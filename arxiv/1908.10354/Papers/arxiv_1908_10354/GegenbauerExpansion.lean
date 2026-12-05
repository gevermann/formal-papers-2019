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

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.MvPolynomial.FunkHeckeGeneral
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_1908_10354.SignedEnergy

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.PositiveDefinite.MercerTrace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Gegenbauer Expansions, Schoenberg Characterization, Absolute Convergence, and Parseval Identity

Formalizes Section 2.1 (Eqs. `(2.1)`–`(2.4)`, including the addition formula `(2.4)`, and unified
Funk–Hecke), Proposition 2.2 (Schoenberg characterization and 4-way TFAE), Lemma 2.3 (absolute and
uniform convergence on `[-1, 1]`), its Section 3.2 finite-positive-terms corollary (Eq. `(3.4)`),
the harmonic Parseval identity for `sphereEnergy f μ`, and a `d = 1` sharpness witness on
`S^{d-1} ⊂ ℝ^d` (`arXiv:1908.10354v1`).

## Main declarations

* `Papers.arxiv_1908_10354.sphereGegenbauerCoeff`,
  `Papers.arxiv_1908_10354.sphereEnergy_uniformSphereMeasure_eq`,
  `Papers.arxiv_1908_10354.sphereEnergy_uniformSphereMeasure_eq_two`,
  `Papers.arxiv_1908_10354.finrank_sphericalHarmonicLpSubmodule_eq`,
  `Papers.arxiv_1908_10354.sum_orthonormalBasis_sphericalHarmonic_eq`.
* `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_tfae`.
* `Papers.arxiv_1908_10354.hasSum_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn`,
  `Papers.arxiv_1908_10354.tendstoUniformlyOn_gegenbauerExpansion_of_isSpherePosDefOn`,
  `Papers.arxiv_1908_10354.tsum_gegenbauerExpansion_eq_of_isSpherePosDefOn`.
* `Papers.arxiv_1908_10354.summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos`,
  `Papers.arxiv_1908_10354.tendstoUniformlyOn_gegenbauerExpansion_of_finite_pos`,
  `Papers.arxiv_1908_10354.sphereHarmonicBasis`,
  `Papers.arxiv_1908_10354.sphereEnergy_eq_tsum_sphericalHarmonic`.
* `Papers.arxiv_1908_10354.exists_isSpherePosDefOn_univ_dim_one_not_eq_gegenbauer`.

## Source correspondence

* `arXiv:1908.10354v1` (Section 2.1–2.2 & Section 3.2):
  * Section 2.1 Eqs. `(2.1)`–`(2.4)`:
    `Papers.arxiv_1908_10354.sphereEnergy_uniformSphereMeasure_eq`,
    `Papers.arxiv_1908_10354.sphereEnergy_uniformSphereMeasure_eq_two`,
    `Papers.arxiv_1908_10354.finrank_sphericalHarmonicLpSubmodule_eq`,
    `Papers.arxiv_1908_10354.sum_orthonormalBasis_sphericalHarmonic_eq`.
  * Proposition 2.2:
    `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg`,
    `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_tfae`.
  * Lemma 2.3:
    `Papers.arxiv_1908_10354.hasSum_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn`,
    `Papers.arxiv_1908_10354.tendstoUniformlyOn_gegenbauerExpansion_of_isSpherePosDefOn`,
    `Papers.arxiv_1908_10354.tsum_gegenbauerExpansion_eq_of_isSpherePosDefOn`.
  * Section 3.2 Eq. `(3.4)` and harmonic Parseval identity:
    `Papers.arxiv_1908_10354.summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos`,
    `Papers.arxiv_1908_10354.tendstoUniformlyOn_gegenbauerExpansion_of_finite_pos`,
    `Papers.arxiv_1908_10354.sphereEnergy_eq_tsum_sphericalHarmonic`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators MvPolynomial

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Private geometric and analytic helpers -/

section Helpers

private lemma inner_mem_Icc_of_mem_sphere {d : ℕ} (x y : Sph d) :
    ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp <| (abs_real_inner_le_norm _ _).trans_eq <| by
    rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property, mul_one]

private lemma inner_self_of_mem_sphere {d : ℕ} (x : Sph d) :
    ⟪(x : Eucl d), (x : Eucl d)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.property, one_pow]

/-- Continuity of the zonal kernel `(x, y) ↦ f ⟪x, y⟫` on `S^{d-1} × S^{d-1}`. -/
theorem continuous_sphereKernel {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Continuous fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ :=
  hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)) fun p ↦ inner_mem_Icc_of_mem_sphere p.1 p.2

private lemma continuous_cos_comp_mul_chebyshev {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (n : ℕ) :
    Continuous fun θ : ℝ ↦
      f (Real.cos θ) * (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ) :=
  (hf.comp_continuous Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
    ((Polynomial.Chebyshev.T ℝ n).continuous.comp Real.continuous_cos)

private lemma intervalIntegrable_weight_mul {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable
      (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ ((((d - 1 : ℕ) : ℝ) - 2) / 2)) volume (-1) 1 := by
  have hd' : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 1)
  have hf' : ContinuousOn f (uIcc (-1 : ℝ) 1) := by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (hf'.mul (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith))
    ).intervalIntegrable

private lemma exists_sphere_pair_with_inner {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ x y : Sph d, ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ = t := by
  let e0 : Eucl d := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e1 : Eucl d := EuclideanSpace.single ⟨1, by omega⟩ 1
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have horth : ⟪e0, e1⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e1, h01]
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hysq : ‖t • e0 + s • e1‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0, he1, mul_one, mul_one,
      sq_abs, sq_abs, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; ring
  refine ⟨⟨e0, mem_sphere_zero_iff_norm.mpr he0⟩,
    ⟨t • e0 + s • e1, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (t • e0 + s • e1)])⟩,
    ?_⟩
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he0, horth]; ring

end Helpers

/-! ### 1. Gegenbauer Coefficients and Algebraic Properties -/

section GegenbauerCoeff

/-- The degree-`n` spherical Gegenbauer coefficient `\widehat{f}_n` of `f : ℝ → ℝ` on
`S^{d-1} ⊂ ℝ^d`, equal to the degree-`n` Funk–Hecke eigenvalue under `uniformSphereMeasure`
for `2 ≤ d` and `0` for `d < 2`. -/
noncomputable def sphereGegenbauerCoeff (d n : ℕ) (f : ℝ → ℝ) : ℝ :=
  if d = 2 then
    (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      f (Real.cos θ) * (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ)
  else if 3 ≤ d then
    (TauCeti.roundSphereVolume (d - 1))⁻¹ *
      MvPolynomial.funkHeckeEigenvalueGeneral (d - 1) n f
  else 0

/-- Definitional formula for `Papers.arxiv_1908_10354.sphereGegenbauerCoeff`. -/
theorem sphereGegenbauerCoeff_def (d n : ℕ) (f : ℝ → ℝ) :
    sphereGegenbauerCoeff d n f =
      if d = 2 then
        (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
          f (Real.cos θ) * (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ)
      else if 3 ≤ d then
        (TauCeti.roundSphereVolume (d - 1))⁻¹ *
          MvPolynomial.funkHeckeEigenvalueGeneral (d - 1) n f
      else 0 := by rfl

/-- The zero kernel has vanishing Gegenbauer coefficients. -/
@[simp, grind =]
theorem sphereGegenbauerCoeff_zero_right (d n : ℕ) :
    sphereGegenbauerCoeff d n (fun _ ↦ 0) = 0 := by
  rw [sphereGegenbauerCoeff_def]; split_ifs <;> simp

/-- Scaling linearity of `Papers.arxiv_1908_10354.sphereGegenbauerCoeff`. -/
theorem sphereGegenbauerCoeff_const_mul (d n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    sphereGegenbauerCoeff d n (fun t ↦ c * f t) = c * sphereGegenbauerCoeff d n f := by
  rw [sphereGegenbauerCoeff_def, sphereGegenbauerCoeff_def]
  split_ifs with h2 h3
  · simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]; ring
  · rw [MvPolynomial.funkHeckeEigenvalueGeneral_const_mul]; ring
  · ring

/-- Negation linearity of `Papers.arxiv_1908_10354.sphereGegenbauerCoeff`. -/
theorem sphereGegenbauerCoeff_neg (d n : ℕ) (f : ℝ → ℝ) :
    sphereGegenbauerCoeff d n (fun t ↦ -f t) = -sphereGegenbauerCoeff d n f := by
  simpa using sphereGegenbauerCoeff_const_mul d n (-1) f

/-- Additivity of `Papers.arxiv_1908_10354.sphereGegenbauerCoeff` for continuous kernels. -/
theorem sphereGegenbauerCoeff_add (d n : ℕ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    sphereGegenbauerCoeff d n (fun t ↦ f t + g t) =
      sphereGegenbauerCoeff d n f + sphereGegenbauerCoeff d n g := by
  rw [sphereGegenbauerCoeff_def, sphereGegenbauerCoeff_def, sphereGegenbauerCoeff_def]
  split_ifs with h2 h3
  · simp_rw [add_mul]
    rw [intervalIntegral.integral_add
      ((continuous_cos_comp_mul_chebyshev hf n).intervalIntegrable _ _)
      ((continuous_cos_comp_mul_chebyshev hg n).intervalIntegrable _ _), mul_add]
  · rw [MvPolynomial.funkHeckeEigenvalueGeneral_add (d - 1) n
      (intervalIntegrable_weight_mul h3 hf) (intervalIntegrable_weight_mul h3 hg), mul_add]
  · ring

/-- Subtraction linearity of `Papers.arxiv_1908_10354.sphereGegenbauerCoeff`. -/
theorem sphereGegenbauerCoeff_sub (d n : ℕ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    sphereGegenbauerCoeff d n (fun t ↦ f t - g t) =
      sphereGegenbauerCoeff d n f - sphereGegenbauerCoeff d n g := by
  have hg' : ContinuousOn (fun t ↦ -g t) (Icc (-1 : ℝ) 1) := hg.neg
  simpa [sub_eq_add_neg, sphereGegenbauerCoeff_neg] using sphereGegenbauerCoeff_add d n hf hg'

/-- Parity transformation under `t ↦ -t`: `\widehat{f(-·)}_n = (-1)^n \widehat{f}_n`. -/
theorem sphereGegenbauerCoeff_comp_neg (d n : ℕ) (f : ℝ → ℝ) :
    sphereGegenbauerCoeff d n (fun t ↦ f (-t)) =
      (-1 : ℝ) ^ n * sphereGegenbauerCoeff d n f := by
  rw [sphereGegenbauerCoeff_def, sphereGegenbauerCoeff_def]
  split_ifs with h2 h3
  · have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ f (-Real.cos θ) * (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ)) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    rw [sub_self, sub_zero] at hsub; rw [← hsub]
    have hcongr : (fun θ : ℝ ↦ f (-Real.cos (Real.pi - θ)) *
          (Polynomial.Chebyshev.T ℝ n).eval (Real.cos (Real.pi - θ))) =
        fun θ ↦ (-1 : ℝ) ^ n * (f (Real.cos θ) *
          (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ)) := by
      ext θ
      rw [Real.cos_pi_sub, neg_neg, ← Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT,
        Polynomial.sphericalGegenbauerPoly_eval_neg]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  · rw [MvPolynomial.funkHeckeEigenvalueGeneral_def, MvPolynomial.funkHeckeEigenvalueGeneral_def]
    have hsub := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ f (-t) *
        (Polynomial.gegenbauerPoly ℝ ((((d - 1 : ℕ) : ℝ) - 1) / 2) n).eval t *
        (1 - t ^ 2) ^ ((((d - 1 : ℕ) : ℝ) - 2) / 2)) (a := (-1 : ℝ)) (b := 1)
    rw [neg_neg] at hsub; rw [← hsub]
    have hcongr : (fun t : ℝ ↦ f (-(-t)) *
          (Polynomial.gegenbauerPoly ℝ ((((d - 1 : ℕ) : ℝ) - 1) / 2) n).eval (-t) *
          (1 - (-t) ^ 2) ^ ((((d - 1 : ℕ) : ℝ) - 2) / 2)) =
        fun t ↦ (-1 : ℝ) ^ n * (f t *
          (Polynomial.gegenbauerPoly ℝ ((((d - 1 : ℕ) : ℝ) - 1) / 2) n).eval t *
          (1 - t ^ 2) ^ ((((d - 1 : ℕ) : ℝ) - 2) / 2)) := by
      ext t; rw [neg_neg, neg_sq, Polynomial.gegenbauerPoly_eval_neg]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  · ring

end GegenbauerCoeff

/-! ### 2. Harmonic Dimensions, Addition Formula, and Unified Funk–Hecke -/

section SphericalHarmonicBridges

/-- Exact dimension identity for `3 ≤ d`:
`(n + d - 2) * dim H_n^d = (2n + d - 2) * C(n + d - 2, d - 2)`. -/
theorem finrank_sphericalHarmonicLpSubmodule_mul_eq {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (n + d - 2) * Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n) =
      (2 * n + d - 2) * (n + d - 2).choose (d - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h1 := MvPolynomial.finrank_harmonicSubmodule_fin_succ (by omega : 2 ≤ m) n
  have hch := Nat.add_one_mul_choose_eq (n + m - 2) (m - 2)
  rw [show n + m - 2 + 1 = n + m - 1 by omega, show m - 2 + 1 = m - 1 by omega,
    ← Nat.choose_symm (by omega : m - 2 ≤ n + m - 2), show n + m - 2 - (m - 2) = n by omega] at hch
  rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule, show n + (m + 1) - 2 = n + m - 1 by omega,
    show 2 * n + (m + 1) - 2 = 2 * n + m - 1 by omega, show m + 1 - 2 = m - 1 by omega]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m - 1) (by
    calc (m - 1) * ((n + m - 1) *
            Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ n))
        = (n + m - 1) * ((m - 1) *
            Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ n)) := by ring
      _ = (2 * n + m - 1) * ((n + m - 1) * (n + m - 2).choose n) := by rw [h1]; ring
      _ = (m - 1) * ((2 * n + m - 1) * (n + m - 1).choose (m - 1)) := by rw [hch]; ring)

private lemma finrank_harmonicSubmodule_fin_two_aux (j : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ j) = if j = 0 then 1 else 2 := by
  have hmult (k : ℕ) : (2 : ℕ).multichoose k = k + 1 := by
    rw [Nat.multichoose_eq, show 2 + k - 1 = k + 1 by omega, Nat.choose_succ_self_right]
  rcases j with _ | _ | e
  · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
  · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin, hmult (e + 2), hmult e]
    simp

/-- Closed-form dimension of `MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n` for `2 ≤ d`. -/
theorem finrank_sphericalHarmonicLpSubmodule_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n) =
      if d = 2 then (if n = 0 then 1 else 2)
      else (2 * n + d - 2) * (n + d - 2).choose (d - 2) / (n + d - 2) := by
  by_cases h2 : d = 2
  · subst h2; simp only [↓reduceIte, MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
      finrank_harmonicSubmodule_fin_two_aux]
  · simp only [h2, ↓reduceIte]
    exact Nat.eq_div_of_mul_eq_right (by omega : n + d - 2 ≠ 0)
      (finrank_sphericalHarmonicLpSubmodule_mul_eq (by omega) n)

/-- For `2 ≤ d`, every spherical harmonic subspace `H_n^d` has strictly positive dimension. -/
theorem finrank_sphericalHarmonicLpSubmodule_pos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n) := by
  by_cases h2 : d = 2
  · subst h2; rw [finrank_sphericalHarmonicLpSubmodule_eq le_rfl]; split_ifs <;> omega
  · have hpos : 0 < (2 * n + d - 2) * (n + d - 2).choose (d - 2) :=
      Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    rw [← finrank_sphericalHarmonicLpSubmodule_mul_eq (by omega) n] at hpos
    exact Nat.pos_of_mul_pos_left hpos

private lemma finrank_harmonic_pos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (0 : ℝ) < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [← MvPolynomial.finrank_sphericalHarmonicLpSubmodule (σ := Fin d) n]
  exact Nat.cast_pos.mpr (finrank_sphericalHarmonicLpSubmodule_pos hd n)

/-- Uniform bound `|P_n^{(d)}(t)| ≤ 1` on `[-1, 1]` for all `2 ≤ d`. -/
theorem abs_sphericalGegenbauerPoly_eval_le_one {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(Polynomial.sphericalGegenbauerPoly ℝ d n).eval t| ≤ 1 := by
  by_cases h2 : d = 2
  · subst h2
    rw [Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT, ← Real.cos_arccos ht.1 ht.2,
      Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  · have h3 : 3 ≤ d := by omega
    have hlam : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast h3
      linarith
    have hpos := Polynomial.eval_one_gegenbauerPoly_pos hlam n
    rw [Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ h3 n, Polynomial.eval_mul,
      Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul, div_le_one hpos]
    exact Polynomial.abs_gegenbauerPoly_eval_le_eval_one hlam n ht

private lemma norm_gegenbauerTerm_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
      (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t‖ ≤
      |sphereGegenbauerCoeff d n f| *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (abs_sphericalGegenbauerPoly_eval_le_one hd n ht)

/-- **Spherical harmonic addition formula**: for `2 ≤ d` and any
`L²(uniformSphereMeasure)`-orthonormal basis `b` of `sphericalHarmonicLpSubmodule (Fin d) n`,
`∑ j, Y_j(x) Y_j(y) = dim H_n^d * P_n^{(d)}(⟪x, y⟫)`. -/
theorem sum_orthonormalBasis_sphericalHarmonic_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {J : Type*} [Fintype J]
    (b : OrthonormalBasis J ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n))
    (x y : Sph d) :
    ∑ j : J,
        ((MvPolynomial.sphericalHarmonicEquivLp n).symm (b j) : C(Sph d, ℝ)) x *
          ((MvPolynomial.sphericalHarmonicEquivLp n).symm (b j) : C(Sph d, ℝ)) y =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
        (Polynomial.sphericalGegenbauerPoly ℝ d n).eval ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ := by
  rw [← MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis n b y x,
    InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd n y x]

private lemma poly_eq_sum_chebyshevT :
    ∀ (m : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ m →
      ∃ c : ℕ → ℝ, Q = ∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ k
  | 0, Q, hQ => ⟨fun _ ↦ Q.coeff 0, by
      simpa using Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | m + 1, Q, hQ => by
      let T := Polynomial.sphericalGegenbauerPoly ℝ 2 (m + 1)
      have hTeq : T = Polynomial.Chebyshev.T ℝ (m + 1 : ℕ) :=
        Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT ℝ (m + 1)
      have hdeg : T.natDegree = m + 1 :=
        Polynomial.natDegree_sphericalGegenbauerPoly ℝ le_rfl (m + 1)
      have hlc : T.coeff (m + 1) ≠ 0 := hdeg ▸ Polynomial.leadingCoeff_ne_zero.mpr fun h ↦
        (one_ne_zero (α := ℝ)) <| by
          simpa [T, Polynomial.eval_one_sphericalGegenbauerPoly ℝ le_rfl] using
            congrArg (Polynomial.eval (1 : ℝ)) h
      let a : ℝ := Q.coeff (m + 1) / T.coeff (m + 1)
      let R : Polynomial ℝ := Q - Polynomial.C a * T
      obtain ⟨c, hc⟩ := poly_eq_sum_chebyshevT m R (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        fun k hk ↦ by
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases hkm : k = m + 1
          · subst hkm; dsimp only [a]; rw [div_mul_cancel₀ _ hlc, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), mul_zero, sub_zero])
      refine ⟨fun k ↦ if k = m + 1 then a else c k, ?_⟩
      rw [Finset.sum_range_succ]; simp only [↓reduceIte, ← hTeq]
      rw [show ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (if k = m + 1 then a else c k) * Polynomial.Chebyshev.T ℝ k = R by
        rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by
          simp [show k ≠ m + 1 by have := Finset.mem_range.mp hk; omega]]
      dsimp only [R]; ring

private lemma integral_uniformSphereMeasure_funkHecke_fin_two_aux {n : ℕ} (ξ : Sph 2)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 2) n) :
    ∫ η : Sph 2, f ⟪(ξ : Eucl 2), (η : Eucl 2)⟫_ℝ * (Y : C(Sph 2, ℝ)) η
        ∂TauCeti.Probability.uniformSphereMeasure (Eucl 2) =
      ((Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        f (Real.cos θ) * (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ)) *
        (Y : C(Sph 2, ℝ)) ξ := by
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl 2)
  let F (g : ℝ → ℝ) : ℝ :=
    ∫ η : Sph 2, g ⟪(ξ : Eucl 2), (η : Eucl 2)⟫_ℝ * (Y : C(Sph 2, ℝ)) η ∂σ
  let G (g : ℝ → ℝ) : ℝ :=
    ((Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      g (Real.cos θ) * (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ)) * (Y : C(Sph 2, ℝ)) ξ
  have hT (k : ℕ) : F (fun t ↦ (Polynomial.Chebyshev.T ℝ k).eval t) =
      G (fun t ↦ (Polynomial.Chebyshev.T ℝ k).eval t) := by
    dsimp only [F, G]
    let Zk := MvPolynomial.zonalHarmonic (σ := Fin 2) k ξ
    have hdim_k : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ k) : ℝ) =
        if k = 0 then 1 else 2 := by rw [finrank_harmonicSubmodule_fin_two_aux]; split_ifs <;> simp
    have hTk (η : Sph 2) : (Polynomial.Chebyshev.T ℝ k).eval ⟪(ξ : Eucl 2), (η : Eucl 2)⟫_ℝ =
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ k) : ℝ)⁻¹ *
          (Zk : C(Sph 2, ℝ)) η := by
      have hz := InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
        (D := 2) le_rfl k ξ η
      rw [Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT, real_inner_comm] at hz
      rw [hz, ← mul_assoc, inv_mul_cancel₀ (finrank_harmonic_pos le_rfl k).ne', one_mul]
    simp_rw [hTk, mul_assoc]
    rw [integral_const_mul, ← Polynomial.Chebyshev.integral_measureT_eq_integral_cos
      (f := fun t ↦ (Polynomial.Chebyshev.T ℝ k).eval t * (Polynomial.Chebyshev.T ℝ n).eval t)]
    by_cases hkn : k = n
    · subst hkn; rw [MvPolynomial.integral_zonalHarmonic_mul, hdim_k]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.cast_zero, Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]; simp
      · rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hk0]
        simp only [hk0, ↓reduceIte, ← mul_assoc]; congr 1; field_simp [Real.pi_pos.ne']
    · rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Zk.2 with ⟨p, hp, hpeq⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2 with ⟨q, hq, hqeq⟩
      rw [← hpeq, ← hqeq,
        MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp hq hkn,
        Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkn]; ring
  have hpoly (P : Polynomial ℝ) : F (fun t ↦ P.eval t) = G (fun t ↦ P.eval t) := by
    dsimp only [F, G]
    obtain ⟨c, hP⟩ := poly_eq_sum_chebyshevT P.natDegree P le_rfl
    have hev (t : ℝ) : P.eval t =
        ∑ k ∈ Finset.range (P.natDegree + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t := by
      conv_lhs => rw [hP]
      rw [Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hi (k : ℕ) : Integrable (fun η : Sph 2 ↦ c k *
        ((Polynomial.Chebyshev.T ℝ k).eval ⟪(ξ : Eucl 2), (η : Eucl 2)⟫_ℝ *
          (Y : C(Sph 2, ℝ)) η)) σ :=
      (continuous_const.mul (((Polynomial.Chebyshev.T ℝ k).continuous.comp
        (continuous_const.inner continuous_subtype_val)).mul Y.1.continuous)
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hj (k : ℕ) : IntervalIntegrable (fun θ : ℝ ↦ c k *
        ((Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) *
          (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ))) volume 0 Real.pi :=
      (continuous_const.mul (continuous_cos_comp_mul_chebyshev
        (Polynomial.Chebyshev.T ℝ k).continuous.continuousOn n)).intervalIntegrable _ _
    simp_rw [hev, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun k _ ↦ hi k, intervalIntegral.integral_finsetSum fun k _ ↦ hj k,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, intervalIntegral.integral_const_mul]
      have hk := hT k
      dsimp only [F, G] at hk
      rw [hk]; ring
  obtain ⟨CY, hCY⟩ := isCompact_univ.exists_bound_of_continuousOn Y.1.continuous.continuousOn
  set C1 : ℝ := max CY 0; set M : ℝ := C1 + |(Y : C(Sph 2, ℝ)) ξ| + 1
  have hM : 0 < M := by positivity
  suffices hzero : ∀ ε > 0, |F f - G f| ≤ ε from sub_eq_zero.mp <| by_contra fun hne ↦ by
    have hpos : 0 < |F f - G f| := abs_pos.mpr hne
    linarith [hzero (|F f - G f| / 2) (half_pos hpos)]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf (ε / M) (div_pos hε hM)
  have hi1 : Integrable (fun η : Sph 2 ↦ f ⟪(ξ : Eucl 2), (η : Eucl 2)⟫_ℝ *
      (Y : C(Sph 2, ℝ)) η) σ :=
    (((continuous_sphereKernel hf).comp (continuous_const.prodMk continuous_id)).mul
      Y.1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun η : Sph 2 ↦ P.eval ⟪(ξ : Eucl 2), (η : Eucl 2)⟫_ℝ *
      (Y : C(Sph 2, ℝ)) η) σ :=
    ((P.continuous.comp (continuous_const.inner continuous_subtype_val)).mul
      Y.1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : |F f - F (fun t ↦ P.eval t)| ≤ (ε / M) * C1 := by
    dsimp only [F]; rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono (hi1.sub hi2).norm (integrable_const _) fun η ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
    rw [Real.norm_eq_abs, Pi.sub_apply, ← sub_mul, abs_mul, abs_sub_comm]
    exact mul_le_mul (hP _ (inner_mem_Icc_of_mem_sphere ξ η)).le
      ((hCY η (mem_univ η)).trans (le_max_left _ _)) (abs_nonneg _) (div_pos hε hM).le
  have h2 : |G f - G (fun t ↦ P.eval t)| ≤ (ε / M) * |(Y : C(Sph 2, ℝ)) ξ| := by
    dsimp only [G]
    rw [← sub_mul, ← mul_sub, ← intervalIntegral.integral_sub
      ((continuous_cos_comp_mul_chebyshev hf n).intervalIntegrable _ _)
      ((continuous_cos_comp_mul_chebyshev P.continuous.continuousOn n).intervalIntegrable _ _),
      abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / M)
      (f := fun θ ↦ f (Real.cos θ) * (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ) -
        P.eval (Real.cos θ) * (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ))
      (a := (0 : ℝ)) (b := Real.pi) fun θ _ ↦ by
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_sub_comm, Polynomial.Chebyshev.T_real_cos]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (hP _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hnorm
    calc (Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..Real.pi, _| * |(Y : C(Sph 2, ℝ)) ξ|
        ≤ (Real.pi)⁻¹ * ((ε / M) * Real.pi) * |(Y : C(Sph 2, ℝ)) ξ| := by gcongr
      _ = (ε / M) * |(Y : C(Sph 2, ℝ)) ξ| := by field_simp [Real.pi_pos.ne']
  have hle : (ε / M) * C1 + (ε / M) * |(Y : C(Sph 2, ℝ)) ξ| ≤ ε := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hM]; dsimp only [M]; nlinarith
  have hre : F f - G f = (F f - F (fun t ↦ P.eval t)) - (G f - G (fun t ↦ P.eval t)) := by
    linarith [hpoly P]
  exact (hre ▸ (abs_sub _ _).trans (add_le_add h1 h2)).trans hle

/-- **Unified Funk–Hecke formula** under `uniformSphereMeasure` for all `2 ≤ d`:
`∫ η, f ⟪ξ, η⟫ * Y η ∂σ = sphereGegenbauerCoeff d n f * Y ξ`. -/
theorem integral_sphere_kernel_mul_harmonic {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (ξ : Sph d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) :
    ∫ η : Sph d, f ⟪(ξ : Eucl d), (η : Eucl d)⟫_ℝ * (Y : C(Sph d, ℝ)) η
        ∂TauCeti.Probability.uniformSphereMeasure (Eucl d) =
      sphereGegenbauerCoeff d n f * (Y : C(Sph d, ℝ)) ξ := by
  by_cases h2 : d = 2
  · subst h2; rw [sphereGegenbauerCoeff_def]; simp only [↓reduceIte]
    exact integral_uniformSphereMeasure_funkHecke_fin_two_aux ξ hf Y
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [sphereGegenbauerCoeff_def]
    simp only [show m + 1 ≠ 2 by omega, ↓reduceIte, show 3 ≤ m + 1 by omega, Nat.add_sub_cancel]
    have hfh := MvPolynomial.integral_toSphere_funkHecke_of_continuousOn (by omega : 2 ≤ m) ξ hf Y
    rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure m,
      integral_smul_measure, ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos m).le,
      smul_eq_mul] at hfh
    have hvol : TauCeti.roundSphereVolume m ≠ 0 := (TauCeti.roundSphereVolume_pos m).ne'
    apply mul_left_cancel₀ hvol; rw [hfh]; field_simp [hvol]

/-- The sphere energy of the uniform measure equals `sphereGegenbauerCoeff d 0 f` (`2 ≤ d`). -/
theorem sphereEnergy_uniformSphereMeasure_eq_sphereGegenbauerCoeff {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    sphereEnergy f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) =
      sphereGegenbauerCoeff d 0 f := by
  let ξ : Sph d := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let Y₁ : MvPolynomial.sphericalHarmonicSubmodule (Fin d) 0 :=
    ⟨1, by simpa using MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin d)⟩
  rw [← spherePotential_uniformSphereMeasure_eq_sphereEnergy hf ξ, spherePotential_def]
  simpa [Y₁] using integral_sphere_kernel_mul_harmonic hd 0 ξ hf Y₁

/-- Explicit integral formula (Eq. `(2.1)`) for `sphereEnergy f σ` on `S^{d-1}` (`2 ≤ d`):
`I_f(σ) = (ω_{d-2} / ω_{d-1}) ∫_{-1}^1 f(t) (1 - t^2)^{(d-3)/2} dt`. -/
theorem sphereEnergy_uniformSphereMeasure_eq {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    sphereEnergy f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) =
      (TauCeti.roundSphereVolume (d - 2) / TauCeti.roundSphereVolume (d - 1)) *
        ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  rw [sphereEnergy_uniformSphereMeasure_eq_sphereGegenbauerCoeff hd hf, sphereGegenbauerCoeff_def]
  by_cases h2 : d = 2
  · subst h2; simp only [↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
      Polynomial.eval_one, mul_one]
    have hcos : ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) =
        ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (-(1 : ℝ) / 2) := by
      rw [← Polynomial.Chebyshev.integral_measureT_eq_integral_cos,
        Polynomial.Chebyshev.integral_measureT]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by nlinarith [ht.1, ht.2])]; ring_nf
    have hvol0 : TauCeti.roundSphereVolume 0 = 2 := by
      rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
      simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    have hvol1 : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
      rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; norm_num [Real.Gamma_one]
    rw [show 2 - 2 = 0 by rfl, show 2 - 1 = 1 by rfl, hvol0, hvol1,
      show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 : ℝ) / 2 by norm_num, hcos]
    congr 1; field_simp [Real.pi_pos.ne']
  · simp only [h2, ↓reduceIte, show 3 ≤ d by omega]
    rw [MvPolynomial.funkHeckeEigenvalueGeneral_eq_roundSphereVolume_mul (by omega : 2 ≤ d - 1) 0 f]
    simp only [Polynomial.gegenbauerPoly_zero, Polynomial.eval_one, div_one, mul_one]
    rw [show d - 1 - 1 = d - 2 by omega,
      show (((d - 1 : ℕ) : ℝ) - 2) / 2 = ((d : ℝ) - 3) / 2 by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring]; ring

/-- Explicit `[0, π]` trigonometric formula for `sphereEnergy f σ` on `S^1 ⊂ ℝ^2`. -/
theorem sphereEnergy_uniformSphereMeasure_eq_two {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    sphereEnergy f (TauCeti.Probability.uniformSphereMeasure (Eucl 2)) =
      (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
  rw [sphereEnergy_uniformSphereMeasure_eq_sphereGegenbauerCoeff le_rfl hf,
    sphereGegenbauerCoeff_def]; simp

/-- Orthogonality of `sphereGegenbauerCoeff` on normalized spherical Gegenbauer polynomials:
`\widehat{P_m^{(d)}}_n = (dim H_n^d)⁻¹` if `m = n` and `0` otherwise (`2 ≤ d`). -/
theorem sphereGegenbauerCoeff_sphericalGegenbauerPoly {d : ℕ} (hd : 2 ≤ d) (m n : ℕ) :
    sphereGegenbauerCoeff d n (fun t ↦ (Polynomial.sphericalGegenbauerPoly ℝ d m).eval t) =
      if m = n then (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)⁻¹
      else 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let ξ : Sph d := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let Zm := MvPolynomial.zonalHarmonic (σ := Fin d) m ξ
  let Zn := MvPolynomial.zonalHarmonic (σ := Fin d) n ξ
  have hfh := integral_sphere_kernel_mul_harmonic hd n ξ
    (Polynomial.sphericalGegenbauerPoly ℝ d m).continuous.continuousOn Zn
  rw [MvPolynomial.zonalHarmonic_apply_self] at hfh
  have hPm (η : Sph d) :
      (Polynomial.sphericalGegenbauerPoly ℝ d m).eval ⟪(ξ : Eucl d), (η : Eucl d)⟫_ℝ =
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) : ℝ)⁻¹ *
          (Zm : C(Sph d, ℝ)) η := by
    rw [InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd m ξ η,
      real_inner_comm, ← mul_assoc, inv_mul_cancel₀ (finrank_harmonic_pos hd m).ne', one_mul]
  simp_rw [hPm, mul_assoc] at hfh; rw [integral_const_mul] at hfh
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    rw [MvPolynomial.integral_zonalHarmonic_mul, MvPolynomial.zonalHarmonic_apply_self,
      inv_mul_cancel₀ (finrank_harmonic_pos hd m).ne'] at hfh
    exact eq_inv_of_mul_eq_one_left hfh.symm
  · simp only [hmn, ↓reduceIte]
    rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Zm.2 with ⟨p, hp, hpeq⟩
    rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Zn.2 with ⟨q, hq, hqeq⟩
    rw [← hpeq, ← hqeq,
      MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp hq hmn,
      mul_zero] at hfh
    exact (mul_eq_zero.mp hfh.symm).resolve_right (finrank_harmonic_pos hd n).ne'

/-- Constant kernels have `sphereGegenbauerCoeff d n (fun _ ↦ c) = if n = 0 then c else 0`. -/
theorem sphereGegenbauerCoeff_const {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (c : ℝ) :
    sphereGegenbauerCoeff d n (fun _ ↦ c) = if n = 0 then c else 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [show (fun _ : ℝ ↦ c) = fun t ↦ c * (Polynomial.sphericalGegenbauerPoly ℝ d 0).eval t by
      ext t; simp,
    sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_sphericalGegenbauerPoly hd 0 n]
  by_cases hn : n = 0
  · subst hn; simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1)]
  · simp [Ne.symm hn, hn]

/-- Adding a constant `c` shifts only the degree-`0` Gegenbauer coefficient by `c` (`2 ≤ d`). -/
theorem sphereGegenbauerCoeff_add_const {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (c : ℝ) :
    sphereGegenbauerCoeff d n (fun t ↦ f t + c) =
      sphereGegenbauerCoeff d n f + if n = 0 then c else 0 := by
  rw [sphereGegenbauerCoeff_add d n hf continuousOn_const, sphereGegenbauerCoeff_const hd n c]

end SphericalHarmonicBridges

/-! ### 3. Integral Operator Diagonalization and Proposition 2.2 -/

section SchoenbergCharacterization

/-- The continuous symmetric zonal kernel `(x, y) ↦ f ⟪x, y⟫` on `S^{d-1} × S^{d-1}`. -/
noncomputable def sphereKernelMap {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    C(Sph d × Sph d, ℝ) :=
  ⟨fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ, continuous_sphereKernel hf⟩

/-- Definitional formula for `Papers.arxiv_1908_10354.sphereKernelMap`. -/
theorem sphereKernelMap_def {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    sphereKernelMap hf =
      ⟨fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ, continuous_sphereKernel hf⟩ :=
  by rfl

/-- Evaluation formula for `Papers.arxiv_1908_10354.sphereKernelMap`. -/
@[simp, grind =]
theorem sphereKernelMap_apply {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (x y : Sph d) : sphereKernelMap hf (x, y) = f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ := by rfl

/-- Symmetry of `Papers.arxiv_1908_10354.sphereKernelMap`. -/
theorem sphereKernelMap_symm {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (x y : Sph d) : sphereKernelMap hf (x, y) = sphereKernelMap hf (y, x) := by
  simp only [sphereKernelMap_apply, real_inner_comm]

/-- Every degree-`n` spherical harmonic is an eigenfunction of the Hilbert–Schmidt integral
operator `T_K` on `L²(uniformSphereMeasure)` with eigenvalue `sphereGegenbauerCoeff d n f`. -/
theorem hilbertSchmidtIntegralCLM_toLp_sphericalHarmonic {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) :
    let σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
    MeasureTheory.hilbertSchmidtIntegralCLM
        ((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ) ((Y : C(Sph d, ℝ)).toLp 2 σ ℝ) =
      sphereGegenbauerCoeff d n f • (Y : C(Sph d, ℝ)).toLp 2 σ ℝ := by
  intro σ
  refine MeasureTheory.hilbertSchmidtIntegralCLM_eq_iff.mpr ?_
  filter_upwards
    [Measure.ae_ae_of_ae_prod ((sphereKernelMap hf).coeFn_toLp (p := 2) (μ := σ.prod σ) (𝕜 := ℝ)),
      Lp.coeFn_smul (sphereGegenbauerCoeff d n f) ((Y : C(Sph d, ℝ)).toLp 2 σ ℝ),
      (Y : C(Sph d, ℝ)).coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ)] with x hx hsmul hYx
  have hint :
      ∫ y : Sph d, ((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ) (x, y) *
          ((Y : C(Sph d, ℝ)).toLp 2 σ ℝ) y ∂σ =
        ∫ y : Sph d, f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ * (Y : C(Sph d, ℝ)) y ∂σ :=
    integral_congr_ae <| by
      filter_upwards [hx, (Y : C(Sph d, ℝ)).coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ)] with y hxy hYy
      rw [hxy, hYy, sphereKernelMap_apply]
  rw [hint, integral_sphere_kernel_mul_harmonic hd n x hf Y, hsmul, Pi.smul_apply, hYx,
    smul_eq_mul]

private lemma hilbertSchmidtIntegralCLM_sphericalHarmonicHilbertBasis {d : ℕ} [Nonempty (Fin d)]
    (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (idx : Σ n : ℕ, Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n))) :
    let σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
    MeasureTheory.hilbertSchmidtIntegralCLM ((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ)
        (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d) idx) =
      sphereGegenbauerCoeff d idx.1 f •
        MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d) idx := by
  obtain ⟨Y, hY, hYeq⟩ := MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicHilbertBasis_mem (σ := Fin d) idx)
  rw [← hYeq]; exact hilbertSchmidtIntegralCLM_toLp_sphericalHarmonic hd idx.1 hf ⟨Y, hY⟩

private lemma isSelfAdjoint_hilbertSchmidtIntegralCLM_sphereKernelMap {d : ℕ}
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    let σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
    IsSelfAdjoint (MeasureTheory.hilbertSchmidtIntegralCLM
      ((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ)) := by
  intro σ
  refine MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (MeasureTheory.adjointKernelL2_eq_iff.mpr ?_)
  filter_upwards
    [(sphereKernelMap hf).coeFn_toLp (p := 2) (μ := σ.prod σ) (𝕜 := ℝ),
      (Measure.measurePreserving_swap (μ := σ) (ν := σ)).quasiMeasurePreserving.ae_eq_comp
        ((sphereKernelMap hf).coeFn_toLp (p := 2) (μ := σ.prod σ) (𝕜 := ℝ))] with p hp hpswap
  change starRingEnd ℝ (((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ) p.swap) =
    ((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ) p
  have hpswap' : ((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ) p.swap = sphereKernelMap hf p.swap :=
    hpswap
  rw [hpswap', hp, RCLike.conj_to_real, Prod.swap, sphereKernelMap_symm]

private lemma isPositive_of_hilbertBasis_eigenvalues {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : E →L[ℝ] E} (hsa : IsSelfAdjoint T) (b : HilbertBasis ι ℝ E)
    {c : ι → ℝ} (hTb : ∀ i, T (b i) = c i • b i) (hc : ∀ i, 0 ≤ c i) : T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨hsa, fun u ↦ ?_⟩
  rw [real_inner_comm]
  have hsum : HasSum (fun i ↦ ⟪u, T (b.repr u i • b i)⟫_ℝ) ⟪u, T u⟫_ℝ :=
    ((b.hasSum_repr u).mapL T).mapL (innerSL ℝ u)
  refine hsum.nonneg fun i ↦ ?_
  rw [map_smul, hTb i, smul_smul, inner_smul_right, b.repr_apply_apply, real_inner_comm (b i) u]
  have hsq : ⟪b i, u⟫_ℝ * c i * ⟪b i, u⟫_ℝ = c i * (⟪b i, u⟫_ℝ) ^ 2 := by ring
  rw [hsq]; exact mul_nonneg (hc i) (sq_nonneg _)

/-- **Schoenberg's theorem**: for `2 ≤ d` and `f` continuous on `[-1, 1]`, `f` is positive
definite on `S^{d-1}` iff all `sphereGegenbauerCoeff d n f ≥ 0`. -/
theorem isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IsSpherePosDefOn (univ : Set (Sph d)) f ↔ ∀ n : ℕ, 0 ≤ sphereGegenbauerCoeff d n f := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  set T := MeasureTheory.hilbertSchmidtIntegralCLM ((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ)
  set b := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d)
  constructor
  · intro hpd n
    have hT_pos : T.IsPositive :=
      MeasureTheory.isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (K := sphereKernelMap hf)
        fun N x ↦ (isSpherePosDefOn_iff_posSemidef_real.mp hpd) N x (fun _ ↦ mem_univ _)
    let idx : Σ k : ℕ,
        Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) k)) :=
      ⟨n, ⟨0, finrank_sphericalHarmonicLpSubmodule_pos hd n⟩⟩
    have h0 := hT_pos.inner_nonneg_right (b idx)
    rwa [hilbertSchmidtIntegralCLM_sphericalHarmonicHilbertBasis hd hf idx, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 idx, one_pow, mul_one] at h0
  · intro hc
    have hT_pos : T.IsPositive :=
      isPositive_of_hilbertBasis_eigenvalues
        (isSelfAdjoint_hilbertSchmidtIntegralCLM_sphereKernelMap hf) b
        (hilbertSchmidtIntegralCLM_sphericalHarmonicHilbertBasis hd hf) fun i ↦ hc i.1
    rw [isSpherePosDefOn_iff_posSemidef_real]
    exact fun N x _ ↦ MeasureTheory.posSemidef_of_isPositive_hilbertSchmidtIntegralCLM
      (sphereKernelMap_symm hf) hT_pos N x

/-- **Four-way characterization of positive definite spherical kernels**: equivalence on `S^{d-1}`
(`2 ≤ d`) for `f` continuous on `[-1, 1]` between positive definiteness, nonnegative signed energy,
nonnegative Gegenbauer coefficients, and nonnegative energy minimization by the uniform surface
measure. -/
theorem isSpherePosDefOn_univ_tfae {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    List.TFAE
      [ IsSpherePosDefOn (univ : Set (Sph d)) f,
        ∀ ν : SignedMeasure (Sph d), 0 ≤ sphereSignedEnergy f ν,
        ∀ n : ℕ, 0 ≤ sphereGegenbauerCoeff d n f,
        IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) ∧
          0 ≤ sphereEnergy f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) ] := by
  tfae_have 1 ↔ 2 := isSpherePosDefOn_univ_iff_sphereSignedEnergy_nonneg hf
  tfae_have 1 ↔ 3 := isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hf
  tfae_have 1 ↔ 4 :=
    isSpherePosDefOn_univ_iff_uniformSphereMeasure_minimizer_nonneg (by omega : 1 ≤ d) hf
  tfae_finish

end SchoenbergCharacterization

/-! ### 4. Absolute/Uniform Convergence (Lemma 2.3) and Parseval Energy Identity -/

section ConvergenceAndParseval

/-- **Mercer trace identity for positive definite spherical kernels**: for `2 ≤ d`, `f` continuous
on `[-1, 1]`, and `IsSpherePosDefOn univ f`, `∑_n \widehat{f}_n * dim H_n^d` sums to `f 1`. -/
theorem hasSum_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hpd : IsSpherePosDefOn (univ : Set (Sph d)) f) :
    HasSum (fun n : ℕ ↦ sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)) (f 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  set T := MeasureTheory.hilbertSchmidtIntegralCLM ((sphereKernelMap hf).toLp 2 (σ.prod σ) ℝ)
  set b := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d)
  obtain ⟨hT_nuc, hT_tr⟩ := MeasureTheory.mercer_nuclearENorm_lt_top_and_operatorTrace_eq
    (μ := σ) (K := sphereKernelMap hf)
    (fun N x ↦ (isSpherePosDefOn_iff_posSemidef_real.mp hpd) N x (fun _ ↦ mem_univ _))
  have hT_mem : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (Lp ℝ 2 σ) (Lp ℝ 2 σ)).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hc_nn := (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hf).mp hpd
  have hdiag (idx : Σ n : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n))) :
      ⟪b idx, T (b idx)⟫_ℝ = sphereGegenbauerCoeff d idx.1 f := by
    rw [hilbertSchmidtIntegralCLM_sphericalHarmonicHilbertBasis hd hf idx, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 idx, one_pow, mul_one]
  have hsum_sigma : Summable fun idx :
      Σ n : ℕ, Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)) ↦
        sphereGegenbauerCoeff d idx.1 f :=
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hT_mem b).congr fun idx ↦ by
      rw [hdiag idx, Real.norm_eq_abs, abs_of_nonneg (hc_nn idx.1)]
  have hinner_eq (n : ℕ) :
      (∑' _ : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          sphereGegenbauerCoeff d n f) =
        sphereGegenbauerCoeff d n f *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      MvPolynomial.finrank_sphericalHarmonicLpSubmodule, mul_comm]
  have hsum_nat : Summable fun n : ℕ ↦ sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) := by
    simpa only [hinner_eq] using hsum_sigma.sigma
  have htsum_eq : (∑' n : ℕ, sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)) = f 1 := by
    have htr := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT_mem b
    simp_rw [hdiag] at htr; simp_rw [← hinner_eq]
    rw [← hsum_sigma.tsum_sigma, htr, hT_tr,
      show (fun x : Sph d ↦ sphereKernelMap hf (x, x)) = fun _ ↦ f 1 by
        ext x; rw [sphereKernelMap_apply, inner_self_of_mem_sphere],
      integral_const, probReal_univ, one_smul]
  exact htsum_eq ▸ hsum_nat.hasSum

/-- Summability of `n ↦ sphereGegenbauerCoeff d n f * dim H_n^d` for positive definite kernels. -/
theorem summable_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hpd : IsSpherePosDefOn (univ : Set (Sph d)) f) :
    Summable fun n : ℕ ↦ sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) :=
  (hasSum_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn hd hf hpd).summable

/-- Exact sum `∑' n, sphereGegenbauerCoeff d n f * dim H_n^d = f 1` for positive definite kernels.
-/
theorem tsum_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hpd : IsSpherePosDefOn (univ : Set (Sph d)) f) :
    (∑' n : ℕ, sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)) = f 1 :=
  (hasSum_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn hd hf hpd).tsum_eq

/-- Uniqueness of Gegenbauer coefficients on `[-1, 1]` (`2 ≤ d`). -/
theorem eq_on_Icc_of_forall_sphereGegenbauerCoeff_eq {d : ℕ} (hd : 2 ≤ d)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hcoeff : ∀ n : ℕ, sphereGegenbauerCoeff d n f = sphereGegenbauerCoeff d n g)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : f t = g t := by
  let h : ℝ → ℝ := fun s ↦ f s - g s
  have hh : ContinuousOn h (Icc (-1 : ℝ) 1) := hf.sub hg
  have hh0 (n : ℕ) : sphereGegenbauerCoeff d n h = 0 := by
    rw [sphereGegenbauerCoeff_sub d n hf hg, hcoeff n, sub_self]
  have hpd : IsSpherePosDefOn (univ : Set (Sph d)) h :=
    (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hh).mpr fun n ↦ by
      rw [hh0 n]
  have hpd_neg : IsSpherePosDefOn (univ : Set (Sph d)) (fun s ↦ -h s) :=
    (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd
      (show ContinuousOn (fun s ↦ -h s) _ from hh.neg)).mpr fun n ↦ by
        rw [sphereGegenbauerCoeff_neg, hh0 n, neg_zero]
  obtain ⟨x, y, hxy⟩ := exists_sphere_pair_with_inner hd ht
  have hyx : ⟪(y : Eucl d), (x : Eucl d)⟫_ℝ = t := by rw [real_inner_comm, hxy]
  have h1_nn : 0 ≤ h 1 := by
    simpa [inner_self_of_mem_sphere] using
      (isSpherePosDefOn_iff_real_quadForm.mp hpd) 1 ![x] (fun _ ↦ mem_univ _) ![1]
  have h1_np : h 1 ≤ 0 := by
    have hq := (isSpherePosDefOn_iff_real_quadForm.mp hpd_neg) 1 ![x] (fun _ ↦ mem_univ _) ![1]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, inner_self_of_mem_sphere] at hq
    linarith
  have h2 := (isSpherePosDefOn_iff_real_quadForm.mp hpd) 2 ![x, y] (fun _ ↦ mem_univ _) ![-h t, 1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_self_of_mem_sphere,
    hxy, hyx, le_antisymm h1_np h1_nn] at h2
  exact sub_eq_zero.mp (by nlinarith : h t = 0)

/-- If `f` is continuous on `[-1, 1]` and `∑_n |c_n| * dim H_n^d < ∞`, then the Gegenbauer
expansion converges uniformly to `f` on `[-1, 1]` (`2 ≤ d`). -/
theorem tendstoUniformlyOn_gegenbauerExpansion_of_summable {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hsum : Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N,
        sphereGegenbauerCoeff d n f *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t)
      f atTop (Icc (-1 : ℝ) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let u : ℕ → ℝ → ℝ := fun n t ↦ sphereGegenbauerCoeff d n f *
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
    (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t
  have hbound : ∀ n t, t ∈ Icc (-1 : ℝ) 1 → ‖u n t‖ ≤ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) :=
    fun n _ ht ↦ norm_gegenbauerTerm_le hd n f ht
  let g : ℝ → ℝ := fun t ↦ ∑' n : ℕ, u n t
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun n ↦ (continuous_const.mul
      (Polynomial.sphericalGegenbauerPoly ℝ d n).continuous).continuousOn) hsum hbound
  refine (tendstoUniformlyOn_tsum_nat hsum hbound).congr_right fun t ht ↦
    eq_on_Icc_of_forall_sphereGegenbauerCoeff_eq hd hg_cont hf (fun m ↦ ?_) ht
  let ξ : Sph d := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  let Zm := MvPolynomial.zonalHarmonic (σ := Fin d) m ξ
  let F : ℕ → Sph d → ℝ := fun n η ↦ u n ⟪(ξ : Eucl d), (η : Eucl d)⟫_ℝ * (Zm : C(Sph d, ℝ)) η
  have hF_int (n : ℕ) : Integrable (F n) σ :=
    ((continuous_const.mul ((Polynomial.sphericalGegenbauerPoly ℝ d n).continuous.comp
      (continuous_const.inner continuous_subtype_val))).mul Zm.1.continuous
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ η : Sph d, ‖F n η‖ ∂σ := by
    refine .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsum.mul_right (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) : ℝ))
    refine (integral_mono (hF_int n).norm (integrable_const _) fun η ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    dsimp only [F]; rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hbound n _ (inner_mem_Icc_of_mem_sphere ξ η))
      (MvPolynomial.abs_zonalHarmonic_apply_le m ξ η) (abs_nonneg _) (by positivity)
  have htsum_int := integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hterm (n : ℕ) : ∫ η : Sph d, F n η ∂σ =
      if n = m then sphereGegenbauerCoeff d m f *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) : ℝ) else 0 := by
    have hrew : (fun η : Sph d ↦ F n η) = fun η : Sph d ↦ (sphereGegenbauerCoeff d n f *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)) *
          ((Polynomial.sphericalGegenbauerPoly ℝ d n).eval ⟪(ξ : Eucl d), (η : Eucl d)⟫_ℝ *
            (Zm : C(Sph d, ℝ)) η) := by ext η; dsimp only [F, u]; ring
    rw [hrew, integral_const_mul, integral_sphere_kernel_mul_harmonic hd m ξ
        (Polynomial.sphericalGegenbauerPoly ℝ d n).continuous.continuousOn Zm,
      sphereGegenbauerCoeff_sphericalGegenbauerPoly hd n m, MvPolynomial.zonalHarmonic_apply_self]
    by_cases hnm : n = m
    · subst hnm; simp only [↓reduceIte]; field_simp [(finrank_harmonic_pos hd n).ne']
    · simp [hnm]
  have hsum_F (η : Sph d) : (∑' n : ℕ, F n η) =
      g ⟪(ξ : Eucl d), (η : Eucl d)⟫_ℝ * (Zm : C(Sph d, ℝ)) η := tsum_mul_right
  simp_rw [hsum_F, hterm] at htsum_int
  rw [tsum_ite_eq, integral_sphere_kernel_mul_harmonic hd m ξ hg_cont Zm,
    MvPolynomial.zonalHarmonic_apply_self] at htsum_int
  exact mul_right_cancel₀ (finrank_harmonic_pos hd m).ne' htsum_int.symm

/-- Pointwise Gegenbauer expansion under `Summable (fun n ↦ |c_n| * dim H_n^d)` (`2 ≤ d`). -/
theorem tsum_gegenbauerExpansion_eq_of_summable {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hsum : Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (∑' n : ℕ, sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
      (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t) = f t :=
  tendsto_nhds_unique
    (Summable.of_norm_bounded hsum fun n ↦ norm_gegenbauerTerm_le hd n f ht).hasSum.tendsto_sum_nat
    ((tendstoUniformlyOn_gegenbauerExpansion_of_summable hd hf hsum).tendsto_at ht)

/-- **Uniform convergence of the Gegenbauer expansion**: the Gegenbauer expansion of a continuous
positive definite kernel on `S^{d-1}` (`2 ≤ d`) converges uniformly to `f` on `[-1, 1]`. -/
theorem tendstoUniformlyOn_gegenbauerExpansion_of_isSpherePosDefOn {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hpd : IsSpherePosDefOn (univ : Set (Sph d)) f) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N,
        sphereGegenbauerCoeff d n f *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t)
      f atTop (Icc (-1 : ℝ) 1) :=
  tendstoUniformlyOn_gegenbauerExpansion_of_summable hd hf <|
    (summable_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn hd hf hpd).congr fun n ↦ by
      rw [abs_of_nonneg
        ((isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hf).mp hpd n)]

/-- **Pointwise Gegenbauer expansion identity**: for every `t ∈ [-1, 1]`, the Gegenbauer expansion
of a continuous positive definite kernel on `S^{d-1}` (`2 ≤ d`) sums to `f t`. -/
theorem tsum_gegenbauerExpansion_eq_of_isSpherePosDefOn {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hpd : IsSpherePosDefOn (univ : Set (Sph d)) f) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (∑' n : ℕ, sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
      (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t) = f t :=
  tsum_gegenbauerExpansion_eq_of_summable hd hf
    ((summable_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn hd hf hpd).congr fun n ↦ by
      rw [abs_of_nonneg
        ((isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hf).mp hpd n)]) ht

private lemma sphereGegenbauerCoeff_finsetSum {ι : Type*} (d n : ℕ) (s : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, ContinuousOn (F i) (Icc (-1 : ℝ) 1)) :
    sphereGegenbauerCoeff d n (fun t ↦ ∑ i ∈ s, F i t) =
      ∑ i ∈ s, sphereGegenbauerCoeff d n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [sphereGegenbauerCoeff_add d n (hF a (Finset.mem_insert_self a s))
      (continuousOn_finsetSum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- **Absolute convergence for kernels with finitely many positive coefficients**: if `f` is
continuous on `[-1, 1]` and has only finitely many positive Gegenbauer coefficients, then
`n ↦ |c_n| * dim H_n^d` is summable (`2 ≤ d`). -/
theorem summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite) :
    Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) := by
  let S : Finset ℕ := hfin.toFinset
  let P : ℝ → ℝ := fun t ↦ ∑ k ∈ S, sphereGegenbauerCoeff d k f *
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) : ℝ) *
    (Polynomial.sphericalGegenbauerPoly ℝ d k).eval t
  let g : ℝ → ℝ := fun t ↦ P t - f t
  have hP_cont : ContinuousOn P (Icc (-1 : ℝ) 1) :=
    continuousOn_finsetSum S fun k _ ↦
      (continuous_const.mul (Polynomial.sphericalGegenbauerPoly ℝ d k).continuous).continuousOn
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) := hP_cont.sub hf
  have hg_coeff (n : ℕ) : sphereGegenbauerCoeff d n g =
      if n ∈ S then 0 else -sphereGegenbauerCoeff d n f := by
    have hP_coeff : sphereGegenbauerCoeff d n P =
        if n ∈ S then sphereGegenbauerCoeff d n f else 0 := by
      dsimp only [P]
      rw [sphereGegenbauerCoeff_finsetSum d n S
        (fun k t ↦ sphereGegenbauerCoeff d k f *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ d k).eval t)
        fun k _ ↦ (continuous_const.mul
          (Polynomial.sphericalGegenbauerPoly ℝ d k).continuous).continuousOn]
      have hterm (k : ℕ) : sphereGegenbauerCoeff d n (fun t ↦ sphereGegenbauerCoeff d k f *
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) : ℝ) *
            (Polynomial.sphericalGegenbauerPoly ℝ d k).eval t) =
          if k = n then sphereGegenbauerCoeff d n f else 0 := by
        rw [sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_sphericalGegenbauerPoly hd k n]
        by_cases hkn : k = n
        · subst hkn; simp only [↓reduceIte]; field_simp [(finrank_harmonic_pos hd k).ne']
        · simp [hkn]
      simp_rw [hterm, Finset.sum_ite_eq']
    rw [sphereGegenbauerCoeff_sub d n hP_cont hf, hP_coeff]; split_ifs <;> ring
  have hpd_g : IsSpherePosDefOn (univ : Set (Sph d)) g :=
    (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hg_cont).mpr fun n ↦ by
      rw [hg_coeff n]; split_ifs with hn
      · exact le_rfl
      · have hnot : ¬ (0 < sphereGegenbauerCoeff d n f) := by simpa [S] using hn
        linarith
  refine (summable_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn hd hg_cont
    hpd_g).congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine hfin.subset fun n hn ↦ by_contra fun hnpos ↦ hn ?_
  have hle : sphereGegenbauerCoeff d n f ≤ 0 := not_lt.mp hnpos
  have hnS : n ∉ S := by simpa [S] using hnpos
  simp only [hg_coeff n, hnS, ↓reduceIte, abs_of_nonpos hle]

/-- **Uniform convergence for kernels with finitely many positive coefficients**: if `f` is
continuous on `[-1, 1]` and has only finitely many positive Gegenbauer coefficients, then its
Gegenbauer expansion converges uniformly to `f` on `[-1, 1]` (`2 ≤ d`). -/
theorem tendstoUniformlyOn_gegenbauerExpansion_of_finite_pos {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N,
        sphereGegenbauerCoeff d n f *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t)
      f atTop (Icc (-1 : ℝ) 1) :=
  tendstoUniformlyOn_gegenbauerExpansion_of_summable hd hf
    (summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos hd hf hfin)

/-- Pointwise Gegenbauer expansion for continuous kernels with finitely many positive Gegenbauer
coefficients (`2 ≤ d`). -/
theorem tsum_gegenbauerExpansion_eq_of_finite_pos {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (∑' n : ℕ, sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
      (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t) = f t :=
  tsum_gegenbauerExpansion_eq_of_summable hd hf
    (summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos hd hf hfin) ht

/-- Canonical continuous `L²(uniformSphereMeasure)`-orthonormal spherical harmonic basis element
`Y_{n, j}` of degree `n` on `S^{d-1} ⊂ ℝ^d`. -/
noncomputable def sphereHarmonicBasis (d n : ℕ)
    (j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n))) :
    C(Sph d, ℝ) :=
  ((MvPolynomial.sphericalHarmonicEquivLp n).symm
    (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n) j) : C(Sph d, ℝ))

/-- Definitional formula for `Papers.arxiv_1908_10354.sphereHarmonicBasis`. -/
theorem sphereHarmonicBasis_def (d n : ℕ)
    (j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n))) :
    sphereHarmonicBasis d n j =
      ((MvPolynomial.sphericalHarmonicEquivLp n).symm
        (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n) j) :
          C(Sph d, ℝ)) := by rfl

private lemma integral_gegenbauer_prod_eq_sum_sq {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    ∫ p : Sph d × Sph d,
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ d n).eval ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ
        ∂(μ.prod μ) =
      ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
        (∫ x : Sph d, sphereHarmonicBasis d n j x ∂μ) ^ 2 := by
  have hfn : (fun p : Sph d × Sph d ↦
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ d n).eval ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) =
      fun p ↦ ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
        sphereHarmonicBasis d n j p.1 * sphereHarmonicBasis d n j p.2 := by
    ext p
    rw [← sum_orthonormalBasis_sphericalHarmonic_eq hd n
      (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)) p.1 p.2]; rfl
  have hi (j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n))) :
      Integrable (fun p : Sph d × Sph d ↦
        sphereHarmonicBasis d n j p.1 * sphereHarmonicBasis d n j p.2) (μ.prod μ) :=
    (((sphereHarmonicBasis d n j).continuous.comp continuous_fst).mul
      ((sphereHarmonicBasis d n j).continuous.comp continuous_snd)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hfn, integral_finsetSum _ fun j _ ↦ hi j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_prod_mul (fun x ↦ sphereHarmonicBasis d n j x)
      (fun y ↦ sphereHarmonicBasis d n j y), sq]

/-- **Harmonic Parseval identity** (`HasSum` form): under absolute Gegenbauer summability
(`2 ≤ d`), `sphereEnergy f μ` equals the sum of `c_n * ∑ j, (∫ x, Y_{n,j} x ∂μ) ^ 2`. -/
theorem hasSum_sphereEnergy_sphericalHarmonic {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hsum : Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    HasSum
      (fun n : ℕ ↦ sphereGegenbauerCoeff d n f *
        ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          (∫ x : Sph d, sphereHarmonicBasis d n j x ∂μ) ^ 2)
      (sphereEnergy f μ) := by
  let u : ℕ → Sph d × Sph d → ℝ := fun n p ↦ sphereGegenbauerCoeff d n f *
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
    (Polynomial.sphericalGegenbauerPoly ℝ d n).eval ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ
  have hu_int (n : ℕ) : Integrable (u n) (μ.prod μ) :=
    (continuous_const.mul ((Polynomial.sphericalGegenbauerPoly ℝ d n).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hu_norm_sum : Summable fun n : ℕ ↦ ∫ p : Sph d × Sph d, ‖u n p‖ ∂(μ.prod μ) := by
    refine .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsum.mul_left ((μ.prod μ).real univ))
    refine (integral_mono (hu_int n).norm (integrable_const _) fun p ↦
      norm_gegenbauerTerm_le hd n f (inner_mem_Icc_of_mem_sphere p.1 p.2)).trans_eq
      (by rw [integral_const, smul_eq_mul])
  have hhas := hasSum_integral_of_summable_integral_norm hu_int hu_norm_sum
  have hterm (n : ℕ) :
      sphereGegenbauerCoeff d n f *
          ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
            (∫ x : Sph d, sphereHarmonicBasis d n j x ∂μ) ^ 2 =
        ∫ p : Sph d × Sph d, u n p ∂(μ.prod μ) := by
    rw [← integral_gegenbauer_prod_eq_sum_sq hd n μ, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [u]; ring)
  have htsum_eq : ∫ p : Sph d × Sph d, (∑' n : ℕ, u n p) ∂(μ.prod μ) = sphereEnergy f μ := by
    rw [show (fun p : Sph d × Sph d ↦ ∑' n : ℕ, u n p) =
        fun p ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ by
      ext p; exact tsum_gegenbauerExpansion_eq_of_summable hd hf hsum
        (inner_mem_Icc_of_mem_sphere p.1 p.2),
      integral_prod _ ((continuous_sphereKernel hf).integrable_of_hasCompactSupport
        (.of_compactSpace _)), sphereEnergy_def]
  rw [htsum_eq] at hhas
  exact hhas.congr_fun hterm

/-- Absolute summability of the harmonic energy terms under `Summable (|c_n| * dim H_n^d)`. -/
theorem summable_abs_sphereEnergy_sphericalHarmonic {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hsum : Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f *
      ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
        (∫ x : Sph d, sphereHarmonicBasis d n j x ∂μ) ^ 2| := by
  refine .of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hsum.mul_right ((μ.real univ) ^ 2))
  have hsum_sq :
      ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          (∫ x : Sph d, sphereHarmonicBasis d n j x ∂μ) ^ 2 ≤
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
          (μ.real univ) ^ 2 := by
    rw [← integral_gegenbauer_prod_eq_sum_sq hd n μ]
    refine (integral_mono
      ((continuous_const.mul ((Polynomial.sphericalGegenbauerPoly ℝ d n).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd)))).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (integrable_const (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ))
      fun p ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) ((le_abs_self _).trans
        (abs_sphericalGegenbauerPoly_eval_le_one hd n (inner_mem_Icc_of_mem_sphere p.1 p.2)))
      ).trans_eq ?_
    rw [integral_const, smul_eq_mul, measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, ← sq, mul_comm]
  have hnn : 0 ≤ ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
      (∫ x : Sph d, sphereHarmonicBasis d n j x ∂μ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_mul, abs_of_nonneg hnn, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_sq (abs_nonneg _)

/-- Summability of the harmonic Parseval series for `sphereEnergy f μ`. -/
theorem summable_sphereEnergy_sphericalHarmonic {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hsum : Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    Summable fun n : ℕ ↦ sphereGegenbauerCoeff d n f *
      ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
        (∫ x : Sph d, sphereHarmonicBasis d n j x ∂μ) ^ 2 :=
  (hasSum_sphereEnergy_sphericalHarmonic hd hf hsum μ).summable

/-- **Harmonic Parseval identity for sphere energy**: under absolute Gegenbauer summability
(`2 ≤ d`), `sphereEnergy f μ = ∑' n, sphereGegenbauerCoeff d n f * ∑ j, (∫ x, Y_{n,j} x ∂μ) ^ 2`.
-/
theorem sphereEnergy_eq_tsum_sphericalHarmonic {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hsum : Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    sphereEnergy f μ =
      ∑' n : ℕ, sphereGegenbauerCoeff d n f *
        ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          (∫ x : Sph d, sphereHarmonicBasis d n j x ∂μ) ^ 2 :=
  (hasSum_sphereEnergy_sphericalHarmonic hd hf hsum μ).tsum_eq.symm

end ConvergenceAndParseval

/-! ### 5. Dimension Sharpness Witness (`d = 1`) -/

section SharpnessWitness

/-- Dimension sharpness witness (`d = 1`): on `S^0 ⊂ ℝ^1`, `f(t) = 1 - t^2` vanishes identically on
`⟪x, y⟫ ∈ {-1, 1}` (hence is positive definite on `S^0`), yet `f 0 = 1 ≠ 0` while every
`sphereGegenbauerCoeff 1 n f = 0`. -/
theorem exists_isSpherePosDefOn_univ_dim_one_not_eq_gegenbauer :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1 : ℝ) 1) ∧
      IsSpherePosDefOn (univ : Set (Sph 1)) f ∧
      (∀ n : ℕ, sphereGegenbauerCoeff 1 n f = 0) ∧
      ∃ t ∈ Icc (-1 : ℝ) 1,
        (∑' n : ℕ, sphereGegenbauerCoeff 1 n f *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 1) ℝ n) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ 1 n).eval t) ≠ f t := by
  refine ⟨fun t ↦ 1 - t ^ 2, (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).continuousOn,
    ?_, fun n ↦ by simp [sphereGegenbauerCoeff_def], 0, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [isSpherePosDefOn_iff_real_quadForm]
    intro N x _ c
    have hsq (u : Sph 1) : ((u : Eucl 1) 0) ^ 2 = 1 := by
      have h := real_inner_self_eq_norm_sq (u : Eucl 1)
      rw [mem_sphere_zero_iff_norm.mp u.property, one_pow, PiLp.inner_apply, Fin.sum_univ_one] at h
      simpa [RCLike.inner_apply, sq] using h
    have hzero (i j : Fin N) : 1 - (⟪(x i : Eucl 1), (x j : Eucl 1)⟫_ℝ) ^ 2 = 0 := by
      rw [show ⟪(x i : Eucl 1), (x j : Eucl 1)⟫_ℝ = (x i : Eucl 1) 0 * (x j : Eucl 1) 0 by
        simp [PiLp.inner_apply, mul_comm], mul_pow, hsq (x i), hsq (x j)]; ring
    simp [hzero]
  · simp [sphereGegenbauerCoeff_def]

end SharpnessWitness

end Papers.arxiv_1908_10354
