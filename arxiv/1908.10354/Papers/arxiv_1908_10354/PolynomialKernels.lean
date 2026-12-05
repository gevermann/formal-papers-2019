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

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Papers.arxiv_1908_10354.AnalyticKernels
public import Papers.arxiv_1908_10354.DiscreteMinimizers

import Mathlib.Analysis.Analytic.Constructions

/-!
# Polynomial Kernels, Weighted Spherical Designs, and Weighted `M`-Designs (Section 6)

Formalizes Section 6 of `arXiv:1908.10354v1`:
* **Corollary 6.1**: for any polynomial kernel `f` on `S^{d-1}` (`2 ≤ d`),
  1. there exists a discrete minimizer `μ` with support cardinality bounded by
     `1 + ∑_{n ≥ 1, c_n > 0} dim H_n^d`;
  2. if `σ` is not a minimizer (equivalently some degree `n ≥ 1` coefficient is negative), then
     every minimizer has empty support interior, and for `S¹` (`d = 2`) every minimizer has finite
     discrete support.
  Both the general `Polynomial ℝ` form and the explicit classical Gegenbauer (`C_n^λ`, `d ≥ 3`)
  and Chebyshev (`T_n`, `d = 2`) expansions are proved.
* **Weighted spherical `m`-designs and weighted `M`-designs**: formalizes both definitions, proves
  their equivalence when `M = {0, ..., m}`, proves that discrete minimizers of strictly positive
  definite polynomials supported on `M` are precisely weighted `M`-designs, and deduces the
  existence of weighted `M`-designs (and weighted spherical `m`-designs) of cardinality at most
  `∑ n ∈ M, dim H_n^d`.

## Main declarations

* `Papers.arxiv_1908_10354.sphereGegenbauerCoeff_of_natDegree_lt`
* `Papers.arxiv_1908_10354.sphereGegenbauerCoeff_sum_gegenbauerPoly`
* `Papers.arxiv_1908_10354.sphereGegenbauerCoeff_sum_chebyshevT`
* `Papers.arxiv_1908_10354.exists_discrete_minimizer_of_polynomial`
* `Papers.arxiv_1908_10354.polynomial_not_uniform_minimizer_iff`
* `Papers.arxiv_1908_10354.polynomial_minimizer_empty_interior_and_dim_two_finite`
* `Papers.arxiv_1908_10354.cor_poly_gegenbauer`
* `Papers.arxiv_1908_10354.cor_poly_chebyshev_dim_two`
* `Papers.arxiv_1908_10354.IsWeightedMDesign`,
  `Papers.arxiv_1908_10354.IsWeightedSphericalDesign`,
  `Papers.arxiv_1908_10354.isWeightedSphericalDesign_iff_isWeightedMDesign_Iic`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_iff_isWeightedMDesign_of_pos_on_finset`,
  `Papers.arxiv_1908_10354.exists_weightedMDesign_ncard_le`,
  `Papers.arxiv_1908_10354.exists_weightedSphericalDesign_ncard_le`
* `Papers.arxiv_1908_10354.exists_weightedSphericalDesign_two_dim_three`

## Source correspondence

* `arXiv:1908.10354v1` (Section 6):
  * Corollary 6.1 (parts (i) and (ii)):
    `Papers.arxiv_1908_10354.exists_discrete_minimizer_of_polynomial`,
    `Papers.arxiv_1908_10354.polynomial_not_uniform_minimizer_iff`,
    `Papers.arxiv_1908_10354.polynomial_minimizer_empty_interior_and_dim_two_finite`,
    `Papers.arxiv_1908_10354.cor_poly_gegenbauer`,
    `Papers.arxiv_1908_10354.cor_poly_chebyshev_dim_two`.
  * Section 6 weighted spherical `m`-designs and weighted `M`-designs:
    `Papers.arxiv_1908_10354.IsWeightedMDesign`,
    `Papers.arxiv_1908_10354.IsWeightedSphericalDesign`,
    `Papers.arxiv_1908_10354.isWeightedSphericalDesign_iff_isWeightedMDesign_Iic`,
    `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_iff_isWeightedMDesign_of_pos_on_finset`,
    `Papers.arxiv_1908_10354.exists_weightedMDesign_ncard_le`,
    `Papers.arxiv_1908_10354.exists_weightedSphericalDesign_ncard_le`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators MvPolynomial

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Gegenbauer Coefficients of Polynomials and Classical Expansions -/

section PolynomialCoeffs

private lemma continuousOn_finsetSum_Icc {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContinuousOn (F i) (Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, F i t) (Icc (-1 : ℝ) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma sphereGegenbauerCoeff_finsetSum {ι : Type*} (d n : ℕ) (s : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, ContinuousOn (F i) (Icc (-1 : ℝ) 1)) :
    sphereGegenbauerCoeff d n (fun t ↦ ∑ i ∈ s, F i t) =
      ∑ i ∈ s, sphereGegenbauerCoeff d n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_cont := continuousOn_finsetSum_Icc s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [sphereGegenbauerCoeff_add d n (hF a (Finset.mem_insert_self a s)) hsum_cont,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma finrank_harmonic_zero {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ 0) = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [← MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
    finrank_sphericalHarmonicLpSubmodule_eq hd 0]
  simp only [mul_zero, zero_add, Nat.choose_self, mul_one]
  split_ifs
  · simp
  · exact Nat.div_self (by omega)

private lemma finrank_harmonic_pos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (0 : ℝ) < (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h := finrank_sphericalHarmonicLpSubmodule_pos hd n
  rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule] at h
  exact_mod_cast h

private lemma analyticOnNhd_polynomial_eval (P : Polynomial ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ P.eval t) (Icc (-1 : ℝ) 1) := by
  have heq : (fun t : ℝ ↦ P.eval t) =
      fun t ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * t ^ k := by
    ext t; exact P.eval_eq_sum_range t
  rw [heq]
  intro t _
  have hfn : (fun s : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * s ^ k) =
      ∑ k ∈ Finset.range (P.natDegree + 1), fun s : ℝ ↦ P.coeff k * s ^ k := by
    ext s; simp
  rw [hfn]
  exact Finset.analyticAt_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)

/-- For `2 ≤ d`, every univariate polynomial `P : Polynomial ℝ` has vanishing spherical Gegenbauer
coefficients in all degrees `n > P.natDegree`. -/
theorem sphereGegenbauerCoeff_of_natDegree_lt {d : ℕ} (hd : 2 ≤ d) (P : Polynomial ℝ)
    {n : ℕ} (hn : P.natDegree < n) :
    sphereGegenbauerCoeff d n (fun t ↦ P.eval t) = 0 := by
  suffices h : ∀ k : ℕ, ∀ Q : Polynomial ℝ, Q.natDegree ≤ k → k < n →
      sphereGegenbauerCoeff d n (fun t ↦ Q.eval t) = 0 from h P.natDegree P le_rfl hn
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Q hQk hkn
    by_cases hQ0 : Q = 0
    · subst hQ0; simp
    · by_cases hlt : Q.natDegree < k
      · exact ih Q.natDegree hlt Q le_rfl (hlt.trans hkn)
      · have hdeg : Q.natDegree = k := le_antisymm hQk (not_lt.mp hlt)
        let G : Polynomial ℝ := Polynomial.sphericalGegenbauerPoly ℝ d k
        have hGdeg : G.natDegree = k := Polynomial.natDegree_sphericalGegenbauerPoly (K := ℝ) hd k
        have hG0 : G ≠ 0 := by
          intro h0
          have h1 := Polynomial.eval_one_sphericalGegenbauerPoly (K := ℝ) hd k
          change G.eval 1 = 1 at h1
          rw [h0, Polynomial.eval_zero] at h1
          norm_num at h1
        have hGlc : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG0
        let c : ℝ := Q.leadingCoeff / G.leadingCoeff
        let R : Polynomial ℝ := Q - Polynomial.C c * G
        have hQ_eq : (fun t : ℝ ↦ Q.eval t) = fun t ↦ R.eval t + c * G.eval t := by
          ext t; simp [R]
        have hG_coeff : sphereGegenbauerCoeff d n (fun t ↦ G.eval t) = 0 := by
          rw [sphereGegenbauerCoeff_sphericalGegenbauerPoly hd k n,
            ite_eq_right_iff.mpr fun h ↦ absurd h hkn.ne]
        have hR_coeff : sphereGegenbauerCoeff d n (fun t ↦ R.eval t) = 0 := by
          by_cases hR0 : R = 0
          · rw [hR0]; simp
          · have hR_lt : R.natDegree < k := by
              have hle : R.natDegree ≤ k :=
                (Polynomial.natDegree_sub_le Q (Polynomial.C c * G)).trans
                  (max_le hdeg.le ((Polynomial.natDegree_C_mul_le c G).trans hGdeg.le))
              refine lt_of_le_of_ne hle fun hReq ↦ ?_
              have hcoeff_zero : R.coeff k = 0 := by
                simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
                have hQlc : Q.coeff k = Q.leadingCoeff := by rw [← hdeg]; rfl
                have hGlc' : G.coeff k = G.leadingCoeff := by rw [← hGdeg]; rfl
                rw [hQlc, hGlc']
                dsimp only [c]; field_simp [hGlc]; ring
              exact Polynomial.leadingCoeff_ne_zero.mpr hR0
                (by rw [← hReq] at hcoeff_zero; exact hcoeff_zero)
            exact ih R.natDegree hR_lt R le_rfl (hR_lt.trans hkn)
        have hG_cont : ContinuousOn (fun t ↦ c * G.eval t) (Icc (-1 : ℝ) 1) :=
          (continuous_const.mul G.continuous).continuousOn
        rw [hQ_eq, sphereGegenbauerCoeff_add d n R.continuous.continuousOn hG_cont,
          sphereGegenbauerCoeff_const_mul, hR_coeff, hG_coeff, mul_zero, add_zero]

/-- For `3 ≤ d`, the `n`-th spherical Gegenbauer coefficient of a finite classical Gegenbauer sum
`f(t) = ∑ k ≤ m, a k * C_k^λ(t)` (`λ = (d - 2) / 2`) equals `a n * C_n^λ(1) / dim H_n^d` for
`n ≤ m` and `0` for `m < n`. -/
theorem sphereGegenbauerCoeff_sum_gegenbauerPoly {d : ℕ} (hd : 3 ≤ d) (m : ℕ) (a : ℕ → ℝ)
    (n : ℕ) :
    sphereGegenbauerCoeff d n
        (fun t ↦ ∑ k ∈ Finset.range (m + 1),
          a k * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval t) =
      if n ≤ m then
        a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval 1 /
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)
      else 0 := by
  have hd2 : 2 ≤ d := by omega
  have hlam : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [sphereGegenbauerCoeff_finsetSum d n (Finset.range (m + 1))
    (fun k t ↦ a k * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval t)
    fun k _ ↦ (continuous_const.mul
      (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).continuous).continuousOn]
  have hterm (k : ℕ) :
      sphereGegenbauerCoeff d n
          (fun t ↦ a k * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval t) =
        if k = n then
          a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval 1 /
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)
        else 0 := by
    have hpos := Polynomial.eval_one_gegenbauerPoly_pos hlam k
    have hrel := Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly (K := ℝ) hd k
    have hfun : (fun t : ℝ ↦ a k * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval t) =
        fun t ↦ (a k * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval 1) *
          (Polynomial.sphericalGegenbauerPoly ℝ d k).eval t := by
      ext t
      have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval t) hrel
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1
      rw [h1]
      field_simp [hpos.ne']
    rw [hfun, sphereGegenbauerCoeff_const_mul,
      sphereGegenbauerCoeff_sphericalGegenbauerPoly hd2 k n]
    split_ifs with hkn
    · subst hkn; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- For `d = 2`, the `n`-th spherical Gegenbauer (Chebyshev) coefficient of a finite Chebyshev sum
`f(t) = ∑ k ≤ m, a k * T_k(t)` equals `a n / dim H_n^2` for `n ≤ m` and `0` for `m < n`. -/
theorem sphereGegenbauerCoeff_sum_chebyshevT (m : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    sphereGegenbauerCoeff 2 n
        (fun t ↦ ∑ k ∈ Finset.range (m + 1), a k * (Polynomial.Chebyshev.T ℝ k).eval t) =
      if n ≤ m then
        a n / (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ n) : ℝ)
      else 0 := by
  rw [sphereGegenbauerCoeff_finsetSum 2 n (Finset.range (m + 1))
    (fun k t ↦ a k * (Polynomial.Chebyshev.T ℝ k).eval t)
    fun k _ ↦ (continuous_const.mul (Polynomial.Chebyshev.T ℝ k).continuous).continuousOn]
  have hterm (k : ℕ) :
      sphereGegenbauerCoeff 2 n (fun t ↦ a k * (Polynomial.Chebyshev.T ℝ k).eval t) =
        if k = n then
          a n / (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ n) : ℝ)
        else 0 := by
    have hfun : (fun t : ℝ ↦ a k * (Polynomial.Chebyshev.T ℝ k).eval t) =
        fun t ↦ a k * (Polynomial.sphericalGegenbauerPoly ℝ 2 k).eval t := by
      ext t; rw [Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT]
    rw [hfun, sphereGegenbauerCoeff_const_mul,
      sphereGegenbauerCoeff_sphericalGegenbauerPoly (d := 2) (by decide) k n]
    split_ifs with hkn
    · subst hkn; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

end PolynomialCoeffs

/-! ### 2. Corollary 6.1: Minimizers of Polynomial Energies -/

section PolynomialMinimizers

variable {d : ℕ}

/-- **Discrete minimizer existence for polynomial kernels**: for `2 ≤ d` and any polynomial
`P : Polynomial ℝ`, there exists a discrete minimizer `μ` of `I_P` on `S^{d-1}` with
`|supp μ| ≤ 1 + ∑_{1 ≤ n ≤ deg P, c_n > 0} dim H_n^d`. -/
theorem exists_discrete_minimizer_of_polynomial (hd : 2 ≤ d) (P : Polynomial ℝ) :
    ∃ μ : Measure (Sph d),
      IsSphereEnergyMinimizer (fun t ↦ P.eval t) μ ∧
      μ.support.Finite ∧
      μ.support.ncard ≤
        1 + ∑ n ∈ (Finset.Icc 1 P.natDegree).filter
            (fun n ↦ 0 < sphereGegenbauerCoeff d n (fun t ↦ P.eval t)),
          Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) := by
  have hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n (fun t ↦ P.eval t)}.Finite :=
    (Set.finite_Iic P.natDegree).subset fun n hn ↦ by
      change 0 < sphereGegenbauerCoeff d n (fun t ↦ P.eval t) at hn
      by_contra hgt
      have h0 := sphereGegenbauerCoeff_of_natDegree_lt hd P (not_le.mp hgt)
      linarith
  obtain ⟨μ, hmin, hsupp, hcard⟩ :=
    exists_discrete_minimizer_of_finite_pos_gegenbauer hd P.continuous.continuousOn hfin
  refine ⟨μ, hmin, hsupp, hcard.trans ?_⟩
  let posSet : Finset ℕ := (Finset.Icc 1 P.natDegree).filter
    (fun n ↦ 0 < sphereGegenbauerCoeff d n (fun t ↦ P.eval t))
  have hsub : insert 0 hfin.toFinset ⊆ insert 0 posSet := fun n hn ↦ by
    rcases Finset.mem_insert.mp hn with hn0 | hn'
    · rw [hn0]; exact Finset.mem_insert_self 0 _
    · by_cases hn0 : n = 0
      · rw [hn0]; exact Finset.mem_insert_self 0 _
      · have hpos : 0 < sphereGegenbauerCoeff d n (fun t ↦ P.eval t) := hfin.mem_toFinset.mp hn'
        have hle : n ≤ P.natDegree := by
          by_contra hgt
          linarith [sphereGegenbauerCoeff_of_natDegree_lt hd P (not_le.mp hgt)]
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩, hpos⟩)
  have h0_notMem : 0 ∉ posSet := by simp [posSet]
  refine (Finset.sum_le_sum_of_subset
    (f := fun n ↦ Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n)) hsub).trans_eq ?_
  rw [Finset.sum_insert h0_notMem, finrank_harmonic_zero hd]

/-- Characterization of when the uniform surface measure fails to minimize a polynomial energy
on `S^{d-1}` (`2 ≤ d`): `σ` is not a minimizer of `I_P` iff some coefficient of degree
`1 ≤ n ≤ P.natDegree` is strictly negative. -/
theorem polynomial_not_uniform_minimizer_iff (hd : 2 ≤ d) (P : Polynomial ℝ) :
    ¬ IsSphereEnergyMinimizer (fun t ↦ P.eval t)
        (TauCeti.Probability.uniformSphereMeasure (Eucl d)) ↔
      ∃ n ∈ Finset.Icc 1 P.natDegree, sphereGegenbauerCoeff d n (fun t ↦ P.eval t) < 0 := by
  rw [← isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer (by omega)
      P.continuous.continuousOn,
    isSpherePosDefUpToConst_iff]
  have hpd_iff : (∃ c : ℝ, IsSpherePosDefOn (univ : Set (Sph d)) (fun t ↦ P.eval t + c)) ↔
      ∀ n ∈ Finset.Icc 1 P.natDegree, 0 ≤ sphereGegenbauerCoeff d n (fun t ↦ P.eval t) := by
    constructor
    · rintro ⟨c, hpd⟩ n hn
      have hc_cont : ContinuousOn (fun t ↦ P.eval t + c) (Icc (-1 : ℝ) 1) :=
        P.continuous.continuousOn.add continuousOn_const
      have hge :=
        (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hc_cont).mp hpd n
      rw [sphereGegenbauerCoeff_add_const hd n P.continuous.continuousOn c] at hge
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simpa [hn0] using hge
    · intro hall
      let c : ℝ := -sphereGegenbauerCoeff d 0 (fun t ↦ P.eval t)
      have hc_cont : ContinuousOn (fun t ↦ P.eval t + c) (Icc (-1 : ℝ) 1) :=
        P.continuous.continuousOn.add continuousOn_const
      refine ⟨c,
        (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hc_cont).mpr fun n ↦ ?_⟩
      rw [sphereGegenbauerCoeff_add_const hd n P.continuous.continuousOn c]
      by_cases hn0 : n = 0
      · subst hn0; simp [c]
      · simp only [hn0, ↓reduceIte, add_zero]
        by_cases hle : n ≤ P.natDegree
        · exact hall n (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩)
        · rw [sphereGegenbauerCoeff_of_natDegree_lt hd P (not_le.mp hle)]
  rw [hpd_iff]
  push Not
  rfl

/-- **Empty support interior and `S¹` finiteness for polynomial kernels**: for `2 ≤ d` and a
polynomial `P : Polynomial ℝ`, if `σ` is not a minimizer of `I_P` (equivalently some degree
`n ≥ 1` Gegenbauer coefficient is negative), then every minimizer `μ` of `I_P` has empty support
interior, and when `d = 2`, `μ.support` is finite and discrete. -/
theorem polynomial_minimizer_empty_interior_and_dim_two_finite (hd : 2 ≤ d) (P : Polynomial ℝ)
    (hσ : ¬ IsSphereEnergyMinimizer (fun t ↦ P.eval t)
      (TauCeti.Probability.uniformSphereMeasure (Eucl d)))
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer (fun t ↦ P.eval t) μ) :
    interior μ.support = ∅ ∧ (d = 2 → μ.support.Finite ∧ DiscreteTopology μ.support) :=
  analytic_minimizer_support_empty_interior_and_dim_two_discrete hd
    (analyticOnNhd_polynomial_eval P) hσ hμ

/-- **Polynomial kernels in classical Gegenbauer `C_n^λ` form (`3 ≤ d`)**: for a polynomial
`f(t) = ∑ n ≤ m, a_n C_n^λ(t)` with `λ = (d - 2) / 2`:
1. there exists a discrete minimizer `μ` with
   `|supp μ| ≤ 1 + ∑_{1 ≤ n ≤ m, a_n > 0} dim H_n^d`;
2. `σ` fails to minimize `I_f` iff `∃ n ∈ [1, m], a_n < 0`, in which case every minimizer `μ` of
   `I_f` satisfies `interior μ.support = ∅`. -/
theorem cor_poly_gegenbauer {d : ℕ} (hd : 3 ≤ d) (m : ℕ) (a : ℕ → ℝ) :
    let f : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (m + 1),
      a k * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval t
    (∃ μ : Measure (Sph d),
      IsSphereEnergyMinimizer f μ ∧
      μ.support.Finite ∧
      μ.support.ncard ≤
        1 + ∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ 0 < a n),
          Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n)) ∧
    ((¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) ↔
      ∃ n ∈ Finset.Icc 1 m, a n < 0) ∧
      (¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) →
        ∀ μ : Measure (Sph d), IsSphereEnergyMinimizer f μ → interior μ.support = ∅)) := by
  dsimp only
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (a k) * Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k
  have hP_eval : (fun t ↦ ∑ k ∈ Finset.range (m + 1),
      a k * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval t) =
      fun t ↦ P.eval t := by
    ext t; simp [P, Polynomial.eval_finsetSum]
  have hd2 : 2 ≤ d := by omega
  have hlam : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpos_iff (n : ℕ) (hn : n ≤ m) :
      0 < sphereGegenbauerCoeff d n (fun t ↦ P.eval t) ↔ 0 < a n := by
    rw [← hP_eval, sphereGegenbauerCoeff_sum_gegenbauerPoly hd m a n,
      ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have h1 := Polynomial.eval_one_gegenbauerPoly_pos hlam n
    have h2 := finrank_harmonic_pos hd2 n
    constructor
    · intro h
      have hm := (div_pos_iff_of_pos_right h2).mp h
      exact (mul_pos_iff_of_pos_right h1).mp hm
    · intro ha; exact div_pos (mul_pos ha h1) h2
  have hneg_iff (n : ℕ) (hn : n ≤ m) :
      sphereGegenbauerCoeff d n (fun t ↦ P.eval t) < 0 ↔ a n < 0 := by
    rw [← hP_eval, sphereGegenbauerCoeff_sum_gegenbauerPoly hd m a n,
      ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have h1 := Polynomial.eval_one_gegenbauerPoly_pos hlam n
    have h2 := finrank_harmonic_pos hd2 n
    constructor
    · intro h
      have hm : a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval 1 < 0 :=
        ((div_neg_iff.mp h).resolve_left fun h' ↦ not_lt.mpr h2.le h'.2).1
      exact ((mul_neg_iff.mp hm).resolve_left fun h' ↦ not_lt.mpr h1.le h'.2).1
    · intro ha; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha h1) h2
  have hcoeff_gt (n : ℕ) (hn : m < n) :
      sphereGegenbauerCoeff d n (fun t ↦ P.eval t) = 0 := by
    rw [← hP_eval, sphereGegenbauerCoeff_sum_gegenbauerPoly hd m a n,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)]
  rw [hP_eval]
  refine ⟨?_, ?_, fun hσ μ hμ ↦
    (polynomial_minimizer_empty_interior_and_dim_two_finite hd2 P hσ hμ).1⟩
  · obtain ⟨μ, hmin, hsupp, hcard⟩ := exists_discrete_minimizer_of_polynomial hd2 P
    refine ⟨μ, hmin, hsupp, hcard.trans ?_⟩
    refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset
      (f := fun n ↦ Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n)) ?_) 1
    intro n hn
    obtain ⟨hnIcc, hpos⟩ := Finset.mem_filter.mp hn
    have hnm : n ≤ m := by
      by_contra hgt; linarith [hcoeff_gt n (not_le.mp hgt)]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hnm⟩, (hpos_iff n hnm).mp hpos⟩
  · rw [polynomial_not_uniform_minimizer_iff hd2 P]
    constructor
    · rintro ⟨n, hn, hlt⟩
      have hnm : n ≤ m := by by_contra hgt; linarith [hcoeff_gt n (not_le.mp hgt)]
      exact ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hnm⟩, (hneg_iff n hnm).mp hlt⟩
    · rintro ⟨n, hn, ha⟩
      have hnm := (Finset.mem_Icc.mp hn).2
      have hlt := (hneg_iff n hnm).mpr ha
      have hndeg : n ≤ P.natDegree := by
        by_contra hgt
        linarith [sphereGegenbauerCoeff_of_natDegree_lt hd2 P (not_le.mp hgt)]
      exact ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hndeg⟩, hlt⟩

/-- **Polynomial kernels in Chebyshev `T_n` form on `S¹` (`d = 2`)**: for a polynomial
`f(t) = ∑ n ≤ m, a_n T_n(t)`:
1. there exists a discrete minimizer `μ` with `|supp μ| ≤ 1 + ∑_{1 ≤ n ≤ m, a_n > 0} dim H_n^2`;
2. `σ` fails to minimize `I_f` iff `∃ n ∈ [1, m], a_n < 0`, in which case every minimizer `μ` of
   `I_f` has empty support interior and finite discrete support. -/
theorem cor_poly_chebyshev_dim_two (m : ℕ) (a : ℕ → ℝ) :
    let f : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (m + 1),
      a k * (Polynomial.Chebyshev.T ℝ k).eval t
    (∃ μ : Measure (Sph 2),
      IsSphereEnergyMinimizer f μ ∧
      μ.support.Finite ∧
      μ.support.ncard ≤
        1 + ∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ 0 < a n),
          Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ n)) ∧
    ((¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl 2)) ↔
      ∃ n ∈ Finset.Icc 1 m, a n < 0) ∧
      (¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl 2)) →
        ∀ μ : Measure (Sph 2), IsSphereEnergyMinimizer f μ →
          interior μ.support = ∅ ∧ μ.support.Finite ∧ DiscreteTopology μ.support)) := by
  dsimp only
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (a k) * Polynomial.Chebyshev.T ℝ k
  have hP_eval : (fun t ↦ ∑ k ∈ Finset.range (m + 1),
      a k * (Polynomial.Chebyshev.T ℝ k).eval t) = fun t ↦ P.eval t := by
    ext t; simp [P, Polynomial.eval_finsetSum]
  have hpos_iff (n : ℕ) (hn : n ≤ m) :
      0 < sphereGegenbauerCoeff 2 n (fun t ↦ P.eval t) ↔ 0 < a n := by
    rw [← hP_eval, sphereGegenbauerCoeff_sum_chebyshevT m a n,
      ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    exact div_pos_iff_of_pos_right (finrank_harmonic_pos (d := 2) (by decide) n)
  have hneg_iff (n : ℕ) (hn : n ≤ m) :
      sphereGegenbauerCoeff 2 n (fun t ↦ P.eval t) < 0 ↔ a n < 0 := by
    rw [← hP_eval, sphereGegenbauerCoeff_sum_chebyshevT m a n,
      ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have h2 := finrank_harmonic_pos (d := 2) (by decide) n
    constructor
    · intro h; exact ((div_neg_iff.mp h).resolve_left fun h' ↦ not_lt.mpr h2.le h'.2).1
    · intro ha; exact div_neg_of_neg_of_pos ha h2
  have hcoeff_gt (n : ℕ) (hn : m < n) :
      sphereGegenbauerCoeff 2 n (fun t ↦ P.eval t) = 0 := by
    rw [← hP_eval, sphereGegenbauerCoeff_sum_chebyshevT m a n,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)]
  rw [hP_eval]
  refine ⟨?_, ?_, fun hσ μ hμ ↦ ?_⟩
  · obtain ⟨μ, hmin, hsupp, hcard⟩ :=
      exists_discrete_minimizer_of_polynomial (d := 2) (by decide) P
    refine ⟨μ, hmin, hsupp, hcard.trans ?_⟩
    refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset
      (f := fun n ↦ Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ n)) ?_) 1
    intro n hn
    obtain ⟨hnIcc, hpos⟩ := Finset.mem_filter.mp hn
    have hnm : n ≤ m := by by_contra hgt; linarith [hcoeff_gt n (not_le.mp hgt)]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hnm⟩, (hpos_iff n hnm).mp hpos⟩
  · rw [polynomial_not_uniform_minimizer_iff (d := 2) (by decide) P]
    constructor
    · rintro ⟨n, hn, hlt⟩
      have hnm : n ≤ m := by by_contra hgt; linarith [hcoeff_gt n (not_le.mp hgt)]
      exact ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hnm⟩, (hneg_iff n hnm).mp hlt⟩
    · rintro ⟨n, hn, ha⟩
      have hnm := (Finset.mem_Icc.mp hn).2
      have hlt := (hneg_iff n hnm).mpr ha
      have hndeg : n ≤ P.natDegree := by
        by_contra hgt
        linarith [sphereGegenbauerCoeff_of_natDegree_lt (d := 2) (by decide) P (not_le.mp hgt)]
      exact ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hndeg⟩, hlt⟩
  · have h := polynomial_minimizer_empty_interior_and_dim_two_finite (d := 2) (by decide) P hσ hμ
    exact ⟨h.1, h.2 rfl⟩

end PolynomialMinimizers

/-! ### 3. Weighted Spherical `m`-Designs and Weighted `M`-Designs -/

section WeightedDesigns

variable {d : ℕ}

/-- A finitely supported Borel probability measure `μ` on `S^{d-1} ⊂ ℝ^d` is a **weighted
`M`-design** for a degree set `M ⊆ ℕ` if it integrates every spherical harmonic `Y ∈ H_m^d`
(`m ∈ M`) to its spherical mean `∫ Y dσ`. -/
def IsWeightedMDesign (d : ℕ) (M : Set ℕ) (μ : Measure (Sph d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ.support.Finite ∧
    ∀ m ∈ M, ∀ Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m,
      ∫ x, (Y : C(Sph d, ℝ)) x ∂μ =
        ∫ x, (Y : C(Sph d, ℝ)) x ∂(TauCeti.Probability.uniformSphereMeasure (Eucl d))

theorem isWeightedMDesign_def (d : ℕ) (M : Set ℕ) (μ : Measure (Sph d)) :
    IsWeightedMDesign d M μ =
      (IsProbabilityMeasure μ ∧ μ.support.Finite ∧
        ∀ m ∈ M, ∀ Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m,
          ∫ x, (Y : C(Sph d, ℝ)) x ∂μ =
            ∫ x, (Y : C(Sph d, ℝ)) x ∂(TauCeti.Probability.uniformSphereMeasure (Eucl d))) := by
  rfl

@[simp, grind =]
theorem isWeightedMDesign_iff {d : ℕ} {M : Set ℕ} {μ : Measure (Sph d)} :
    IsWeightedMDesign d M μ ↔
      IsProbabilityMeasure μ ∧ μ.support.Finite ∧
        ∀ m ∈ M, ∀ Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m,
          ∫ x, (Y : C(Sph d, ℝ)) x ∂μ =
            ∫ x, (Y : C(Sph d, ℝ)) x ∂(TauCeti.Probability.uniformSphereMeasure (Eucl d)) := by
  rfl

/-- A finitely supported Borel probability measure `μ` on `S^{d-1} ⊂ ℝ^d` is a **weighted spherical
`m`-design** if it integrates every `d`-variable polynomial `P` of total degree at most `m` to its
spherical mean `∫ P dσ`. -/
def IsWeightedSphericalDesign (d m : ℕ) (μ : Measure (Sph d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ.support.Finite ∧
    ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m →
      ∫ x, MvPolynomial.eval (fun i ↦ (x : Eucl d) i) P ∂μ =
        ∫ x, MvPolynomial.eval (fun i ↦ (x : Eucl d) i) P
          ∂(TauCeti.Probability.uniformSphereMeasure (Eucl d))

theorem isWeightedSphericalDesign_def (d m : ℕ) (μ : Measure (Sph d)) :
    IsWeightedSphericalDesign d m μ =
      (IsProbabilityMeasure μ ∧ μ.support.Finite ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m →
          ∫ x, MvPolynomial.eval (fun i ↦ (x : Eucl d) i) P ∂μ =
            ∫ x, MvPolynomial.eval (fun i ↦ (x : Eucl d) i) P
              ∂(TauCeti.Probability.uniformSphereMeasure (Eucl d))) := by
  rfl

@[simp, grind =]
theorem isWeightedSphericalDesign_iff {d m : ℕ} {μ : Measure (Sph d)} :
    IsWeightedSphericalDesign d m μ ↔
      IsProbabilityMeasure μ ∧ μ.support.Finite ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m →
          ∫ x, MvPolynomial.eval (fun i ↦ (x : Eucl d) i) P ∂μ =
            ∫ x, MvPolynomial.eval (fun i ↦ (x : Eucl d) i) P
              ∂(TauCeti.Probability.uniformSphereMeasure (Eucl d)) := by
  rfl

/-- For `2 ≤ d`, weighted spherical `m`-designs are identical to weighted `{0, 1, ..., m}`-designs.
-/
theorem isWeightedSphericalDesign_iff_isWeightedMDesign_Iic (hd : 2 ≤ d) (m : ℕ)
    {μ : Measure (Sph d)} :
    IsWeightedSphericalDesign d m μ ↔ IsWeightedMDesign d (Set.Iic m) μ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  constructor
  · rintro ⟨hprob, hfin, hP⟩
    refine ⟨hprob, hfin, fun k hk Y ↦ ?_⟩
    obtain ⟨p, hp_harm, hp_eq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.property
    have hdeg : p.totalDegree ≤ m :=
      ((MvPolynomial.mem_harmonicSubmodule_iff.mp hp_harm).1.totalDegree_le).trans hk
    have hev : (fun x : Sph d ↦ (Y : C(Sph d, ℝ)) x) =
        fun x : Sph d ↦ MvPolynomial.eval (fun i ↦ (x : Eucl d) i) p := by
      ext x; rw [← hp_eq, MvPolynomial.sphereEval_apply]
    rw [hev]
    exact hP p hdeg
  · rintro ⟨hprob, hfin, hM⟩
    have : IsProbabilityMeasure μ := hprob
    refine ⟨hprob, hfin, fun P hP ↦ ?_⟩
    have hmem : MvPolynomial.sphereEval P ∈
        ⨆ (k : ℕ) (_ : k ≤ m), MvPolynomial.sphericalHarmonicSubmodule (Fin d) k :=
      MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP
    let eqSub : Submodule ℝ C(Sph d, ℝ) :=
      { carrier := {g : C(Sph d, ℝ) | ∫ x, g x ∂μ = ∫ x, g x ∂σ}
        zero_mem' := by simp
        add_mem' := fun {g₁ g₂} h1 h2 ↦ by
          have hi1 : Integrable (fun x ↦ g₁ x) μ :=
            g₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
          have hi2 : Integrable (fun x ↦ g₂ x) μ :=
            g₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
          have hs1 : Integrable (fun x ↦ g₁ x) σ :=
            g₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
          have hs2 : Integrable (fun x ↦ g₂ x) σ :=
            g₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
          change ∫ x, (g₁ x + g₂ x) ∂μ = ∫ x, (g₁ x + g₂ x) ∂σ
          rw [integral_add hi1 hi2, integral_add hs1 hs2, h1, h2]
        smul_mem' := fun c {g} h1 ↦ by
          change ∫ x, (c * g x) ∂μ = ∫ x, (c * g x) ∂σ
          rw [integral_const_mul, integral_const_mul, h1] }
    have hle : (⨆ (k : ℕ) (_ : k ≤ m), MvPolynomial.sphericalHarmonicSubmodule (Fin d) k) ≤ eqSub :=
      iSup₂_le fun k hk g hg ↦ hM k hk ⟨g, hg⟩
    have heq : ∫ x, MvPolynomial.sphereEval P x ∂μ = ∫ x, MvPolynomial.sphereEval P x ∂σ :=
      hle hmem
    simpa only [MvPolynomial.sphereEval_apply] using heq

private lemma integral_uniformSphereMeasure_harmonic_eq_zero {d : ℕ}
    {m : ℕ} (hm : m ≠ 0) (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) :
    ∫ x, (Y : C(Sph d, ℝ)) x ∂(TauCeti.Probability.uniformSphereMeasure (Eucl d)) = 0 := by
  obtain ⟨p, hp, hpeq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.property
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 0 :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr
      ⟨MvPolynomial.isHomogeneous_one (Fin d) ℝ, by
        simpa using MvPolynomial.laplacian_C (σ := Fin d) (1 : ℝ)⟩
  have hzero := MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp h1 hm
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hzero
  rw [← hpeq, map_one, ContinuousMap.one_apply, mul_one]

private lemma integral_eq_zero_of_forall_basis_zero {d : ℕ} (m : ℕ)
    {μ : Measure (Sph d)} [IsProbabilityMeasure μ]
    (hbasis : ∀ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m)),
      ∫ x, sphereHarmonicBasis d m j x ∂μ = 0)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) :
    ∫ x, (Y : C(Sph d, ℝ)) x ∂μ = 0 := by
  let b := stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m)
  let L : MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦
        ∫ x, ((MvPolynomial.sphericalHarmonicEquivLp m).symm w : C(Sph d, ℝ)) x ∂μ
      map_add' := fun w₁ w₂ ↦ by
        have hi1 : Integrable
            (fun x ↦ ((MvPolynomial.sphericalHarmonicEquivLp m).symm w₁ : C(Sph d, ℝ)) x) μ :=
          ((MvPolynomial.sphericalHarmonicEquivLp m).symm w₁ : C(Sph d, ℝ)
            ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hi2 : Integrable
            (fun x ↦ ((MvPolynomial.sphericalHarmonicEquivLp m).symm w₂ : C(Sph d, ℝ)) x) μ :=
          ((MvPolynomial.sphericalHarmonicEquivLp m).symm w₂ : C(Sph d, ℝ)
            ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hpt : (fun x : Sph d ↦
            ((MvPolynomial.sphericalHarmonicEquivLp m).symm (w₁ + w₂) : C(Sph d, ℝ)) x) =
            fun x ↦ ((MvPolynomial.sphericalHarmonicEquivLp m).symm w₁ : C(Sph d, ℝ)) x +
              ((MvPolynomial.sphericalHarmonicEquivLp m).symm w₂ : C(Sph d, ℝ)) x := by
          ext x; rw [map_add]; rfl
        rw [hpt, integral_add hi1 hi2]
      map_smul' := fun c w ↦ by
        have hpt : (fun x : Sph d ↦
            ((MvPolynomial.sphericalHarmonicEquivLp m).symm (c • w) : C(Sph d, ℝ)) x) =
            fun x ↦ c * ((MvPolynomial.sphericalHarmonicEquivLp m).symm w : C(Sph d, ℝ)) x := by
          ext x; rw [map_smul]; rfl
        rw [hpt, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  have hL0 : L = 0 := b.toBasis.ext fun j ↦ by
    change ∫ x, ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b j) : C(Sph d, ℝ)) x ∂μ = 0
    simpa only [sphereHarmonicBasis_def] using hbasis j
  have hLY := congrArg (fun f : _ →ₗ[ℝ] ℝ ↦ f (MvPolynomial.sphericalHarmonicEquivLp m Y)) hL0
  simpa [L] using hLY

private lemma integral_harmonic_zero_eq {d : ℕ} (hd : 2 ≤ d)
    {μ : Measure (Sph d)} [IsProbabilityMeasure μ]
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) 0) :
    ∫ x, (Y : C(Sph d, ℝ)) x ∂μ =
      ∫ x, (Y : C(Sph d, ℝ)) x ∂(TauCeti.Probability.uniformSphereMeasure (Eucl d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, hp, hpeq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.property
  have hdeg0 : p.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le
  have hconst : p = MvPolynomial.C (MvPolynomial.constantCoeff p) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have hev : (fun x : Sph d ↦ (Y : C(Sph d, ℝ)) x) = fun _ ↦ MvPolynomial.constantCoeff p := by
    ext x
    rw [← hpeq, MvPolynomial.sphereEval_apply]
    conv_lhs => rw [hconst]
    rw [MvPolynomial.eval_C]
  rw [hev, integral_const, integral_const, probReal_univ, probReal_univ]

private lemma sphereEnergy_eq_c0_add_sum_erase {d : ℕ} (hd : 2 ≤ d)
    {M : Finset ℕ} (h0M : 0 ∈ M) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hzero : ∀ n ∉ M, sphereGegenbauerCoeff d n f = 0)
    (μ : Measure (Sph d)) [IsProbabilityMeasure μ] :
    sphereEnergy f μ =
      sphereGegenbauerCoeff d 0 f +
        ∑ n ∈ M.erase 0, sphereGegenbauerCoeff d n f *
          ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
            (∫ x, sphereHarmonicBasis d n j x ∂μ) ^ 2 := by
  have hfin_pos : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite :=
    M.finite_toSet.subset fun n hn ↦ by
      change 0 < sphereGegenbauerCoeff d n f at hn
      by_contra hnot
      have h0 := hzero n hnot
      linarith
  have hsum := summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos hd hf hfin_pos
  rw [sphereEnergy_eq_tsum_sphericalHarmonic hd hf hsum μ,
    tsum_eq_sum (s := M) fun n hn ↦ by rw [hzero n hn, zero_mul],
    ← Finset.add_sum_erase _ _ h0M]
  congr 1
  have hfn : (fun p : Sph d × Sph d ↦
      ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)),
        sphereHarmonicBasis d 0 j p.1 * sphereHarmonicBasis d 0 j p.2) = fun _ ↦ (1 : ℝ) := by
    ext p
    have h := sum_orthonormalBasis_sphericalHarmonic_eq hd 0
      (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)) p.1 p.2
    rw [finrank_harmonic_zero hd, Polynomial.sphericalGegenbauerPoly_zero,
      Polynomial.eval_one] at h
    simpa [sphereHarmonicBasis_def] using h
  have hi (j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0))) :
      Integrable (fun p : Sph d × Sph d ↦
        sphereHarmonicBasis d 0 j p.1 * sphereHarmonicBasis d 0 j p.2) (μ.prod μ) :=
    (((sphereHarmonicBasis d 0 j).continuous.comp continuous_fst).mul
      ((sphereHarmonicBasis d 0 j).continuous.comp continuous_snd)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum0 :
      ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)),
        (∫ x, sphereHarmonicBasis d 0 j x ∂μ) ^ 2 = 1 := by
    have hint : ∫ p : Sph d × Sph d,
        (∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)),
          sphereHarmonicBasis d 0 j p.1 * sphereHarmonicBasis d 0 j p.2) ∂(μ.prod μ) = 1 := by
      rw [hfn, integral_const, probReal_univ, one_smul]
    rw [integral_finsetSum _ fun j _ ↦ hi j] at hint
    refine Eq.trans ?_ hint
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_prod_mul (fun x ↦ sphereHarmonicBasis d 0 j x)
      (fun y ↦ sphereHarmonicBasis d 0 j y), sq]
  rw [hsum0, mul_one]

/-- **Characterization of positive-definite polynomial minimizers as weighted `M`-designs**: for
`2 ≤ d`, a finite degree set `M` with `0 ∈ M`, and a continuous kernel `f` whose Gegenbauer
coefficients are strictly positive on `M \ {0}` and zero outside `M`, a finitely supported
probability measure `μ` minimizes `I_f` if and only if `μ` is a weighted `M`-design. -/
theorem isSphereEnergyMinimizer_iff_isWeightedMDesign_of_pos_on_finset (hd : 2 ≤ d)
    {M : Finset ℕ} (h0M : 0 ∈ M) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hpos : ∀ n ∈ M, n ≠ 0 → 0 < sphereGegenbauerCoeff d n f)
    (hzero : ∀ n ∉ M, sphereGegenbauerCoeff d n f = 0)
    {μ : Measure (Sph d)} [IsProbabilityMeasure μ] (hfin : μ.support.Finite) :
    IsSphereEnergyMinimizer f μ ↔ IsWeightedMDesign d (M : Set ℕ) μ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  have hσ_min : IsSphereEnergyMinimizer f σ := by
    refine (isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer (by omega) hf).mp ?_
    let c : ℝ := -sphereGegenbauerCoeff d 0 f
    have hc_cont : ContinuousOn (fun t ↦ f t + c) (Icc (-1 : ℝ) 1) :=
      hf.add continuousOn_const
    refine isSpherePosDefUpToConst_iff.mpr ⟨c,
      (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hc_cont).mpr fun n ↦ ?_⟩
    rw [sphereGegenbauerCoeff_add_const hd n hf c]
    by_cases hn0 : n = 0
    · subst hn0; simp [c]
    · simp only [hn0, ↓reduceIte, add_zero]
      by_cases hnM : n ∈ M
      · exact (hpos n hnM hn0).le
      · rw [hzero n hnM]
  have hσ_energy : sphereEnergy f σ = sphereGegenbauerCoeff d 0 f :=
    sphereEnergy_uniformSphereMeasure_eq_sphereGegenbauerCoeff hd hf
  have hμ_energy := sphereEnergy_eq_c0_add_sum_erase hd h0M hf hzero μ
  constructor
  · intro hmin
    have heq : sphereEnergy f μ = sphereEnergy f σ :=
      le_antisymm ((isSphereEnergyMinimizer_iff.mp hmin).2 σ inferInstance)
        ((isSphereEnergyMinimizer_iff.mp hσ_min).2 μ inferInstance)
    rw [hμ_energy, hσ_energy] at heq
    have hsum_zero : ∑ n ∈ M.erase 0, sphereGegenbauerCoeff d n f *
        ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          (∫ x, sphereHarmonicBasis d n j x ∂μ) ^ 2 = 0 := by linarith
    have hnn_term (n : ℕ) (hn : n ∈ M.erase 0) :
        0 ≤ sphereGegenbauerCoeff d n f *
          ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
            (∫ x, sphereHarmonicBasis d n j x ∂μ) ^ 2 :=
      mul_nonneg (hpos n (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn)).le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn_term).mp hsum_zero
    refine ⟨inferInstance, hfin, fun m hm Y ↦ ?_⟩
    by_cases hm0 : m = 0
    · subst hm0; exact integral_harmonic_zero_eq hd Y
    · rw [integral_uniformSphereMeasure_harmonic_eq_zero hm0 Y]
      refine integral_eq_zero_of_forall_basis_zero m (fun j ↦ ?_) Y
      have hmn := hall_zero m (Finset.mem_erase.mpr ⟨hm0, hm⟩)
      have hsq_sum : ∑ i : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m)),
          (∫ x, sphereHarmonicBasis d m i x ∂μ) ^ 2 = 0 :=
        (mul_eq_zero.mp hmn).resolve_left (hpos m hm hm0).ne'
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg
        (f := fun i : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) m)) ↦
          (∫ x, sphereHarmonicBasis d m i x ∂μ) ^ 2)
        fun _ _ ↦ sq_nonneg _).mp hsq_sum j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsq0
  · intro hdes
    refine isSphereEnergyMinimizer_iff.mpr ⟨inferInstance, fun ν hν ↦ ?_⟩
    have hle := (isSphereEnergyMinimizer_iff.mp hσ_min).2 ν hν
    have hzero_sum : ∑ n ∈ M.erase 0, sphereGegenbauerCoeff d n f *
        ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          (∫ x, sphereHarmonicBasis d n j x ∂μ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnM : n ∈ M := Finset.mem_of_mem_erase hn
      have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hn
      have hinner : ∑ j : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          (∫ x, sphereHarmonicBasis d n j x ∂μ) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) n :=
          (MvPolynomial.sphericalHarmonicEquivLp n).symm
            (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n) j)
        have hY := hdes.2.2 n hnM Y
        rw [integral_uniformSphereMeasure_harmonic_eq_zero hn0 Y] at hY
        rw [sphereHarmonicBasis_def]
        change (∫ x, (Y : C(Sph d, ℝ)) x ∂μ) ^ 2 = 0
        rw [hY, zero_pow two_ne_zero]
      rw [hinner, mul_zero]
    rw [hμ_energy, hzero_sum, add_zero, ← hσ_energy]
    exact hle

/-- **Existence of weighted `M`-designs**: for `2 ≤ d` and any finite degree set `M : Finset ℕ`
with `0 ∈ M`, there exists a weighted `M`-design `μ` on `S^{d-1}` of cardinality at most
`∑ n ∈ M, dim H_n^d`. -/
theorem exists_weightedMDesign_ncard_le (hd : 2 ≤ d) {M : Finset ℕ} (h0M : 0 ∈ M) :
    ∃ μ : Measure (Sph d),
      IsWeightedMDesign d (M : Set ℕ) μ ∧
      μ.support.ncard ≤
        ∑ n ∈ M, Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) := by
  let f : ℝ → ℝ := fun t ↦ ∑ k ∈ M, (Polynomial.sphericalGegenbauerPoly ℝ d k).eval t
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) :=
    continuousOn_finsetSum_Icc M _ fun k _ ↦
      (Polynomial.sphericalGegenbauerPoly ℝ d k).continuous.continuousOn
  have hcoeff (n : ℕ) : sphereGegenbauerCoeff d n f =
      if n ∈ M then
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ)⁻¹
      else 0 := by
    dsimp only [f]
    rw [sphereGegenbauerCoeff_finsetSum d n M
      (fun k t ↦ (Polynomial.sphericalGegenbauerPoly ℝ d k).eval t)
      fun k _ ↦ (Polynomial.sphericalGegenbauerPoly ℝ d k).continuous.continuousOn]
    simp_rw [sphereGegenbauerCoeff_sphericalGegenbauerPoly hd, Finset.sum_ite_eq']
  have hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite :=
    M.finite_toSet.subset fun n hn ↦ by
      change 0 < sphereGegenbauerCoeff d n f at hn
      rw [hcoeff n] at hn
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_coe.not.mp hnot)] at hn
      exact lt_irrefl _ hn
  obtain ⟨μ, hmin, hsupp, hcard⟩ :=
    exists_discrete_minimizer_of_finite_pos_gegenbauer hd hf hfin
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hmin).1
  have hdes : IsWeightedMDesign d (M : Set ℕ) μ :=
    (isSphereEnergyMinimizer_iff_isWeightedMDesign_of_pos_on_finset hd h0M hf
      (fun n hn _ ↦ by
        rw [hcoeff n, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
        exact inv_pos.mpr (finrank_harmonic_pos hd n))
      (fun n hn ↦ by rw [hcoeff n, ite_eq_right_iff.mpr fun h ↦ absurd h hn]) hsupp).mp hmin
  have hsub : insert 0 hfin.toFinset ⊆ M := fun n hn ↦ by
    rcases Finset.mem_insert.mp hn with hn0 | hn'
    · rw [hn0]; exact h0M
    · have hpos : 0 < sphereGegenbauerCoeff d n f := hfin.mem_toFinset.mp hn'
      rw [hcoeff n] at hpos
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hpos
      exact lt_irrefl _ hpos
  exact ⟨μ, hdes, hcard.trans (Finset.sum_le_sum_of_subset
    (f := fun n ↦ Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n)) hsub)⟩

/-- **Existence of weighted spherical `m`-designs**: for `2 ≤ d` and every `m : ℕ`, there exists a
weighted spherical `m`-design `μ` on `S^{d-1}` with support cardinality at most
`∑ n ≤ m, dim H_n^d`. -/
theorem exists_weightedSphericalDesign_ncard_le (hd : 2 ≤ d) (m : ℕ) :
    ∃ μ : Measure (Sph d),
      IsWeightedSphericalDesign d m μ ∧
      μ.support.ncard ≤
        ∑ n ∈ Finset.range (m + 1),
          Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) := by
  have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  obtain ⟨μ, hdes, hcard⟩ := exists_weightedMDesign_ncard_le hd h0
  have hset : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) = Set.Iic m := by
    ext n; simp
  rw [hset] at hdes
  exact ⟨μ, (isWeightedSphericalDesign_iff_isWeightedMDesign_Iic hd m).mpr hdes, hcard⟩

/-- **Intended-domain joint non-vacuity (`S² ⊂ ℝ³`)**: there exists a weighted spherical `2`-design
on `S²` with support cardinality at most `1 + 3 + 5 = 9`. -/
theorem exists_weightedSphericalDesign_two_dim_three :
    ∃ μ : Measure (Sph 3),
      IsWeightedSphericalDesign 3 2 μ ∧ μ.support.ncard ≤ 9 := by
  obtain ⟨μ, hdes, hcard⟩ := exists_weightedSphericalDesign_ncard_le (d := 3) (by decide) 2
  have hsum : ∑ n ∈ Finset.range 3,
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ n) = 9 := by
    have h0 : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0) = 1 := by
      rw [← MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
        finrank_sphericalHarmonicLpSubmodule_eq (by decide) 0]; norm_num
    have h1 : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1) = 3 := by
      rw [← MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
        finrank_sphericalHarmonicLpSubmodule_eq (by decide) 1]; norm_num
    have h2 : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ 2) = 5 := by
      rw [← MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
        finrank_sphericalHarmonicLpSubmodule_eq (by decide) 2]; norm_num
    simp [Finset.sum_range_succ, h0, h1, h2]
  exact ⟨μ, hdes, hsum ▸ hcard⟩

end WeightedDesigns

end Papers.arxiv_1908_10354
