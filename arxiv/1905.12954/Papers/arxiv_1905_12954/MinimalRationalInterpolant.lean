module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Interpolatory Rational
   Model Order Reduction of Parametric Problems Lacking Uniform Inf-Sup Stability",
   arXiv:1905.12954v2, https://arxiv.org/abs/1905.12954v2,
   DOI: https://doi.org/10.1137/19M1269695. Original paper copyright (c) 2019-2020 Davide Pradovera,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ModuleBarycentricLagrange
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_1905_12954.PolynomialNorms

/-!
# Minimal Rational Interpolation, Target Functional, and SVD Gramian Representation

Formalizes the minimal rational interpolation framework of Davide Pradovera, *Interpolatory
rational model order reduction of parametric problems lacking uniform inf-sup stability*
(`RMOR.tex`, `arXiv:1905.12954v2`), establishing:

1. **Extended-codomain nearest-root distance (`minRootDist`)**:
   - Infimum distance in `ℝ≥0∞` from `z : ℂ` to `Q.roots` (taking `⊤` when `Q.roots = 0`),
     attainment on nonempty root multisets, quantitative `ENNReal.ofReal` characterizations, and
     filter convergence characterization `tendsto_minRootDist_zero_iff`.
2. **Minimal rational interpolation (`targetVector`, `targetFunctional`,
   `IsSeminormMinimalDenom`, `IsMinimalDenom`, `rationalInterpolant`,
   `minimalRationalInterpolant`)**:
   - Normalized iterated-derivative target vector and functional, exact identification with
     `Lagrange.moduleDividedDiff`, existence of optimal denominators both for arbitrary definite
     seminorms `p : Seminorm ℂ ↥(Polynomial.degreeLE ℂ N)` and for Hilbertian norms
     `c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)`, rational interpolant nodal
     exactness, nonzero scalar rescaling invariance, and cleared-denominator error identities.
3. **Variational Euler–Lagrange stationarity and SVD Gramian quadratic form**:
   - Algebraic Rayleigh–Ritz / Euler–Lagrange inner-product stationarity
     `IsMinimalDenom.inner_moduleDividedDiff_eq` for any Hilbertian minimal denominator,
     SVD Gramian factor `gramianFactor`, Euclidean norm-squared identity
     `targetFunctional_sq_eq_sum_norm_sq_gramianFactor`, and Hermitian quadratic-form
     identity `targetFunctional_sq_eq_gramian_quadForm`.
4. **Concrete non-vacuity and sharpness witnesses**:
   - Non-Hilbertian `ℓ¹` norm witness vs Hilbertian `monomialInnerCore` witness, and
     exact rational recovery of a simple-pole function on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* Nearest-root distance: `minRootDist`, `exists_mem_roots_minRootDist_eq`,
  `minRootDist_le_ofReal_iff`, `minRootDist_lt_ofReal_iff`,
  `tendsto_minRootDist_zero_iff`.
* Target functional & minimal denominators: `targetVector`,
  `targetVector_eq_moduleDividedDiff`, `targetFunctional`,
  `targetFunctional_eq_norm_moduleDividedDiff`, `IsSeminormMinimalDenom`,
  `exists_isSeminormMinimalDenom`, `IsMinimalDenom`,
  `exists_isMinimalDenom`, `minimalDenom`, `isMinimalDenom_minimalDenom`.
* Rational interpolants & error identities: `rationalInterpolant`,
  `minimalRationalInterpolant`, `rationalInterpolant_apply_node`,
  `rationalInterpolant_C_mul`, `eval_smul_sub_rationalInterpolant`,
  `eval_smul_sub_rationalInterpolant_eq_sub_moduleInterpolate`,
  `eval_smul_sub_minimalRationalInterpolant`.
* Variational stationarity & SVD Gramian: `IsMinimalDenom.inner_moduleDividedDiff_eq`,
  `gramianFactor`, `gramianFactor_apply_eq_moduleDividedDiff`,
  `targetFunctional_sq_eq_sum_norm_sq_gramianFactor`,
  `targetFunctional_sq_eq_gramian_quadForm`.
* Witnesses: `exists_nonHilbert_seminorm_minimalDenom_witness`,
  `exists_isMinimalDenom_and_rationalInterpolant_witness`.

## Source correspondence

* `RMOR.tex`:
  - Section 2 (Definition 1, `\label{def:approx}`, Eqs. (2)–(4), `\label{eq:target_functional}`):
    `targetVector`, `targetVector_eq_moduleDividedDiff`, `targetFunctional`,
    `targetFunctional_eq_norm_moduleDividedDiff`, `IsSeminormMinimalDenom`,
    `exists_isSeminormMinimalDenom`, `IsMinimalDenom`,
    `exists_isMinimalDenom`, `minimalDenom`, `rationalInterpolant`,
    `minimalRationalInterpolant`, `rationalInterpolant_apply_node`,
    `rationalInterpolant_C_mul`.
  - Section 2 (Eq. (5), `\label{eq:quadratic_form}`):
    `IsMinimalDenom.inner_moduleDividedDiff_eq`, `gramianFactor`,
    `targetFunctional_sq_eq_sum_norm_sq_gramianFactor`,
    `targetFunctional_sq_eq_gramian_quadForm`.
  - Sections 3.2–3.4 (`\label{th:poles_N}`, `\label{th:poles_notN}`, `\label{eq:error_equivalent}`,
    `\label{th:poles_N_no}`): `minRootDist`, `tendsto_minRootDist_zero_iff`,
    `eval_smul_sub_rationalInterpolant`,
    `eval_smul_sub_rationalInterpolant_eq_sub_moduleInterpolate`.

-/

@[expose] public section

namespace Papers.arxiv_1905_12954

open Filter Metric Polynomial Set
open scoped ENNReal InnerProductSpace Matrix Polynomial Topology

/-! ### 1. Extended-codomain nearest-root distance (`minRootDist`) -/

section MinRootDist

/-- Distance in `ℝ≥0∞` from `z : ℂ` to the nearest root of `Q : ℂ[X]`, taking the value `⊤` when
`Q` has no roots (`Q.roots = 0`). -/
noncomputable def minRootDist (Q : ℂ[X]) (z : ℂ) : ℝ≥0∞ :=
  ⨅ r ∈ Q.roots, ENNReal.ofReal ‖r - z‖

/-- Explicit unfolding equation for `minRootDist`. -/
theorem minRootDist_def (Q : ℂ[X]) (z : ℂ) :
    minRootDist Q z = ⨅ r ∈ Q.roots, ENNReal.ofReal ‖r - z‖ := rfl

@[simp, grind =]
theorem minRootDist_C_eq_top (c z : ℂ) : minRootDist (C c) z = ⊤ := by
  simp [minRootDist_def]

@[simp, grind =]
theorem minRootDist_zero_eq_top (z : ℂ) : minRootDist 0 z = ⊤ := by
  simp [minRootDist_def]

theorem minRootDist_le_of_mem_roots {Q : ℂ[X]} {r : ℂ} (hr : r ∈ Q.roots) (z : ℂ) :
    minRootDist Q z ≤ ENNReal.ofReal ‖r - z‖ := by
  rw [minRootDist_def]
  exact iInf₂_le r hr

@[simp, grind =]
theorem minRootDist_eq_top_iff {Q : ℂ[X]} {z : ℂ} :
    minRootDist Q z = ⊤ ↔ Q.roots = 0 := by
  rw [minRootDist_def, iInf₂_eq_top]
  simp [Multiset.eq_zero_iff_forall_notMem]

/-- When `Q.roots ≠ 0`, `minRootDist Q z` is attained at some root `r ∈ Q.roots`. -/
theorem exists_mem_roots_minRootDist_eq {Q : ℂ[X]} (h : Q.roots ≠ 0) (z : ℂ) :
    ∃ r ∈ Q.roots, minRootDist Q z = ENNReal.ofReal ‖r - z‖ := by
  classical
  have hfin : Q.roots.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr h
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    Finset.exists_min_image Q.roots.toFinset (fun r ↦ ENNReal.ofReal ‖r - z‖) hfin
  have hr₀ : r₀ ∈ Q.roots := Multiset.mem_toFinset.mp hr₀_mem
  refine ⟨r₀, hr₀, le_antisymm (minRootDist_le_of_mem_roots hr₀ z) ?_⟩
  rw [minRootDist_def]
  exact le_iInf₂ fun r hr ↦ hr₀_min r (Multiset.mem_toFinset.mpr hr)

@[grind =]
theorem minRootDist_le_ofReal_iff {Q : ℂ[X]} {z : ℂ} {B : ℝ} (hB : 0 ≤ B) :
    minRootDist Q z ≤ ENNReal.ofReal B ↔ ∃ r ∈ Q.roots, ‖r - z‖ ≤ B := by
  refine ⟨fun hle ↦ ?_, fun ⟨r, hr, hrb⟩ ↦
    (minRootDist_le_of_mem_roots hr z).trans (ENNReal.ofReal_le_ofReal hrb)⟩
  have hne : Q.roots ≠ 0 := fun hemp ↦
    ENNReal.ofReal_ne_top (top_unique ((minRootDist_eq_top_iff.mpr hemp).symm.trans_le hle))
  obtain ⟨r, hr, heq⟩ := exists_mem_roots_minRootDist_eq hne z
  exact ⟨r, hr, (ENNReal.ofReal_le_ofReal_iff hB).mp (heq ▸ hle)⟩

theorem minRootDist_lt_ofReal_iff {Q : ℂ[X]} {z : ℂ} {ε : ℝ} (hε : 0 < ε) :
    minRootDist Q z < ENNReal.ofReal ε ↔ ∃ r ∈ Q.roots, ‖r - z‖ < ε := by
  refine ⟨fun hlt ↦ ?_, fun ⟨r, hr, hlt⟩ ↦
    (minRootDist_le_of_mem_roots hr z).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt)⟩
  have hne : Q.roots ≠ 0 := fun hemp ↦
    not_top_lt ((minRootDist_eq_top_iff.mpr hemp).symm ▸ hlt)
  obtain ⟨r, hr, heq⟩ := exists_mem_roots_minRootDist_eq hne z
  exact ⟨r, hr, (ENNReal.ofReal_lt_ofReal_iff hε).mp (heq ▸ hlt)⟩

/-- Convergence of `minRootDist (Q n) z` to `0` in `ℝ≥0∞` is equivalent to eventual existence of a
root of `Q n` within distance `ε` of `z` for every `ε > 0`. -/
theorem tendsto_minRootDist_zero_iff {Q : ℕ → ℂ[X]} {z : ℂ} :
    Tendsto (fun n ↦ minRootDist (Q n) z) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ r ∈ (Q n).roots, ‖r - z‖ < ε := by
  rw [ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h a ha ↦ ?_⟩
  · filter_upwards [h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))] with n hn
    obtain ⟨r, hr, hle⟩ := (minRootDist_le_ofReal_iff (half_pos hε).le).mp hn
    exact ⟨r, hr, hle.trans_lt (half_lt_self hε)⟩
  · rcases eq_or_ne a ⊤ with rfl | htop
    · exact Eventually.of_forall fun n ↦ le_top
    · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' htop
      filter_upwards [h a.toReal ha_pos] with n ⟨r, hr, hlt⟩
      exact (minRootDist_le_of_mem_roots hr z).trans
        ((ENNReal.ofReal_le_ofReal hlt.le).trans (ENNReal.ofReal_toReal htop).le)

end MinRootDist


/-! ### 2. Minimal rational interpolation, target functional, and error identities -/


section MinimalRationalInterpolant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Normalized leading-derivative vector `(((Ξ.card - 1)! : ℂ)⁻¹) • d^(Ξ.card - 1)/dμ^(Ξ.card - 1)
I^Ξ(Q • u)(0)` whose norm defines `targetFunctional`. -/
noncomputable def targetVector (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) : V :=
  (((Ξ.card - 1).factorial : ℂ)⁻¹) •
    iteratedDeriv (Ξ.card - 1) (Lagrange.moduleInterpolate Ξ id (fun μ ↦ Q.eval μ • u μ)) 0

/-- Explicit unfolding equation for `targetVector`. -/
theorem targetVector_def (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) :
    targetVector Ξ u Q =
      (((Ξ.card - 1).factorial : ℂ)⁻¹) •
        iteratedDeriv (Ξ.card - 1)
          (Lagrange.moduleInterpolate Ξ id (fun μ ↦ Q.eval μ • u μ)) 0 := rfl

private lemma inv_factorial_iteratedDeriv_eq_moduleDividedDiff {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (Ξ : Finset ℂ) (f : ℂ → W) :
    (((Ξ.card - 1).factorial : ℂ)⁻¹) •
        iteratedDeriv (Ξ.card - 1) (Lagrange.moduleInterpolate Ξ id f) 0 =
      Lagrange.moduleDividedDiff Ξ id f := by
  rcases Ξ.eq_empty_or_nonempty with rfl | hΞ
  · have hemp : Lagrange.moduleInterpolate (∅ : Finset ℂ) id f = 0 :=
      funext (Lagrange.moduleInterpolate_empty id f)
    simp [hemp]
  · exact Lagrange.inv_factorial_smul_iteratedDeriv_moduleInterpolate
      Function.injective_id.injOn hΞ f 0

/-- Identification of `targetVector` with `Lagrange.moduleDividedDiff`. -/
theorem targetVector_eq_moduleDividedDiff (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) :
    targetVector Ξ u Q = Lagrange.moduleDividedDiff Ξ id (fun μ ↦ Q.eval μ • u μ) := by
  rw [targetVector_def, inv_factorial_iteratedDeriv_eq_moduleDividedDiff]

/-- Target functional `j^Ξ(Q)` of minimal rational interpolation: the norm in `V` of
`(((Ξ.card - 1)! : ℂ)⁻¹)` times the `(Ξ.card - 1)`-st iterated derivative at `0` of the Lagrange
interpolant of `μ ↦ Q.eval μ • u μ` on `Ξ`. -/
noncomputable def targetFunctional (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) : ℝ :=
  ‖targetVector Ξ u Q‖

/-- Explicit unfolding equation for `targetFunctional`. -/
theorem targetFunctional_def (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) :
    targetFunctional Ξ u Q = ‖targetVector Ξ u Q‖ := rfl

/-- Identification of `targetFunctional Ξ u Q` with the norm of `Lagrange.moduleDividedDiff` of
`μ ↦ Q.eval μ • u μ` on `Ξ`. -/
theorem targetFunctional_eq_norm_moduleDividedDiff (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) :
    targetFunctional Ξ u Q =
      ‖Lagrange.moduleDividedDiff Ξ id (fun μ ↦ Q.eval μ • u μ)‖ := by
  rw [targetFunctional_def, targetVector_eq_moduleDividedDiff]

theorem targetFunctional_nonneg (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) :
    0 ≤ targetFunctional Ξ u Q := by
  rw [targetFunctional_def]; exact norm_nonneg _

@[simp, grind =]
theorem targetFunctional_zero (Ξ : Finset ℂ) (u : ℂ → V) :
    targetFunctional Ξ u 0 = 0 := by
  rw [targetFunctional_eq_norm_moduleDividedDiff]
  simp only [Polynomial.eval_zero, zero_smul]
  rw [show (fun _ : ℂ ↦ (0 : V)) = 0 from rfl, Lagrange.moduleDividedDiff_zero, norm_zero]

@[simp, grind =]
theorem targetFunctional_empty (u : ℂ → V) (Q : ℂ[X]) :
    targetFunctional ∅ u Q = 0 := by
  rw [targetFunctional_eq_norm_moduleDividedDiff, Lagrange.moduleDividedDiff_empty, norm_zero]

@[simp, grind =]
theorem targetFunctional_smul (Ξ : Finset ℂ) (u : ℂ → V) (c : ℂ) (Q : ℂ[X]) :
    targetFunctional Ξ u (c • Q) = ‖c‖ * targetFunctional Ξ u Q := by
  rw [targetFunctional_eq_norm_moduleDividedDiff, targetFunctional_eq_norm_moduleDividedDiff]
  have hfun : (fun μ : ℂ ↦ (c • Q).eval μ • u μ) = fun μ ↦ c • (Q.eval μ • u μ) := by
    ext μ; simp [Polynomial.eval_smul, mul_smul]
  rw [hfun, Lagrange.moduleDividedDiff_smul, norm_smul]

@[simp, grind =]
theorem targetFunctional_C_mul (Ξ : Finset ℂ) (u : ℂ → V) (c : ℂ) (Q : ℂ[X]) :
    targetFunctional Ξ u (Polynomial.C c * Q) = ‖c‖ * targetFunctional Ξ u Q := by
  rw [← Polynomial.smul_eq_C_mul, targetFunctional_smul]

theorem targetFunctional_add_le (Ξ : Finset ℂ) (u : ℂ → V) (P Q : ℂ[X]) :
    targetFunctional Ξ u (P + Q) ≤ targetFunctional Ξ u P + targetFunctional Ξ u Q := by
  rw [targetFunctional_eq_norm_moduleDividedDiff, targetFunctional_eq_norm_moduleDividedDiff,
    targetFunctional_eq_norm_moduleDividedDiff]
  have hfun : (fun μ : ℂ ↦ (P + Q).eval μ • u μ) =
      fun μ ↦ P.eval μ • u μ + Q.eval μ • u μ := by
    ext μ; simp [add_smul]
  rw [hfun, Lagrange.moduleDividedDiff_add]
  exact norm_add_le _ _

private noncomputable def degreeLEEquivPi' (N : ℕ) :
    ↥(Polynomial.degreeLE ℂ N) ≃ₗ[ℂ] Fin (N + 1) → ℂ :=
  (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE.symm).trans
    (Polynomial.degreeLTEquiv ℂ (N + 1))

private lemma finiteDimensional_degreeLE' (N : ℕ) :
    FiniteDimensional ℂ ↥(Polynomial.degreeLE ℂ N) :=
  Module.Finite.equiv (degreeLEEquivPi' N).symm

private noncomputable def targetLinearMap (Ξ : Finset ℂ) (u : ℂ → V) (N : ℕ) :
    ↥(Polynomial.degreeLE ℂ N) →ₗ[ℂ] V where
  toFun Q := Lagrange.moduleDividedDiff Ξ id (fun μ ↦ Q.1.eval μ • u μ)
  map_add' P Q := by
    have hfun : (fun μ : ℂ ↦ (P + Q).1.eval μ • u μ) =
        fun μ ↦ P.1.eval μ • u μ + Q.1.eval μ • u μ := by
      ext μ; simp [add_smul]
    rw [hfun, Lagrange.moduleDividedDiff_add]
  map_smul' c Q := by
    have hfun : (fun μ : ℂ ↦ (c • Q).1.eval μ • u μ) = fun μ ↦ c • (Q.1.eval μ • u μ) := by
      ext μ; simp [Polynomial.eval_smul, mul_smul]
    rw [hfun, Lagrange.moduleDividedDiff_smul, RingHom.id_apply]

@[simp]
private lemma targetLinearMap_apply (Ξ : Finset ℂ) (u : ℂ → V) (N : ℕ)
    (Q : ↥(Polynomial.degreeLE ℂ N)) :
    targetLinearMap Ξ u N Q = Lagrange.moduleDividedDiff Ξ id (fun μ ↦ Q.1.eval μ • u μ) := rfl

/-- General normed minimal denominator predicate on `↥(Polynomial.degreeLE ℂ N)` for an arbitrary
norm `p : Seminorm ℂ ↥(Polynomial.degreeLE ℂ N)`: `p Q₀ = 1` and `Q₀` minimizes
`targetFunctional Ξ u` over `{Q | p Q = 1}`. -/
def IsSeminormMinimalDenom (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (p : Seminorm ℂ ↥(Polynomial.degreeLE ℂ N)) (Q₀ : ↥(Polynomial.degreeLE ℂ N)) : Prop :=
  p Q₀ = 1 ∧ ∀ Q : ↥(Polynomial.degreeLE ℂ N), p Q = 1 →
    targetFunctional Ξ u Q₀.1 ≤ targetFunctional Ξ u Q.1

/-- Explicit unfolding equation for `IsSeminormMinimalDenom`. -/
theorem isSeminormMinimalDenom_def (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (p : Seminorm ℂ ↥(Polynomial.degreeLE ℂ N)) (Q₀ : ↥(Polynomial.degreeLE ℂ N)) :
    IsSeminormMinimalDenom Ξ u p Q₀ =
      (p Q₀ = 1 ∧ ∀ Q : ↥(Polynomial.degreeLE ℂ N), p Q = 1 →
        targetFunctional Ξ u Q₀.1 ≤ targetFunctional Ξ u Q.1) := rfl

@[simp, grind =]
theorem isSeminormMinimalDenom_iff {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {p : Seminorm ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ↥(Polynomial.degreeLE ℂ N)} :
    IsSeminormMinimalDenom Ξ u p Q₀ ↔
      p Q₀ = 1 ∧ ∀ Q : ↥(Polynomial.degreeLE ℂ N), p Q = 1 →
        targetFunctional Ξ u Q₀.1 ≤ targetFunctional Ξ u Q.1 := Iff.rfl

/-- Existence of an optimal denominator for any definite norm `p : Seminorm ℂ ↥(degreeLE ℂ N)`
(`∀ Q, p Q = 0 → Q = 0`), without requiring `p` to be Hilbertian. -/
theorem exists_isSeminormMinimalDenom (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (p : Seminorm ℂ ↥(Polynomial.degreeLE ℂ N))
    (hp : ∀ Q : ↥(Polynomial.degreeLE ℂ N), p Q = 0 → Q = 0) :
    ∃ Q₀ : ↥(Polynomial.degreeLE ℂ N), IsSeminormMinimalDenom Ξ u p Q₀ := by
  let e := degreeLEEquivPi' N
  let pE : Seminorm ℂ (Fin (N + 1) → ℂ) := p.comp e.symm.toLinearMap
  have hpE_cont : Continuous pE := by
    have hpE_sum : ∀ (s : Finset (Fin (N + 1))) (g : Fin (N + 1) → (Fin (N + 1) → ℂ)),
        pE (∑ i ∈ s, g i) ≤ ∑ i ∈ s, pE (g i) := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (map_add_le_add pE (g a) _).trans (by linarith)
    have hsum : ∀ x : Fin (N + 1) → ℂ, x = ∑ i : Fin (N + 1), x i • Pi.single i 1 := fun x ↦ by
      ext j; simp [Pi.single_apply]
    have hlip : ∃ C ≥ 0, ∀ x : Fin (N + 1) → ℂ, pE x ≤ C * ‖x‖ := by
      refine ⟨∑ i : Fin (N + 1), pE (Pi.single i 1),
        Finset.sum_nonneg fun i _ ↦ apply_nonneg pE _, fun x ↦ ?_⟩
      calc pE x = pE (∑ i : Fin (N + 1), x i • Pi.single i 1) := congrArg pE (hsum x)
        _ ≤ ∑ i : Fin (N + 1), pE (x i • Pi.single i 1) := hpE_sum _ _
        _ = ∑ i : Fin (N + 1), ‖x i‖ * pE (Pi.single i 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul pE _ _
        _ ≤ ∑ i : Fin (N + 1), ‖x‖ * pE (Pi.single i 1) := by
            gcongr with i
            exact norm_le_pi_norm x i
        _ = (∑ i : Fin (N + 1), pE (Pi.single i 1)) * ‖x‖ := by
            rw [← Finset.mul_sum, mul_comm]
    obtain ⟨C, hC0, hC⟩ := hlip
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    refine ⟨ε / (C + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |pE y - pE x| ≤ pE (y - x) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hle := map_add_le_add pE (x - y) y
        rw [sub_add_cancel, ← neg_sub y x, map_neg_eq_map] at hle
        linarith
      · have hle := map_add_le_add pE (y - x) x
        rw [sub_add_cancel] at hle
        linarith
    have h2 : pE (y - x) ≤ (C + 1) * ‖y - x‖ :=
      (hC (y - x)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    rw [dist_eq_norm] at hy
    calc |pE y - pE x| ≤ (C + 1) * ‖y - x‖ := h1.trans h2
      _ < (C + 1) * (ε / (C + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hpE_zero : ∀ x : Fin (N + 1) → ℂ, pE x = 0 → x = 0 := fun x hx ↦
    e.symm.injective (by simpa using hp (e.symm x) hx)
  have hS_ne : (Metric.sphere (0 : Fin (N + 1) → ℂ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x_min, hx_mem, hx_min⟩ := (isCompact_sphere (0 : Fin (N + 1) → ℂ) 1).exists_isMinOn
    hS_ne hpE_cont.continuousOn
  have hx_ne : x_min ≠ 0 := by
    intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hx_mem; norm_num at hx_mem
  have hm_pos : 0 < pE x_min := lt_of_le_of_ne (apply_nonneg pE x_min)
    (fun h0 ↦ hx_ne (hpE_zero x_min h0.symm))
  have h_bdd : IsCompact {x : Fin (N + 1) → ℂ | pE x = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hpE_cont continuous_const) ?_
    refine (isBounded_closedBall (x := (0 : Fin (N + 1) → ℂ)) (r := (pE x_min)⁻¹)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne x 0 with rfl | hne
    · simp [inv_nonneg.mpr hm_pos.le]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
      let u_x : Fin (N + 1) → ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hu_mem : u_x ∈ Metric.sphere (0 : Fin (N + 1) → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), inv_mul_cancel₀ hnx_pos.ne']
      have hmin_le : pE x_min ≤ pE u_x := hx_min hu_mem
      have hpE_ux : pE u_x = ‖x‖⁻¹ := by
        change pE ((((‖x‖⁻¹ : ℝ) : ℂ) • x)) = ‖x‖⁻¹
        rw [map_smul_eq_mul pE, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), hx, mul_one]
      rw [hpE_ux] at hmin_le
      exact (le_inv_comm₀ hm_pos hnx_pos).mp hmin_le
  have h1_ne : ({x : Fin (N + 1) → ℂ | pE x = 1}).Nonempty := by
    refine ⟨(((pE x_min)⁻¹ : ℝ) : ℂ) • x_min, ?_⟩
    change pE ((((pE x_min)⁻¹ : ℝ) : ℂ) • x_min) = 1
    rw [map_smul_eq_mul pE, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
      inv_mul_cancel₀ hm_pos.ne']
  let fE : (Fin (N + 1) → ℂ) → ℝ := fun x ↦ targetFunctional Ξ u (e.symm x).1
  have hfE_cont : Continuous fE := by
    have hlin : Continuous ((targetLinearMap Ξ u N).comp e.symm.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    simpa only [fE, targetFunctional_eq_norm_moduleDividedDiff, LinearMap.comp_apply,
      LinearEquiv.coe_coe, targetLinearMap_apply] using hlin.norm
  obtain ⟨x₀, hx₀_pE, hx₀_min⟩ := h_bdd.exists_isMinOn h1_ne hfE_cont.continuousOn
  refine ⟨e.symm x₀, hx₀_pE, fun Q hQ ↦ ?_⟩
  have hQe : pE (e Q) = 1 := by simpa [pE] using hQ
  simpa [fE] using hx₀_min hQe

/-- Continuity of `Q ↦ targetFunctional Ξ u Q.1` on `↥(Polynomial.degreeLE ℂ N)` endowed with any
`InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)`. -/
theorem continuous_targetFunctional_degreeLE (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) :
    let _ : NormedAddCommGroup ↥(Polynomial.degreeLE ℂ N) := c.toNormedAddCommGroup
    Continuous (fun Q : ↥(Polynomial.degreeLE ℂ N) ↦ targetFunctional Ξ u Q.1) := by
  let : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(Polynomial.degreeLE ℂ N) := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ ↥(Polynomial.degreeLE ℂ N) := .ofCore _
  have : FiniteDimensional ℂ ↥(Polynomial.degreeLE ℂ N) := finiteDimensional_degreeLE' N
  have hcont : Continuous (targetLinearMap Ξ u N) :=
    (targetLinearMap Ξ u N).continuous_of_finiteDimensional
  simpa only [targetFunctional_eq_norm_moduleDividedDiff, targetLinearMap_apply] using hcont.norm

/-- Hilbertian minimal denominator predicate: `Q₀ : ℂ[X]` belongs to `Polynomial.degreeLE ℂ N`,
has unit `degreeLENorm c Q₀ = 1`, and minimizes `targetFunctional Ξ u` over all
unit-norm polynomials in `Polynomial.degreeLE ℂ N`. -/
def IsMinimalDenom (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) (Q₀ : ℂ[X]) : Prop :=
  Q₀ ∈ Polynomial.degreeLE ℂ N ∧ degreeLENorm c Q₀ = 1 ∧
    ∀ Q ∈ Polynomial.degreeLE ℂ N, degreeLENorm c Q = 1 →
      targetFunctional Ξ u Q₀ ≤ targetFunctional Ξ u Q

/-- Explicit unfolding equation for `IsMinimalDenom`. -/
theorem isMinimalDenom_def (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) (Q₀ : ℂ[X]) :
    IsMinimalDenom Ξ u c Q₀ =
      (Q₀ ∈ Polynomial.degreeLE ℂ N ∧ degreeLENorm c Q₀ = 1 ∧
        ∀ Q ∈ Polynomial.degreeLE ℂ N, degreeLENorm c Q = 1 →
          targetFunctional Ξ u Q₀ ≤ targetFunctional Ξ u Q) := rfl

@[simp, grind =]
theorem isMinimalDenom_iff {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]} :
    IsMinimalDenom Ξ u c Q₀ ↔
      Q₀ ∈ Polynomial.degreeLE ℂ N ∧ degreeLENorm c Q₀ = 1 ∧
        ∀ Q ∈ Polynomial.degreeLE ℂ N, degreeLENorm c Q = 1 →
          targetFunctional Ξ u Q₀ ≤ targetFunctional Ξ u Q := Iff.rfl

theorem IsMinimalDenom.mem_degreeLE {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (h : IsMinimalDenom Ξ u c Q₀) : Q₀ ∈ Polynomial.degreeLE ℂ N := h.1

theorem IsMinimalDenom.degreeLENorm_eq_one {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (h : IsMinimalDenom Ξ u c Q₀) : degreeLENorm c Q₀ = 1 := h.2.1

theorem IsMinimalDenom.ne_zero {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (h : IsMinimalDenom Ξ u c Q₀) : Q₀ ≠ 0 := by
  rintro rfl
  have h1 := h.degreeLENorm_eq_one
  rw [degreeLENorm_zero] at h1
  exact zero_ne_one h1

theorem IsMinimalDenom.natDegree_le {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (h : IsMinimalDenom Ξ u c Q₀) : Q₀.natDegree ≤ N :=
  Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp h.mem_degreeLE)

theorem IsMinimalDenom.targetFunctional_le {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (h : IsMinimalDenom Ξ u c Q₀) {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ N)
    (hnorm : degreeLENorm c Q = 1) :
    targetFunctional Ξ u Q₀ ≤ targetFunctional Ξ u Q :=
  h.2.2 Q hQ hnorm

/-- Homogeneous optimality inequality: for any `IsMinimalDenom Ξ u c Q₀` and ANY `Q ∈ degreeLE ℂ N`
(including `Q = 0` or unnormalized `Q`),
`targetFunctional Ξ u Q₀ * degreeLENorm c Q ≤ targetFunctional Ξ u Q`. -/
theorem IsMinimalDenom.targetFunctional_mul_degreeLENorm_le {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (h : IsMinimalDenom Ξ u c Q₀) {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ N) :
    targetFunctional Ξ u Q₀ * degreeLENorm c Q ≤ targetFunctional Ξ u Q := by
  rcases eq_or_ne Q 0 with rfl | hQ_ne
  · rw [degreeLENorm_zero, mul_zero, targetFunctional_zero]
  · have hpos : 0 < degreeLENorm c Q :=
      (degreeLENorm_pos_iff c hQ).mpr hQ_ne
    let s : ℂ := ((degreeLENorm c Q)⁻¹ : ℝ)
    have hs_mem : s • Q ∈ Polynomial.degreeLE ℂ N := Submodule.smul_mem _ s hQ
    have hs_norm : degreeLENorm c (s • Q) = 1 := by
      rw [degreeLENorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := h.targetFunctional_le hs_mem hs_norm
    rw [targetFunctional_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hle
    exact (le_inv_mul_iff₀' hpos).mp hle

/-- Existence of a Hilbertian minimal denominator `IsMinimalDenom Ξ u c Q₀` for every sample
finset `Ξ`, target map `u`, degree `N`, and `c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)`. -/
theorem exists_isMinimalDenom (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) :
    ∃ Q₀ : ℂ[X], IsMinimalDenom Ξ u c Q₀ := by
  obtain ⟨Q₀, hQ₀_sphere, hQ₀_min⟩ := exists_isMinOn_unitSphere_degreeLE c
    (fun Q ↦ targetFunctional Ξ u Q.1) (continuous_targetFunctional_degreeLE Ξ u c)
  refine ⟨Q₀.1, Q₀.2, (degreeLENorm_coe c Q₀).trans hQ₀_sphere, fun Q hQ hnorm ↦ ?_⟩
  have hmem : (⟨Q, hQ⟩ : ↥(Polynomial.degreeLE ℂ N)) ∈
      {R : ↥(Polynomial.degreeLE ℂ N) | Real.sqrt (c.inner R R).re = 1} := by
    simpa only [Set.mem_ofPred_eq, ← degreeLENorm_of_mem c hQ] using hnorm
  exact hQ₀_min hmem

/-- Canonical choice of an optimal denominator `Q_N^Ξ` minimizing `targetFunctional Ξ u` on the
unit sphere of `c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)`. -/
noncomputable def minimalDenom (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) : ℂ[X] :=
  (exists_isMinimalDenom Ξ u c).choose

/-- Explicit unfolding equation for `minimalDenom`. -/
theorem minimalDenom_def (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) :
    minimalDenom Ξ u c = (exists_isMinimalDenom Ξ u c).choose := rfl

/-- `minimalDenom Ξ u c` satisfies `IsMinimalDenom Ξ u c`. -/
theorem isMinimalDenom_minimalDenom (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) :
    IsMinimalDenom Ξ u c (minimalDenom Ξ u c) :=
  (exists_isMinimalDenom Ξ u c).choose_spec

/-- Rational interpolant `(Q.eval μ)⁻¹ • I^Ξ(Q • u)(μ)` formed by interpolating
`μ' ↦ Q.eval μ' • u μ'` on `Ξ` and dividing by `Q.eval μ` (totalized via `0⁻¹ = 0` at roots of
`Q`). -/
noncomputable def rationalInterpolant (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) (μ : ℂ) : V :=
  (Q.eval μ)⁻¹ • Lagrange.moduleInterpolate Ξ id (fun μ' ↦ Q.eval μ' • u μ') μ

/-- Explicit unfolding equation for `rationalInterpolant`. -/
theorem rationalInterpolant_def (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) (μ : ℂ) :
    rationalInterpolant Ξ u Q μ =
      (Q.eval μ)⁻¹ • Lagrange.moduleInterpolate Ξ id (fun μ' ↦ Q.eval μ' • u μ') μ := rfl

@[simp, grind =]
theorem rationalInterpolant_apply (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) (μ : ℂ) :
    rationalInterpolant Ξ u Q μ =
      (Q.eval μ)⁻¹ • Lagrange.moduleInterpolate Ξ id (fun μ' ↦ Q.eval μ' • u μ') μ := rfl

/-- Minimal rational interpolant `u_N^Ξ(μ)` of type `[Ξ.card - 1 / N]` associated with `Ξ`, `u`,
and Hilbertian denominator norm `c`. -/
noncomputable def minimalRationalInterpolant (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) (μ : ℂ) : V :=
  rationalInterpolant Ξ u (minimalDenom Ξ u c) μ

/-- Explicit unfolding equation for `minimalRationalInterpolant`. -/
theorem minimalRationalInterpolant_def (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) (μ : ℂ) :
    minimalRationalInterpolant Ξ u c μ = rationalInterpolant Ξ u (minimalDenom Ξ u c) μ := rfl

@[simp, grind =]
theorem minimalRationalInterpolant_apply (Ξ : Finset ℂ) (u : ℂ → V) {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) (μ : ℂ) :
    minimalRationalInterpolant Ξ u c μ = rationalInterpolant Ξ u (minimalDenom Ξ u c) μ := rfl

/-- Nonzero scalar rescaling invariance: `rationalInterpolant Ξ u (C α * Q) μ =
rationalInterpolant Ξ u Q μ` whenever `α ≠ 0`. -/
theorem rationalInterpolant_C_mul (Ξ : Finset ℂ) (u : ℂ → V) {α : ℂ} (hα : α ≠ 0) (Q : ℂ[X])
    (μ : ℂ) :
    rationalInterpolant Ξ u (Polynomial.C α * Q) μ = rationalInterpolant Ξ u Q μ := by
  rw [rationalInterpolant_apply, rationalInterpolant_apply]
  have hfun : (fun μ' : ℂ ↦ (Polynomial.C α * Q).eval μ' • u μ') =
      fun μ' ↦ α • (Q.eval μ' • u μ') := by
    ext μ'; simp [mul_smul]
  rw [hfun, Lagrange.moduleInterpolate_smul, Polynomial.eval_mul, Polynomial.eval_C, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hα, mul_one]

/-- Nodal interpolation exactness: at any sample node `μ ∈ Ξ` where `Q.eval μ ≠ 0`,
`rationalInterpolant Ξ u Q μ = u μ`. -/
theorem rationalInterpolant_apply_node {Ξ : Finset ℂ} (u : ℂ → V) {Q : ℂ[X]} {μ : ℂ}
    (hμ : μ ∈ Ξ) (hQ : Q.eval μ ≠ 0) :
    rationalInterpolant Ξ u Q μ = u μ := by
  rw [rationalInterpolant_apply]
  have hnode := Lagrange.moduleInterpolate_apply_node Function.injective_id.injOn
    (f := fun μ' ↦ Q.eval μ' • u μ') hμ
  change (Q.eval μ)⁻¹ • Lagrange.moduleInterpolate Ξ id (fun μ' ↦ Q.eval μ' • u μ') (id μ) = u μ
  rw [hnode, inv_smul_smul₀ hQ]

/-- Cleared-denominator error identity `Q(μ) • (u(μ) - rationalInterpolant Ξ u Q μ) =
Q(μ) • u(μ) - I^Ξ(Q • u)(μ)` whenever `Q.eval μ ≠ 0`. -/
theorem eval_smul_sub_rationalInterpolant (Ξ : Finset ℂ) (u : ℂ → V) {Q : ℂ[X]} {μ : ℂ}
    (hQ : Q.eval μ ≠ 0) :
    Q.eval μ • (u μ - rationalInterpolant Ξ u Q μ) =
      Q.eval μ • u μ - Lagrange.moduleInterpolate Ξ id (fun μ' ↦ Q.eval μ' • u μ') μ := by
  rw [smul_sub, rationalInterpolant_apply, smul_inv_smul₀ hQ]

/-- Cleared-denominator interpolation difference identity: when `Q = 0 ∨ Q.natDegree < Ξ.card` and
`Q.eval μ ≠ 0`, `Q(μ) • (u(μ) - rationalInterpolant Ξ u Q μ)` equals
`I^Ξ(μ' ↦ Q(μ') • u(μ))(μ) - I^Ξ(μ' ↦ Q(μ') • u(μ'))(μ)`. -/
theorem eval_smul_sub_rationalInterpolant_eq_sub_moduleInterpolate {Ξ : Finset ℂ} (u : ℂ → V)
    {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Ξ.card) {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    Q.eval μ • (u μ - rationalInterpolant Ξ u Q μ) =
      Lagrange.moduleInterpolate Ξ id (fun μ' ↦ Q.eval μ' • u μ) μ -
        Lagrange.moduleInterpolate Ξ id (fun μ' ↦ Q.eval μ' • u μ') μ := by
  rw [eval_smul_sub_rationalInterpolant Ξ u hQ]
  have hid := Lagrange.moduleInterpolate_polynomial_smul (s := Ξ) (v := id)
    Function.injective_id.injOn hdeg (u μ) μ
  simpa only [id_eq] using congrArg (· - Lagrange.moduleInterpolate Ξ id
    (fun μ' ↦ Q.eval μ' • u μ') μ) hid.symm

/-- Cleared-denominator interpolation difference identity for `minimalRationalInterpolant` when
`N < Ξ.card` and `(minimalDenom Ξ u c).eval μ ≠ 0`. -/
theorem eval_smul_sub_minimalRationalInterpolant {Ξ : Finset ℂ} (u : ℂ → V) {N : ℕ}
    (hN : N < Ξ.card) (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {μ : ℂ}
    (hQ : (minimalDenom Ξ u c).eval μ ≠ 0) :
    (minimalDenom Ξ u c).eval μ • (u μ - minimalRationalInterpolant Ξ u c μ) =
      Lagrange.moduleInterpolate Ξ id
          (fun μ' ↦ (minimalDenom Ξ u c).eval μ' • u μ) μ -
        Lagrange.moduleInterpolate Ξ id
          (fun μ' ↦ (minimalDenom Ξ u c).eval μ' • u μ') μ := by
  have hdeg : (minimalDenom Ξ u c).natDegree < Ξ.card :=
    (isMinimalDenom_minimalDenom Ξ u c).natDegree_le.trans_lt hN
  exact eval_smul_sub_rationalInterpolant_eq_sub_moduleInterpolate u (Or.inr hdeg) hQ

end MinimalRationalInterpolant

/-! ### 3. Variational Euler–Lagrange stationarity and SVD Gramian quadratic form -/

section GramianAndStationarity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma sq_le_mul_of_quad_nonneg {A B I : ℝ} (hB0 : 0 ≤ B)
    (hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * I + t ^ 2 * B) : I ^ 2 ≤ A * B := by
  rcases eq_or_lt_of_le hB0 with rfl | hB_pos
  · by_cases hI : I = 0
    · simp [hI]
    · exfalso
      have h := hquad ((A + 1) / (2 * I))
      have hcancel : 2 * ((A + 1) / (2 * I)) * I = A + 1 := by field_simp [hI]
      linarith
  · have h := mul_le_mul_of_nonneg_right (hquad (I / B)) hB_pos.le
    have hsimp : (A - 2 * (I / B) * I + (I / B) ^ 2 * B) * B = A * B - I ^ 2 := by
      field_simp [hB_pos.ne']; ring
    linarith

/-- Algebraic Rayleigh–Ritz / Euler–Lagrange inner-product stationarity for any Hilbertian minimal
denominator `hQ₀ : IsMinimalDenom Ξ u c Q₀`: for every `P ∈ Polynomial.degreeLE ℂ N`,
`⟪D(P), D(Q₀)⟫_ℂ = (targetFunctional Ξ u Q₀ ^ 2 : ℂ) * c.inner ⟨P, hP⟩ ⟨Q₀, hQ₀.mem_degreeLE⟩`,
where `D(P) = Lagrange.moduleDividedDiff Ξ id (fun μ ↦ P.eval μ • u μ)`.
Note Mathlib's `inner ℂ` is conjugate-linear in the first argument (`P`). -/
theorem IsMinimalDenom.inner_moduleDividedDiff_eq {Ξ : Finset ℂ} {u : ℂ → V} {N : ℕ}
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (hQ₀ : IsMinimalDenom Ξ u c Q₀) {P : ℂ[X]} (hP : P ∈ Polynomial.degreeLE ℂ N) :
    ⟪Lagrange.moduleDividedDiff Ξ id (fun μ ↦ P.eval μ • u μ),
        Lagrange.moduleDividedDiff Ξ id (fun μ ↦ Q₀.eval μ • u μ)⟫_ℂ =
      ((targetFunctional Ξ u Q₀ ^ 2 : ℝ) : ℂ) *
        c.inner ⟨P, hP⟩ ⟨Q₀, hQ₀.mem_degreeLE⟩ := by
  let : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(Polynomial.degreeLE ℂ N) := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ ↥(Polynomial.degreeLE ℂ N) := .ofCore _
  let D : ↥(Polynomial.degreeLE ℂ N) →ₗ[ℂ] V := targetLinearMap Ξ u N
  set q₀ : ↥(Polynomial.degreeLE ℂ N) := ⟨Q₀, hQ₀.mem_degreeLE⟩
  set p : ↥(Polynomial.degreeLE ℂ N) := ⟨P, hP⟩
  set lam : ℝ := targetFunctional Ξ u Q₀ ^ 2
  let S : ↥(Polynomial.degreeLE ℂ N) → ↥(Polynomial.degreeLE ℂ N) → ℂ :=
    fun x y ↦ ⟪D x, D y⟫_ℂ - (lam : ℂ) * ⟪x, y⟫_ℂ
  change ⟪D p, D q₀⟫_ℂ = (lam : ℂ) * ⟪p, q₀⟫_ℂ
  suffices hS0 : S p q₀ = 0 from sub_eq_zero.mp hS0
  have hS_self_re : ∀ x : ↥(Polynomial.degreeLE ℂ N), 0 ≤ (S x x).re := fun x ↦ by
    have hre : (S x x).re =
        targetFunctional Ξ u x.1 ^ 2 - lam * degreeLENorm c x.1 ^ 2 := by
      dsimp only [S]
      rw [Complex.sub_re, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      have hd : ‖D x‖ = targetFunctional Ξ u x.1 :=
        (targetFunctional_eq_norm_moduleDividedDiff Ξ u x.1).symm
      have hx : ‖x‖ = degreeLENorm c x.1 := (degreeLENorm_coe c x).symm
      have hre_sq : ∀ r : ℝ, ((r : ℂ) ^ 2).re = r ^ 2 := fun r ↦ by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      change ((‖D x‖ : ℂ) ^ 2).re - ((lam : ℂ) * (‖x‖ : ℂ) ^ 2).re =
        targetFunctional Ξ u x.1 ^ 2 - lam * degreeLENorm c x.1 ^ 2
      rw [hd, hx, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hre_sq, hre_sq]
    rw [hre]
    have hineq := hQ₀.targetFunctional_mul_degreeLENorm_le x.2
    have hsq := pow_le_pow_left₀
      (mul_nonneg (targetFunctional_nonneg Ξ u Q₀) (degreeLENorm_nonneg c x.1)) hineq 2
    rw [mul_pow] at hsq
    linarith
  have hS_q0 : (S q₀ q₀).re = 0 := by
    dsimp only [S]
    rw [Complex.sub_re, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    have hd : ‖D q₀‖ = targetFunctional Ξ u Q₀ :=
      (targetFunctional_eq_norm_moduleDividedDiff Ξ u Q₀).symm
    have hq : ‖q₀‖ = 1 := (degreeLENorm_coe c q₀).symm.trans hQ₀.degreeLENorm_eq_one
    rw [hd, hq]
    simp [lam]
  by_contra hne
  set α : ℂ := S p q₀
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hne
  let u_phase : ℂ := α / (‖α‖ : ℂ)
  have hu_norm : ‖u_phase‖ = 1 := by
    simp [u_phase, div_eq_mul_inv, hα_pos.ne']
  have hquad : ∀ t : ℝ, 0 ≤ (S p p).re - 2 * t * ‖α‖ + t ^ 2 * (S q₀ q₀).re := fun t ↦ by
    let w : ℂ := -(t : ℂ) * starRingEnd ℂ u_phase
    have hnn := hS_self_re (p + w • q₀)
    have hexp : S (p + w • q₀) (p + w • q₀) =
        S p p + w * S p q₀ + starRingEnd ℂ w * S q₀ p +
          (starRingEnd ℂ w * w) * S q₀ q₀ := by
      dsimp only [S]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right]
      ring
    have hconj_qp : S q₀ p = starRingEnd ℂ α := by
      dsimp only [α, S]
      rw [map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm (D q₀) (D p),
        inner_conj_symm q₀ p]
    have hwα : w * α = -((t * ‖α‖ : ℝ) : ℂ) := by
      dsimp only [w, u_phase]
      have hconj_div : starRingEnd ℂ (α / (‖α‖ : ℂ)) * α = (‖α‖ : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul]
        have hsq : ((‖α‖ : ℂ) ^ 2) / (‖α‖ : ℂ) = (‖α‖ : ℂ) := by
          rw [sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hα_pos.ne')]
        simpa using hsq
      calc -(t : ℂ) * starRingEnd ℂ (α / (‖α‖ : ℂ)) * α
          = -(t : ℂ) * (starRingEnd ℂ (α / (‖α‖ : ℂ)) * α) := by ring
        _ = -(t : ℂ) * (‖α‖ : ℂ) := by rw [hconj_div]
        _ = -((t * ‖α‖ : ℝ) : ℂ) := by push_cast; ring
    have hw_conj : starRingEnd ℂ w * S q₀ p = -((t * ‖α‖ : ℝ) : ℂ) := by
      rw [hconj_qp, ← map_mul, hwα, map_neg, Complex.conj_ofReal]
    have hww : starRingEnd ℂ w * w = ((t ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]
      have hwn : ‖w‖ = |t| := by
        simp [w, Complex.norm_real, hu_norm]
      rw [hwn]
      norm_cast
      exact congrArg Complex.ofReal (sq_abs t)
    rw [hexp, show w * S p q₀ = w * α from rfl, hwα, hw_conj, hww] at hnn
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hnn
    linarith
  have hcs := sq_le_mul_of_quad_nonneg (hS_self_re q₀) hquad
  rw [hS_q0, mul_zero] at hcs
  linarith [pow_pos hα_pos 2]

/-- SVD Gramian factor `Ψ ∈ ℂ^{M × (N + 1)}` associated with sample nodes `Ξ`, snapshots of `u`,
spatial vectors `φ : Fin M → V`, and polynomial basis `ψ : Fin (N + 1) → ℂ[X]`. -/
noncomputable def gramianFactor {M N : ℕ} (Ξ : Finset ℂ) (u : ℂ → V) (φ : Fin M → V)
    (ψ : Fin (N + 1) → ℂ[X]) : Matrix (Fin M) (Fin (N + 1)) ℂ :=
  Matrix.of fun i l ↦
    (((Ξ.card - 1).factorial : ℂ)⁻¹) *
      iteratedDeriv (Ξ.card - 1)
        (Lagrange.moduleInterpolate Ξ id (fun μ ↦ (ψ l).eval μ • ⟪φ i, u μ⟫_ℂ)) 0

/-- Explicit unfolding equation for `gramianFactor`. -/
theorem gramianFactor_def {M N : ℕ} (Ξ : Finset ℂ) (u : ℂ → V) (φ : Fin M → V)
    (ψ : Fin (N + 1) → ℂ[X]) :
    gramianFactor Ξ u φ ψ = Matrix.of fun i l ↦
      (((Ξ.card - 1).factorial : ℂ)⁻¹) *
        iteratedDeriv (Ξ.card - 1)
          (Lagrange.moduleInterpolate Ξ id (fun μ ↦ (ψ l).eval μ • ⟪φ i, u μ⟫_ℂ)) 0 := rfl

@[simp, grind =]
theorem gramianFactor_apply {M N : ℕ} (Ξ : Finset ℂ) (u : ℂ → V) (φ : Fin M → V)
    (ψ : Fin (N + 1) → ℂ[X]) (i : Fin M) (l : Fin (N + 1)) :
    gramianFactor Ξ u φ ψ i l =
      (((Ξ.card - 1).factorial : ℂ)⁻¹) *
        iteratedDeriv (Ξ.card - 1)
          (Lagrange.moduleInterpolate Ξ id (fun μ ↦ (ψ l).eval μ • ⟪φ i, u μ⟫_ℂ)) 0 := rfl

/-- Evaluates `gramianFactor Ξ u φ ψ i l` as a scalar divided difference. -/
theorem gramianFactor_apply_eq_moduleDividedDiff {M N : ℕ} (Ξ : Finset ℂ) (u : ℂ → V)
    (φ : Fin M → V) (ψ : Fin (N + 1) → ℂ[X]) (i : Fin M) (l : Fin (N + 1)) :
    gramianFactor Ξ u φ ψ i l =
      Lagrange.moduleDividedDiff Ξ id (fun μ ↦ (ψ l).eval μ • ⟪φ i, u μ⟫_ℂ) := by
  rw [gramianFactor_apply, ← smul_eq_mul, inv_factorial_iteratedDeriv_eq_moduleDividedDiff]

private lemma gramianFactor_mulVec_eq_inner {M N : ℕ} (Ξ : Finset ℂ) (u : ℂ → V)
    (φ : Fin M → V) (ψ : Fin (N + 1) → ℂ[X]) (q : Fin (N + 1) → ℂ) (i : Fin M) :
    (gramianFactor Ξ u φ ψ *ᵥ q) i =
      ⟪φ i, Lagrange.moduleDividedDiff Ξ id
        (fun μ ↦ (∑ l : Fin (N + 1), Polynomial.C (q l) * ψ l).eval μ • u μ)⟫_ℂ := by
  rw [Matrix.mulVec, dotProduct]
  have hentry : ∀ l : Fin (N + 1),
      gramianFactor Ξ u φ ψ i l * q l =
        ⟪φ i, q l • Lagrange.moduleDividedDiff Ξ id (fun μ ↦ (ψ l).eval μ • u μ)⟫_ℂ := fun l ↦ by
    rw [gramianFactor_apply_eq_moduleDividedDiff, inner_smul_right, mul_comm]
    congr 1
    rw [Lagrange.inner_moduleDividedDiff_right]
    exact Lagrange.moduleDividedDiff_congr fun μ _ ↦
      (inner_smul_right (φ i) (u μ) ((ψ l).eval μ)).symm
  simp_rw [hentry, ← inner_sum]
  congr 1
  have hexp : (fun μ : ℂ ↦ (∑ l : Fin (N + 1), Polynomial.C (q l) * ψ l).eval μ • u μ) =
      fun μ ↦ ∑ l : Fin (N + 1), q l • ((ψ l).eval μ • u μ) := by
    ext μ
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Finset.sum_smul, mul_smul]
  rw [hexp]
  have hlin : Lagrange.moduleDividedDiff Ξ id
        (fun μ ↦ ∑ l : Fin (N + 1), q l • ((ψ l).eval μ • u μ)) =
      ∑ l : Fin (N + 1), q l • Lagrange.moduleDividedDiff Ξ id (fun μ ↦ (ψ l).eval μ • u μ) := by
    rw [Lagrange.moduleDividedDiff_apply]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Lagrange.moduleDividedDiff_smul, Lagrange.moduleDividedDiff_apply]
  rw [hlin]

/-- Euclidean norm-squared representation of `targetFunctional` via `gramianFactor`: if
`φ : Fin M → V` is orthonormal in `V` and every snapshot `u μ` (`μ ∈ Ξ`) lies in
`Submodule.span ℂ (Set.range φ)`, then for `Q = ∑ l, C (q l) * ψ l`,
`targetFunctional Ξ u Q ^ 2 = ∑ i : Fin M, ‖(gramianFactor Ξ u φ ψ *ᵥ q) i‖ ^ 2`. -/
theorem targetFunctional_sq_eq_sum_norm_sq_gramianFactor {M N : ℕ} (Ξ : Finset ℂ) (u : ℂ → V)
    {φ : Fin M → V} (hφ : Orthonormal ℂ φ)
    (hu : ∀ μ ∈ Ξ, u μ ∈ Submodule.span ℂ (Set.range φ))
    (ψ : Fin (N + 1) → ℂ[X]) (q : Fin (N + 1) → ℂ) :
    targetFunctional Ξ u (∑ l : Fin (N + 1), Polynomial.C (q l) * ψ l) ^ 2 =
      ∑ i : Fin M, ‖(gramianFactor Ξ u φ ψ *ᵥ q) i‖ ^ 2 := by
  set Q : ℂ[X] := ∑ l : Fin (N + 1), Polynomial.C (q l) * ψ l
  set w : V := Lagrange.moduleDividedDiff Ξ id (fun μ ↦ Q.eval μ • u μ)
  have hw_span : w ∈ Submodule.span ℂ (Set.range φ) := by
    have hsub : Set.image (fun μ ↦ Q.eval μ • u μ) (Ξ : Set ℂ) ⊆
        (Submodule.span ℂ (Set.range φ) : Set V) := by
      rintro _ ⟨μ, hμ, rfl⟩
      exact Submodule.smul_mem _ (Q.eval μ) (hu μ hμ)
    have hmem := Lagrange.moduleDividedDiff_mem_span Ξ id (fun μ ↦ Q.eval μ • u μ)
    exact Submodule.span_le.mpr hsub hmem
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw_span
  have hc_inner : ∀ i : Fin M, ⟪φ i, w⟫_ℂ = c i := fun i ↦ by
    rw [← hc_eq, inner_sum]
    have hterm : ∀ j : Fin M, ⟪φ i, c j • φ j⟫_ℂ = if i = j then c j else 0 := fun j ↦ by
      rw [inner_smul_right, orthonormal_iff_ite.mp hφ i j]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  have hw_norm_sq : ‖w‖ ^ 2 = ∑ i : Fin M, ‖c i‖ ^ 2 := by
    have hinner : ⟪w, w⟫_ℂ = ((∑ i : Fin M, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪w, w⟫_ℂ = ⟪∑ i : Fin M, c i • φ i, w⟫_ℂ := by rw [hc_eq]
        _ = ∑ i : Fin M, starRingEnd ℂ (c i) * ⟪φ i, w⟫_ℂ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_left]
        _ = ∑ i : Fin M, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hc_inner i, RCLike.conj_mul]
            norm_cast
        _ = ((∑ i : Fin M, ‖c i‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hinner' : ((‖w‖ ^ 2 : ℝ) : ℂ) = ((∑ i : Fin M, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      simpa using hinner
    exact Complex.ofReal_inj.mp hinner'
  rw [targetFunctional_eq_norm_moduleDividedDiff, hw_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gramianFactor_mulVec_eq_inner, ← hc_inner i]

/-- Hermitian quadratic-form representation of `targetFunctional` via `gramianFactor`: under the
hypotheses of `targetFunctional_sq_eq_sum_norm_sq_gramianFactor`, for `Q = ∑ l, C (q l) * ψ l`,
`((targetFunctional Ξ u Q ^ 2 : ℝ) : ℂ) = star q ⬝ᵥ ((Ψᴴ * Ψ) *ᵥ q)`. -/
theorem targetFunctional_sq_eq_gramian_quadForm {M N : ℕ} (Ξ : Finset ℂ) (u : ℂ → V)
    {φ : Fin M → V} (hφ : Orthonormal ℂ φ)
    (hu : ∀ μ ∈ Ξ, u μ ∈ Submodule.span ℂ (Set.range φ))
    (ψ : Fin (N + 1) → ℂ[X]) (q : Fin (N + 1) → ℂ) :
    ((targetFunctional Ξ u (∑ l : Fin (N + 1), Polynomial.C (q l) * ψ l) ^ 2 : ℝ) : ℂ) =
      star q ⬝ᵥ (((gramianFactor Ξ u φ ψ).conjTranspose * gramianFactor Ξ u φ ψ) *ᵥ q) := by
  rw [targetFunctional_sq_eq_sum_norm_sq_gramianFactor Ξ u hφ hu ψ q, Complex.ofReal_sum,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  norm_cast

end GramianAndStationarity

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-Hilbertian norm witness: the `ℓ∞` coefficient norm `p` on `↥(Polynomial.degreeLE ℂ 1)`
pulled back from `Fin 2 → ℂ` is a definite norm failing the parallelogram law (hence not induced by
any `InnerProductSpace.Core`), yet `IsSeminormMinimalDenom` admits a minimizer. -/
theorem exists_nonHilbert_seminorm_minimalDenom_witness :
    ∃ p : Seminorm ℂ ↥(Polynomial.degreeLE ℂ 1),
      (∀ Q, p Q = 0 → Q = 0) ∧
      (∃ P Q : ↥(Polynomial.degreeLE ℂ 1),
        p (P + Q) ^ 2 + p (P - Q) ^ 2 ≠ 2 * (p P ^ 2 + p Q ^ 2)) ∧
      ∃ Q₀ : ↥(Polynomial.degreeLE ℂ 1),
        IsSeminormMinimalDenom ({0, 1} : Finset ℂ) (fun _ : ℂ ↦ (0 : ℂ)) p Q₀ := by
  let e : ↥(Polynomial.degreeLE ℂ 1) ≃ₗ[ℂ] (Fin 2 → ℂ) := degreeLEEquivPi' 1
  let p : Seminorm ℂ ↥(Polynomial.degreeLE ℂ 1) := (normSeminorm ℂ (Fin 2 → ℂ)).comp e.toLinearMap
  have hp0 : ∀ Q : ↥(Polynomial.degreeLE ℂ 1), p Q = 0 → Q = 0 := fun Q hQ ↦
    e.injective (by simpa [p] using hQ)
  refine ⟨p, hp0, ?_, exists_isSeminormMinimalDenom ({0, 1} : Finset ℂ) _ p hp0⟩
  let P : ↥(Polynomial.degreeLE ℂ 1) := e.symm ![1, 0]
  let Q : ↥(Polynomial.degreeLE ℂ 1) := e.symm ![0, 1]
  refine ⟨P, Q, ?_⟩
  have hp_eq : ∀ R : ↥(Polynomial.degreeLE ℂ 1), p R = ‖e R‖ := fun _ ↦ rfl
  rw [hp_eq, hp_eq, hp_eq, hp_eq, map_add, map_sub]
  simp only [P, Q, LinearEquiv.apply_symm_apply]
  have hnP : ‖(![1, 0] : Fin 2 → ℂ)‖ = 1 := by
    rw [Pi.norm_def]; simp [Fin.univ_succ]
  have hnQ : ‖(![0, 1] : Fin 2 → ℂ)‖ = 1 := by
    rw [Pi.norm_def]; simp [Fin.univ_succ]
  have hnAdd : ‖(![1, 0] + ![0, 1] : Fin 2 → ℂ)‖ = 1 := by
    rw [Pi.norm_def]; simp [Fin.univ_succ]
  have hnSub : ‖(![1, 0] - ![0, 1] : Fin 2 → ℂ)‖ = 1 := by
    rw [Pi.norm_def]; simp [Fin.univ_succ]
  rw [hnP, hnQ, hnAdd, hnSub]
  norm_num

/-- Concrete Hilbertian witness on `EuclideanSpace ℂ (Fin 2)` with `Ξ = {0, 1}` and `N = 1`: for
`u μ = (2 - μ)⁻¹ • e₀`, `Q_opt = (√5)⁻¹ • (X - 2)` satisfies
`IsMinimalDenom Ξ u (monomialInnerCore 0 1) Q_opt` and recovers `u` exactly via
`rationalInterpolant`, whereas the unit constant `1` fails `IsMinimalDenom`. -/
theorem exists_isMinimalDenom_and_rationalInterpolant_witness :
    ∃ (Ξ : Finset ℂ) (u : ℂ → EuclideanSpace ℂ (Fin 2)) (Q_opt : ℂ[X]),
      Ξ.card = 2 ∧
      IsMinimalDenom Ξ u (monomialInnerCore 0 1) Q_opt ∧
      ¬ IsMinimalDenom Ξ u (monomialInnerCore 0 1) 1 ∧
      degreeLENorm (monomialInnerCore 0 1) 1 = 1 ∧
      rationalInterpolant Ξ u Q_opt (-1 : ℂ) = u (-1 : ℂ) ∧
      rationalInterpolant Ξ u Q_opt (-1 : ℂ) ≠ 0 := by
  let Ξ : Finset ℂ := {0, 1}
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let u : ℂ → EuclideanSpace ℂ (Fin 2) := fun μ ↦ ((2 - μ)⁻¹ : ℂ) • e₀
  let s5 : ℂ := ((Real.sqrt 5 : ℝ)⁻¹ : ℝ)
  set Q_opt : ℂ[X] := Polynomial.C s5 * (Polynomial.X - Polynomial.C 2)
  set c₀ := monomialInnerCore 0 1
  have hcard : Ξ.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have h1_mem : (1 : ℂ[X]) ∈ Polynomial.degreeLE ℂ (1 : ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (by simp))
  have h1_norm : degreeLENorm c₀ 1 = 1 := by
    refine (sq_eq_sq₀ (degreeLENorm_nonneg _ _) zero_le_one).mp ?_
    dsimp [c₀]
    rw [sq_degreeLENorm_of_mem _ h1_mem, monomialInnerCore_inner_apply,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.coeff_one]
  have hQ_deg : Q_opt ∈ Polynomial.degreeLE ℂ (1 : ℕ) := by
    dsimp [Q_opt]
    rw [← Polynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ s5 ?_
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_X_sub_C_le 2
  have hQ_norm : degreeLENorm c₀ Q_opt = 1 := by
    refine (sq_eq_sq₀ (degreeLENorm_nonneg _ _) zero_le_one).mp ?_
    dsimp [c₀]
    rw [sq_degreeLENorm_of_mem _ hQ_deg, monomialInnerCore_inner_apply,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hcomp0 : Q_opt.comp (Polynomial.X + Polynomial.C 0) = Q_opt := by simp
    rw [hcomp0]
    have hc0 : Q_opt.coeff 0 = -2 * s5 := by simp [Q_opt, sub_eq_add_neg]; ring
    have hc1 : Q_opt.coeff 1 = s5 := by simp [Q_opt, sub_eq_add_neg]
    rw [hc0, hc1, RCLike.conj_mul, RCLike.conj_mul]
    have hs5_norm : ‖s5‖ = (Real.sqrt 5)⁻¹ := by
      simp [s5, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]
    rw [norm_mul, norm_neg, Complex.norm_ofNat, hs5_norm]
    have hsq5 : (Real.sqrt 5)⁻¹ ^ 2 = (5 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_cast
    rw [mul_pow, hsq5]
    norm_num
  have hΞ_ne : Ξ.Nonempty := ⟨0, by simp [Ξ]⟩
  have hprod_const : ∀ μ ∈ Ξ, Q_opt.eval μ • u μ = (-s5) • e₀ := fun μ hμ ↦ by
    have hne2 : (2 : ℂ) - μ ≠ 0 := by
      rcases Finset.mem_insert.mp hμ with rfl | h1
      · norm_num
      · rw [Finset.mem_singleton.mp h1]; norm_num
    simp only [Q_opt, u, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, smul_smul]
    congr 1
    calc s5 * (μ - 2) * (2 - μ)⁻¹ = -s5 * ((2 - μ) * (2 - μ)⁻¹) := by ring
      _ = -s5 := by rw [mul_inv_cancel₀ hne2, mul_one]
  have htf_Q : targetFunctional Ξ u Q_opt = 0 := by
    rw [targetFunctional_eq_norm_moduleDividedDiff,
      Lagrange.moduleDividedDiff_congr hprod_const,
      ← Lagrange.moduleInterpolateCoeff_card_sub_one Function.injective_id.injOn hΞ_ne]
    have hinterp_const :
        Lagrange.moduleInterpolate Ξ id (fun _ ↦ (-s5) • e₀) = fun _ ↦ (-s5) • e₀ :=
      funext (Lagrange.moduleInterpolate_const Function.injective_id.injOn hΞ_ne ((-s5) • e₀))
    have hderiv0 : iteratedDeriv (Ξ.card - 1)
        (Lagrange.moduleInterpolate Ξ id (fun _ ↦ (-s5) • e₀)) 0 = 0 := by
      rw [hinterp_const, hcard]; simp
    have hdd0 := Lagrange.inv_factorial_smul_iteratedDeriv_moduleInterpolate
      Function.injective_id.injOn hΞ_ne (fun _ : ℂ ↦ (-s5) • e₀) 0
    rw [Lagrange.moduleInterpolateCoeff_card_sub_one Function.injective_id.injOn hΞ_ne,
      ← hdd0, hderiv0, smul_zero, norm_zero]
  have hmin_Q : IsMinimalDenom Ξ u c₀ Q_opt :=
    ⟨hQ_deg, hQ_norm, fun Q _ _ ↦ htf_Q ▸ targetFunctional_nonneg Ξ u Q⟩
  have htf_1_ne : targetFunctional Ξ u 1 ≠ 0 := by
    rw [targetFunctional_eq_norm_moduleDividedDiff]
    have h1_u : (fun μ : ℂ ↦ (1 : ℂ[X]).eval μ • u μ) =
        fun μ ↦ ((1 : ℂ[X]).eval (id μ) / ((2 : ℂ) - id μ)) • e₀ := by
      ext μ; simp [u, div_eq_mul_inv]
    have hp2 : ∀ μ ∈ Ξ, (2 : ℂ) ≠ id μ := by
      intro μ hμ
      rcases Finset.mem_insert.mp hμ with rfl | h1
      · norm_num
      · rw [Finset.mem_singleton.mp h1]; norm_num
    have hdeg1 : (1 : ℂ[X]) = 0 ∨ (1 : ℂ[X]).natDegree < Ξ.card := by
      right; rw [hcard]; simp
    rw [h1_u, Lagrange.moduleDividedDiff_eval_div_sub_smul Function.injective_id.injOn hp2 hdeg1 e₀]
    have hnod2 : (Lagrange.nodal Ξ id).eval (2 : ℂ) = 2 := by
      rw [Lagrange.eval_nodal, Finset.prod_insert (by simp), Finset.prod_singleton]
      norm_num
    rw [hnod2, Polynomial.eval_one, norm_smul]
    have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    rw [he0_norm]; norm_num
  have hnot_min_1 : ¬ IsMinimalDenom Ξ u c₀ 1 := fun h1m ↦ by
    have hle := h1m.targetFunctional_le hQ_deg hQ_norm
    rw [htf_Q] at hle
    exact htf_1_ne (le_antisymm hle (targetFunctional_nonneg Ξ u 1))
  have hrec : rationalInterpolant Ξ u Q_opt (-1 : ℂ) = u (-1 : ℂ) := by
    rw [rationalInterpolant_apply, Lagrange.moduleInterpolate_congr hprod_const (-1 : ℂ),
      Lagrange.moduleInterpolate_const Function.injective_id.injOn hΞ_ne ((-s5) • e₀) (-1 : ℂ)]
    have hs5_ne : s5 ≠ 0 := by
      dsimp [s5]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    have heval_m1 : Q_opt.eval (-1 : ℂ) = -3 * s5 := by
      simp [Q_opt]; ring
    rw [heval_m1, smul_smul]
    simp only [u]
    congr 1
    field_simp [hs5_ne]; norm_num
  have hu_ne : rationalInterpolant Ξ u Q_opt (-1 : ℂ) ≠ 0 := by
    rw [hrec]
    intro h0
    have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h0
    simp [u, e₀] at hc; norm_num at hc
  exact ⟨Ξ, u, Q_opt, hcard, hmin_Q, hnot_min_1, h1_norm, hrec, hu_ne⟩

end Witnesses

end Papers.arxiv_1905_12954
