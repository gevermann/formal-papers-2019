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

public import Papers.arxiv_1905_12954.MinimalRationalInterpolant

/-!
# A Posteriori Residual Indicators, Linear Parameter Pencils, and Multivariate Extensions

Formalizes the *a posteriori* residual decompositions, linear-parameter residual identities and
bounds, offline residual calibration, multi-parameter pMOR marginalization, and multivariate
total-degree target functional of Davide Pradovera, *Interpolatory rational model order reduction
of parametric problems lacking uniform inf-sup stability*
(`RMOR.tex`, `arXiv:1905.12954v2`), establishing:

1. **Affine separable parametric operators (`\label{eq:affine_decomposition}`,
   `\label{eq:affine_residual_decomposition}`)**:
   - Definition `affineParametricOp` for separable operators
     `v ↦ (∑ i, θF i μ • F i v) - ∑ j, θf j μ • f j`.
   - Both exact identities for `Q(μ) • F_μ(u_N^Z(μ))`: the barycentric expansion off `Z`
     (`eval_smul_affineParametricOp_rationalInterpolant_eq_barycentric`) and the
     everywhere-valid interpolation-error expansion
     (`eval_smul_affineParametricOp_rationalInterpolant_eq_sub_interpError`).
   - Both Hilbert-space squared-norm decompositions: the `(n_F + n_f)^2` inner-product expansion
     from the interpolation-error representation
     (`norm_sq_affineParametricOp_rationalInterpolant_sum_sq`) and the genuinely
     `μ`-independent offline-online `(n_F * Z.card + n_f)^2` Gram decomposition via
     `Lagrange.basis` (`norm_sq_affineParametricOp_rationalInterpolant_offline_online`).
2. **Linear parameter dependence (`\label{eq:affine_decomposition_linear}`,
   `\label{eq:residual_bound_linear}`, `\label{eq:residual_bound_linear_ineq}`, and Section 6.2
   offline calibration)**:
   - Definition `linearParametricOp` and specialization bridge
     `linearParametricOp_eq_affineParametricOp`.
   - Exact cleared-denominator residual vector identity
     `eval_smul_linearParametricOp_rationalInterpolant`, exact residual norm identity
     `norm_linearParametricOp_rationalInterpolant`, continuous-operator norm upper bound
     `norm_linearParametricOp_rationalInterpolant_le`, and offline single-point
     calibration identity `norm_linearParametricOp_rationalInterpolant_calibration`.
3. **Multi-parameter pMOR (`\label{eq:multi_par}`) and multivariate total-degree functional**:
   - Definition `multiParamPencilOp` for `(A(p) - μ E(p)) v = B(p)`, bridge
     `multiParamPencilOp_eq_linearParametricOp`, and marginalized exact residual identity
     and operator-norm bound at each fixed auxiliary parameter `p`.
   - Squared multivariate total-degree-`M` functional `multiTotalDegFunctionalSq` on
     `V`-valued `d`-variate coefficient maps `(Fin d →₀ ℕ) →₀ V`, with nonnegativity, zero,
     quadratic homogeneity, triangle inequality and convexity of its square root (and of the
     squared functional), and exact `d = 1` specialization to `targetFunctional ^ 2`.
4. **Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℂ (Fin 2)`**:
   - Non-degenerate witnesses verifying strictly positive residual norm, exact residual identity,
     offline calibration, operator-norm bound, pMOR marginalization, and `d = 1` total-degree
     matching.

## Main declarations

* Affine separable operators & residual decompositions: `affineParametricOp`,
  `eval_smul_affineParametricOp_rationalInterpolant_eq_barycentric`,
  `eval_smul_affineParametricOp_rationalInterpolant_eq_sub_interpError`,
  `norm_sq_affineParametricOp_rationalInterpolant_sum_sq`,
  `norm_sq_affineParametricOp_rationalInterpolant_offline_online`.
* Linear parameter dependence & offline calibration: `linearParametricOp`,
  `linearParametricOp_eq_affineParametricOp`,
  `eval_smul_linearParametricOp_rationalInterpolant`,
  `norm_linearParametricOp_rationalInterpolant`,
  `norm_linearParametricOp_rationalInterpolant_le`,
  `norm_linearParametricOp_rationalInterpolant_calibration`.
* Multi-parameter pMOR & multivariate functional: `multiParamPencilOp`,
  `multiParamPencilOp_eq_linearParametricOp`,
  `eval_smul_multiParamPencilOp_rationalInterpolant`,
  `norm_multiParamPencilOp_rationalInterpolant`,
  `norm_multiParamPencilOp_rationalInterpolant_le`,
  `multiTotalDegFunctionalSq`, `multiTotalDegFunctionalSq_nonneg`,
  `multiTotalDegFunctionalSq_zero`, `multiTotalDegFunctionalSq_smul`,
  `sqrt_multiTotalDegFunctionalSq_add_le`,
  `convexOn_sqrt_multiTotalDegFunctionalSq`,
  `convexOn_multiTotalDegFunctionalSq`, `multiTotalDegFunctionalSq_one`,
  `multiTotalDegFunctionalSq_eq_targetFunctional_sq`,
  `multiTotalDegFunctionalSq_univariateInterpolant_eq_targetFunctional_sq`.
* Witnesses: `exists_linearParametricOp_residual_and_calibration_witness`,
  `exists_multiParamPencilOp_and_multiTotalDegFunctionalSq_witness`.

## Source correspondence

* `RMOR.tex`:
  - Section 4 (`\label{sec:Greedy}`, `\label{eq:affine_decomposition}`,
    `\label{eq:affine_residual_decomposition}`): `affineParametricOp`,
    `eval_smul_affineParametricOp_rationalInterpolant_eq_barycentric`,
    `eval_smul_affineParametricOp_rationalInterpolant_eq_sub_interpError`,
    `norm_sq_affineParametricOp_rationalInterpolant_sum_sq`,
    `norm_sq_affineParametricOp_rationalInterpolant_offline_online`.
  - Section 4 (`\label{eq:affine_decomposition_linear}`, `\label{eq:residual_bound_linear}`,
    `\label{eq:residual_bound_linear_ineq}`): `linearParametricOp`,
    `linearParametricOp_eq_affineParametricOp`,
    `eval_smul_linearParametricOp_rationalInterpolant`,
    `norm_linearParametricOp_rationalInterpolant`,
    `norm_linearParametricOp_rationalInterpolant_le`.
  - Section 6.2 (lines 898–906):
    `norm_linearParametricOp_rationalInterpolant_calibration`.
  - Section 5 (`\label{sec:conclusions_multi}`, `\label{eq:multi_par}`):
    `multiParamPencilOp`, `multiParamPencilOp_eq_linearParametricOp`,
    `eval_smul_multiParamPencilOp_rationalInterpolant`,
    `norm_multiParamPencilOp_rationalInterpolant`,
    `norm_multiParamPencilOp_rationalInterpolant_le`,
    `multiTotalDegFunctionalSq`,
    `sqrt_multiTotalDegFunctionalSq_add_le`,
    `convexOn_sqrt_multiTotalDegFunctionalSq`,
    `convexOn_multiTotalDegFunctionalSq`,
    `multiTotalDegFunctionalSq_eq_targetFunctional_sq`,
    `multiTotalDegFunctionalSq_univariateInterpolant_eq_targetFunctional_sq`.

## Formalization notes

None. (In the informal calibration formula on line 904 of `RMOR.tex`,
the operator subscript reads `\mu` instead of `\mu'` while the preceding sentence specifies
evaluating the residual at `\mu'`; `norm_linearParametricOp_rationalInterpolant_calibration` uses
the intended operator evaluation at `\mu'`.)
-/

@[expose] public section

namespace Papers.arxiv_1905_12954

open Polynomial
open scoped InnerProductSpace Polynomial

/-! ### 1. Affine separable parametric operators and residual decompositions -/

section AffineParametricOp

/-- Affine separable parametric operator
`μ ↦ v ↦ (∑ i : ιF, θF i μ • F i v) - ∑ j : ιf, θf j μ • f j`. -/
def affineParametricOp {ιF ιf : Type*} [Fintype ιF] [Fintype ιf]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (θF : ιF → ℂ → ℂ) (F : ιF → V →ₗ[ℂ] W) (θf : ιf → ℂ → ℂ) (f : ιf → W)
    (μ : ℂ) (v : V) : W :=
  (∑ i : ιF, θF i μ • F i v) - ∑ j : ιf, θf j μ • f j

/-- Unapplied unfolding equation for `affineParametricOp`. -/
theorem affineParametricOp_def {ιF ιf : Type*} [Fintype ιF] [Fintype ιf]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    affineParametricOp (ιF := ιF) (ιf := ιf) (V := V) (W := W) =
      fun θF F θf f μ v ↦ (∑ i : ιF, θF i μ • F i v) - ∑ j : ιf, θf j μ • f j := rfl

@[simp, grind =]
theorem affineParametricOp_apply {ιF ιf : Type*} [Fintype ιF] [Fintype ιf]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (θF : ιF → ℂ → ℂ) (F : ιF → V →ₗ[ℂ] W) (θf : ιf → ℂ → ℂ) (f : ιf → W)
    (μ : ℂ) (v : V) :
    affineParametricOp θF F θf f μ v =
      (∑ i : ιF, θF i μ • F i v) - ∑ j : ιf, θf j μ • f j := rfl

private lemma eval_smul_affineParametricOp_rationalInterpolant_expand
    {ιF ιf : Type*} [Fintype ιF] [Fintype ιf]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (θF : ιF → ℂ → ℂ) (F : ιF → V →ₗ[ℂ] W) (θf : ιf → ℂ → ℂ) (f : ιf → W)
    (Z : Finset ℂ) (u : ℂ → V) {Q : ℂ[X]} {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    Q.eval μ • affineParametricOp θF F θf f μ (rationalInterpolant Z u Q μ) =
      (∑ i : ιF,
          θF i μ • F i (Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • u μ') μ)) -
        ∑ j : ιf, (θf j μ * Q.eval μ) • f j := by
  rw [affineParametricOp_apply, rationalInterpolant_apply, smul_sub, Finset.smul_sum,
    Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hQ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm]

/-- Barycentric residual decomposition for an affine separable parametric operator: whenever
`Q = 0 ∨ Q.natDegree < Z.card`, `μ ∉ Z`, and `Q.eval μ ≠ 0`,
`Q(μ) • F_μ(u_Q^Z(μ)) = ∑ μ' ∈ Z, (Q(μ') ω^Z(μ) / ((μ - μ') (ω^Z)'(μ'))) • F_μ(u(μ'))`. -/
theorem eval_smul_affineParametricOp_rationalInterpolant_eq_barycentric
    {ιF ιf : Type*} [Fintype ιF] [Fintype ιf]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (θF : ιF → ℂ → ℂ) (F : ιF → V →ₗ[ℂ] W) (θf : ιf → ℂ → ℂ) (f : ιf → W)
    {Z : Finset ℂ} (u : ℂ → V) {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Z.card)
    {μ : ℂ} (hμ : μ ∉ Z) (hQ : Q.eval μ ≠ 0) :
    Q.eval μ • affineParametricOp θF F θf f μ (rationalInterpolant Z u Q μ) =
      ∑ μ' ∈ Z,
        (Q.eval μ' * (Lagrange.nodal Z id).eval μ /
          ((μ - μ') * (Lagrange.nodal Z id).derivative.eval μ')) •
          affineParametricOp θF F θf f μ (u μ') := by
  have hμ_ne : ∀ μ' ∈ Z, μ ≠ id μ' := fun μ' hμ' heq ↦ hμ (heq ▸ hμ')
  have hrhs :
      (∑ μ' ∈ Z,
          (Q.eval μ' * (Lagrange.nodal Z id).eval μ /
            ((μ - μ') * (Lagrange.nodal Z id).derivative.eval μ')) •
            affineParametricOp θF F θf f μ (u μ')) =
        Lagrange.moduleInterpolate Z id
          (fun μ' ↦ Q.eval μ' • affineParametricOp θF F θf f μ (u μ')) μ := by
    rw [Lagrange.moduleInterpolate_eq_nodal_smul_sum _ hμ_ne, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    simp only [id_eq, smul_smul]
    congr 1
    rw [div_eq_mul_inv, mul_comm (μ - μ')]
    ring
  rw [hrhs, eval_smul_affineParametricOp_rationalInterpolant_expand θF F θf f Z u hQ]
  have hsplit :
      (fun μ' : ℂ ↦ Q.eval μ' • affineParametricOp θF F θf f μ (u μ')) =
        fun μ' ↦ (∑ i : ιF, θF i μ • F i (Q.eval μ' • u μ')) -
          ∑ j : ιf, θf j μ • (Q.eval μ' • f j) := by
    ext μ'
    rw [affineParametricOp_apply, smul_sub, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_comm]
  rw [hsplit, Lagrange.moduleInterpolate_sub, Lagrange.moduleInterpolate_finset_sum,
    Lagrange.moduleInterpolate_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lagrange.moduleInterpolate_smul, ← (F i).map_moduleInterpolate]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Lagrange.moduleInterpolate_smul]
    have hpoly := Lagrange.moduleInterpolate_polynomial_smul (s := Z) (v := id)
      Function.injective_id.injOn hdeg (f j) μ
    simpa only [id_eq, smul_smul] using congrArg (θf j μ • ·) hpoly.symm

/-- Interpolation-error residual decomposition for an affine separable parametric operator:
for any snapshot map `u` solving `affineParametricOp θF F θf f μ' (u μ') = 0` on `Z` and any
`μ : ℂ` with `Q.eval μ ≠ 0`,
`Q(μ) • F_μ(u_Q^Z(μ)) = ∑ i, F_i(Δ^Z(θ_i^F I^Z(Q u))(μ)) - ∑ j, Δ^Z(θ_j^f Q)(μ) • f_j`. -/
theorem eval_smul_affineParametricOp_rationalInterpolant_eq_sub_interpError
    {ιF ιf : Type*} [Fintype ιF] [Fintype ιf]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (θF : ιF → ℂ → ℂ) (F : ιF → V →ₗ[ℂ] W) (θf : ιf → ℂ → ℂ) (f : ιf → W)
    {Z : Finset ℂ} {u : ℂ → V} (hu : ∀ μ' ∈ Z, affineParametricOp θF F θf f μ' (u μ') = 0)
    {Q : ℂ[X]} {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    Q.eval μ • affineParametricOp θF F θf f μ (rationalInterpolant Z u Q μ) =
      (∑ i : ιF, F i (Lagrange.moduleInterpError Z id
          (fun z ↦ θF i z • Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • u μ') z) μ)) -
        ∑ j : ιf, Lagrange.moduleInterpError Z id (fun z ↦ θf j z * Q.eval z) μ • f j := by
  have hF_term : ∀ i : ιF,
      F i (Lagrange.moduleInterpError Z id
        (fun z ↦ θF i z • Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • u μ') z) μ) =
      θF i μ • F i (Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • u μ') μ) -
        Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • (θF i μ' • F i (u μ'))) μ := by
    intro i
    have hmul := Lagrange.moduleInterpError_smul_moduleInterpolate (s := Z) (v := id)
      Function.injective_id.injOn (θF i) (fun μ' ↦ Q.eval μ' • u μ') μ
    dsimp only [id_eq] at hmul
    rw [hmul, map_sub, map_smul]
    congr 1
    rw [(F i).map_moduleInterpolate]
    refine Lagrange.moduleInterpolate_congr (fun μ' _ ↦ ?_) μ
    rw [map_smul, map_smul, smul_comm]
  have hf_term : ∀ j : ιf,
      Lagrange.moduleInterpError Z id (fun z ↦ θf j z * Q.eval z) μ • f j =
        (θf j μ * Q.eval μ) • f j -
          Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • (θf j μ' • f j)) μ := by
    intro j
    rw [Lagrange.moduleInterpError_apply, sub_smul]
    congr 1
    let L : ℂ →ₗ[ℂ] W :=
      { toFun := fun c ↦ c • f j
        map_add' := fun a b ↦ add_smul a b (f j)
        map_smul' := fun a b ↦ by simp [mul_smul] }
    have hL := L.map_moduleInterpolate Z id (fun μ' ↦ θf j μ' * Q.eval μ') μ
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, id_eq, smul_smul, mul_comm] using hL
  have hzero :
      Lagrange.moduleInterpolate Z id
        (fun μ' ↦ Q.eval μ' • affineParametricOp θF F θf f μ' (u μ')) μ = 0 := by
    have hcongr :
        Lagrange.moduleInterpolate Z id
            (fun μ' ↦ Q.eval μ' • affineParametricOp θF F θf f μ' (u μ')) μ =
          Lagrange.moduleInterpolate Z id (0 : ℂ → W) μ :=
      Lagrange.moduleInterpolate_congr (fun μ' hμ' ↦ by rw [hu μ' hμ', smul_zero]; rfl) μ
    rw [hcongr, Lagrange.moduleInterpolate_zero]
  have hzero_expand :
      (∑ i : ιF, Lagrange.moduleInterpolate Z id
          (fun μ' ↦ Q.eval μ' • (θF i μ' • F i (u μ'))) μ) -
        ∑ j : ιf, Lagrange.moduleInterpolate Z id
          (fun μ' ↦ Q.eval μ' • (θf j μ' • f j)) μ = 0 := by
    rw [← Lagrange.moduleInterpolate_finset_sum, ← Lagrange.moduleInterpolate_finset_sum,
      ← Lagrange.moduleInterpolate_sub]
    convert hzero using 2
    ext μ'
    rw [affineParametricOp_apply, smul_sub, Finset.smul_sum, Finset.smul_sum]
  rw [eval_smul_affineParametricOp_rationalInterpolant_expand θF F θf f Z u hQ]
  simp_rw [hF_term, hf_term, Finset.sum_sub_distrib]
  have halg : ∀ a b c d : W, b - d = 0 → a - c = (a - b) - (c - d) := fun a b c d h ↦ by
    have : b = d := sub_eq_zero.mp h
    subst this; abel
  exact halg _ _ _ _ hzero_expand

private lemma norm_sq_sum_eq_sum_re_inner {α W : Type*} [Fintype α]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (v : α → W) :
    ‖∑ a : α, v a‖ ^ 2 = ∑ a : α, ∑ b : α, (⟪v a, v b⟫_ℂ).re := by
  have hinner : ⟪∑ a : α, v a, ∑ b : α, v b⟫_ℂ = ∑ a : α, ∑ b : α, ⟪v a, v b⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ inner_sum _ _ _
  have hre := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq_to_K] at hre
  have hlhs : (RCLike.ofReal ‖∑ a : α, v a‖ ^ 2 : ℂ).re = ‖∑ a : α, v a‖ ^ 2 := by
    change ((‖∑ a : α, v a‖ : ℂ) ^ 2).re = ‖∑ a : α, v a‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hlhs, Complex.re_sum] at hre
  simpa only [Complex.re_sum] using hre

/-- Squared-norm `(n_F + n_f)^2` inner-product decomposition of the affine residual directly from
the interpolation-error representation. -/
theorem norm_sq_affineParametricOp_rationalInterpolant_sum_sq
    {ιF ιf : Type*} [Fintype ιF] [Fintype ιf]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (θF : ιF → ℂ → ℂ) (F : ιF → V →ₗ[ℂ] W) (θf : ιf → ℂ → ℂ) (f : ιf → W)
    {Z : Finset ℂ} {u : ℂ → V} (hu : ∀ μ' ∈ Z, affineParametricOp θF F θf f μ' (u μ') = 0)
    {Q : ℂ[X]} {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    let r : ιF ⊕ ιf → W :=
      Sum.elim
        (fun i ↦ (Q.eval μ)⁻¹ • F i (Lagrange.moduleInterpError Z id
          (fun z ↦ θF i z • Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • u μ') z) μ))
        (fun j ↦ -(((Q.eval μ)⁻¹ *
          Lagrange.moduleInterpError Z id (fun z ↦ θf j z * Q.eval z) μ) • f j))
    ‖affineParametricOp θF F θf f μ (rationalInterpolant Z u Q μ)‖ ^ 2 =
      ∑ a : ιF ⊕ ιf, ∑ b : ιF ⊕ ιf, (⟪r a, r b⟫_ℂ).re := by
  intro r
  have hres :
      affineParametricOp θF F θf f μ (rationalInterpolant Z u Q μ) = ∑ a : ιF ⊕ ιf, r a := by
    have hmul := congrArg ((Q.eval μ)⁻¹ • ·)
      (eval_smul_affineParametricOp_rationalInterpolant_eq_sub_interpError θF F θf f hu hQ)
    rw [inv_smul_smul₀ hQ, smul_sub, Finset.smul_sum, Finset.smul_sum] at hmul
    rw [hmul, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [r, smul_smul]
  rw [hres, norm_sq_sum_eq_sum_re_inner]

/-- Genuinely `μ`-independent offline-online `(n_F * Z.card + n_f)^2` squared-norm Gram
decomposition of the affine residual via `Lagrange.basis`: the inner products `⟪w a, w b⟫_ℂ`
depend only on the offline vectors `F i (u μ')` (`μ' ∈ Z`) and `f j`, while all `μ`-dependence
sits in the scalar online coefficients `c`. -/
theorem norm_sq_affineParametricOp_rationalInterpolant_offline_online
    {ιF ιf : Type*} [Fintype ιF] [Fintype ιf]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (θF : ιF → ℂ → ℂ) (F : ιF → V →ₗ[ℂ] W) (θf : ιf → ℂ → ℂ) (f : ιf → W)
    (Z : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) (μ : ℂ) :
    let c : (ιF × ↥Z) ⊕ ιf → ℂ := by
      classical
      exact Sum.elim
        (fun p ↦ θF p.1 μ * (Q.eval μ)⁻¹ * (Lagrange.basis Z id p.2.1).eval μ * Q.eval p.2.1)
        (fun j ↦ -θf j μ)
    let w : (ιF × ↥Z) ⊕ ιf → W := Sum.elim (fun p ↦ F p.1 (u p.2.1)) f
    ‖affineParametricOp θF F θf f μ (rationalInterpolant Z u Q μ)‖ ^ 2 =
      ∑ a : (ιF × ↥Z) ⊕ ιf, ∑ b : (ιF × ↥Z) ⊕ ιf,
        (starRingEnd ℂ (c a) * c b * ⟪w a, w b⟫_ℂ).re := by
  classical
  intro c w
  have hres : affineParametricOp θF F θf f μ (rationalInterpolant Z u Q μ) =
      ∑ a : (ιF × ↥Z) ⊕ ιf, c a • w a := by
    rw [affineParametricOp_apply, rationalInterpolant_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Lagrange.moduleInterpolate_apply, map_smul, map_sum, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_coe_sort Z]
      refine Finset.sum_congr rfl fun μ' _ ↦ ?_
      simp only [c, w, Sum.elim_inl, map_smul, smul_smul]
      congr 1
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c, w, neg_smul]
  rw [hres, norm_sq_sum_eq_sum_re_inner]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, mul_assoc]

end AffineParametricOp

/-! ### 2. Linear parameter dependence, exact residual norms, and offline calibration -/

section LinearParametricOp

/-- Linearly parameter-dependent operator `μ ↦ v ↦ F₀ v + μ • F₁ v - f`. -/
def linearParametricOp {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (F₀ F₁ : V →ₗ[ℂ] W) (f : W) (μ : ℂ) (v : V) : W :=
  F₀ v + μ • F₁ v - f

/-- Unapplied unfolding equation for `linearParametricOp`. -/
theorem linearParametricOp_def {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] :
    linearParametricOp (V := V) (W := W) =
      fun F₀ F₁ f μ v ↦ F₀ v + μ • F₁ v - f := rfl

@[simp, grind =]
theorem linearParametricOp_apply {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (F₀ F₁ : V →ₗ[ℂ] W) (f : W) (μ : ℂ) (v : V) :
    linearParametricOp F₀ F₁ f μ v = F₀ v + μ • F₁ v - f := rfl

/-- Realization of `linearParametricOp` as a `2`-term `affineParametricOp`. -/
theorem linearParametricOp_eq_affineParametricOp {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (F₀ F₁ : V →ₗ[ℂ] W) (f : W) (μ : ℂ) (v : V) :
    linearParametricOp F₀ F₁ f μ v =
      affineParametricOp ![fun _ ↦ (1 : ℂ), id] ![F₀, F₁] ![fun _ ↦ (1 : ℂ)] ![f] μ v := by
  simp [affineParametricOp_apply, Fin.sum_univ_two]

/-- Exact cleared-denominator residual vector identity for linearly parameter-dependent operators:
if `u` solves `linearParametricOp F₀ F₁ f μ' (u μ') = 0` on `Z`, `Q = 0 ∨ Q.natDegree < Z.card`,
and `Q.eval μ ≠ 0`, then
`Q(μ) • linearParametricOp F₀ F₁ f μ (rationalInterpolant Z u Q μ) =
  (Lagrange.nodal Z id).eval μ • F₁ (targetVector Z u Q)`. -/
theorem eval_smul_linearParametricOp_rationalInterpolant {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (F₀ F₁ : V →ₗ[ℂ] W) (f : W) {Z : Finset ℂ} {u : ℂ → V}
    (hu : ∀ μ' ∈ Z, linearParametricOp F₀ F₁ f μ' (u μ') = 0)
    {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Z.card) {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    Q.eval μ • linearParametricOp F₀ F₁ f μ (rationalInterpolant Z u Q μ) =
      (Lagrange.nodal Z id).eval μ • F₁ (targetVector Z u Q) := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ (by simp [h0])
  have hZ : Z.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt (hdeg.resolve_left hQ_ne))
  have hu_aff : ∀ μ' ∈ Z,
      affineParametricOp ![fun _ ↦ (1 : ℂ), id] ![F₀, F₁] ![fun _ ↦ (1 : ℂ)] ![f] μ' (u μ') =
        0 := fun μ' hμ' ↦ by
    rw [← linearParametricOp_eq_affineParametricOp]
    exact hu μ' hμ'
  rw [linearParametricOp_eq_affineParametricOp,
    eval_smul_affineParametricOp_rationalInterpolant_eq_sub_interpError _ _ _ _ hu_aff hQ,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, id_eq,
    one_mul]
  have h0 : Lagrange.moduleInterpError Z id
      (Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • u μ')) μ = 0 :=
    Lagrange.moduleInterpError_moduleInterpolate Function.injective_id.injOn _ μ
  have h1 : Lagrange.moduleInterpError Z id
      (fun z ↦ z • Lagrange.moduleInterpolate Z id (fun μ' ↦ Q.eval μ' • u μ') z) μ =
      (Lagrange.nodal Z id).eval μ • targetVector Z u Q := by
    rw [Lagrange.moduleInterpError_id_smul_moduleInterpolate Function.injective_id.injOn hZ,
      targetVector_eq_moduleDividedDiff]
  have hf0 : Lagrange.moduleInterpError Z id (fun z ↦ Q.eval z) μ = 0 := by
    simpa only [smul_eq_mul, mul_one] using
      Lagrange.moduleInterpError_polynomial_smul (s := Z) (v := id)
        Function.injective_id.injOn hdeg (1 : ℂ) μ
  rw [h0, h1, hf0, map_zero, zero_add, zero_smul, sub_zero, map_smul]

/-- Exact residual norm identity for linearly parameter-dependent operators:
`‖linearParametricOp F₀ F₁ f μ (rationalInterpolant Z u Q μ)‖ =
  ‖F₁ (targetVector Z u Q)‖ * (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖)`. -/
theorem norm_linearParametricOp_rationalInterpolant {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (F₀ F₁ : V →ₗ[ℂ] W) (f : W) {Z : Finset ℂ} {u : ℂ → V}
    (hu : ∀ μ' ∈ Z, linearParametricOp F₀ F₁ f μ' (u μ') = 0)
    {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Z.card) {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    ‖linearParametricOp F₀ F₁ f μ (rationalInterpolant Z u Q μ)‖ =
      ‖F₁ (targetVector Z u Q)‖ * (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖) := by
  have hnorm := congrArg norm
    (eval_smul_linearParametricOp_rationalInterpolant F₀ F₁ f hu hdeg hQ)
  rw [norm_smul, norm_smul] at hnorm
  have hQ_norm_ne : ‖Q.eval μ‖ ≠ 0 := norm_ne_zero_iff.mpr hQ
  calc ‖linearParametricOp F₀ F₁ f μ (rationalInterpolant Z u Q μ)‖
      = ‖Q.eval μ‖ * ‖linearParametricOp F₀ F₁ f μ (rationalInterpolant Z u Q μ)‖ /
          ‖Q.eval μ‖ := (mul_div_cancel_left₀ _ hQ_norm_ne).symm
    _ = ‖(Lagrange.nodal Z id).eval μ‖ * ‖F₁ (targetVector Z u Q)‖ / ‖Q.eval μ‖ := by rw [hnorm]
    _ = ‖F₁ (targetVector Z u Q)‖ * (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖) := by ring

/-- Operator-norm *a posteriori* residual bound for linearly parameter-dependent operators with
continuous linear leading part `F₁ : V →L[ℂ] W`:
`‖linearParametricOp F₀ F₁.toLinearMap f μ (rationalInterpolant Z u Q μ)‖ ≤
  ‖F₁‖ * targetFunctional Z u Q * (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖)`. -/
theorem norm_linearParametricOp_rationalInterpolant_le {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (F₀ : V →ₗ[ℂ] W) (F₁ : V →L[ℂ] W) (f : W) {Z : Finset ℂ} {u : ℂ → V}
    (hu : ∀ μ' ∈ Z, linearParametricOp F₀ F₁.toLinearMap f μ' (u μ') = 0)
    {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Z.card) {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    ‖linearParametricOp F₀ F₁.toLinearMap f μ (rationalInterpolant Z u Q μ)‖ ≤
      ‖F₁‖ * targetFunctional Z u Q * (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖) := by
  rw [norm_linearParametricOp_rationalInterpolant F₀ F₁.toLinearMap f hu hdeg hQ,
    targetFunctional_def]
  exact mul_le_mul_of_nonneg_right (F₁.le_opNorm (targetVector Z u Q)) (by positivity)

/-- Offline single-point calibration identity: for a linearly parameter-dependent operator, any
calibration point `μ' ∉ Z` with `Q.eval μ' ≠ 0` determines the exact residual norm at every `μ`
with `Q.eval μ ≠ 0` via scalar scaling by `‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖`. -/
theorem norm_linearParametricOp_rationalInterpolant_calibration {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (F₀ F₁ : V →ₗ[ℂ] W) (f : W) {Z : Finset ℂ} {u : ℂ → V}
    (hu : ∀ μ' ∈ Z, linearParametricOp F₀ F₁ f μ' (u μ') = 0)
    {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Z.card)
    {μ' μ : ℂ} (hμ' : μ' ∉ Z) (hQ' : Q.eval μ' ≠ 0) (hQ : Q.eval μ ≠ 0) :
    ‖linearParametricOp F₀ F₁ f μ (rationalInterpolant Z u Q μ)‖ =
      (‖linearParametricOp F₀ F₁ f μ' (rationalInterpolant Z u Q μ')‖ *
        (‖Q.eval μ'‖ / ‖(Lagrange.nodal Z id).eval μ'‖)) *
        (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖) := by
  rw [norm_linearParametricOp_rationalInterpolant F₀ F₁ f hu hdeg hQ,
    norm_linearParametricOp_rationalInterpolant F₀ F₁ f hu hdeg hQ']
  have hnod_ne : (Lagrange.nodal Z id).eval μ' ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun z hz heq ↦ hμ' (heq ▸ hz)
  have hnod_norm_ne : ‖(Lagrange.nodal Z id).eval μ'‖ ≠ 0 := norm_ne_zero_iff.mpr hnod_ne
  have hQ'_norm_ne : ‖Q.eval μ'‖ ≠ 0 := norm_ne_zero_iff.mpr hQ'
  congr 1
  field_simp [hnod_norm_ne, hQ'_norm_ne]

end LinearParametricOp

/-! ### 3. Multi-parameter pMOR pencils and multivariate total-degree functional -/

section MultiParamPencil

/-- Multi-parameter pencil operator `(A p - μ • E p) v - B p = A p v - μ • E p v - B p`
parametrized by frequency `μ : ℂ` and auxiliary parameters `p : P`. -/
def multiParamPencilOp {P V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (A E : P → V →ₗ[ℂ] W) (B : P → W) (μ : ℂ) (p : P) (v : V) : W :=
  A p v - μ • E p v - B p

/-- Unapplied unfolding equation for `multiParamPencilOp`. -/
theorem multiParamPencilOp_def {P V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] :
    multiParamPencilOp (P := P) (V := V) (W := W) =
      fun A E B μ p v ↦ A p v - μ • E p v - B p := rfl

@[simp, grind =]
theorem multiParamPencilOp_apply {P V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (A E : P → V →ₗ[ℂ] W) (B : P → W) (μ : ℂ) (p : P) (v : V) :
    multiParamPencilOp A E B μ p v = A p v - μ • E p v - B p := rfl

/-- Marginalizing `multiParamPencilOp` at a fixed auxiliary parameter `p : P` yields
`linearParametricOp (A p) (-E p) (B p)`. -/
theorem multiParamPencilOp_eq_linearParametricOp {P V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (A E : P → V →ₗ[ℂ] W) (B : P → W) (μ : ℂ) (p : P) (v : V) :
    multiParamPencilOp A E B μ p v = linearParametricOp (A p) (-E p) (B p) μ v := by
  simp [linearParametricOp_apply, sub_eq_add_neg]

/-- Exact cleared-denominator residual vector identity for a multi-parameter pencil marginalized at
a fixed auxiliary parameter `p : P`. -/
theorem eval_smul_multiParamPencilOp_rationalInterpolant {P V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (A E : P → V →ₗ[ℂ] W) (B : P → W) (p : P) {Z : Finset ℂ} {u : ℂ → P → V}
    (hu : ∀ μ' ∈ Z, multiParamPencilOp A E B μ' p (u μ' p) = 0)
    {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Z.card) {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    Q.eval μ • multiParamPencilOp A E B μ p (rationalInterpolant Z (fun z ↦ u z p) Q μ) =
      -((Lagrange.nodal Z id).eval μ • E p (targetVector Z (fun z ↦ u z p) Q)) := by
  have hu' : ∀ μ' ∈ Z, linearParametricOp (A p) (-E p) (B p) μ' (u μ' p) = 0 := fun μ' hμ' ↦ by
    rw [← multiParamPencilOp_eq_linearParametricOp]
    exact hu μ' hμ'
  rw [multiParamPencilOp_eq_linearParametricOp,
    eval_smul_linearParametricOp_rationalInterpolant (A p) (-E p) (B p) hu' hdeg hQ]
  simp [smul_neg]

/-- Exact residual norm identity for a multi-parameter pencil marginalized at fixed `p : P`. -/
theorem norm_multiParamPencilOp_rationalInterpolant {P V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (A E : P → V →ₗ[ℂ] W) (B : P → W) (p : P) {Z : Finset ℂ} {u : ℂ → P → V}
    (hu : ∀ μ' ∈ Z, multiParamPencilOp A E B μ' p (u μ' p) = 0)
    {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Z.card) {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    ‖multiParamPencilOp A E B μ p (rationalInterpolant Z (fun z ↦ u z p) Q μ)‖ =
      ‖E p (targetVector Z (fun z ↦ u z p) Q)‖ *
        (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖) := by
  have hu' : ∀ μ' ∈ Z, linearParametricOp (A p) (-E p) (B p) μ' (u μ' p) = 0 := fun μ' hμ' ↦ by
    rw [← multiParamPencilOp_eq_linearParametricOp]
    exact hu μ' hμ'
  rw [multiParamPencilOp_eq_linearParametricOp,
    norm_linearParametricOp_rationalInterpolant (A p) (-E p) (B p) hu' hdeg hQ,
    LinearMap.neg_apply, norm_neg]

/-- Operator-norm *a posteriori* residual bound for a multi-parameter pencil marginalized at fixed
`p : P` with continuous linear `E p : V →L[ℂ] W`. -/
theorem norm_multiParamPencilOp_rationalInterpolant_le {P V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (A : P → V →ₗ[ℂ] W) (E : P → V →L[ℂ] W) (B : P → W) (p : P) {Z : Finset ℂ}
    {u : ℂ → P → V}
    (hu : ∀ μ' ∈ Z, multiParamPencilOp A (fun q ↦ (E q).toLinearMap) B μ' p (u μ' p) = 0)
    {Q : ℂ[X]} (hdeg : Q = 0 ∨ Q.natDegree < Z.card) {μ : ℂ} (hQ : Q.eval μ ≠ 0) :
    ‖multiParamPencilOp A (fun q ↦ (E q).toLinearMap) B μ p
        (rationalInterpolant Z (fun z ↦ u z p) Q μ)‖ ≤
      ‖E p‖ * targetFunctional Z (fun z ↦ u z p) Q *
        (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖) := by
  rw [norm_multiParamPencilOp_rationalInterpolant A (fun q ↦ (E q).toLinearMap) B p hu hdeg hQ,
    targetFunctional_def]
  exact mul_le_mul_of_nonneg_right ((E p).le_opNorm (targetVector Z (fun z ↦ u z p) Q))
    (by positivity)

end MultiParamPencil

section MultivariateFunctional

/-- Squared multivariate total-degree-`M` minimal rational target functional on a `V`-valued
`d`-variate polynomial coefficient map `P : (Fin d →₀ ℕ) →₀ V`:
`∑ α ∈ P.support.filter (fun α ↦ α.sum (fun _ k ↦ k) = M), ‖P α‖ ^ 2`. -/
def multiTotalDegFunctionalSq {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    (M : ℕ) (P : (Fin d →₀ ℕ) →₀ V) : ℝ :=
  ∑ α ∈ P.support.filter (fun α ↦ α.sum (fun _ k ↦ k) = M), ‖P α‖ ^ 2

/-- Explicit unfolding equation for `multiTotalDegFunctionalSq`. -/
theorem multiTotalDegFunctionalSq_def {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    (M : ℕ) (P : (Fin d →₀ ℕ) →₀ V) :
    multiTotalDegFunctionalSq M P =
      ∑ α ∈ P.support.filter (fun α ↦ α.sum (fun _ k ↦ k) = M), ‖P α‖ ^ 2 := rfl

/-- Evaluating `multiTotalDegFunctionalSq M P` over any finset `s` containing `P.support`. -/
theorem multiTotalDegFunctionalSq_eq_sum_of_subset {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    (M : ℕ) {P : (Fin d →₀ ℕ) →₀ V} {s : Finset (Fin d →₀ ℕ)} (hs : P.support ⊆ s) :
    multiTotalDegFunctionalSq M P =
      ∑ α ∈ s.filter (fun α ↦ α.sum (fun _ k ↦ k) = M), ‖P α‖ ^ 2 := by
  rw [multiTotalDegFunctionalSq_def]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hs) fun α hα hnot ↦ ?_
  have hnot_supp : α ∉ P.support := fun hsupp ↦
    hnot (Finset.mem_filter.mpr ⟨hsupp, (Finset.mem_filter.mp hα).2⟩)
  rw [Finsupp.notMem_support_iff.mp hnot_supp, norm_zero, sq, mul_zero]

/-- Nonnegativity of `multiTotalDegFunctionalSq`. -/
theorem multiTotalDegFunctionalSq_nonneg {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    (M : ℕ) (P : (Fin d →₀ ℕ) →₀ V) :
    0 ≤ multiTotalDegFunctionalSq M P := by
  rw [multiTotalDegFunctionalSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `multiTotalDegFunctionalSq` vanishes on the zero coefficient map. -/
@[simp, grind =]
theorem multiTotalDegFunctionalSq_zero {d : ℕ} {V : Type*} [NormedAddCommGroup V] (M : ℕ) :
    multiTotalDegFunctionalSq M (0 : (Fin d →₀ ℕ) →₀ V) = 0 := by
  rw [multiTotalDegFunctionalSq_def]
  simp

/-- Quadratic scalar homogeneity of `multiTotalDegFunctionalSq`. -/
@[simp, grind =]
theorem multiTotalDegFunctionalSq_smul {d : ℕ} {𝕜 V : Type*} [NormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (M : ℕ) (c : 𝕜) (P : (Fin d →₀ ℕ) →₀ V) :
    multiTotalDegFunctionalSq M (c • P) = ‖c‖ ^ 2 * multiTotalDegFunctionalSq M P := by
  rw [multiTotalDegFunctionalSq_eq_sum_of_subset M Finsupp.support_smul,
    multiTotalDegFunctionalSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finsupp.smul_apply, norm_smul, mul_pow]

/-- Triangle inequality for the `ℓ²` total-degree-`M` functional
`P ↦ Real.sqrt (multiTotalDegFunctionalSq M P)`. -/
theorem sqrt_multiTotalDegFunctionalSq_add_le {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    (M : ℕ) (P Q : (Fin d →₀ ℕ) →₀ V) :
    Real.sqrt (multiTotalDegFunctionalSq M (P + Q)) ≤
      Real.sqrt (multiTotalDegFunctionalSq M P) + Real.sqrt (multiTotalDegFunctionalSq M Q) := by
  classical
  let s : Finset (Fin d →₀ ℕ) := P.support ∪ Q.support
  let t : Finset (Fin d →₀ ℕ) := s.filter (fun α ↦ α.sum (fun _ k ↦ k) = M)
  have hPQ : multiTotalDegFunctionalSq M (P + Q) = ∑ α ∈ t, ‖P α + Q α‖ ^ 2 := by
    simpa only [Finsupp.add_apply] using
      multiTotalDegFunctionalSq_eq_sum_of_subset M (P := P + Q) (s := s) Finsupp.support_add
  have hP : multiTotalDegFunctionalSq M P = ∑ α ∈ t, ‖P α‖ ^ 2 :=
    multiTotalDegFunctionalSq_eq_sum_of_subset M (s := s) Finset.subset_union_left
  have hQ : multiTotalDegFunctionalSq M Q = ∑ α ∈ t, ‖Q α‖ ^ 2 :=
    multiTotalDegFunctionalSq_eq_sum_of_subset M (s := s) Finset.subset_union_right
  have hP0 : 0 ≤ ∑ α ∈ t, ‖P α‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ0 : 0 ≤ ∑ α ∈ t, ‖Q α‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs_sq : (∑ α ∈ t, ‖P α‖ * ‖Q α‖) ^ 2 ≤
      (∑ α ∈ t, ‖P α‖ ^ 2) * ∑ α ∈ t, ‖Q α‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq t (fun α ↦ ‖P α‖) (fun α ↦ ‖Q α‖)
  have hcs : ∑ α ∈ t, ‖P α‖ * ‖Q α‖ ≤
      Real.sqrt (∑ α ∈ t, ‖P α‖ ^ 2) * Real.sqrt (∑ α ∈ t, ‖Q α‖ ^ 2) := by
    rw [← Real.sqrt_mul hP0]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hsum_le : ∑ α ∈ t, ‖P α + Q α‖ ^ 2 ≤
      (Real.sqrt (∑ α ∈ t, ‖P α‖ ^ 2) + Real.sqrt (∑ α ∈ t, ‖Q α‖ ^ 2)) ^ 2 := by
    calc ∑ α ∈ t, ‖P α + Q α‖ ^ 2
        ≤ ∑ α ∈ t, (‖P α‖ + ‖Q α‖) ^ 2 :=
          Finset.sum_le_sum fun α _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (P α) (Q α)) 2
      _ = (∑ α ∈ t, ‖P α‖ ^ 2) + 2 * (∑ α ∈ t, ‖P α‖ * ‖Q α‖) + ∑ α ∈ t, ‖Q α‖ ^ 2 := by
          simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ (∑ α ∈ t, ‖P α‖ ^ 2) +
            2 * (Real.sqrt (∑ α ∈ t, ‖P α‖ ^ 2) * Real.sqrt (∑ α ∈ t, ‖Q α‖ ^ 2)) +
            ∑ α ∈ t, ‖Q α‖ ^ 2 := by linarith
      _ = (Real.sqrt (∑ α ∈ t, ‖P α‖ ^ 2) + Real.sqrt (∑ α ∈ t, ‖Q α‖ ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hP0, Real.sq_sqrt hQ0]; ring
  rw [hPQ, hP, hQ]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_le⟩

/-- Convexity of `P ↦ Real.sqrt (multiTotalDegFunctionalSq M P)` on `(Fin d →₀ ℕ) →₀ V`. -/
theorem convexOn_sqrt_multiTotalDegFunctionalSq {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (M : ℕ) :
    ConvexOn ℝ Set.univ
      (fun P : (Fin d →₀ ℕ) →₀ V ↦ Real.sqrt (multiTotalDegFunctionalSq M P)) := by
  refine ⟨convex_univ, fun P _ Q _ a b ha hb _ ↦ ?_⟩
  have hsmul : ∀ (r : ℝ) (R : (Fin d →₀ ℕ) →₀ V), 0 ≤ r →
      Real.sqrt (multiTotalDegFunctionalSq M (r • R)) =
        r * Real.sqrt (multiTotalDegFunctionalSq M R) := fun r R hr ↦ by
    rw [multiTotalDegFunctionalSq_smul, Real.norm_of_nonneg hr, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr]
  calc Real.sqrt (multiTotalDegFunctionalSq M (a • P + b • Q))
      ≤ Real.sqrt (multiTotalDegFunctionalSq M (a • P)) +
          Real.sqrt (multiTotalDegFunctionalSq M (b • Q)) :=
        sqrt_multiTotalDegFunctionalSq_add_le M (a • P) (b • Q)
    _ = a * Real.sqrt (multiTotalDegFunctionalSq M P) +
          b * Real.sqrt (multiTotalDegFunctionalSq M Q) := by
        rw [hsmul a P ha, hsmul b Q hb]

/-- Convexity of the squared multivariate total-degree-`M` functional
`P ↦ multiTotalDegFunctionalSq M P` on `(Fin d →₀ ℕ) →₀ V`. -/
theorem convexOn_multiTotalDegFunctionalSq {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (M : ℕ) :
    ConvexOn ℝ Set.univ (fun P : (Fin d →₀ ℕ) →₀ V ↦ multiTotalDegFunctionalSq M P) := by
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab ↦ ?_⟩
  have hsqrt := (convexOn_sqrt_multiTotalDegFunctionalSq (d := d) (V := V) M).2
    (Set.mem_univ P) (Set.mem_univ Q) ha hb hab
  have hsq : multiTotalDegFunctionalSq M (a • P + b • Q) ≤
      (a * Real.sqrt (multiTotalDegFunctionalSq M P) +
        b * Real.sqrt (multiTotalDegFunctionalSq M Q)) ^ 2 := by
    have hnn := multiTotalDegFunctionalSq_nonneg M (a • P + b • Q)
    rw [← Real.sq_sqrt hnn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  set x := Real.sqrt (multiTotalDegFunctionalSq M P)
  set y := Real.sqrt (multiTotalDegFunctionalSq M Q)
  have hx2 : x ^ 2 = multiTotalDegFunctionalSq M P :=
    Real.sq_sqrt (multiTotalDegFunctionalSq_nonneg M P)
  have hy2 : y ^ 2 = multiTotalDegFunctionalSq M Q :=
    Real.sq_sqrt (multiTotalDegFunctionalSq_nonneg M Q)
  have hquad : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      have ha' : a * (1 - a) = a * b := by rw [← hab]; ring
      have hb' : b * (1 - b) = a * b := by rw [← hab]; ring
      nlinarith [ha', hb']
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    linarith
  exact hsq.trans (by simpa only [smul_eq_mul, hx2, hy2] using hquad)

/-- Exact `d = 1` evaluation of `multiTotalDegFunctionalSq`: in one variable the unique
multi-index of total degree `M` is `Finsupp.single 0 M`. -/
theorem multiTotalDegFunctionalSq_one {V : Type*} [NormedAddCommGroup V]
    (M : ℕ) (P : (Fin 1 →₀ ℕ) →₀ V) :
    multiTotalDegFunctionalSq M P = ‖P (Finsupp.single 0 M)‖ ^ 2 := by
  have huniq : ∀ α : Fin 1 →₀ ℕ, α.sum (fun _ k ↦ k) = M ↔ α = Finsupp.single 0 M := by
    intro α
    have hsum : α.sum (fun _ k ↦ k) = α 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
    rw [hsum]
    constructor
    · intro h0
      exact Finsupp.ext fun i ↦ by rw [Fin.eq_zero i, h0, Finsupp.single_eq_same]
    · rintro rfl
      simp
  by_cases h0 : P (Finsupp.single 0 M) = 0
  · rw [multiTotalDegFunctionalSq_def, h0, norm_zero, sq, mul_zero]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_eq : α = Finsupp.single 0 M := (huniq α).mp (Finset.mem_filter.mp hα).2
    rw [hα_eq, h0, norm_zero, sq, mul_zero]
  · have hmem : Finsupp.single (0 : Fin 1) M ∈ P.support := Finsupp.mem_support_iff.mpr h0
    have hfilt : P.support.filter (fun α ↦ α.sum (fun _ k ↦ k) = M) = {Finsupp.single 0 M} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_singleton, huniq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
    rw [multiTotalDegFunctionalSq_def, hfilt, Finset.sum_singleton]

/-- Exact `d = 1` bridge: any univariate coefficient map `P : (Fin 1 →₀ ℕ) →₀ V` whose
degree-`(Ξ.card - 1)` coefficient equals `Lagrange.moduleInterpolateCoeff Ξ id (fun μ ↦
Q.eval μ • u μ) (Ξ.card - 1)` over a nonempty sample finset `Ξ` satisfies
`multiTotalDegFunctionalSq (Ξ.card - 1) P = targetFunctional Ξ u Q ^ 2`. -/
theorem multiTotalDegFunctionalSq_eq_targetFunctional_sq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {Ξ : Finset ℂ} (hΞ : Ξ.Nonempty)
    (u : ℂ → V) (Q : ℂ[X]) {P : (Fin 1 →₀ ℕ) →₀ V}
    (hP : P (Finsupp.single 0 (Ξ.card - 1)) =
      Lagrange.moduleInterpolateCoeff Ξ id (fun μ ↦ Q.eval μ • u μ) (Ξ.card - 1)) :
    multiTotalDegFunctionalSq (Ξ.card - 1) P = targetFunctional Ξ u Q ^ 2 := by
  rw [multiTotalDegFunctionalSq_one, hP,
    Lagrange.moduleInterpolateCoeff_card_sub_one Function.injective_id.injOn hΞ,
    targetFunctional_eq_norm_moduleDividedDiff]

/-- Concrete `d = 1` specialization for the finitely supported coefficient map of
`Lagrange.moduleInterpolate Ξ id (fun μ ↦ Q.eval μ • u μ)` (valid for every `Ξ : Finset ℂ`,
including `Ξ = ∅`). -/
theorem multiTotalDegFunctionalSq_univariateInterpolant_eq_targetFunctional_sq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) :
    multiTotalDegFunctionalSq (Ξ.card - 1)
      (∑ k ∈ Finset.range Ξ.card,
        Finsupp.single (Finsupp.single (0 : Fin 1) k)
          (Lagrange.moduleInterpolateCoeff Ξ id (fun μ ↦ Q.eval μ • u μ) k)) =
      targetFunctional Ξ u Q ^ 2 := by
  rcases Ξ.eq_empty_or_nonempty with rfl | hΞ
  · simp
  · refine multiTotalDegFunctionalSq_eq_targetFunctional_sq hΞ u Q ?_
    have hsum_apply :
        (∑ k ∈ Finset.range Ξ.card,
          Finsupp.single (Finsupp.single (0 : Fin 1) k)
            (Lagrange.moduleInterpolateCoeff Ξ id (fun μ ↦ Q.eval μ • u μ) k))
          (Finsupp.single 0 (Ξ.card - 1)) =
        ∑ k ∈ Finset.range Ξ.card,
          Finsupp.single (Finsupp.single (0 : Fin 1) k)
            (Lagrange.moduleInterpolateCoeff Ξ id (fun μ ↦ Q.eval μ • u μ) k)
            (Finsupp.single 0 (Ξ.card - 1)) :=
      map_sum (Finsupp.applyAddHom (Finsupp.single (0 : Fin 1) (Ξ.card - 1))) _ _
    rw [hsum_apply, Finset.sum_eq_single (Ξ.card - 1)]
    · rw [Finsupp.single_eq_same]
    · intro k _ hkne
      refine Finsupp.single_eq_of_ne fun heq ↦ hkne ?_
      have h0 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq
      simpa using h0.symm
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.sub_lt hΞ.card_pos zero_lt_one))

end MultivariateFunctional

/-! ### 4. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for linear parameter dependence: with
`F₀ = 2 • id`, `F₁ = -id`, `f = e₀`, `u(μ) = (2 - μ)⁻¹ • e₀`, `Z = {0, 1}`, `Q = 1`, the residual
at `μ = -1` is strictly positive (`= 1`), satisfies the exact residual norm identity, matches the
offline calibration from `μ' = 3 ∉ Z`, and attains the operator-norm bound with equality. -/
theorem exists_linearParametricOp_residual_and_calibration_witness :
    ∃ (F₀ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (F₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (f : EuclideanSpace ℂ (Fin 2)) (Z : Finset ℂ)
      (u : ℂ → EuclideanSpace ℂ (Fin 2)) (Q : ℂ[X]) (μ' μ : ℂ),
      (∀ z ∈ Z, linearParametricOp F₀ F₁.toLinearMap f z (u z) = 0) ∧
      (Q = 0 ∨ Q.natDegree < Z.card) ∧
      μ' ∉ Z ∧ Q.eval μ' ≠ 0 ∧ Q.eval μ ≠ 0 ∧
      0 < ‖linearParametricOp F₀ F₁.toLinearMap f μ (rationalInterpolant Z u Q μ)‖ ∧
      ‖linearParametricOp F₀ F₁.toLinearMap f μ (rationalInterpolant Z u Q μ)‖ =
        (‖linearParametricOp F₀ F₁.toLinearMap f μ' (rationalInterpolant Z u Q μ')‖ *
          (‖Q.eval μ'‖ / ‖(Lagrange.nodal Z id).eval μ'‖)) *
          (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖) ∧
      ‖linearParametricOp F₀ F₁.toLinearMap f μ (rationalInterpolant Z u Q μ)‖ ≤
        ‖F₁‖ * targetFunctional Z u Q * (‖(Lagrange.nodal Z id).eval μ‖ / ‖Q.eval μ‖) := by
  let F₀ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • LinearMap.id
  let F₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    -ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let Z : Finset ℂ := {0, 1}
  let u : ℂ → EuclideanSpace ℂ (Fin 2) := fun z ↦ ((2 - z)⁻¹ : ℂ) • e₀
  let Q : ℂ[X] := 1
  have hu : ∀ z ∈ Z, linearParametricOp F₀ F₁.toLinearMap e₀ z (u z) = 0 := by
    intro z hz
    have hne : (2 : ℂ) - z ≠ 0 := by
      rcases Finset.mem_insert.mp hz with rfl | h1
      · norm_num
      · rw [Finset.mem_singleton.mp h1]; norm_num
    have hF1 : F₁.toLinearMap (u z) = -u z := rfl
    rw [linearParametricOp_apply, hF1]
    simp only [F₀, u, LinearMap.smul_apply, LinearMap.id_apply, smul_neg, smul_smul,
      ← sub_eq_add_neg, ← sub_smul]
    have hcoeff : (2 : ℂ) * (2 - z)⁻¹ - z * (2 - z)⁻¹ = 1 := by
      rw [← sub_mul, mul_inv_cancel₀ hne]
    rw [hcoeff, one_smul, sub_self]
  have hcard : Z.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hdeg : Q = 0 ∨ Q.natDegree < Z.card := Or.inr (by simp [Q, hcard])
  have h3 : (3 : ℂ) ∉ Z := by simp [Z]
  have hQ3 : Q.eval (3 : ℂ) ≠ 0 := by simp [Q]
  have hQm1 : Q.eval (-1 : ℂ) ≠ 0 := by simp [Q]
  have hnod_m1 : (Lagrange.nodal Z id).eval (-1 : ℂ) = 2 := by
    rw [Lagrange.eval_nodal, Finset.prod_insert (by simp), Finset.prod_singleton]
    norm_num
  have hnod_2 : (Lagrange.nodal Z id).eval (2 : ℂ) = 2 := by
    rw [Lagrange.eval_nodal, Finset.prod_insert (by simp), Finset.prod_singleton]
    norm_num
  have htv : targetVector Z u Q = ((2 : ℂ)⁻¹) • e₀ := by
    rw [targetVector_eq_moduleDividedDiff]
    have hfun : (fun z : ℂ ↦ Q.eval z • u z) =
        fun z ↦ (Q.eval (id z) / ((2 : ℂ) - id z)) • e₀ := by
      ext z; simp [Q, u, div_eq_mul_inv]
    have hp2 : ∀ z ∈ Z, (2 : ℂ) ≠ id z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h1
      · norm_num
      · rw [Finset.mem_singleton.mp h1]; norm_num
    rw [hfun, Lagrange.moduleDividedDiff_eval_div_sub_smul Function.injective_id.injOn hp2 hdeg e₀,
      hnod_2]
    simp [Q]
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  have hres_pos : 0 < ‖linearParametricOp F₀ F₁.toLinearMap e₀ (-1 : ℂ)
      (rationalInterpolant Z u Q (-1 : ℂ))‖ := by
    rw [norm_linearParametricOp_rationalInterpolant F₀ F₁.toLinearMap e₀ hu hdeg hQm1,
      htv, hnod_m1]
    have hF1v : F₁.toLinearMap (((2 : ℂ)⁻¹) • e₀) = -(((2 : ℂ)⁻¹) • e₀) := rfl
    rw [hF1v, norm_neg, norm_smul, norm_inv, Complex.norm_ofNat, he₀_norm, mul_one]
    simp [Q]
  exact ⟨F₀, F₁, e₀, Z, u, Q, 3, -1, hu, hdeg, h3, hQ3, hQm1, hres_pos,
    norm_linearParametricOp_rationalInterpolant_calibration F₀ F₁.toLinearMap e₀ hu hdeg h3
      hQ3 hQm1,
    norm_linearParametricOp_rationalInterpolant_le F₀ F₁ e₀ hu hdeg hQm1⟩

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for multi-parameter pMOR marginalization and
the `d = 1` specialization of `multiTotalDegFunctionalSq`, exhibiting a strictly positive
squared target functional `1 / 4` and exact marginalized residual norm `1`. -/
theorem exists_multiParamPencilOp_and_multiTotalDegFunctionalSq_witness :
    ∃ (A : ℂ → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (E : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (B : ℂ → EuclideanSpace ℂ (Fin 2)) (p : ℂ) (Z : Finset ℂ)
      (u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (Q : ℂ[X]) (μ : ℂ),
      (∀ z ∈ Z, multiParamPencilOp A (fun q ↦ (E q).toLinearMap) B z p (u z p) = 0) ∧
      (Q = 0 ∨ Q.natDegree < Z.card) ∧
      Q.eval μ ≠ 0 ∧
      ‖multiParamPencilOp A (fun q ↦ (E q).toLinearMap) B μ p
          (rationalInterpolant Z (fun z ↦ u z p) Q μ)‖ = 1 ∧
      0 < multiTotalDegFunctionalSq (Z.card - 1)
        (∑ k ∈ Finset.range Z.card,
          Finsupp.single (Finsupp.single (0 : Fin 1) k)
            (Lagrange.moduleInterpolateCoeff Z id (fun z ↦ Q.eval z • u z p) k)) := by
  let A : ℂ → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := fun p ↦ p • LinearMap.id
  let E : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun _ ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let B : ℂ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ e₀
  let Z : Finset ℂ := {0, 1}
  let u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun μ p ↦ ((p - μ)⁻¹ : ℂ) • e₀
  let Q : ℂ[X] := 1
  have hu : ∀ z ∈ Z, multiParamPencilOp A (fun q ↦ (E q).toLinearMap) B z (2 : ℂ) (u z 2) = 0 := by
    intro z hz
    have hne : (2 : ℂ) - z ≠ 0 := by
      rcases Finset.mem_insert.mp hz with rfl | h1
      · norm_num
      · rw [Finset.mem_singleton.mp h1]; norm_num
    have hEv : (E 2).toLinearMap (u z 2) = u z 2 := rfl
    rw [multiParamPencilOp_apply, hEv]
    simp only [A, B, u, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← sub_smul]
    have hcoeff : (2 : ℂ) * (2 - z)⁻¹ - z * (2 - z)⁻¹ = 1 := by
      rw [← sub_mul, mul_inv_cancel₀ hne]
    rw [hcoeff, one_smul, sub_self]
  have hcard : Z.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hdeg : Q = 0 ∨ Q.natDegree < Z.card := Or.inr (by simp [Q, hcard])
  have hQm1 : Q.eval (-1 : ℂ) ≠ 0 := by simp [Q]
  have hnod_m1 : (Lagrange.nodal Z id).eval (-1 : ℂ) = 2 := by
    rw [Lagrange.eval_nodal, Finset.prod_insert (by simp), Finset.prod_singleton]
    norm_num
  have hnod_2 : (Lagrange.nodal Z id).eval (2 : ℂ) = 2 := by
    rw [Lagrange.eval_nodal, Finset.prod_insert (by simp), Finset.prod_singleton]
    norm_num
  have htv : targetVector Z (fun z ↦ u z 2) Q = ((2 : ℂ)⁻¹) • e₀ := by
    rw [targetVector_eq_moduleDividedDiff]
    have hfun : (fun z : ℂ ↦ Q.eval z • u z 2) =
        fun z ↦ (Q.eval (id z) / ((2 : ℂ) - id z)) • e₀ := by
      ext z; simp [Q, u, div_eq_mul_inv]
    have hp2 : ∀ z ∈ Z, (2 : ℂ) ≠ id z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h1
      · norm_num
      · rw [Finset.mem_singleton.mp h1]; norm_num
    rw [hfun, Lagrange.moduleDividedDiff_eval_div_sub_smul Function.injective_id.injOn hp2 hdeg e₀,
      hnod_2]
    simp [Q]
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  have hres_eq : ‖multiParamPencilOp A (fun q ↦ (E q).toLinearMap) B (-1 : ℂ) (2 : ℂ)
      (rationalInterpolant Z (fun z ↦ u z 2) Q (-1 : ℂ))‖ = 1 := by
    rw [norm_multiParamPencilOp_rationalInterpolant A (fun q ↦ (E q).toLinearMap) B 2 hu hdeg hQm1,
      htv, hnod_m1]
    have hEv : (E 2).toLinearMap (((2 : ℂ)⁻¹) • e₀) = ((2 : ℂ)⁻¹) • e₀ := rfl
    rw [hEv, norm_smul, norm_inv, Complex.norm_ofNat, he₀_norm, mul_one]
    simp [Q]
  have hfunc_pos : 0 < multiTotalDegFunctionalSq (Z.card - 1)
      (∑ k ∈ Finset.range Z.card,
        Finsupp.single (Finsupp.single (0 : Fin 1) k)
          (Lagrange.moduleInterpolateCoeff Z id (fun z ↦ Q.eval z • u z 2) k)) := by
    rw [multiTotalDegFunctionalSq_univariateInterpolant_eq_targetFunctional_sq,
      targetFunctional_def, htv, norm_smul, norm_inv, Complex.norm_ofNat, he₀_norm, mul_one]
    norm_num
  exact ⟨A, E, B, 2, Z, u, Q, -1, hu, hdeg, hQm1, hres_eq, hfunc_pos⟩

end Witnesses

end Papers.arxiv_1905_12954
