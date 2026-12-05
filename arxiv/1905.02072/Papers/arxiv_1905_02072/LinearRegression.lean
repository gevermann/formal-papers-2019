module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth D. Harris, "Characterizing the
   invariances of learning algorithms using category theory", arXiv:1905.02072 (v1),
   https://arxiv.org/abs/1905.02072. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_1905_02072.Framework

/-!
# Invariances of Multivariate Linear Regression

This module formalizes Section 3 (`main.tex:144–175`, `113`, `199–202`) of Kenneth D. Harris's
categorical characterization of learning-algorithm invariances (`arXiv:1905.02072v1`).

## Main declarations

* `olsRightInverse`: coordinate-free Moore–Penrose right inverse `X →ₗ[ℝ] I` of a surjective
  predictor sample map `x : I →ₗ[ℝ] X` on a finite-dimensional Euclidean index space `I`.
* `olsPredictor`: coordinate-free ordinary least squares predictor `y ∘ₗ olsRightInverse x hx`.
* `olsSumSqError`: sum-squared error objective `E(g) = ∑ i, ‖y (b i) - g (x (b i))‖ ^ 2`
  (`eq:linregerr`, `main.tex:151`).
* `olsSumSqError_eq_add`, `olsPredictor_le_sumSqError`, and `olsPredictor_unique_minimizer`:
  Pythagorean error decomposition and unique global optimality when `x` is surjective
  (`main.tex:154–160`).
* `olsMatrixSol` and `olsPredictor_eq_olsMatrixSol`: exact equivalence between coordinate-free
  `olsPredictor` and the normal-equation matrix formula `(Xᵀ X)⁻¹ Xᵀ Y`
  (`eq:linregsol`, `main.tex:157`).
* `olsAlgorithm` and `olsAlgorithm_isInvariant`: proof that multivariate linear regression is an
  invariant learning algorithm (`IsInvariantAlgorithm`) for predictor category `FinVecIsoCat`,
  target category `FinVecCat`, and contravariant index category `FinEucEpi`
  (equivalently covariant `FinEucMono` via `olsAlgorithmCovariant_isInvariant`,
  `main.tex:162–172, 199`), together with set-indexed permutation invariance (`SetIsoCat`) and
  2-to-1 dataset duplication invariance (`main.tex:113, 168`).
* `olsRankDef_zero_error_iff`, `olsShear_fixes_predictor`, `olsShear_shifts_solution`,
  `no_finVecIso_invariant_ols_minimizer`, `no_finVec_invariant_extension_of_ols`, and
  `fullRank_not_preserved_by_finEucMono_predictor`: formalization of the rank-deficient shear
  family on `ℝ^2` (`main.tex:166`) proving that linear regression is neither invariant under
  non-invertible predictor maps nor closed under higher-dimensional orthogonal embeddings
  (`main.tex:201`).
-/

public section

namespace Papers.arxiv_1905_02072

open CategoryTheory
open scoped CategoryTheory.Prod Matrix RealInnerProductSpace

universe w

section CoordinateFreeOLS

variable {I : Type w} [NormedAddCommGroup I] [InnerProductSpace ℝ I] [FiniteDimensional ℝ I]
variable {X : Type w} [AddCommGroup X] [Module ℝ X]
variable {Y : Type w} [AddCommGroup Y] [Module ℝ Y]

/-- Restricting a surjective linear map `x : I →ₗ[ℝ] X` to `(LinearMap.ker x)ᗮ` yields a
linear bijection onto `X`. -/
theorem olsKerOrthogonal_bijective (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) :
    Function.Bijective (x.comp (LinearMap.ker x)ᗮ.subtype) := by
  constructor
  · intro w₁ w₂ hw
    have hker : (w₁ : I) - (w₂ : I) ∈ LinearMap.ker x := by
      rw [LinearMap.mem_ker, map_sub]
      have hw' : x w₁ = x w₂ := hw
      exact sub_eq_zero.mpr hw'
    have horth : (w₁ : I) - (w₂ : I) ∈ (LinearMap.ker x)ᗮ :=
      Submodule.sub_mem (LinearMap.ker x)ᗮ w₁.2 w₂.2
    have hinner : ⟪(w₁ : I) - (w₂ : I), (w₁ : I) - (w₂ : I)⟫ = 0 :=
      (Submodule.mem_orthogonal (LinearMap.ker x) ((w₁ : I) - (w₂ : I))).mp horth _ hker
    have hzero : (w₁ : I) - (w₂ : I) = 0 := inner_self_eq_zero.mp hinner
    exact Subtype.ext (sub_eq_zero.mp hzero)
  · intro u
    obtain ⟨v, rfl⟩ := hx u
    obtain ⟨k, hk, hvk⟩ :=
      Submodule.HasOrthogonalProjection.exists_orthogonal (K := LinearMap.ker x) v
    refine ⟨⟨v - k, hvk⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_sub]
    rw [LinearMap.mem_ker.mp hk, sub_zero]

/-- Coordinate-free Moore–Penrose right inverse `X →ₗ[ℝ] I` of a surjective predictor map
`x : I →ₗ[ℝ] X`, mapping into `(LinearMap.ker x)ᗮ`. -/
@[expose]
noncomputable def olsRightInverse (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) :
    X →ₗ[ℝ] I :=
  (LinearMap.ker x)ᗮ.subtype ∘ₗ
    (LinearEquiv.ofBijective (x.comp (LinearMap.ker x)ᗮ.subtype)
      (olsKerOrthogonal_bijective x hx)).symm.toLinearMap

@[simp]
theorem comp_olsRightInverse (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) :
    x ∘ₗ olsRightInverse x hx = LinearMap.id := by
  ext u
  let e := LinearEquiv.ofBijective (x.comp (LinearMap.ker x)ᗮ.subtype)
    (olsKerOrthogonal_bijective x hx)
  change (x.comp (LinearMap.ker x)ᗮ.subtype) (e.symm u) = u
  exact e.apply_symm_apply u

@[simp]
theorem apply_olsRightInverse (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) (u : X) :
    x (olsRightInverse x hx u) = u := by
  have h := LinearMap.congr_fun (comp_olsRightInverse x hx) u
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h

theorem olsRightInverse_mem_orthogonal (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) (u : X) :
    olsRightInverse x hx u ∈ (LinearMap.ker x)ᗮ := by
  dsimp [olsRightInverse]
  exact Subtype.prop _

theorem olsRightInverse_congr {x₁ x₂ : I →ₗ[ℝ] X} (h : x₁ = x₂)
    (hx₁ : Function.Surjective x₁) (hx₂ : Function.Surjective x₂) :
    olsRightInverse x₁ hx₁ = olsRightInverse x₂ hx₂ := by
  cases h
  rfl

/-- Uniqueness of the Moore–Penrose right inverse: any right inverse of `x` taking values in
`(LinearMap.ker x)ᗮ` equals `olsRightInverse x hx`. -/
theorem olsRightInverse_unique {x : I →ₗ[ℝ] X} (hx : Function.Surjective x) {s : X →ₗ[ℝ] I}
    (hxs : x ∘ₗ s = LinearMap.id) (horth : ∀ u : X, s u ∈ (LinearMap.ker x)ᗮ) :
    s = olsRightInverse x hx := by
  ext u
  have hker : s u - olsRightInverse x hx u ∈ LinearMap.ker x := by
    rw [LinearMap.mem_ker, map_sub, apply_olsRightInverse]
    have hu := LinearMap.congr_fun hxs u
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hu
    rw [hu, sub_self]
  have horth_diff : s u - olsRightInverse x hx u ∈ (LinearMap.ker x)ᗮ :=
    Submodule.sub_mem (LinearMap.ker x)ᗮ (horth u) (olsRightInverse_mem_orthogonal x hx u)
  have hinner : ⟪s u - olsRightInverse x hx u, s u - olsRightInverse x hx u⟫ = 0 :=
    (Submodule.mem_orthogonal (LinearMap.ker x) (s u - olsRightInverse x hx u)).mp
      horth_diff _ hker
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- Coordinate-free ordinary least squares predictor `f = y ∘ₗ olsRightInverse x hx : X →ₗ[ℝ] Y`
(`eq:linregsol`, `main.tex:157, 170`). -/
@[expose]
noncomputable def olsPredictor (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y)
    (hx : Function.Surjective x) : X →ₗ[ℝ] Y :=
  y ∘ₗ olsRightInverse x hx

theorem olsPredictor_def (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y)
    (hx : Function.Surjective x) :
    olsPredictor x y hx = y ∘ₗ olsRightInverse x hx :=
  rfl

@[simp]
theorem olsPredictor_apply (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y)
    (hx : Function.Surjective x) (u : X) :
    olsPredictor x y hx u = y (olsRightInverse x hx u) :=
  rfl

/-- Orthogonal projection `P = olsRightInverse x hx ∘ₗ x : I →ₗ[ℝ] I` onto `(LinearMap.ker x)ᗮ`. -/
@[expose]
noncomputable def olsSampleProj (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) : I →ₗ[ℝ] I :=
  olsRightInverse x hx ∘ₗ x

theorem sub_olsSampleProj_mem_ker (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) (v : I) :
    v - olsSampleProj x hx v ∈ LinearMap.ker x := by
  rw [LinearMap.mem_ker, map_sub, olsSampleProj, LinearMap.comp_apply, apply_olsRightInverse,
    sub_self]

theorem olsSampleProj_idem (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) :
    olsSampleProj x hx ∘ₗ olsSampleProj x hx = olsSampleProj x hx := by
  ext v
  simp [olsSampleProj]

theorem olsSampleProj_symm (x : I →ₗ[ℝ] X) (hx : Function.Surjective x) (v₁ v₂ : I) :
    ⟪olsSampleProj x hx v₁, v₂⟫ = ⟪v₁, olsSampleProj x hx v₂⟫ := by
  let P := olsSampleProj x hx
  have ho₁ : ⟪v₁ - P v₁, P v₂⟫ = 0 :=
    (Submodule.mem_orthogonal (LinearMap.ker x) (P v₂)).mp
      (olsRightInverse_mem_orthogonal x hx (x v₂)) _ (sub_olsSampleProj_mem_ker x hx v₁)
  have ho₂ : ⟪P v₁, v₂ - P v₂⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (LinearMap.ker x) (P v₁)).mp
      (olsRightInverse_mem_orthogonal x hx (x v₁)) _ (sub_olsSampleProj_mem_ker x hx v₂)
  have hv₂ : v₂ = P v₂ + (v₂ - P v₂) := (add_sub_cancel _ _).symm
  have hv₁ : v₁ = P v₁ + (v₁ - P v₁) := (add_sub_cancel _ _).symm
  calc
    ⟪P v₁, v₂⟫ = ⟪P v₁, P v₂ + (v₂ - P v₂)⟫ := by rw [← hv₂]
    _ = ⟪P v₁, P v₂⟫ + ⟪P v₁, v₂ - P v₂⟫ := inner_add_right _ _ _
    _ = ⟪P v₁, P v₂⟫ := by rw [ho₂, add_zero]
    _ = ⟪P v₁, P v₂⟫ + ⟪v₁ - P v₁, P v₂⟫ := by rw [ho₁, add_zero]
    _ = ⟪P v₁ + (v₁ - P v₁), P v₂⟫ := (inner_add_left _ _ _).symm
    _ = ⟪v₁, P v₂⟫ := by rw [← hv₁]

end CoordinateFreeOLS

section LeastSquaresOptimality

variable {ι : Type*} [Fintype ι]
variable {I : Type w} [NormedAddCommGroup I] [InnerProductSpace ℝ I] [FiniteDimensional ℝ I]
variable {X : Type w} [AddCommGroup X] [Module ℝ X]
variable {Y : Type w} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Sum-squared error objective `E(g) = ∑ i, ‖y_i - g(x_i)‖ ^ 2` indexed by an orthonormal basis
`b` of the sample space `I` (`eq:linregerr`, `main.tex:151`). -/
@[expose]
noncomputable def olsSumSqError (b : OrthonormalBasis ι ℝ I) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y)
    (g : X →ₗ[ℝ] Y) : ℝ :=
  ∑ i : ι, ‖y (b i) - g (x (b i))‖ ^ 2

omit [FiniteDimensional ℝ I] in
theorem olsSumSqError_def (b : OrthonormalBasis ι ℝ I) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y)
    (g : X →ₗ[ℝ] Y) :
    olsSumSqError b x y g = ∑ i : ι, ‖y (b i) - g (x (b i))‖ ^ 2 :=
  rfl

/-- Normal-equation orthogonality: the OLS residual `y - f ∘ x` is orthogonal in sample-summed
inner product to `h ∘ x` for every linear map `h : X →ₗ[ℝ] Y`. -/
theorem olsResidual_inner_sum_eq_zero (b : OrthonormalBasis ι ℝ I) (x : I →ₗ[ℝ] X)
    (y : I →ₗ[ℝ] Y) (hx : Function.Surjective x) (h : X →ₗ[ℝ] Y) :
    ∑ i : ι, ⟪y (b i) - olsPredictor x y hx (x (b i)), h (x (b i))⟫ = 0 := by
  let P := olsSampleProj x hx
  let r : I →ₗ[ℝ] Y := y - olsPredictor x y hx ∘ₗ x
  have hrP : ∀ v : I, r (P v) = 0 := by
    intro v
    dsimp [r, P, olsSampleProj, olsPredictor]
    rw [apply_olsRightInverse, sub_self]
  have hxP : ∀ v : I, h (x v) = h (x (P v)) := by
    intro v
    dsimp [P, olsSampleProj]
    rw [apply_olsRightInverse]
  have step1 : ∀ i : ι,
      ⟪r (b i), h (x (b i))⟫ =
        ∑ j : ι, ⟪b j, P (b i)⟫ * ⟪r (b i), h (x (b j))⟫ := by
    intro i
    rw [hxP (b i)]
    conv_lhs => rw [← b.sum_repr' (P (b i))]
    rw [map_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_right]
  have hsum :
      ∑ i : ι, ⟪y (b i) - olsPredictor x y hx (x (b i)), h (x (b i))⟫ =
        ∑ i : ι, ∑ j : ι, ⟪b j, P (b i)⟫ * ⟪r (b i), h (x (b j))⟫ :=
    Finset.sum_congr rfl fun i _ ↦ step1 i
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have step2 :
      ∑ i : ι, ⟪b j, P (b i)⟫ * ⟪r (b i), h (x (b j))⟫ =
        ⟪r (∑ i : ι, ⟪b i, P (b j)⟫ • b i), h (x (b j))⟫ := by
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left]
    have hsym : ⟪b j, P (b i)⟫ = ⟪b i, P (b j)⟫ := by
      rw [real_inner_comm, olsSampleProj_symm x hx (b i) (b j), real_inner_comm]
    rw [hsym]
  rw [step2, b.sum_repr' (P (b j)), hrP (b j), inner_zero_left]

/-- Pythagorean decomposition of the sum-squared error around `olsPredictor`
(`main.tex:148–160`). -/
theorem olsSumSqError_eq_add (b : OrthonormalBasis ι ℝ I) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y)
    (hx : Function.Surjective x) (g : X →ₗ[ℝ] Y) :
    olsSumSqError b x y g =
      olsSumSqError b x y (olsPredictor x y hx) +
        ∑ i : ι, ‖(olsPredictor x y hx - g) (x (b i))‖ ^ 2 := by
  let f := olsPredictor x y hx
  have hpoint : ∀ i : ι,
      ‖y (b i) - g (x (b i))‖ ^ 2 =
        (‖y (b i) - f (x (b i))‖ ^ 2 + ‖(f - g) (x (b i))‖ ^ 2) +
          2 * ⟪y (b i) - f (x (b i)), (f - g) (x (b i))⟫ := by
    intro i
    have hsplit : y (b i) - g (x (b i)) = (y (b i) - f (x (b i))) + (f - g) (x (b i)) := by
      simp only [LinearMap.sub_apply]
      abel
    rw [hsplit, norm_add_sq_real]
    ring
  unfold olsSumSqError
  calc
    ∑ i : ι, ‖y (b i) - g (x (b i))‖ ^ 2
      = ∑ i : ι, ((‖y (b i) - f (x (b i))‖ ^ 2 + ‖(f - g) (x (b i))‖ ^ 2) +
          2 * ⟪y (b i) - f (x (b i)), (f - g) (x (b i))⟫) :=
          Finset.sum_congr rfl fun i _ ↦ hpoint i
    _ = (∑ i : ι, ‖y (b i) - f (x (b i))‖ ^ 2 + ∑ i : ι, ‖(f - g) (x (b i))‖ ^ 2) +
          2 * ∑ i : ι, ⟪y (b i) - f (x (b i)), (f - g) (x (b i))⟫ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i : ι, ‖y (b i) - f (x (b i))‖ ^ 2 + ∑ i : ι, ‖(f - g) (x (b i))‖ ^ 2 := by
          rw [olsResidual_inner_sum_eq_zero b x y hx (f - g), mul_zero, add_zero]

/-- `olsPredictor` globally minimizes the sum-squared error `olsSumSqError` over all linear maps
`X →ₗ[ℝ] Y` (`main.tex:148–158`). -/
theorem olsPredictor_le_sumSqError (b : OrthonormalBasis ι ℝ I) (x : I →ₗ[ℝ] X)
    (y : I →ₗ[ℝ] Y) (hx : Function.Surjective x) (g : X →ₗ[ℝ] Y) :
    olsSumSqError b x y (olsPredictor x y hx) ≤ olsSumSqError b x y g := by
  rw [olsSumSqError_eq_add b x y hx g]
  have hnn : 0 ≤ ∑ i : ι, ‖(olsPredictor x y hx - g) (x (b i))‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

/-- When `x` is surjective (full rank), `olsPredictor x y hx` is the unique linear map minimizing
`olsSumSqError` (`main.tex:154–160`). -/
theorem olsPredictor_unique_minimizer (b : OrthonormalBasis ι ℝ I) (x : I →ₗ[ℝ] X)
    (y : I →ₗ[ℝ] Y) (hx : Function.Surjective x) (g : X →ₗ[ℝ] Y) :
    olsSumSqError b x y g ≤ olsSumSqError b x y (olsPredictor x y hx) ↔
      g = olsPredictor x y hx := by
  constructor
  · intro hle
    rw [olsSumSqError_eq_add b x y hx g] at hle
    have hnn : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ ‖(olsPredictor x y hx - g) (x (b i))‖ ^ 2 :=
      fun i _ ↦ sq_nonneg _
    have hsum0 : ∑ i : ι, ‖(olsPredictor x y hx - g) (x (b i))‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hnn)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
    have hbasis : ∀ i : ι, (olsPredictor x y hx - g) (x (b i)) = 0 := by
      intro i
      have hi := sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i))
      exact norm_eq_zero.mp hi
    have hsample : ∀ v : I, (olsPredictor x y hx - g) (x v) = 0 := by
      intro v
      rw [← b.sum_repr' v, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, map_smul, hbasis i, smul_zero]
    ext u
    obtain ⟨v, rfl⟩ := hx u
    have hv := hsample v
    rw [LinearMap.sub_apply] at hv
    exact (sub_eq_zero.mp hv).symm
  · rintro rfl
    exact le_rfl

end LeastSquaresOptimality

section MatrixClosedForm

/-- Linear map `ℝ^m →ₗ[ℝ] ℝ^n` given by right-multiplying row vectors by an `m × n` matrix `M`
(`v ↦ M.vecMul v`), matching the row-vector matrix convention of `main.tex:154–170`. -/
@[expose]
def rowMatrixLinearMap {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (M.vecMul v.ofLp)
  map_add' v₁ v₂ := by
    ext j
    simp [Matrix.add_vecMul]
  map_smul' c v := by
    ext j
    simp [Matrix.smul_vecMul]

@[simp]
theorem rowMatrixLinearMap_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (rowMatrixLinearMap M v).ofLp = M.vecMul v.ofLp :=
  rfl

@[simp]
theorem rowMatrixLinearMap_comp {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    rowMatrixLinearMap B ∘ₗ rowMatrixLinearMap A = rowMatrixLinearMap (A * B) := by
  ext v j
  simp [rowMatrixLinearMap, Matrix.vecMul_vecMul]

@[simp]
theorem rowMatrixLinearMap_one (n : ℕ) :
    rowMatrixLinearMap (1 : Matrix (Fin n) (Fin n) ℝ) = LinearMap.id := by
  ext v j
  simp [rowMatrixLinearMap]

/-- Closed-form matrix solution `(Xᵀ X)⁻¹ Xᵀ Y` of ordinary least squares
(`eq:linregsol`, `main.tex:157`). -/
@[expose]
noncomputable def olsMatrixSol {N p q : ℕ} (Xmat : Matrix (Fin N) (Fin p) ℝ)
    (Ymat : Matrix (Fin N) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  (Xmatᵀ * Xmat)⁻¹ * Xmatᵀ * Ymat

/-- When `Xmatᵀ * Xmat` has invertible determinant (full rank `p`), `rowMatrixLinearMap Xmat`
is surjective (`main.tex:154`). -/
theorem rowMatrixLinearMap_surjective_of_isUnit_det {N p : ℕ}
    (Xmat : Matrix (Fin N) (Fin p) ℝ) (hdet : IsUnit (Xmatᵀ * Xmat).det) :
    Function.Surjective (rowMatrixLinearMap Xmat) := by
  intro u
  refine ⟨rowMatrixLinearMap ((Xmatᵀ * Xmat)⁻¹ * Xmatᵀ) u, ?_⟩
  have hcomp :
      rowMatrixLinearMap Xmat (rowMatrixLinearMap ((Xmatᵀ * Xmat)⁻¹ * Xmatᵀ) u) =
        (rowMatrixLinearMap Xmat ∘ₗ rowMatrixLinearMap ((Xmatᵀ * Xmat)⁻¹ * Xmatᵀ)) u :=
    rfl
  rw [hcomp, rowMatrixLinearMap_comp, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (Xmatᵀ * Xmat) hdet, rowMatrixLinearMap_one, LinearMap.id_apply]

/-- Equivalence between the coordinate-free `olsPredictor` and the closed-form matrix formula
`(Xmatᵀ * Xmat)⁻¹ * Xmatᵀ * Ymat` (`eq:linregsol`, `main.tex:157`). -/
theorem olsPredictor_eq_olsMatrixSol {N p q : ℕ} (Xmat : Matrix (Fin N) (Fin p) ℝ)
    (Ymat : Matrix (Fin N) (Fin q) ℝ) (hdet : IsUnit (Xmatᵀ * Xmat).det) :
    olsPredictor (rowMatrixLinearMap Xmat) (rowMatrixLinearMap Ymat)
        (rowMatrixLinearMap_surjective_of_isUnit_det Xmat hdet) =
      rowMatrixLinearMap (olsMatrixSol Xmat Ymat) := by
  let hx := rowMatrixLinearMap_surjective_of_isUnit_det Xmat hdet
  let s := rowMatrixLinearMap ((Xmatᵀ * Xmat)⁻¹ * Xmatᵀ)
  have hxs : rowMatrixLinearMap Xmat ∘ₗ s = LinearMap.id := by
    dsimp [s]
    rw [rowMatrixLinearMap_comp, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (Xmatᵀ * Xmat) hdet, rowMatrixLinearMap_one]
  have horth : ∀ u : EuclideanSpace ℝ (Fin p),
      s u ∈ (LinearMap.ker (rowMatrixLinearMap Xmat))ᗮ := by
    intro u
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv0 : Xmat.vecMul v.ofLp = 0 := by
      have h0 := congrArg WithLp.ofLp hv
      simpa [rowMatrixLinearMap] using h0
    rw [PiLp.inner_apply]
    have hdot :
        (∑ i : Fin N, ⟪v i, (s u) i⟫) =
          dotProduct v.ofLp (((Xmatᵀ * Xmat)⁻¹ * Xmatᵀ).vecMul u.ofLp) := by
      simp [s, rowMatrixLinearMap, dotProduct, mul_comm]
    rw [hdot, ← Matrix.vecMul_vecMul, dotProduct_comm, Matrix.vecMul_transpose,
      dotProduct_comm, Matrix.dotProduct_mulVec, hv0, zero_dotProduct]
  have hs : olsRightInverse (rowMatrixLinearMap Xmat) hx = s :=
    (olsRightInverse_unique hx hxs horth).symm
  change rowMatrixLinearMap Ymat ∘ₗ olsRightInverse (rowMatrixLinearMap Xmat) hx =
    rowMatrixLinearMap (olsMatrixSol Xmat Ymat)
  rw [hs]
  dsimp [s, olsMatrixSol]
  rw [rowMatrixLinearMap_comp]

end MatrixClosedForm

section CategoricalInvariance

/-- Multivariate linear regression (ordinary least squares) as a categorical learning algorithm
on `fullRankDatasetFunctor` (`main.tex:154–172`). -/
@[expose]
noncomputable def olsAlgorithm :
    LearningAlgorithm fullRankDatasetFunctor.{w}
      (outputLinFunctor finVecIsoToFinVec (Functor.id FinVecCat.{w}) FinEucEpi.{w}) :=
  fun _ _ _ d ↦ olsPredictor d.1.1 d.1.2 d.2

@[simp]
theorem olsAlgorithm_apply (X : FinVecIsoCat.{w}) (Y : FinVecCat.{w}) (I : FinEucEpi.{w})
    (d : fullRankDatasetFunctor.obj (X, Y, Opposite.op I)) :
    olsAlgorithm X Y I d = olsPredictor d.1.1 d.1.2 d.2 :=
  rfl

/-- Behavior of `olsRightInverse` under postcomposition with a linear equivalence `e : X' ≃ₗ[ℝ] X`
(`main.tex:164`). -/
theorem olsRightInverse_comp_linearEquiv
    {I : Type w} [NormedAddCommGroup I] [InnerProductSpace ℝ I] [FiniteDimensional ℝ I]
    {X' X : Type w} [AddCommGroup X'] [Module ℝ X'] [AddCommGroup X] [Module ℝ X]
    (e : X' ≃ₗ[ℝ] X) (x' : I →ₗ[ℝ] X') (hx' : Function.Surjective x')
    (hx : Function.Surjective (e.toLinearMap ∘ₗ x')) :
    olsRightInverse (e.toLinearMap ∘ₗ x') hx =
      olsRightInverse x' hx' ∘ₗ e.symm.toLinearMap := by
  symm
  refine olsRightInverse_unique hx ?_ ?_
  · ext u
    simp only [LinearMap.comp_apply, LinearMap.id_apply, apply_olsRightInverse,
      LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
  · intro u
    have hker : LinearMap.ker (e.toLinearMap ∘ₗ x') = LinearMap.ker x' := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        map_eq_zero_iff e e.injective]
    rw [hker]
    exact olsRightInverse_mem_orthogonal x' hx' (e.symm u)

/-- Behavior of `olsRightInverse` under precomposition with a coisometry `a : I' ⟶ I` in
`FinEucEpi` (`main.tex:168–170`). -/
theorem olsRightInverse_comp_finEucEpi
    {I' I : FinEucEpi.{w}} {X : Type w} [AddCommGroup X] [Module ℝ X]
    (a : I' ⟶ I) (x : I.of →ₗ[ℝ] X) (hx : Function.Surjective x)
    (hxa : Function.Surjective (x ∘ₗ a.toLinearMap)) :
    olsRightInverse (x ∘ₗ a.toLinearMap) hxa =
      a.toLinearMap.adjoint ∘ₗ olsRightInverse x hx := by
  symm
  refine olsRightInverse_unique hxa ?_ ?_
  · calc
      (x ∘ₗ a.toLinearMap) ∘ₗ (a.toLinearMap.adjoint ∘ₗ olsRightInverse x hx)
        = x ∘ₗ (a.toLinearMap ∘ₗ a.toLinearMap.adjoint) ∘ₗ olsRightInverse x hx := by
          ext u
          simp
      _ = x ∘ₗ olsRightInverse x hx := by
          rw [FinEucEpi.self_comp_adjoint a, LinearMap.id_comp]
      _ = LinearMap.id := comp_olsRightInverse x hx
  · intro u
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hw
    have haw : a.toLinearMap w ∈ LinearMap.ker x := LinearMap.mem_ker.mpr hw
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal (LinearMap.ker x) (olsRightInverse x hx u)).mp
      (olsRightInverse_mem_orthogonal x hx u) (a.toLinearMap w) haw

/-- Main invariance theorem for linear regression (`main.tex:162–172, 199`):
multivariate ordinary least squares is natural in target category `FinVecCat`, dinatural in
predictor category `FinVecIsoCat`, and natural in contravariant index category `FinEucEpi`. -/
theorem olsAlgorithm_isInvariant : IsInvariantAlgorithm olsAlgorithm.{w} where
  natural_target {X Y Y' I} η d := by
    let dm := fullRankDatasetFunctor.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) d
    have hdm1 : dm.1.1 = d.1.1 := by
      ext v
      rfl
    have hdm2 : dm.1.2 = η.hom.hom ∘ₗ d.1.2 := by
      ext v
      rfl
    have hri : olsRightInverse dm.1.1 dm.2 = olsRightInverse d.1.1 d.2 :=
      olsRightInverse_congr hdm1 dm.2 d.2
    change dm.1.2 ∘ₗ olsRightInverse dm.1.1 dm.2 =
      η.hom.hom ∘ₗ (d.1.2 ∘ₗ olsRightInverse d.1.1 d.2) ∘ₗ (finVecIsoToFinVec.map (𝟙 X)).hom.hom
    rw [hdm2, hri]
    ext u
    rfl
  dinatural_predictor {X' X Y I} ξ d' := by
    let dm := fullRankDatasetFunctor.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d'
    let e : X'.of ≃ₗ[ℝ] X.of := FGModuleCat.isoToLinearEquiv ξ.iso
    have hdm1 : dm.1.1 = e.toLinearMap ∘ₗ d'.1.1 := by
      ext v
      rfl
    have hdm2 : dm.1.2 = d'.1.2 := by
      ext v
      rfl
    have hx : Function.Surjective (e.toLinearMap ∘ₗ d'.1.1) := by
      rw [← hdm1]
      exact dm.2
    have hri : olsRightInverse dm.1.1 dm.2 = olsRightInverse d'.1.1 d'.2 ∘ₗ e.symm.toLinearMap :=
      (olsRightInverse_congr hdm1 dm.2 hx).trans
        (olsRightInverse_comp_linearEquiv e d'.1.1 d'.2 hx)
    change (𝟙 Y : Y ⟶ Y).hom.hom ∘ₗ (dm.1.2 ∘ₗ olsRightInverse dm.1.1 dm.2) ∘ₗ
      ξ.iso.hom.hom.hom = d'.1.2 ∘ₗ olsRightInverse d'.1.1 d'.2
    rw [hdm2, hri, FGModuleCat.hom_hom_id, LinearMap.id_comp]
    ext u'
    change d'.1.2 (olsRightInverse d'.1.1 d'.2 (e.symm (e u'))) =
      d'.1.2 (olsRightInverse d'.1.1 d'.2 u')
    rw [e.symm_apply_apply]
  natural_index {X Y I' I} σ d := by
    let dm := fullRankDatasetFunctor.map (𝟙 X ×ₘ (𝟙 Y ×ₘ σ.op)) d
    have hdm1 : dm.1.1 = d.1.1 ∘ₗ σ.toLinearMap := by
      ext v
      rfl
    have hdm2 : dm.1.2 = d.1.2 ∘ₗ σ.toLinearMap := by
      ext v
      rfl
    have hxa : Function.Surjective (d.1.1 ∘ₗ σ.toLinearMap) := by
      rw [← hdm1]
      exact dm.2
    have hri : olsRightInverse dm.1.1 dm.2 =
        σ.toLinearMap.adjoint ∘ₗ olsRightInverse d.1.1 d.2 :=
      (olsRightInverse_congr hdm1 dm.2 hxa).trans
        (olsRightInverse_comp_finEucEpi σ d.1.1 d.2 hxa)
    change dm.1.2 ∘ₗ olsRightInverse dm.1.1 dm.2 =
      (𝟙 Y : Y ⟶ Y).hom.hom ∘ₗ (d.1.2 ∘ₗ olsRightInverse d.1.1 d.2) ∘ₗ
        (finVecIsoToFinVec.map (𝟙 X)).hom.hom
    rw [hdm2, hri]
    ext u
    have hid := LinearMap.congr_fun (FinEucEpi.self_comp_adjoint σ) (olsRightInverse d.1.1 d.2 u)
    exact congrArg d.1.2 hid

/-- Covariant-index formulation of linear regression invariance on
`FinVecIsoCat × FinVecCat × FinEucMono` acting by `(x, y) ↦ (x ∘ a†, y ∘ a†)`
(`main.tex:168, 172`). -/
theorem olsAlgorithmCovariant_isInvariant :
    IsInvariantAlgorithmCovariant finVecIsoToFinVec (Functor.id FinVecCat.{w})
      fullRankDatasetCovariantFunctor.{w}
      (fun X Y I d ↦ olsAlgorithm X Y (finEucMonoOpToFinEucEpi.obj (Opposite.op I)) d) :=
  olsAlgorithm_isInvariant.toCovariantFinEucMono

/-- Set-valued output invariance of linear regression (`main.tex:81, 172`). -/
theorem olsAlgorithmSet_isInvariant :
    IsInvariantAlgorithm (D := fullRankDatasetFunctor.{w})
      (P := outputFunFunctor
        (finVecIsoToFinVec ⋙ CategoryTheory.forget (FGModuleCat.{w} ℝ))
        (Functor.id FinVecCat.{w} ⋙ CategoryTheory.forget (FGModuleCat.{w} ℝ))
        FinEucEpi.{w})
      (fun X Y I d x ↦ (show X.of →ₗ[ℝ] Y from olsAlgorithm X Y I d) x) :=
  olsAlgorithm_isInvariant.toOutputFun

/-- Inclusion functor `FinEucIso ⥤ FinEucEpi`: every orthogonal isomorphism is a coisometry. -/
@[expose]
def finEucIsoToFinEucEpi : FinEucIso.{w} ⥤ FinEucEpi.{w} where
  obj X := ⟨X.of⟩
  map {X Y} f :=
    { toLinearMap := f.toLinearMap
      norm_adjoint := fun y ↦ by
        have hadj : f.toLinearMap.adjoint y = LinearIsometryEquiv.symm f y := by
          refine ext_inner_left ℝ fun x ↦ ?_
          rw [LinearMap.adjoint_inner_right]
          have h1 := (LinearIsometryEquiv.symm f).inner_map_map (f.toLinearMap x) y
          have h2 : LinearIsometryEquiv.symm f (f.toLinearMap x) = x :=
            LinearIsometryEquiv.symm_apply_apply f x
          rw [h2] at h1
          exact h1.symm
        rw [hadj]
        exact (LinearIsometryEquiv.symm f).norm_map y }
  map_id _ := by
    apply FinEucEpi.hom_ext
    rfl
  map_comp _ _ := by
    apply FinEucEpi.hom_ext
    rfl

attribute [local instance] FintypeCat.fintype in
/-- Functor `SetIsoCat ⥤ FinEucIso` sending a finite index set `I` to `EuclideanSpace ℝ I` and a
bijection `σ : I' ≅ I` to the coordinate permutation linear isometry (`main.tex:75, 168`). -/
@[expose]
noncomputable def setIsoToFinEucIso : SetIsoCat.{0} ⥤ FinEucIso.{0} where
  obj I := ⟨FinEuc.of (EuclideanSpace ℝ I.of)⟩
  map σ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((CategoryTheory.forget FintypeCat.{0}).mapIso σ.iso).toEquiv
  map_id I := by
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro k
    change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((CategoryTheory.forget FintypeCat.{0}).mapIso (Iso.refl I.of)).toEquiv v) k = v k
    simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  map_comp {I₁ I₂ I₃} σ₁ σ₂ := by
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro k
    change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((CategoryTheory.forget FintypeCat.{0}).mapIso (σ₁ ≫ σ₂).iso).toEquiv v) k =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        ((CategoryTheory.forget FintypeCat.{0}).mapIso σ₂.iso).toEquiv
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          ((CategoryTheory.forget FintypeCat.{0}).mapIso σ₁.iso).toEquiv v)) k
    simp [LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Finite-set permutation functor `SetIsoCat ⥤ FinEucEpi` sending a finite index set `I` to
`EuclideanSpace ℝ I` and a bijection `σ : I' ≅ I` to coordinate reindexing (`main.tex:75, 168`). -/
@[expose]
noncomputable def setIsoToFinEucEpi : SetIsoCat.{0} ⥤ FinEucEpi.{0} :=
  setIsoToFinEucIso ⋙ finEucIsoToFinEucEpi

/-- Invariance of discrete sum-of-squares error under arbitrary bijections `σ : I' ≃ I`
and 2-to-1 sample duplication `Fin 2 × I → I` (`main.tex:113, 168`). -/
theorem olsFiniteSum_perm_and_double_invariance {I I' : Type*} [Fintype I] [Fintype I']
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (e : I' ≃ I) (x : I → X) (y : I → Y) (g : X →ₗ[ℝ] Y) :
    (∑ i' : I', ‖y (e i') - g (x (e i'))‖ ^ 2 = ∑ i : I, ‖y i - g (x i)‖ ^ 2) ∧
      (∑ p : Fin 2 × I, ‖y p.2 - g (x p.2)‖ ^ 2 =
        2 * ∑ i : I, ‖y i - g (x i)‖ ^ 2) := by
  constructor
  · exact Equiv.sum_comp e (fun i ↦ ‖y i - g (x i)‖ ^ 2)
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two, two_mul]

end CategoricalInvariance

section RankDeficientCounterexample

/-- Linear map `f_a : ℝ^2 →ₗ[ℝ] ℝ^1` with row matrix `[1, a]` (`u ↦ ![u 0 + a * u 1]`)
from the rank-deficient example in `main.tex:166`. -/
@[expose]
def olsRankDefCandidate (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 ![u 0 + a * u 1]
  map_add' u₁ u₂ := by
    ext j
    fin_cases j
    simp
    ring
  map_smul' c u := by
    ext j
    fin_cases j
    simp
    ring

/-- Single-example predictor map `x : ℝ^1 →ₗ[ℝ] ℝ^2` sending `t ↦ ![t 0, 0]`, corresponding to
predictor example `x₁ = [1, 0]ᵀ` (`main.tex:166`). -/
@[expose]
def olsRankDefX : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun t := WithLp.toLp 2 ![t 0, 0]
  map_add' t₁ t₂ := by
    ext j
    fin_cases j
    · simp
    · simp
  map_smul' c t := by
    ext j
    fin_cases j
    · simp
    · simp

@[simp]
theorem olsRankDefX_ofLp (t : EuclideanSpace ℝ (Fin 1)) :
    (olsRankDefX t).ofLp = ![t.ofLp 0, 0] :=
  rfl

/-- Single-example target map `y : ℝ^1 →ₗ[ℝ] ℝ^1` (`y₁ = [1]`, `main.tex:166`). -/
@[expose]
def olsRankDefY : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.id

/-- Shear automorphism `ξ_k : ℝ^2 ≃ₗ[ℝ] ℝ^2` given by `(u₀, u₁) ↦ (u₀ + k * u₁, u₁)`,
representing the matrix `[[1, k], [0, 1]]` (`main.tex:166`). -/
@[expose]
def olsShear (k : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![u 0 + k * u 1, u 1]
  map_add' u₁ u₂ := by
    ext j
    fin_cases j
    · simp
      ring
    · simp
  map_smul' c u := by
    ext j
    fin_cases j
    · simp
      ring
    · simp
  invFun u := WithLp.toLp 2 ![u 0 - k * u 1, u 1]
  left_inv u := by
    ext j
    fin_cases j
    · simp
    · simp
  right_inv u := by
    ext j
    fin_cases j
    · simp
    · simp

/-- Exact characterization of all zero-error linear maps on the rank-deficient dataset
`x₁ = [1, 0]ᵀ, y₁ = [1]`: a linear map `f : ℝ^2 →ₗ[ℝ] ℝ^1` achieves the minimum error `E = 0`
if and only if `f = olsRankDefCandidate a` for some `a : ℝ` (`main.tex:166`). -/
theorem olsRankDef_zero_error_iff
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    olsSumSqError (EuclideanSpace.basisFun (Fin 1) ℝ) olsRankDefX olsRankDefY f = 0 ↔
      ∃ a : ℝ, f = olsRankDefCandidate a := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  constructor
  · intro h0
    unfold olsSumSqError at h0
    rw [Fin.sum_univ_one] at h0
    have hnorm := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hfe0 : f (olsRankDefX (b 0)) = olsRankDefY (b 0) :=
      (sub_eq_zero.mp hnorm).symm
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hb0 : olsRankDefX (b 0) = e₀ := by
      ext j
      fin_cases j
      · simp [b, olsRankDefX, e₀, EuclideanSpace.basisFun_apply]
      · simp [b, olsRankDefX, e₀, EuclideanSpace.basisFun_apply]
    have hy0 : (olsRankDefY (b 0)) 0 = 1 := by
      simp [b, olsRankDefY, EuclideanSpace.basisFun_apply]
    have hfe0_val : (f e₀) 0 = 1 := by
      rw [← hb0, hfe0, hy0]
    refine ⟨(f e₁) 0, ?_⟩
    ext u j
    fin_cases j
    have hu : u = u 0 • e₀ + u 1 • e₁ := by
      ext k
      fin_cases k
      · simp [e₀, e₁]
      · simp [e₀, e₁]
    have hfu : f u = u 0 • f e₀ + u 1 • f e₁ := by
      conv_lhs => rw [hu]
      rw [map_add, map_smul, map_smul]
    simp [hfu, hfe0_val, olsRankDefCandidate]
    ring
  · rintro ⟨a, rfl⟩
    unfold olsSumSqError
    rw [Fin.sum_univ_one]
    have hdiff : olsRankDefY (b 0) - olsRankDefCandidate a (olsRankDefX (b 0)) = 0 := by
      ext j
      fin_cases j
      simp [b, olsRankDefX, olsRankDefY, olsRankDefCandidate, EuclideanSpace.basisFun_apply]
    rw [hdiff, norm_zero, sq]
    ring

/-- The shear `olsShear k` fixes the rank-deficient predictor map `olsRankDefX` (`main.tex:166`). -/
@[simp]
theorem olsShear_fixes_predictor (k : ℝ) :
    (olsShear k).toLinearMap ∘ₗ olsRankDefX = olsRankDefX := by
  ext t j
  fin_cases j
  · simp [olsShear, olsRankDefX]
  · simp [olsShear, olsRankDefX]

/-- Pulling back `olsRankDefCandidate a` along `(olsShear k)⁻¹` yields `olsRankDefCandidate (a - k)`
(`main.tex:166`). -/
theorem olsShear_shifts_solution (a k : ℝ) :
    olsRankDefCandidate a ∘ₗ (olsShear k).symm.toLinearMap = olsRankDefCandidate (a - k) := by
  ext u j
  fin_cases j
  simp [olsRankDefCandidate, olsShear]
  ring

/-- No `FinVecIsoCat`-invariant learning algorithm on all linear datasets can output a sum-squared
error minimizer on every dataset (`main.tex:166`). -/
theorem no_finVecIso_invariant_ols_minimizer :
    ¬ ∃ α : LearningAlgorithm
        (linDatasetFunctor finVecIsoToFinVec.{0} (Functor.id FinVecCat.{0}) FinEucEpi.toFinVec.{0})
        (outputLinFunctor finVecIsoToFinVec.{0} (Functor.id FinVecCat.{0}) FinEucEpi.{0}),
      IsInvariantAlgorithm α ∧
        ∀ d : (FinEuc.std 1 →ₗ[ℝ] FinEuc.std 2) × (FinEuc.std 1 →ₗ[ℝ] FinEuc.std 1),
          ∀ g : FinEuc.std 2 →ₗ[ℝ] FinEuc.std 1,
            olsSumSqError (EuclideanSpace.basisFun (Fin 1) ℝ) d.1 d.2
              (α (Core.mk (FinEuc.std 2).toFinVec) (FinEuc.std 1).toFinVec ⟨FinEuc.std 1⟩ d) ≤
              olsSumSqError (EuclideanSpace.basisFun (Fin 1) ℝ) d.1 d.2 g := by
  rintro ⟨α, hα, hmin⟩
  let D := linDatasetFunctor finVecIsoToFinVec.{0} (Functor.id FinVecCat.{0}) FinEucEpi.toFinVec.{0}
  let X₂ : FinVecIsoCat.{0} := Core.mk (FinEuc.std 2).toFinVec
  let Y₁ : FinVecCat.{0} := (FinEuc.std 1).toFinVec
  let I₁ : FinEucEpi.{0} := ⟨FinEuc.std 1⟩
  let d : D.obj (X₂, Y₁, Opposite.op I₁) := (olsRankDefX, olsRankDefY)
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := α X₂ Y₁ I₁ d
  have hf_le : olsSumSqError (EuclideanSpace.basisFun (Fin 1) ℝ) olsRankDefX olsRankDefY f ≤
      olsSumSqError (EuclideanSpace.basisFun (Fin 1) ℝ) olsRankDefX olsRankDefY
        (olsRankDefCandidate 0) :=
    hmin (olsRankDefX, olsRankDefY) (olsRankDefCandidate 0)
  have hc0 : olsSumSqError (EuclideanSpace.basisFun (Fin 1) ℝ) olsRankDefX olsRankDefY
      (olsRankDefCandidate 0) = 0 :=
    (olsRankDef_zero_error_iff (olsRankDefCandidate 0)).mpr ⟨0, rfl⟩
  have hf_nn : 0 ≤ olsSumSqError (EuclideanSpace.basisFun (Fin 1) ℝ) olsRankDefX olsRankDefY f :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hf0 : olsSumSqError (EuclideanSpace.basisFun (Fin 1) ℝ) olsRankDefX olsRankDefY f = 0 :=
    le_antisymm (by linarith) hf_nn
  obtain ⟨a, ha⟩ := (olsRankDef_zero_error_iff f).mp hf0
  let ξ : X₂ ⟶ X₂ := CoreHom.mk (olsShear 1).toFGModuleCatIso
  have hd_fix : D.map (ξ ×ₘ (𝟙 Y₁ ×ₘ 𝟙 (Opposite.op I₁))) d = d := by
    refine Prod.ext ?_ rfl
    exact olsShear_fixes_predictor 1
  have hdinat := hα.dinatural_predictor ξ d
  rw [hd_fix] at hdinat
  have hfeq : f ∘ₗ (olsShear 1).toLinearMap = f := by
    have h0 :
        (𝟙 Y₁ : Y₁ ⟶ Y₁).hom.hom ∘ₗ f ∘ₗ (finVecIsoToFinVec.map ξ).hom.hom = f := hdinat
    rw [FGModuleCat.hom_hom_id, LinearMap.id_comp] at h0
    exact h0
  have hval := LinearMap.congr_fun hfeq (WithLp.toLp 2 ![0, 1])
  have hval0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hval
  rw [ha] at hval0
  simp [olsRankDefCandidate, olsShear] at hval0

/-- No `FinVecCat`-invariant linear-output learning algorithm on all linear datasets can agree
with ordinary least squares on full-rank datasets (`main.tex:166`). -/
theorem no_finVec_invariant_extension_of_ols :
    ¬ ∃ α : LearningAlgorithm
        (linDatasetFunctor (Functor.id FinVecCat.{0}) (Functor.id FinVecCat.{0})
          FinEucEpi.toFinVec.{0})
        (outputLinFunctor (Functor.id FinVecCat.{0}) (Functor.id FinVecCat.{0}) FinEucEpi.{0}),
      IsInvariantAlgorithm α ∧
        ∀ (X Y : FinVecCat.{0}) (I : FinEucEpi.{0})
          (d : (I.of →ₗ[ℝ] X) × (I.of →ₗ[ℝ] Y)) (hd : Function.Surjective d.1),
          α X Y I d = olsPredictor d.1 d.2 hd := by
  rintro ⟨α, hα, hfull⟩
  let D := linDatasetFunctor (Functor.id FinVecCat.{0}) (Functor.id FinVecCat.{0})
    FinEucEpi.toFinVec.{0}
  let X₁ : FinVecCat.{0} := (FinEuc.std 1).toFinVec
  let X₂ : FinVecCat.{0} := (FinEuc.std 2).toFinVec
  let Y₁ : FinVecCat.{0} := (FinEuc.std 1).toFinVec
  let I₁ : FinEucEpi.{0} := ⟨FinEuc.std 1⟩
  let d₁ : D.obj (X₁, Y₁, Opposite.op I₁) := (LinearMap.id, LinearMap.id)
  have hd₁ : Function.Surjective (LinearMap.id : I₁.of →ₗ[ℝ] X₁) := Function.surjective_id
  have hα₁ : (show EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) from
      α X₁ Y₁ I₁ d₁) = LinearMap.id := by
    have hf1 := hfull X₁ Y₁ I₁ d₁ hd₁
    change (show EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) from
        α X₁ Y₁ I₁ d₁) = olsPredictor LinearMap.id LinearMap.id hd₁ at hf1
    rw [hf1]
    have hri : olsRightInverse (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 1)) hd₁ = LinearMap.id := by
      symm
      refine olsRightInverse_unique hd₁ rfl ?_
      intro w
      rw [LinearMap.ker_id, Submodule.bot_orthogonal_eq_top]
      trivial
    ext u
    exact LinearMap.congr_fun hri u
  let ι : X₁ ⟶ X₂ := FGModuleCat.ofHom olsRankDefX
  let d₂ : D.obj (X₂, Y₁, Opposite.op I₁) := (olsRankDefX, olsRankDefY)
  have hd_push : D.map (ι ×ₘ (𝟙 Y₁ ×ₘ 𝟙 (Opposite.op I₁))) d₁ = d₂ := by
    refine Prod.ext ?_ rfl
    ext v
    rfl
  have hdinat_ι := hα.dinatural_predictor ι d₁
  rw [hd_push] at hdinat_ι
  let f₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := α X₂ Y₁ I₁ d₂
  have hι_eq : f₂ ∘ₗ olsRankDefX = LinearMap.id := by
    have h0 :
        (𝟙 Y₁ : Y₁ ⟶ Y₁).hom.hom ∘ₗ f₂ ∘ₗ ι.hom.hom =
          (show EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) from α X₁ Y₁ I₁ d₁) :=
      hdinat_ι
    rw [FGModuleCat.hom_hom_id, LinearMap.id_comp, hα₁] at h0
    exact h0
  have hf_e0 : f₂ (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![1] := by
    have h1 := LinearMap.congr_fun hι_eq (WithLp.toLp 2 ![1])
    have he0 : olsRankDefX (WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![1, 0] := by
      ext j
      fin_cases j
      · simp [olsRankDefX]
      · simp [olsRankDefX]
    simpa [he0] using h1
  let ξ : X₂ ⟶ X₂ := FGModuleCat.ofHom (olsShear 1).toLinearMap
  have hd_shear : D.map (ξ ×ₘ (𝟙 Y₁ ×ₘ 𝟙 (Opposite.op I₁))) d₂ = d₂ := by
    refine Prod.ext ?_ rfl
    exact olsShear_fixes_predictor 1
  have hdinat_ξ := hα.dinatural_predictor ξ d₂
  rw [hd_shear] at hdinat_ξ
  have hf_shear : f₂ ∘ₗ (olsShear 1).toLinearMap = f₂ := by
    have h0 : (𝟙 Y₁ : Y₁ ⟶ Y₁).hom.hom ∘ₗ f₂ ∘ₗ ξ.hom.hom = f₂ := hdinat_ξ
    rw [FGModuleCat.hom_hom_id, LinearMap.id_comp] at h0
    exact h0
  have hv := LinearMap.congr_fun hf_shear (WithLp.toLp 2 ![0, 1])
  have split_vec : (olsShear 1).toLinearMap (WithLp.toLp 2 ![0, 1]) =
      WithLp.toLp 2 ![1, 0] + WithLp.toLp 2 ![0, 1] := by
    ext j
    fin_cases j
    · simp [olsShear]
    · simp [olsShear]
  rw [LinearMap.comp_apply, split_vec, map_add, hf_e0] at hv
  have hv0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hv
  simp at hv0

/-- Higher-dimensional orthogonal embeddings in `FinEucMono` do not preserve the full-rank
surjectivity condition required by unregularized linear regression (`main.tex:166, 201`). -/
theorem fullRank_not_preserved_by_finEucMono_predictor :
    ∃ (X' X : FinEucMono.{0}) (I : FinEucEpi.{0}) (ξ : X' ⟶ X) (x' : I.of →ₗ[ℝ] X'.of),
      Function.Surjective x' ∧ ¬ Function.Surjective (ξ.toLinearMap ∘ₗ x') := by
  let ξ : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap := olsRankDefX
      norm_map' := fun u ↦ by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_one]
        simp [olsRankDefX] }
  refine ⟨FinEucMono.mkOf (EuclideanSpace ℝ (Fin 1)),
    FinEucMono.mkOf (EuclideanSpace ℝ (Fin 2)),
    FinEucEpi.mkOf (EuclideanSpace ℝ (Fin 1)),
    ξ, LinearMap.id, Function.surjective_id, fun hsurj ↦ ?_⟩
  obtain ⟨v, hv⟩ := hsurj (WithLp.toLp 2 ![0, 1])
  have hv1 := congrArg (fun (z : EuclideanSpace ℝ (Fin 2)) ↦ z 1) hv
  simp at hv1
  have hz : ((ξ.toLinearMap ∘ₗ LinearMap.id) v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
    simp [ξ, olsRankDefX]
  have h01 : (1 : ℝ) = 0 := hv1.symm.trans hz
  norm_num at h01

end RankDeficientCounterexample

end Papers.arxiv_1905_02072
