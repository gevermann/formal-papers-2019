module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_1908_09666.FunctionStarProps

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel

/-!
# Star Products and Poisson Brackets at the Level of Fields and Functionals

This module formalizes Section 5 (Part A) of `arXiv:1908.09666v4`:
- Smooth scalar fields `ScalarField I X = C^∞⟮I, X; ℝ⟯`, smooth two-point propagators
  `FieldPropagator I X = C^∞⟮I.prod I, X × X; ℝ⟯`, configuration spaces `Fin d → X`,
  configuration-field densities `FieldDensity I X d`, pointwise propagator matrices
  `evalPropagatorMatrix`, field evaluations `fieldEval`, and slice maps `fieldSlice`.
- Field-level star product `fieldStar` and field-level Poisson bracket `fieldPoissonBracket`,
  explicit finite-sum derivative expansion (`seriesCoeff_fieldStarPointwise_eq_sum`), smoothness
  on `(Fin d → X) × (Fin d → X)`, symmetry under symmetric propagators, diagonal specialization to
  `ordinaryStar` and `poissonBracket`, skew-symmetry, Leibniz laws, and the commutator-bracket
  identity.
- Scalar-field functionals `fieldFunctional` via Bochner integration against `Measure.pi`,
  functional star product `functionalStar`, functional-field star product `functionalFieldStar`,
  functional Poisson bracket `functionalPoissonBracket`, and structural laws under explicit
  `Integrable` hypotheses.
- A concrete non-vacuity and noncommutativity witness on `X = ℝ`, `d = 2`, `μ = volume`.

## Main declarations
- `Papers.arxiv_1908_09666.ScalarField`, `FieldPropagator`, `ConfigSpace`, `FieldDensity`,
  `evalPropagatorMatrix`, `fieldEval`, `contMDiff_fieldEval`, `fieldSlice`, `fieldPullback`
- `Papers.arxiv_1908_09666.partialDerivSmoothList`, `tensorEvalPair`, `tensorBivectorEvalPair`,
  `fieldStarPointwise`, `seriesCoeff_fieldStarPointwise_eq_sum`, `fieldStar`,
  `fieldStar_comm_of_symm`, `fieldStar_diag`
- `Papers.arxiv_1908_09666.fieldPoissonBracketPointwise`, `fieldPoissonBracket`,
  `fieldPoissonBracket_eq_diag`, `fieldPoissonBracket_skew`, `fieldPoissonBracket_eq_star_sub`,
  `fieldPoissonBracket_mul_left`, `fieldPoissonBracket_mul_right`
- `Papers.arxiv_1908_09666.prodMeas`, `fieldFunctional`, `functionalStarIntegrand`,
  `functionalPoissonIntegrand`, `functionalStar`, `functionalFieldStar`,
  `functionalPoissonBracket`, `functionalStar_coeff_zero`, `functionalStar_comm_of_symm`,
  `functionalPoissonBracket_skew`, `functionalPoissonBracket_eq_star_sub`,
  `functionalStar_eq_integral_functionalFieldStar`
- `Papers.arxiv_1908_09666.witnessField`, `witnessSymProp`, `witnessAsymProp`,
  `witnessDensityF`, `witnessDensityG`, `fieldFunctional_witnessDensityF_ne_zero`,
  `functionalStar_witnessSymProp_comm`, `functionalPoissonBracket_witnessAsymProp_ne_zero`,
  `functionalStar_witnessAsymProp_noncomm`

## Source correspondence
- Section 5 (`main.tex`, lines 1748–1843): scalar fields, smooth propagators, Definition 5.1
  and Eq. (5.1) (`fieldStar`), Definition 5.2 and Eq. (5.2) (`fieldPoissonBracket`), Remark 5.1
  and Eqs. (5.3)–(5.4) (`fieldStar_diag`, `fieldPoissonBracket_eq_diag`).
- Section 5 (`main.tex`, lines 1960–2028): Eq. (5.10) (`fieldFunctional`), Definition 5.4 and
  Eqs. (5.11)–(5.13) (`functionalStar`, `functionalFieldStar`, `functionalPoissonBracket`).
-/

public section

namespace Papers.arxiv_1908_09666

open scoped Manifold ContDiff TensorProduct Papers.arxiv_1908_09666
open TopologicalSpace

/-! ### Manifold and Field Setup -/

section ManifoldSetup

/-- A smooth real scalar field `φ ∈ C^∞(X)` on a manifold modeled on `I`. -/
abbrev ScalarField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] : Type _ := C^∞⟮I, X; ℝ⟯

/-- A smooth two-point field propagator `K ∈ C^∞(X × X)`. -/
abbrev FieldPropagator {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] : Type _ := C^∞⟮I.prod I, X × X; ℝ⟯

/-- The `d`-point configuration space `X^d = Fin d → X`. -/
abbrev ConfigSpace (X : Type*) (d : ℕ) : Type _ := Fin d → X

/-- A smooth density `f ∈ C^∞(X^d × ℝ^d)` depending on `d` points and `d` field values. -/
abbrev FieldDensity {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] (d : ℕ) : Type _ :=
  C^∞⟮(ModelWithCorners.pi fun _ : Fin d ↦ I).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)),
    (Fin d → X) × EuclideanSpace ℝ (Fin d); ℝ⟯

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {d : ℕ}

/-- The `d × d` matrix `K_{ij} = K(x_i, y_j)` obtained by evaluating `K` at `x, y : Fin d → X`. -/
def evalPropagatorMatrix (K : FieldPropagator I X) (x y : Fin d → X) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ K (x i, y j)
theorem evalPropagatorMatrix_def (K : FieldPropagator I X) (x y : Fin d → X) :
    evalPropagatorMatrix K x y = Matrix.of fun i j ↦ K (x i, y j) := by rfl
@[simp] theorem evalPropagatorMatrix_apply (K : FieldPropagator I X) (x y : Fin d → X)
    (i j : Fin d) : evalPropagatorMatrix K x y i j = K (x i, y j) := by rfl

/-- Evaluation of `φ` on a `d`-tuple `x : Fin d → X`, valued in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fieldEval (φ : ScalarField I X) (x : Fin d → X) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ φ (x i)
theorem fieldEval_def (φ : ScalarField I X) (x : Fin d → X) :
    fieldEval φ x = WithLp.toLp 2 fun i ↦ φ (x i) := by rfl
@[simp] theorem fieldEval_apply (φ : ScalarField I X) (x : Fin d → X) (i : Fin d) :
    fieldEval φ x i = φ (x i) := by rfl

/-- Smoothness of `x ↦ (φ(x_1), …, φ(x_d))` into `EuclideanSpace ℝ (Fin d)`. -/
theorem contMDiff_fieldEval (φ : ScalarField I X) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ I) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fieldEval (d := d) φ) := by
  have hcomp : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ I) 𝓘(ℝ, Fin d → ℝ) ∞
      (fun x : Fin d → X ↦ fun i : Fin d ↦ φ (x i)) :=
    contMDiff_pi_module_iff.mpr fun i ↦ φ.contMDiff.comp contMDiff_apply
  have hlin : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm :
      (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).contMDiff
  exact hlin.comp hcomp

/-- Smooth pullback `x ↦ f(φ(x_1), …, φ(x_d))` of `f ∈ C^∞(ℝ^d)` along `fieldEval φ`. -/
noncomputable def fieldPullback (φ : ScalarField I X) (f : SmoothFun d) :
    C^∞⟮ModelWithCorners.pi fun _ : Fin d ↦ I, Fin d → X; ℝ⟯ :=
  ⟨fun x ↦ f ⟨fieldEval φ x, trivial⟩, by
    simpa only [Function.comp_def, f.extend_apply_of_mem trivial] using
      (contDiffOn_univ.mp f.contDiffOn_extend).comp_contMDiff (contMDiff_fieldEval (d := d) φ)⟩
@[simp] theorem fieldPullback_apply (φ : ScalarField I X) (f : SmoothFun d) (x : Fin d → X) :
    fieldPullback φ f x = f ⟨fieldEval φ x, trivial⟩ := by rfl

/-- Restricting a field density `f : FieldDensity I X d` to a fixed configuration `x` yields a
smooth function on `ℝ^d`. -/
noncomputable def fieldSlice (f : FieldDensity I X d) (x : Fin d → X) : SmoothFun d :=
  SmoothMap.ofContDiff (fun y ↦ f (x, y))
    (contMDiff_iff_contDiff.mp (ContMDiff.curry_right (f := fun a b ↦ f (a, b)) f.contMDiff))
theorem fieldSlice_def (f : FieldDensity I X d) (x : Fin d → X) :
    fieldSlice f x = SmoothMap.ofContDiff (fun y ↦ f (x, y))
      (contMDiff_iff_contDiff.mp (ContMDiff.curry_right (f := fun a b ↦ f (a, b)) f.contMDiff)) :=
  by rfl
@[simp] theorem fieldSlice_apply (f : FieldDensity I X d) (x : Fin d → X)
    (y : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : fieldSlice f x y = f (x, y.1) := by rfl
@[simp] theorem fieldSlice_zero (x : Fin d → X) :
    fieldSlice (0 : FieldDensity I X d) x = 0 := by ext y; simp [fieldSlice_apply]
@[simp] theorem fieldSlice_add (f g : FieldDensity I X d) (x : Fin d → X) :
    fieldSlice (f + g) x = fieldSlice f x + fieldSlice g x := by ext y; simp [fieldSlice_apply]
@[simp] theorem fieldSlice_sub (f g : FieldDensity I X d) (x : Fin d → X) :
    fieldSlice (f - g) x = fieldSlice f x - fieldSlice g x := by ext y; simp [fieldSlice_apply]
@[simp] theorem fieldSlice_neg (f : FieldDensity I X d) (x : Fin d → X) :
    fieldSlice (-f) x = -fieldSlice f x := by ext y; simp [fieldSlice_apply]
@[simp] theorem fieldSlice_smul (c : ℝ) (f : FieldDensity I X d) (x : Fin d → X) :
    fieldSlice (c • f) x = c • fieldSlice f x := by ext y; simp [fieldSlice_apply]

end ManifoldSetup

/-! ### Field-Level Star Product and Poisson Bracket -/

section FieldStarAndPoisson

/-- Iterated coordinate partial derivative `∂_{i_1} ⋯ ∂_{i_k}` along a list of coordinate
indices on `SmoothFun d`. -/
noncomputable def partialDerivSmoothList {d : ℕ} : List (Fin d) → SmoothFun d →ₗ[ℝ] SmoothFun d
  | [] => LinearMap.id
  | i :: is => (partialDerivSmooth i).comp (partialDerivSmoothList is)
@[simp] theorem partialDerivSmoothList_nil {d : ℕ} (f : SmoothFun d) :
    partialDerivSmoothList [] f = f := by rfl
@[simp] theorem partialDerivSmoothList_cons {d : ℕ} (i : Fin d) (is : List (Fin d))
    (f : SmoothFun d) :
    partialDerivSmoothList (i :: is) f = partialDerivSmooth i (partialDerivSmoothList is f) := by
  rfl
theorem partialDerivSmoothList_singleton {d : ℕ} (i : Fin d) (f : SmoothFun d) :
    partialDerivSmoothList [i] f = partialDerivSmooth i f := by rfl

/-- Pairwise evaluation morphism `(C^∞(ℝ^d) ⊗ C^∞(ℝ^d)) →ₐ[ℝ] ℝ` at `(u, v) ∈ ℝ^d × ℝ^d`. -/
noncomputable def tensorEvalPair {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (SmoothFunAlg d ℝ ⊗[ℝ] SmoothFunAlg d ℝ) →ₐ[ℝ] ℝ :=
  Algebra.TensorProduct.lift (evalAt u) (evalAt v) (fun _ _ ↦ Commute.all _ _)
@[simp] theorem tensorEvalPair_tmul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (a b : SmoothFunAlg d ℝ) :
    tensorEvalPair u v (a ⊗ₜ[ℝ] b) = evalAt u a * evalAt v b := by simp [tensorEvalPair]

/-- Pairwise evaluation linear map on `TensorSmooth d ℝ 1 ⊗[ℝ] TensorSmooth d ℝ 1` sending
`X ⊗ Y ↦ ev_u(m X) * ev_v(m Y)`. -/
noncomputable def tensorBivectorEvalPair {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (TensorSmooth d ℝ 1 ⊗[ℝ] TensorSmooth d ℝ 1) →ₗ[ℝ] ℝ :=
  (tensorEvalPair u v).toLinearMap.comp (TensorProduct.map
    (tensorMul (d := d) (𝒜 := ℝ) (m := 1)) (tensorMul (d := d) (𝒜 := ℝ) (m := 1)))
@[simp] theorem tensorBivectorEvalPair_tmul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (X Y : TensorSmooth d ℝ 1) :
    tensorBivectorEvalPair u v (X ⊗ₜ[ℝ] Y) = evalAt u (tensorMul X) * evalAt v (tensorMul Y) := by
  simp [tensorBivectorEvalPair]
theorem tensorBivectorEvalPair_ofTensor1 {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (a b : SmoothFunAlg d ℝ) :
    tensorBivectorEvalPair u v (ofTensor1 a ⊗ₜ[ℝ] ofTensor1 b) = evalAt u a * evalAt v b := by
  simp
theorem tensorBivectorEvalPair_diag {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (T : TensorSmooth d ℝ 1 ⊗[ℝ] TensorSmooth d ℝ 1) :
    tensorBivectorEvalPair u u T = evalAt u (tensorMul (tensorSplitEquiv 1 1 T)) := by
  induction T using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul X Y => rw [tensorBivectorEvalPair_tmul, tensorMul_tensorSplitEquiv, map_mul]

/-- Explicit multi-index expansion of `(bivectorOp M)^k` on `ofTensor1 f ⊗ ofTensor1 g`. -/
theorem bivectorOp_pow_ofTensor1 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (f g : SmoothFun d) (k : ℕ) :
    ((bivectorOp (m := 1) (n := 1) M) ^ k)
        (ofTensor1 (ofSmoothFun f) ⊗ₜ[ℝ] ofTensor1 (ofSmoothFun g)) =
      ∑ p : Fin k → Fin d × Fin d, (∏ r : Fin k, M (p r).1 (p r).2) •
        (ofTensor1 (ofSmoothFun (partialDerivSmoothList (List.ofFn fun r ↦ (p r).1) f)) ⊗ₜ[ℝ]
          ofTensor1 (ofSmoothFun (partialDerivSmoothList (List.ofFn fun r ↦ (p r).2) g))) := by
  induction k with
  | zero => rw [pow_zero, one_apply_eq_self, Fintype.sum_unique]; simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    have hstep (p : Fin k → Fin d × Fin d) :
        bivectorOp (m := 1) (n := 1) M ((∏ r : Fin k, M (p r).1 (p r).2) •
            (ofTensor1 (ofSmoothFun (partialDerivSmoothList (List.ofFn fun r ↦ (p r).1) f)) ⊗ₜ[ℝ]
              ofTensor1 (ofSmoothFun (partialDerivSmoothList (List.ofFn fun r ↦ (p r).2) g)))) =
          ∑ ij : Fin d × Fin d, (M ij.1 ij.2 * ∏ r : Fin k, M (p r).1 (p r).2) •
            (ofTensor1 (ofSmoothFun
                (partialDerivSmoothList (ij.1 :: List.ofFn fun r ↦ (p r).1) f)) ⊗ₜ[ℝ]
              ofTensor1 (ofSmoothFun
                (partialDerivSmoothList (ij.2 :: List.ofFn fun r ↦ (p r).2) g))) := by
      rw [map_smul, bivectorOp_tmul, Finset.smul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm (∏ r : Fin k, M (p r).1 (p r).2), tensorPartialDeriv_ofTensor1,
        tensorPartialDeriv_ofTensor1, partialDeriv_ofSmoothFun, partialDeriv_ofSmoothFun]; rfl
    simp_rw [hstep, ← Fintype.sum_prod_type']
    let e : (Fin k → Fin d × Fin d) × (Fin d × Fin d) ≃ (Fin (k + 1) → Fin d × Fin d) :=
      { toFun := fun q ↦ Fin.cons q.2 q.1, invFun := fun p ↦ (Fin.tail p, p 0),
        left_inv := fun ⟨q, ij⟩ ↦ by simp, right_inv := fun p ↦ Fin.cons_self_tail p }
    refine Fintype.sum_equiv e _ _ fun ⟨q, ij⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ]

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {d : ℕ}

/-- Pointwise formal power series `(f(φ(x)) ⋆_K g(φ(y)))` in `PowerSeries ℝ` at `(x, y)`. -/
noncomputable def fieldStarPointwise (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) : PowerSeries ℝ :=
  mapSeries (tensorBivectorEvalPair (fieldEval φ x) (fieldEval φ y))
    (formalExp (bivectorOp (d := d) (𝒜 := ℝ) (m := 1) (n := 1) (evalPropagatorMatrix K x y))
      (ofTensor1 (ofSmoothFun f) ⊗ₜ[ℝ] ofTensor1 (ofSmoothFun g)))
theorem fieldStarPointwise_def (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) :
    fieldStarPointwise K φ f g x y =
      mapSeries (tensorBivectorEvalPair (fieldEval φ x) (fieldEval φ y))
        (formalExp (bivectorOp (d := d) (𝒜 := ℝ) (m := 1) (n := 1) (evalPropagatorMatrix K x y))
          (ofTensor1 (ofSmoothFun f) ⊗ₜ[ℝ] ofTensor1 (ofSmoothFun g))) := by rfl
theorem seriesCoeff_fieldStarPointwise (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldStarPointwise K φ f g x y) =
      (k.factorial : ℝ)⁻¹ * tensorBivectorEvalPair (fieldEval φ x) (fieldEval φ y)
        (((bivectorOp (d := d) (𝒜 := ℝ) (m := 1) (n := 1) (evalPropagatorMatrix K x y)) ^ k)
          (ofTensor1 (ofSmoothFun f) ⊗ₜ[ℝ] ofTensor1 (ofSmoothFun g))) := by
  simp [fieldStarPointwise, smul_eq_mul]

/-- Explicit finite-sum formula for the `k`-th coefficient of `fieldStarPointwise`. -/
theorem seriesCoeff_fieldStarPointwise_eq_sum (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldStarPointwise K φ f g x y) =
      (k.factorial : ℝ)⁻¹ * ∑ p : Fin k → Fin d × Fin d,
        (∏ r : Fin k, K (x (p r).1, y (p r).2)) *
          (partialDerivSmoothList (List.ofFn fun r ↦ (p r).1) f) ⟨fieldEval φ x, trivial⟩ *
          (partialDerivSmoothList (List.ofFn fun r ↦ (p r).2) g) ⟨fieldEval φ y, trivial⟩ := by
  rw [seriesCoeff_fieldStarPointwise, bivectorOp_pow_ofTensor1, map_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, tensorBivectorEvalPair_ofTensor1, evalAt_ofSmoothFun, evalAt_ofSmoothFun]
  simp only [evalPropagatorMatrix_apply, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  ring

@[simp] theorem seriesCoeff_zero_fieldStarPointwise (K : FieldPropagator I X)
    (φ : ScalarField I X) (f g : SmoothFun d) (x y : Fin d → X) :
    seriesCoeff 0 (fieldStarPointwise K φ f g x y) =
      f ⟨fieldEval φ x, trivial⟩ * g ⟨fieldEval φ y, trivial⟩ := by
  rw [seriesCoeff_fieldStarPointwise_eq_sum, Fintype.sum_unique]; simp

theorem seriesCoeff_one_fieldStarPointwise (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) :
    seriesCoeff 1 (fieldStarPointwise K φ f g x y) =
      ∑ i : Fin d, ∑ j : Fin d, K (x i, y j) * partialDerivSmooth i f ⟨fieldEval φ x, trivial⟩ *
        partialDerivSmooth j g ⟨fieldEval φ y, trivial⟩ := by
  rw [seriesCoeff_fieldStarPointwise_eq_sum, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  let e : Fin d × Fin d ≃ (Fin 1 → Fin d × Fin d) :=
    { toFun := fun q _ ↦ q, invFun := fun p ↦ p 0, left_inv := fun _ ↦ rfl,
      right_inv := fun p ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [e]

@[simp] theorem seriesCoeff_fieldStarPointwise_add_left (K : FieldPropagator I X)
    (φ : ScalarField I X) (f₁ f₂ g : SmoothFun d) (x y : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldStarPointwise K φ (f₁ + f₂) g x y) =
      seriesCoeff k (fieldStarPointwise K φ f₁ g x y) +
        seriesCoeff k (fieldStarPointwise K φ f₂ g x y) := by
  simp only [seriesCoeff_fieldStarPointwise_eq_sum, map_add, add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem seriesCoeff_fieldStarPointwise_add_right (K : FieldPropagator I X)
    (φ : ScalarField I X) (f g₁ g₂ : SmoothFun d) (x y : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldStarPointwise K φ f (g₁ + g₂) x y) =
      seriesCoeff k (fieldStarPointwise K φ f g₁ x y) +
        seriesCoeff k (fieldStarPointwise K φ f g₂ x y) := by
  simp only [seriesCoeff_fieldStarPointwise_eq_sum, map_add, add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem seriesCoeff_fieldStarPointwise_smul_left (K : FieldPropagator I X)
    (φ : ScalarField I X) (c : ℝ) (f g : SmoothFun d) (x y : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldStarPointwise K φ (c • f) g x y) =
      c * seriesCoeff k (fieldStarPointwise K φ f g x y) := by
  simp only [seriesCoeff_fieldStarPointwise_eq_sum, map_smul, smul_apply, smul_eq_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem seriesCoeff_fieldStarPointwise_smul_right (K : FieldPropagator I X)
    (φ : ScalarField I X) (c : ℝ) (f g : SmoothFun d) (x y : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldStarPointwise K φ f (c • g) x y) =
      c * seriesCoeff k (fieldStarPointwise K φ f g x y) := by
  simp only [seriesCoeff_fieldStarPointwise_eq_sum, map_smul, smul_apply, smul_eq_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fieldStarPointwise_comm_of_symm (K : FieldPropagator I X)
    (hK : ∀ a b : X, K (a, b) = K (b, a)) (φ : ScalarField I X) (f g : SmoothFun d)
    (x y : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldStarPointwise K φ f g x y) =
      seriesCoeff k (fieldStarPointwise K φ g f y x) := by
  rw [seriesCoeff_fieldStarPointwise_eq_sum, seriesCoeff_fieldStarPointwise_eq_sum]; congr 1
  let e : (Fin k → Fin d × Fin d) ≃ (Fin k → Fin d × Fin d) :=
    { toFun := fun p r ↦ (p r).swap, invFun := fun p r ↦ (p r).swap,
      left_inv := fun _ ↦ funext fun _ ↦ Prod.swap_swap _,
      right_inv := fun _ ↦ funext fun _ ↦ Prod.swap_swap _ }
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have hprod : (∏ r : Fin k, K (x (p r).1, y (p r).2)) =
      ∏ r : Fin k, K (y (e p r).1, x (e p r).2) :=
    Finset.prod_congr rfl fun r _ ↦ hK (x (p r).1) (y (p r).2)
  simp only [e, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap] at hprod ⊢; rw [hprod]; ring

private lemma contMDiff_smoothFun_eval (φ : ScalarField I X) (h : SmoothFun d)
    {proj : (Fin d → X) × (Fin d → X) → Fin d → X}
    (hp : ContMDiff
      ((ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I))
      (ModelWithCorners.pi fun _ : Fin d ↦ I) ∞ proj) :
    ContMDiff
      ((ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I))
      𝓘(ℝ, ℝ) ∞ (fun z ↦ h ⟨fieldEval φ (proj z), trivial⟩) := by
  simpa only [Function.comp_def, h.extend_apply_of_mem trivial] using
    (contDiffOn_univ.mp h.contDiffOn_extend).comp_contMDiff
      ((contMDiff_fieldEval (d := d) φ).comp hp)

private lemma contMDiff_propagator_entry (K : FieldPropagator I X) (i j : Fin d) :
    ContMDiff
      ((ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I))
      𝓘(ℝ, ℝ) ∞ (fun z : (Fin d → X) × (Fin d → X) ↦ K (z.1 i, z.2 j)) :=
  K.contMDiff.comp (((contMDiff_apply (i := i)).comp contMDiff_fst).prodMk
    ((contMDiff_apply (i := j)).comp contMDiff_snd))

/-- Smoothness of each `ℏ^k` coefficient of `fieldStarPointwise` on
`(Fin d → X) × (Fin d → X)`. -/
theorem contMDiff_fieldStarCoeff (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (k : ℕ) :
    ContMDiff
      ((ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I))
      𝓘(ℝ, ℝ) ∞ (fun z : (Fin d → X) × (Fin d → X) ↦
        seriesCoeff k (fieldStarPointwise K φ f g z.1 z.2)) := by
  simp_rw [seriesCoeff_fieldStarPointwise_eq_sum]
  refine contMDiff_const.mul (ContMDiff.sum fun p _ ↦ ?_)
  exact ((ContMDiff.prod fun r _ ↦ contMDiff_propagator_entry K (p r).1 (p r).2).mul
    (contMDiff_smoothFun_eval φ _ contMDiff_fst)).mul
    (contMDiff_smoothFun_eval φ _ contMDiff_snd)

/-- The field-level star product `f(φ(x)) ⋆_K g(φ(y))` as a formal power series of smooth
functions on `(Fin d → X) × (Fin d → X)`. -/
noncomputable def fieldStar (K : FieldPropagator I X) (φ : ScalarField I X) (f g : SmoothFun d) :
    PowerSeries
      C^∞⟮(ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I),
        (Fin d → X) × (Fin d → X); ℝ⟯ :=
  PowerSeries.mk fun k ↦
    (⟨fun z ↦ seriesCoeff k (fieldStarPointwise K φ f g z.1 z.2),
      contMDiff_fieldStarCoeff K φ f g k⟩ :
      C^∞⟮(ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I),
        (Fin d → X) × (Fin d → X); ℝ⟯)

@[simp] theorem seriesCoeff_fieldStar_apply (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (k : ℕ) (x y : Fin d → X) :
    seriesCoeff k (fieldStar K φ f g) (x, y) =
      seriesCoeff k (fieldStarPointwise K φ f g x y) := by
  have h : seriesCoeff k (fieldStar K φ f g) =
      ⟨fun z ↦ seriesCoeff k (fieldStarPointwise K φ f g z.1 z.2),
        contMDiff_fieldStarCoeff K φ f g k⟩ := seriesCoeff_mk k _
  exact DFunLike.congr_fun h (x, y)

/-- When `K` is symmetric on `X × X`, `fieldStar` is commutative up to exchanging `(x, y)`. -/
theorem fieldStar_comm_of_symm (K : FieldPropagator I X) (hK : ∀ a b : X, K (a, b) = K (b, a))
    (φ : ScalarField I X) (f g : SmoothFun d) (k : ℕ) (x y : Fin d → X) :
    seriesCoeff k (fieldStar K φ f g) (x, y) = seriesCoeff k (fieldStar K φ g f) (y, x) := by
  simp only [seriesCoeff_fieldStar_apply]
  exact fieldStarPointwise_comm_of_symm K hK φ f g x y k

/-- Diagonal specialization of `fieldStar` at `x = y` recovers pointwise evaluation of
`ordinaryStar (evalPropagatorMatrix K x x)` at `fieldEval φ x`. -/
theorem fieldStar_diag (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (k : ℕ) (x : Fin d → X) :
    seriesCoeff k (fieldStar K φ f g) (x, x) = evalAt (fieldEval φ x)
      (seriesCoeff k
        (ordinaryStar (evalPropagatorMatrix K x x) (ofSmoothFun f) (ofSmoothFun g))) := by
  rw [seriesCoeff_fieldStar_apply, seriesCoeff_fieldStarPointwise, seriesCoeff_ordinaryStar,
    starCoeffs_apply, map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
    ← tensorBivectorEvalPair_diag]

/-- Pointwise field-level Poisson bracket `{f(φ(x)), g(φ(y))}_K` at `(x, y)`. -/
noncomputable def fieldPoissonBracketPointwise (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (K (x i, y j) - K (y j, x i)) *
    partialDerivSmooth i f ⟨fieldEval φ x, trivial⟩ *
    partialDerivSmooth j g ⟨fieldEval φ y, trivial⟩
theorem fieldPoissonBracketPointwise_def (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ f g x y =
      ∑ i : Fin d, ∑ j : Fin d, (K (x i, y j) - K (y j, x i)) *
        partialDerivSmooth i f ⟨fieldEval φ x, trivial⟩ *
        partialDerivSmooth j g ⟨fieldEval φ y, trivial⟩ := by rfl

theorem fieldPoissonBracketPointwise_eq_star_sub (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ f g x y =
      seriesCoeff 1 (fieldStarPointwise K φ f g x y) -
        seriesCoeff 1 (fieldStarPointwise K φ g f y x) := by
  rw [fieldPoissonBracketPointwise_def, seriesCoeff_one_fieldStarPointwise,
    seriesCoeff_one_fieldStarPointwise]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem fieldPoissonBracketPointwise_skew (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ f g x y = -fieldPoissonBracketPointwise K φ g f y x := by
  rw [fieldPoissonBracketPointwise_eq_star_sub, fieldPoissonBracketPointwise_eq_star_sub, neg_sub]
theorem fieldPoissonBracketPointwise_eq_zero_of_symm (K : FieldPropagator I X)
    (hK : ∀ a b : X, K (a, b) = K (b, a)) (φ : ScalarField I X) (f g : SmoothFun d)
    (x y : Fin d → X) : fieldPoissonBracketPointwise K φ f g x y = 0 := by
  simp [fieldPoissonBracketPointwise_def, hK]

private lemma fieldPoissonBracketPointwise_add_left (K : FieldPropagator I X)
    (φ : ScalarField I X) (f₁ f₂ g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ (f₁ + f₂) g x y =
      fieldPoissonBracketPointwise K φ f₁ g x y +
        fieldPoissonBracketPointwise K φ f₂ g x y := by
  simp [fieldPoissonBracketPointwise_eq_star_sub]; ring
private lemma fieldPoissonBracketPointwise_add_right (K : FieldPropagator I X)
    (φ : ScalarField I X) (f g₁ g₂ : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ f (g₁ + g₂) x y =
      fieldPoissonBracketPointwise K φ f g₁ x y +
        fieldPoissonBracketPointwise K φ f g₂ x y := by
  simp [fieldPoissonBracketPointwise_eq_star_sub]; ring
private lemma fieldPoissonBracketPointwise_smul_left (K : FieldPropagator I X)
    (φ : ScalarField I X) (c : ℝ) (f g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ (c • f) g x y =
      c * fieldPoissonBracketPointwise K φ f g x y := by
  simp [fieldPoissonBracketPointwise_eq_star_sub]; ring
private lemma fieldPoissonBracketPointwise_smul_right (K : FieldPropagator I X)
    (φ : ScalarField I X) (c : ℝ) (f g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ f (c • g) x y =
      c * fieldPoissonBracketPointwise K φ f g x y := by
  simp [fieldPoissonBracketPointwise_eq_star_sub]; ring

/-- Leibniz rule in the left argument for `fieldPoissonBracketPointwise`. -/
theorem fieldPoissonBracketPointwise_mul_left (K : FieldPropagator I X) (φ : ScalarField I X)
    (f₁ f₂ g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ (f₁ * f₂) g x y =
      f₁ ⟨fieldEval φ x, trivial⟩ * fieldPoissonBracketPointwise K φ f₂ g x y +
        f₂ ⟨fieldEval φ x, trivial⟩ * fieldPoissonBracketPointwise K φ f₁ g x y := by
  simp only [fieldPoissonBracketPointwise_def, partialDerivSmooth_mul, add_apply, mul_apply]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Leibniz rule in the right argument for `fieldPoissonBracketPointwise`. -/
theorem fieldPoissonBracketPointwise_mul_right (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g₁ g₂ : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracketPointwise K φ f (g₁ * g₂) x y =
      g₁ ⟨fieldEval φ y, trivial⟩ * fieldPoissonBracketPointwise K φ f g₂ x y +
        g₂ ⟨fieldEval φ y, trivial⟩ * fieldPoissonBracketPointwise K φ f g₁ x y := by
  rw [fieldPoissonBracketPointwise_skew, fieldPoissonBracketPointwise_mul_left,
    fieldPoissonBracketPointwise_skew K φ g₂ f y x,
    fieldPoissonBracketPointwise_skew K φ g₁ f y x]; ring

/-- Smoothness of `fieldPoissonBracketPointwise` on `(Fin d → X) × (Fin d → X)`. -/
theorem contMDiff_fieldPoissonBracket (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) :
    ContMDiff
      ((ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I))
      𝓘(ℝ, ℝ) ∞ (fun z : (Fin d → X) × (Fin d → X) ↦
        fieldPoissonBracketPointwise K φ f g z.1 z.2) := by
  simp_rw [fieldPoissonBracketPointwise_def]
  refine ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ ?_
  have hK2 : ContMDiff
      ((ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I))
      𝓘(ℝ, ℝ) ∞ (fun z : (Fin d → X) × (Fin d → X) ↦ K (z.2 j, z.1 i)) :=
    K.contMDiff.comp (((contMDiff_apply (i := j)).comp contMDiff_snd).prodMk
      ((contMDiff_apply (i := i)).comp contMDiff_fst))
  exact (((contMDiff_propagator_entry K i j).sub hK2).mul
    (contMDiff_smoothFun_eval φ _ contMDiff_fst)).mul
    (contMDiff_smoothFun_eval φ _ contMDiff_snd)

/-- The field-level Poisson bracket `{f(φ(x)), g(φ(y))}_K` as a smooth function on
`(Fin d → X) × (Fin d → X)`. -/
noncomputable def fieldPoissonBracket (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) :
    C^∞⟮(ModelWithCorners.pi fun _ : Fin d ↦ I).prod (ModelWithCorners.pi fun _ : Fin d ↦ I),
      (Fin d → X) × (Fin d → X); ℝ⟯ :=
  ⟨fun z ↦ fieldPoissonBracketPointwise K φ f g z.1 z.2, contMDiff_fieldPoissonBracket K φ f g⟩
@[simp] theorem fieldPoissonBracket_apply (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracket K φ f g (x, y) = fieldPoissonBracketPointwise K φ f g x y := by rfl

/-- Diagonal specialization of `fieldPoissonBracket` at `x = y` recovers evaluation of
`poissonBracket (evalPropagatorMatrix K x x)` at `fieldEval φ x`. -/
theorem fieldPoissonBracket_eq_diag (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x : Fin d → X) :
    fieldPoissonBracket K φ f g (x, x) = evalAt (fieldEval φ x)
      (poissonBracket (evalPropagatorMatrix K x x) (ofSmoothFun f) (ofSmoothFun g)) := by
  rw [fieldPoissonBracket_apply, fieldPoissonBracketPointwise_def, poissonBracket_apply]
  simp only [map_sum, map_smul, map_mul, smul_eq_mul, partialDeriv_ofSmoothFun,
    evalAt_ofSmoothFun, Algebra.algebraMap_self, RingHom.id_apply, evalPropagatorMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fieldPoissonBracket_eq_star_sub (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracket K φ f g (x, y) =
      seriesCoeff 1 (fieldStar K φ f g) (x, y) - seriesCoeff 1 (fieldStar K φ g f) (y, x) := by
  simp [fieldPoissonBracketPointwise_eq_star_sub]
theorem fieldPoissonBracket_skew (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracket K φ f g (x, y) = -fieldPoissonBracket K φ g f (y, x) :=
  fieldPoissonBracketPointwise_skew K φ f g x y
theorem fieldPoissonBracket_eq_zero_of_symm (K : FieldPropagator I X)
    (hK : ∀ a b : X, K (a, b) = K (b, a)) (φ : ScalarField I X) (f g : SmoothFun d) :
    fieldPoissonBracket K φ f g = 0 := by
  ext ⟨x, y⟩; exact fieldPoissonBracketPointwise_eq_zero_of_symm K hK φ f g x y
theorem fieldPoissonBracket_mul_left (K : FieldPropagator I X) (φ : ScalarField I X)
    (f₁ f₂ g : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracket K φ (f₁ * f₂) g (x, y) =
      f₁ ⟨fieldEval φ x, trivial⟩ * fieldPoissonBracket K φ f₂ g (x, y) +
        f₂ ⟨fieldEval φ x, trivial⟩ * fieldPoissonBracket K φ f₁ g (x, y) :=
  fieldPoissonBracketPointwise_mul_left K φ f₁ f₂ g x y
theorem fieldPoissonBracket_mul_right (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g₁ g₂ : SmoothFun d) (x y : Fin d → X) :
    fieldPoissonBracket K φ f (g₁ * g₂) (x, y) =
      g₁ ⟨fieldEval φ y, trivial⟩ * fieldPoissonBracket K φ f g₂ (x, y) +
        g₂ ⟨fieldEval φ y, trivial⟩ * fieldPoissonBracket K φ f g₁ (x, y) :=
  fieldPoissonBracketPointwise_mul_right K φ f g₁ g₂ x y
@[simp] theorem fieldPoissonBracket_add_left (K : FieldPropagator I X) (φ : ScalarField I X)
    (f₁ f₂ g : SmoothFun d) :
    fieldPoissonBracket K φ (f₁ + f₂) g =
      fieldPoissonBracket K φ f₁ g + fieldPoissonBracket K φ f₂ g := by
  ext ⟨x, y⟩; exact fieldPoissonBracketPointwise_add_left K φ f₁ f₂ g x y
@[simp] theorem fieldPoissonBracket_add_right (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g₁ g₂ : SmoothFun d) :
    fieldPoissonBracket K φ f (g₁ + g₂) =
      fieldPoissonBracket K φ f g₁ + fieldPoissonBracket K φ f g₂ := by
  ext ⟨x, y⟩; exact fieldPoissonBracketPointwise_add_right K φ f g₁ g₂ x y
@[simp] theorem fieldPoissonBracket_smul_left (K : FieldPropagator I X) (φ : ScalarField I X)
    (c : ℝ) (f g : SmoothFun d) :
    fieldPoissonBracket K φ (c • f) g = c • fieldPoissonBracket K φ f g := by
  ext ⟨x, y⟩; exact fieldPoissonBracketPointwise_smul_left K φ c f g x y
@[simp] theorem fieldPoissonBracket_smul_right (K : FieldPropagator I X) (φ : ScalarField I X)
    (c : ℝ) (f g : SmoothFun d) :
    fieldPoissonBracket K φ f (c • g) = c • fieldPoissonBracket K φ f g := by
  ext ⟨x, y⟩; exact fieldPoissonBracketPointwise_smul_right K φ c f g x y

end FieldStarAndPoisson

/-! ### Scalar-Field Functionals, Star Product, and Poisson Bracket -/

section Functionals

open MeasureTheory

/-- The `d`-fold product measure on `Fin d → X` induced by `μ : Measure X`. -/
noncomputable abbrev prodMeas {X : Type*} [MeasurableSpace X] (d : ℕ) (μ : Measure X) :
    Measure (Fin d → X) := Measure.pi fun _ : Fin d ↦ μ

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {d : ℕ}

/-- Scalar-field functional `F(φ) = ∫_{X^d} f(x, φ(x_1), …, φ(x_d)) dμ^d(x)`. -/
noncomputable def fieldFunctional [MeasurableSpace X] (μ : Measure X)
    (f : FieldDensity I X d) (φ : ScalarField I X) : ℝ :=
  ∫ x : Fin d → X, f (x, fieldEval φ x) ∂(prodMeas d μ)
theorem fieldFunctional_def [MeasurableSpace X] (μ : Measure X) (f : FieldDensity I X d)
    (φ : ScalarField I X) :
    fieldFunctional μ f φ = ∫ x : Fin d → X, f (x, fieldEval φ x) ∂(prodMeas d μ) := by rfl
@[simp] theorem fieldFunctional_zero [MeasurableSpace X] (μ : Measure X) (φ : ScalarField I X) :
    fieldFunctional μ (0 : FieldDensity I X d) φ = 0 := by simp [fieldFunctional_def]
theorem fieldFunctional_add [MeasurableSpace X] (μ : Measure X)
    {f₁ f₂ : FieldDensity I X d} {φ : ScalarField I X}
    (hf₁ : Integrable (fun x ↦ f₁ (x, fieldEval φ x)) (prodMeas d μ))
    (hf₂ : Integrable (fun x ↦ f₂ (x, fieldEval φ x)) (prodMeas d μ)) :
    fieldFunctional μ (f₁ + f₂) φ = fieldFunctional μ f₁ φ + fieldFunctional μ f₂ φ := by
  simp only [fieldFunctional_def, ContMDiffMap.coe_add, Pi.add_apply]; exact integral_add hf₁ hf₂
theorem fieldFunctional_smul [MeasurableSpace X] (μ : Measure X) (c : ℝ)
    (f : FieldDensity I X d) (φ : ScalarField I X) :
    fieldFunctional μ (c • f) φ = c * fieldFunctional μ f φ := by
  simp only [fieldFunctional_def, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    integral_const_mul]

/-- Pointwise integrand `f(x, φ(x)) ⋆_K g(y, φ(y))` in `PowerSeries ℝ` for the functional star
product. -/
noncomputable def functionalStarIntegrand (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : FieldDensity I X d) (x y : Fin d → X) : PowerSeries ℝ :=
  fieldStarPointwise K φ (fieldSlice f x) (fieldSlice g y) x y
theorem functionalStarIntegrand_def (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : FieldDensity I X d) (x y : Fin d → X) : functionalStarIntegrand K φ f g x y =
      fieldStarPointwise K φ (fieldSlice f x) (fieldSlice g y) x y := by rfl
@[simp] theorem seriesCoeff_zero_functionalStarIntegrand (K : FieldPropagator I X)
    (φ : ScalarField I X) (f g : FieldDensity I X d) (x y : Fin d → X) :
    seriesCoeff 0 (functionalStarIntegrand K φ f g x y) =
      f (x, fieldEval φ x) * g (y, fieldEval φ y) := by simp [functionalStarIntegrand_def]

/-- Pointwise integrand `{f(x, φ(x)), g(y, φ(y))}_K` for the functional Poisson bracket. -/
noncomputable def functionalPoissonIntegrand (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : FieldDensity I X d) (x y : Fin d → X) : ℝ :=
  fieldPoissonBracketPointwise K φ (fieldSlice f x) (fieldSlice g y) x y
theorem functionalPoissonIntegrand_def (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : FieldDensity I X d) (x y : Fin d → X) : functionalPoissonIntegrand K φ f g x y =
      fieldPoissonBracketPointwise K φ (fieldSlice f x) (fieldSlice g y) x y := by rfl
theorem functionalPoissonIntegrand_eq_star_sub (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : FieldDensity I X d) (x y : Fin d → X) : functionalPoissonIntegrand K φ f g x y =
      seriesCoeff 1 (functionalStarIntegrand K φ f g x y) -
        seriesCoeff 1 (functionalStarIntegrand K φ g f y x) :=
  fieldPoissonBracketPointwise_eq_star_sub K φ (fieldSlice f x) (fieldSlice g y) x y
theorem functionalPoissonIntegrand_skew (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g : FieldDensity I X d) (x y : Fin d → X) :
    functionalPoissonIntegrand K φ f g x y = -functionalPoissonIntegrand K φ g f y x :=
  fieldPoissonBracketPointwise_skew K φ (fieldSlice f x) (fieldSlice g y) x y
theorem functionalPoissonIntegrand_eq_zero_of_symm (K : FieldPropagator I X)
    (hK : ∀ a b : X, K (a, b) = K (b, a)) (φ : ScalarField I X) (f g : FieldDensity I X d)
    (x y : Fin d → X) : functionalPoissonIntegrand K φ f g x y = 0 :=
  fieldPoissonBracketPointwise_eq_zero_of_symm K hK φ (fieldSlice f x) (fieldSlice g y) x y

/-- Functional star product `F(φ) ⋆_K G(φ)` in `PowerSeries ℝ`, integrating both `x` and `y`
over `X^d`. -/
noncomputable def functionalStar [MeasurableSpace X] (μ : Measure X) (K : FieldPropagator I X)
    (f g : FieldDensity I X d) (φ : ScalarField I X) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ ∫ x : Fin d → X, ∫ y : Fin d → X,
    seriesCoeff k (functionalStarIntegrand K φ f g x y) ∂(prodMeas d μ) ∂(prodMeas d μ)
theorem functionalStar_def [MeasurableSpace X] (μ : Measure X) (K : FieldPropagator I X)
    (f g : FieldDensity I X d) (φ : ScalarField I X) : functionalStar μ K f g φ =
      PowerSeries.mk fun k ↦ ∫ x : Fin d → X, ∫ y : Fin d → X,
        seriesCoeff k (functionalStarIntegrand K φ f g x y) ∂(prodMeas d μ) ∂(prodMeas d μ) := by
  rfl
@[simp] theorem seriesCoeff_functionalStar [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (f g : FieldDensity I X d) (φ : ScalarField I X) (k : ℕ) :
    seriesCoeff k (functionalStar μ K f g φ) = ∫ x : Fin d → X, ∫ y : Fin d → X,
      seriesCoeff k (functionalStarIntegrand K φ f g x y) ∂(prodMeas d μ) ∂(prodMeas d μ) := by
  rw [functionalStar_def, seriesCoeff_mk]

/-- Star product between a functional `F(φ)` and a field density `g(y, φ(y))`, integrating only
over the `x` variable. -/
noncomputable def functionalFieldStar [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (f g : FieldDensity I X d) (φ : ScalarField I X)
    (y : Fin d → X) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦
    ∫ x : Fin d → X, seriesCoeff k (functionalStarIntegrand K φ f g x y) ∂(prodMeas d μ)
theorem functionalFieldStar_def [MeasurableSpace X] (μ : Measure X) (K : FieldPropagator I X)
    (f g : FieldDensity I X d) (φ : ScalarField I X) (y : Fin d → X) :
    functionalFieldStar μ K f g φ y = PowerSeries.mk fun k ↦
      ∫ x : Fin d → X, seriesCoeff k (functionalStarIntegrand K φ f g x y) ∂(prodMeas d μ) := by
  rfl
@[simp] theorem seriesCoeff_functionalFieldStar [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (f g : FieldDensity I X d) (φ : ScalarField I X)
    (y : Fin d → X) (k : ℕ) : seriesCoeff k (functionalFieldStar μ K f g φ y) =
      ∫ x : Fin d → X, seriesCoeff k (functionalStarIntegrand K φ f g x y) ∂(prodMeas d μ) := by
  rw [functionalFieldStar_def, seriesCoeff_mk]

/-- Functional Poisson bracket `{F(φ), G(φ)}_K`, integrating `functionalPoissonIntegrand` over
`X^d × X^d`. -/
noncomputable def functionalPoissonBracket [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (f g : FieldDensity I X d) (φ : ScalarField I X) : ℝ :=
  ∫ x : Fin d → X, ∫ y : Fin d → X,
    functionalPoissonIntegrand K φ f g x y ∂(prodMeas d μ) ∂(prodMeas d μ)
theorem functionalPoissonBracket_def [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (f g : FieldDensity I X d) (φ : ScalarField I X) :
    functionalPoissonBracket μ K f g φ = ∫ x : Fin d → X, ∫ y : Fin d → X,
      functionalPoissonIntegrand K φ f g x y ∂(prodMeas d μ) ∂(prodMeas d μ) := by rfl

/-- Zeroth-order coefficient of the functional star product factors as the product of the two
functionals. -/
theorem functionalStar_coeff_zero [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : FieldPropagator I X) {f g : FieldDensity I X d} {φ : ScalarField I X}
    (hf : Integrable (fun x ↦ f (x, fieldEval φ x)) (prodMeas d μ))
    (hg : Integrable (fun y ↦ g (y, fieldEval φ y)) (prodMeas d μ)) :
    seriesCoeff 0 (functionalStar μ K f g φ) = fieldFunctional μ f φ * fieldFunctional μ g φ := by
  rw [seriesCoeff_functionalStar]; simp_rw [seriesCoeff_zero_functionalStarIntegrand]
  rw [integral_integral (hf.mul_prod hg),
    integral_prod_mul (fun x ↦ f (x, fieldEval φ x)) (fun y ↦ g (y, fieldEval φ y))]; rfl

/-- Symmetry of the propagator implies commutativity of the functional star product at each order
for integrable integrands. -/
theorem functionalStar_comm_of_symm [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : FieldPropagator I X) (hK : ∀ a b : X, K (a, b) = K (b, a))
    {f g : FieldDensity I X d} {φ : ScalarField I X} {k : ℕ}
    (hint : Integrable (Function.uncurry fun x y ↦
      seriesCoeff k (functionalStarIntegrand K φ f g x y)) ((prodMeas d μ).prod (prodMeas d μ))) :
    seriesCoeff k (functionalStar μ K f g φ) = seriesCoeff k (functionalStar μ K g f φ) := by
  rw [seriesCoeff_functionalStar, seriesCoeff_functionalStar, integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ ?_))
  exact fieldStarPointwise_comm_of_symm K hK φ (fieldSlice f x) (fieldSlice g y) x y k

/-- Skew-symmetry of the functional Poisson bracket under product integrability. -/
theorem functionalPoissonBracket_skew [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : FieldPropagator I X) {f g : FieldDensity I X d} {φ : ScalarField I X}
    (hint : Integrable (Function.uncurry (functionalPoissonIntegrand K φ f g))
      ((prodMeas d μ).prod (prodMeas d μ))) :
    functionalPoissonBracket μ K f g φ = -functionalPoissonBracket μ K g f φ := by
  rw [functionalPoissonBracket_def, functionalPoissonBracket_def, integral_integral_swap hint]
  simp_rw [functionalPoissonIntegrand_skew K φ f g, integral_neg]

/-- The functional Poisson bracket equals the skew-symmetrized first-order functional star
product under integrability. -/
theorem functionalPoissonBracket_eq_star_sub [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : FieldPropagator I X) {f g : FieldDensity I X d} {φ : ScalarField I X}
    (h1 : Integrable (Function.uncurry fun x y ↦
      seriesCoeff 1 (functionalStarIntegrand K φ f g x y)) ((prodMeas d μ).prod (prodMeas d μ)))
    (h2 : Integrable (Function.uncurry fun x y ↦
      seriesCoeff 1 (functionalStarIntegrand K φ g f x y)) ((prodMeas d μ).prod (prodMeas d μ))) :
    functionalPoissonBracket μ K f g φ =
      seriesCoeff 1 (functionalStar μ K f g φ) - seriesCoeff 1 (functionalStar μ K g f φ) := by
  rw [functionalPoissonBracket_def, seriesCoeff_functionalStar, seriesCoeff_functionalStar]
  simp_rw [functionalPoissonIntegrand_eq_star_sub K φ f g]
  have h2swap : Integrable (Function.uncurry fun x y ↦
      seriesCoeff 1 (functionalStarIntegrand K φ g f y x))
      ((prodMeas d μ).prod (prodMeas d μ)) := h2.swap
  have hsub := integral_integral_sub h1 h2swap; dsimp only [Function.uncurry] at hsub
  rw [hsub, integral_integral_swap h2swap]

/-- Vanishing of the functional Poisson bracket when the propagator is symmetric. -/
theorem functionalPoissonBracket_eq_zero_of_symm [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (hK : ∀ a b : X, K (a, b) = K (b, a))
    (f g : FieldDensity I X d) (φ : ScalarField I X) :
    functionalPoissonBracket μ K f g φ = 0 := by
  simp [functionalPoissonBracket_def, functionalPoissonIntegrand_eq_zero_of_symm K hK]

/-- Fubini relation expressing each coefficient of `functionalStar` as the `y`-integral of
`functionalFieldStar`. -/
theorem functionalStar_eq_integral_functionalFieldStar [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (K : FieldPropagator I X) {f g : FieldDensity I X d}
    {φ : ScalarField I X} {k : ℕ}
    (hint : Integrable (Function.uncurry fun x y ↦
      seriesCoeff k (functionalStarIntegrand K φ f g x y)) ((prodMeas d μ).prod (prodMeas d μ))) :
    seriesCoeff k (functionalStar μ K f g φ) =
      ∫ y : Fin d → X, seriesCoeff k (functionalFieldStar μ K f g φ y) ∂(prodMeas d μ) := by
  rw [seriesCoeff_functionalStar, integral_integral_swap hint]
  simp_rw [seriesCoeff_functionalFieldStar]

theorem seriesCoeff_functionalStar_add_left [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : FieldPropagator I X) {f₁ f₂ g : FieldDensity I X d} {φ : ScalarField I X} {k : ℕ}
    (hf₁ : Integrable (Function.uncurry fun x y ↦ seriesCoeff k
      (functionalStarIntegrand K φ f₁ g x y)) ((prodMeas d μ).prod (prodMeas d μ)))
    (hf₂ : Integrable (Function.uncurry fun x y ↦ seriesCoeff k
      (functionalStarIntegrand K φ f₂ g x y)) ((prodMeas d μ).prod (prodMeas d μ))) :
    seriesCoeff k (functionalStar μ K (f₁ + f₂) g φ) =
      seriesCoeff k (functionalStar μ K f₁ g φ) + seriesCoeff k (functionalStar μ K f₂ g φ) := by
  simp only [seriesCoeff_functionalStar, functionalStarIntegrand_def, fieldSlice_add,
    seriesCoeff_fieldStarPointwise_add_left]; exact integral_integral_add hf₁ hf₂
theorem seriesCoeff_functionalStar_add_right [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : FieldPropagator I X) {f g₁ g₂ : FieldDensity I X d} {φ : ScalarField I X} {k : ℕ}
    (hg₁ : Integrable (Function.uncurry fun x y ↦ seriesCoeff k
      (functionalStarIntegrand K φ f g₁ x y)) ((prodMeas d μ).prod (prodMeas d μ)))
    (hg₂ : Integrable (Function.uncurry fun x y ↦ seriesCoeff k
      (functionalStarIntegrand K φ f g₂ x y)) ((prodMeas d μ).prod (prodMeas d μ))) :
    seriesCoeff k (functionalStar μ K f (g₁ + g₂) φ) =
      seriesCoeff k (functionalStar μ K f g₁ φ) + seriesCoeff k (functionalStar μ K f g₂ φ) := by
  simp only [seriesCoeff_functionalStar, functionalStarIntegrand_def, fieldSlice_add,
    seriesCoeff_fieldStarPointwise_add_right]; exact integral_integral_add hg₁ hg₂
theorem functionalStar_smul_left [MeasurableSpace X] (μ : Measure X) (K : FieldPropagator I X)
    (c : ℝ) (f g : FieldDensity I X d) (φ : ScalarField I X) :
    functionalStar μ K (c • f) g φ = c • functionalStar μ K f g φ :=
  powerSeries_ext_seriesCoeff fun k ↦ by
    simp only [seriesCoeff_functionalStar, functionalStarIntegrand_def, fieldSlice_smul,
      seriesCoeff_fieldStarPointwise_smul_left, seriesCoeff_smul, smul_eq_mul, integral_const_mul]
theorem functionalStar_smul_right [MeasurableSpace X] (μ : Measure X) (K : FieldPropagator I X)
    (c : ℝ) (f g : FieldDensity I X d) (φ : ScalarField I X) :
    functionalStar μ K f (c • g) φ = c • functionalStar μ K f g φ :=
  powerSeries_ext_seriesCoeff fun k ↦ by
    simp only [seriesCoeff_functionalStar, functionalStarIntegrand_def, fieldSlice_smul,
      seriesCoeff_fieldStarPointwise_smul_right, seriesCoeff_smul, smul_eq_mul,
      integral_const_mul]

theorem seriesCoeff_functionalFieldStar_add_left [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) {f₁ f₂ g : FieldDensity I X d} {φ : ScalarField I X}
    {y : Fin d → X} {k : ℕ}
    (hf₁ : Integrable (fun x ↦ seriesCoeff k (functionalStarIntegrand K φ f₁ g x y))
      (prodMeas d μ))
    (hf₂ : Integrable (fun x ↦ seriesCoeff k (functionalStarIntegrand K φ f₂ g x y))
      (prodMeas d μ)) :
    seriesCoeff k (functionalFieldStar μ K (f₁ + f₂) g φ y) =
      seriesCoeff k (functionalFieldStar μ K f₁ g φ y) +
        seriesCoeff k (functionalFieldStar μ K f₂ g φ y) := by
  simp only [seriesCoeff_functionalFieldStar, functionalStarIntegrand_def, fieldSlice_add,
    seriesCoeff_fieldStarPointwise_add_left]; exact integral_add hf₁ hf₂
theorem seriesCoeff_functionalFieldStar_add_right [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) {f g₁ g₂ : FieldDensity I X d} {φ : ScalarField I X}
    {y : Fin d → X} {k : ℕ}
    (hg₁ : Integrable (fun x ↦ seriesCoeff k (functionalStarIntegrand K φ f g₁ x y))
      (prodMeas d μ))
    (hg₂ : Integrable (fun x ↦ seriesCoeff k (functionalStarIntegrand K φ f g₂ x y))
      (prodMeas d μ)) :
    seriesCoeff k (functionalFieldStar μ K f (g₁ + g₂) φ y) =
      seriesCoeff k (functionalFieldStar μ K f g₁ φ y) +
        seriesCoeff k (functionalFieldStar μ K f g₂ φ y) := by
  simp only [seriesCoeff_functionalFieldStar, functionalStarIntegrand_def, fieldSlice_add,
    seriesCoeff_fieldStarPointwise_add_right]; exact integral_add hg₁ hg₂
theorem functionalFieldStar_smul_left [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (c : ℝ) (f g : FieldDensity I X d) (φ : ScalarField I X)
    (y : Fin d → X) :
    functionalFieldStar μ K (c • f) g φ y = c • functionalFieldStar μ K f g φ y :=
  powerSeries_ext_seriesCoeff fun k ↦ by
    simp only [seriesCoeff_functionalFieldStar, functionalStarIntegrand_def, fieldSlice_smul,
      seriesCoeff_fieldStarPointwise_smul_left, seriesCoeff_smul, smul_eq_mul, integral_const_mul]
theorem functionalFieldStar_smul_right [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (c : ℝ) (f g : FieldDensity I X d) (φ : ScalarField I X)
    (y : Fin d → X) :
    functionalFieldStar μ K f (c • g) φ y = c • functionalFieldStar μ K f g φ y :=
  powerSeries_ext_seriesCoeff fun k ↦ by
    simp only [seriesCoeff_functionalFieldStar, functionalStarIntegrand_def, fieldSlice_smul,
      seriesCoeff_fieldStarPointwise_smul_right, seriesCoeff_smul, smul_eq_mul,
      integral_const_mul]

theorem functionalPoissonBracket_add_left [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : FieldPropagator I X) {f₁ f₂ g : FieldDensity I X d} {φ : ScalarField I X}
    (hf₁ : Integrable (Function.uncurry (functionalPoissonIntegrand K φ f₁ g))
      ((prodMeas d μ).prod (prodMeas d μ)))
    (hf₂ : Integrable (Function.uncurry (functionalPoissonIntegrand K φ f₂ g))
      ((prodMeas d μ).prod (prodMeas d μ))) :
    functionalPoissonBracket μ K (f₁ + f₂) g φ =
      functionalPoissonBracket μ K f₁ g φ + functionalPoissonBracket μ K f₂ g φ := by
  simp only [functionalPoissonBracket_def, functionalPoissonIntegrand_def, fieldSlice_add,
    fieldPoissonBracketPointwise_add_left]; exact integral_integral_add hf₁ hf₂
theorem functionalPoissonBracket_add_right [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : FieldPropagator I X) {f g₁ g₂ : FieldDensity I X d} {φ : ScalarField I X}
    (hg₁ : Integrable (Function.uncurry (functionalPoissonIntegrand K φ f g₁))
      ((prodMeas d μ).prod (prodMeas d μ)))
    (hg₂ : Integrable (Function.uncurry (functionalPoissonIntegrand K φ f g₂))
      ((prodMeas d μ).prod (prodMeas d μ))) :
    functionalPoissonBracket μ K f (g₁ + g₂) φ =
      functionalPoissonBracket μ K f g₁ φ + functionalPoissonBracket μ K f g₂ φ := by
  simp only [functionalPoissonBracket_def, functionalPoissonIntegrand_def, fieldSlice_add,
    fieldPoissonBracketPointwise_add_right]; exact integral_integral_add hg₁ hg₂
theorem functionalPoissonBracket_smul_left [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (c : ℝ) (f g : FieldDensity I X d) (φ : ScalarField I X) :
    functionalPoissonBracket μ K (c • f) g φ = c * functionalPoissonBracket μ K f g φ := by
  simp only [functionalPoissonBracket_def, functionalPoissonIntegrand_def, fieldSlice_smul,
    fieldPoissonBracketPointwise_smul_left, integral_const_mul]
theorem functionalPoissonBracket_smul_right [MeasurableSpace X] (μ : Measure X)
    (K : FieldPropagator I X) (c : ℝ) (f g : FieldDensity I X d) (φ : ScalarField I X) :
    functionalPoissonBracket μ K f (c • g) φ = c * functionalPoissonBracket μ K f g φ := by
  simp only [functionalPoissonBracket_def, functionalPoissonIntegrand_def, fieldSlice_smul,
    fieldPoissonBracketPointwise_smul_right, integral_const_mul]

end Functionals

/-! ### Non-Vacuity Witness on `X = ℝ`, `d = 2`, `μ = volume` -/

section NonVacuityWitness

open MeasureTheory

/-- Smooth Gaussian scalar field `φ(x) = exp(-x^2)` on `ℝ`. -/
noncomputable def witnessField : ScalarField 𝓘(ℝ, ℝ) ℝ :=
  ⟨fun x ↦ Real.exp (-(x ^ 2)), by
    rw [contMDiff_iff_contDiff]; exact Real.contDiff_exp.comp (contDiff_id.pow 2).neg⟩
@[simp] theorem witnessField_apply (x : ℝ) : witnessField x = Real.exp (-(x ^ 2)) := by rfl

/-- Symmetric smooth Gaussian propagator `K_sym(x, y) = exp(-x^2 - y^2)` on `ℝ × ℝ`. -/
noncomputable def witnessSymProp : FieldPropagator 𝓘(ℝ, ℝ) ℝ :=
  ⟨fun z ↦ Real.exp (-(z.1 ^ 2) - z.2 ^ 2), Real.contDiff_exp.comp_contMDiff
    (((contDiff_id.pow 2).neg.comp_contMDiff contMDiff_fst).sub
      ((contDiff_id.pow 2).comp_contMDiff contMDiff_snd))⟩
@[simp] theorem witnessSymProp_apply (x y : ℝ) :
    witnessSymProp (x, y) = Real.exp (-(x ^ 2) - y ^ 2) := by rfl
theorem witnessSymProp_symm (a b : ℝ) : witnessSymProp (a, b) = witnessSymProp (b, a) := by
  simp only [witnessSymProp_apply]; ring_nf

/-- Asymmetric smooth Gaussian propagator `K_asym(x, y) = exp(-x^2 - 2 y^2)` on `ℝ × ℝ`. -/
noncomputable def witnessAsymProp : FieldPropagator 𝓘(ℝ, ℝ) ℝ :=
  ⟨fun z ↦ Real.exp (-(z.1 ^ 2) - 2 * z.2 ^ 2), Real.contDiff_exp.comp_contMDiff
    (((contDiff_id.pow 2).neg.comp_contMDiff contMDiff_fst).sub
      (contMDiff_const.mul ((contDiff_id.pow 2).comp_contMDiff contMDiff_snd)))⟩
@[simp] theorem witnessAsymProp_apply (x y : ℝ) :
    witnessAsymProp (x, y) = Real.exp (-(x ^ 2) - 2 * y ^ 2) := by rfl

/-- Parametric smooth Gaussian field density `exp(-(c₀ x_0^2 + c₁ x_1^2)) * y_a` for `d = 2`. -/
noncomputable def witnessDensity (c₀ c₁ : ℝ) (a : Fin 2) : FieldDensity 𝓘(ℝ, ℝ) ℝ 2 :=
  ⟨fun z ↦ Real.exp (-(c₀ * (z.1 0) ^ 2 + c₁ * (z.1 1) ^ 2)) * z.2 a,
    (Real.contDiff_exp.comp_contMDiff
      ((contMDiff_const.mul (((contMDiff_apply (i := (0 : Fin 2))).comp contMDiff_fst).pow 2)).add
        (contMDiff_const.mul
          (((contMDiff_apply (i := (1 : Fin 2))).comp contMDiff_fst).pow 2))).neg).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contMDiff.comp contMDiff_snd)⟩
@[simp] theorem witnessDensity_apply (c₀ c₁ : ℝ) (a : Fin 2) (x : Fin 2 → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    witnessDensity c₀ c₁ a (x, y) = Real.exp (-(c₀ * (x 0) ^ 2 + c₁ * (x 1) ^ 2)) * y a := by
  rfl

/-- Smooth field density `f_w(x, y) = exp(-(x_0^2 + x_1^2)) * y_0` for `d = 2`. -/
noncomputable def witnessDensityF : FieldDensity 𝓘(ℝ, ℝ) ℝ 2 := witnessDensity 1 1 0
@[simp] theorem witnessDensityF_apply (x : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    witnessDensityF (x, y) = Real.exp (-((x 0) ^ 2 + (x 1) ^ 2)) * y 0 := by
  simp [witnessDensityF]

/-- Smooth field density `g_w(x, y) = exp(-(x_0^2 + 2 x_1^2)) * y_1` for `d = 2`. -/
noncomputable def witnessDensityG : FieldDensity 𝓘(ℝ, ℝ) ℝ 2 := witnessDensity 1 2 1
@[simp] theorem witnessDensityG_apply (x : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    witnessDensityG (x, y) = Real.exp (-((x 0) ^ 2 + 2 * (x 1) ^ 2)) * y 1 := by
  simp [witnessDensityG]

private lemma norm_exp_nonpos_le_one {t : ℝ} (ht : t ≤ 0) : ‖Real.exp t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; exact ht

private lemma continuous_finTwo_exp (a b : ℝ) :
    Continuous fun x : Fin 2 → ℝ ↦ Real.exp (-(a * (x 0) ^ 2 + b * (x 1) ^ 2)) :=
  Real.continuous_exp.comp ((continuous_const.mul ((continuous_apply 0).pow 2)).add
    (continuous_const.mul ((continuous_apply 1).pow 2))).neg

private lemma norm_finTwo_exp (u : Fin 2 → ℝ) (a b : ℝ) :
    ‖Real.exp (-(a * (u 0) ^ 2 + b * (u 1) ^ 2))‖ =
      Real.exp (-a * (u 0) ^ 2) * Real.exp (-b * (u 1) ^ 2) := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]; congr 1; ring

private lemma integrable_finTwo_gaussian (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : Fin 2 → ℝ ↦ Real.exp (-a * (x 0) ^ 2) * Real.exp (-b * (x 1) ^ 2))
      (prodMeas 2 (volume : Measure ℝ)) :=
  ((measurePreserving_finTwoArrow (volume : Measure ℝ)).integrable_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding).mpr
    ((integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq hb))

private lemma integral_finTwo_gaussian (a b : ℝ) :
    ∫ x : Fin 2 → ℝ, Real.exp (-a * (x 0) ^ 2) * Real.exp (-b * (x 1) ^ 2)
        ∂(prodMeas 2 (volume : Measure ℝ)) =
      Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / b) := by
  have heq := (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
    MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun z : ℝ × ℝ ↦ Real.exp (-a * z.1 ^ 2) * Real.exp (-b * z.2 ^ 2))
  simp only [MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo_apply] at heq
  rw [prodMeas, heq, integral_prod_mul (fun x : ℝ ↦ Real.exp (-a * x ^ 2))
    (fun y : ℝ ↦ Real.exp (-b * y ^ 2)), integral_gaussian, integral_gaussian]

private lemma witnessDensity_eval_eq (c₀ c₁ : ℝ) (a : Fin 2) (x : Fin 2 → ℝ) :
    witnessDensity c₀ c₁ a (x, fieldEval witnessField x) =
      Real.exp (-(c₀ * (x 0) ^ 2 + c₁ * (x 1) ^ 2) - (x a) ^ 2) := by
  simp only [witnessDensity_apply, fieldEval_apply, witnessField_apply, ← Real.exp_add]; rfl

/-- Integrability of `witnessDensityF` evaluated along `witnessField`. -/
theorem integrable_witnessDensityF_eval :
    Integrable (fun x : Fin 2 → ℝ ↦ witnessDensityF (x, fieldEval witnessField x))
      (prodMeas 2 (volume : Measure ℝ)) := by
  have hfun : (fun x : Fin 2 → ℝ ↦ witnessDensityF (x, fieldEval witnessField x)) =
      fun x ↦ Real.exp (-2 * (x 0) ^ 2) * Real.exp (-1 * (x 1) ^ 2) := funext fun x ↦ by
    rw [witnessDensityF, witnessDensity_eval_eq, ← Real.exp_add]; congr 1; ring
  rw [hfun]; exact integrable_finTwo_gaussian 2 1 two_pos one_pos

/-- Integrability of `witnessDensityG` evaluated along `witnessField`. -/
theorem integrable_witnessDensityG_eval :
    Integrable (fun x : Fin 2 → ℝ ↦ witnessDensityG (x, fieldEval witnessField x))
      (prodMeas 2 (volume : Measure ℝ)) := by
  have hfun : (fun x : Fin 2 → ℝ ↦ witnessDensityG (x, fieldEval witnessField x)) =
      fun x ↦ Real.exp (-1 * (x 0) ^ 2) * Real.exp (-3 * (x 1) ^ 2) := funext fun x ↦ by
    rw [witnessDensityG, witnessDensity_eval_eq, ← Real.exp_add]; congr 1; ring
  rw [hfun]; exact integrable_finTwo_gaussian 1 3 one_pos (by norm_num)

private lemma fieldSlice_witnessDensity (c₀ c₁ : ℝ) (a : Fin 2) (x : Fin 2 → ℝ) :
    fieldSlice (witnessDensity c₀ c₁ a) x =
      Real.exp (-(c₀ * (x 0) ^ 2 + c₁ * (x 1) ^ 2)) • coordFun (d := 2) a := by
  ext y; simp [fieldSlice_apply, witnessDensity_apply]

private lemma partialDerivSmoothList_coordFun_eq_zero {d : ℕ} (a : Fin d) :
    ∀ (l : List (Fin d)), 2 ≤ l.length → partialDerivSmoothList l (coordFun a) = 0
  | [], h => by simp at h
  | [_], h => by simp at h
  | [i, j], _ => by
    simp only [partialDerivSmoothList_cons, partialDerivSmoothList_nil,
      partialDerivSmooth_coordFun]; split_ifs <;> simp
  | _ :: j :: k :: rest, _ => by
    have ih := partialDerivSmoothList_coordFun_eq_zero a (j :: k :: rest) (by simp)
    simp only [partialDerivSmoothList_cons] at ih ⊢; rw [ih, map_zero]

private lemma norm_partialDerivSmoothList_coordFun_le_one {d : ℕ} (a : Fin d)
    (l : List (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (hu : ∀ i, |u i| ≤ 1) :
    ‖partialDerivSmoothList l (coordFun a) ⟨u, trivial⟩‖ ≤ 1 := by
  match l with
  | [] => simpa [Real.norm_eq_abs] using hu a
  | [i] =>
    simp only [partialDerivSmoothList_singleton, partialDerivSmooth_coordFun]; split_ifs <;> simp
  | i :: j :: rest =>
    rw [partialDerivSmoothList_coordFun_eq_zero a (i :: j :: rest) (by simp)]; simp

private lemma integrable_witnessStar_gen (K : FieldPropagator 𝓘(ℝ, ℝ) ℝ)
    (hK : ∀ u v : ℝ, ‖K (u, v)‖ ≤ 1) {c₀ c₁ d₀ d₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (a b : Fin 2) (k : ℕ) :
    Integrable (Function.uncurry fun x y : Fin 2 → ℝ ↦
        seriesCoeff k (functionalStarIntegrand K witnessField
          (witnessDensity c₀ c₁ a) (witnessDensity d₀ d₁ b) x y))
      ((prodMeas 2 (volume : Measure ℝ)).prod (prodMeas 2 (volume : Measure ℝ))) := by
  let wf : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (-c₀ * (x 0) ^ 2) * Real.exp (-c₁ * (x 1) ^ 2)
  let wg : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.exp (-d₀ * (y 0) ^ 2) * Real.exp (-d₁ * (y 1) ^ 2)
  let C : ℝ := (k.factorial : ℝ)⁻¹ * (Fintype.card (Fin k → Fin 2 × Fin 2) : ℝ)
  have hdom : Integrable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ C * (wf z.1 * wg z.2))
      ((prodMeas 2 (volume : Measure ℝ)).prod (prodMeas 2 (volume : Measure ℝ))) :=
    ((integrable_finTwo_gaussian c₀ c₁ hc₀ hc₁).mul_prod
      (integrable_finTwo_gaussian d₀ d₁ hd₀ hd₁)).const_mul C
  have hc_eval : Continuous (fieldEval (d := 2) witnessField) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous).comp
      (continuous_pi fun i ↦ witnessField.contMDiff.continuous.comp (continuous_apply i))
  have hcont : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      seriesCoeff k (functionalStarIntegrand K witnessField
        (witnessDensity c₀ c₁ a) (witnessDensity d₀ d₁ b) z.1 z.2) := by
    simp_rw [functionalStarIntegrand_def, seriesCoeff_fieldStarPointwise_eq_sum,
      fieldSlice_witnessDensity, map_smul, smul_apply, smul_eq_mul]
    refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
    exact ((continuous_finsetProd _ fun r _ ↦ K.contMDiff.continuous.comp
      (((continuous_apply (p r).1).comp continuous_fst).prodMk
        ((continuous_apply (p r).2).comp continuous_snd))).mul
      (((continuous_finTwo_exp c₀ c₁).comp continuous_fst).mul
        ((partialDerivSmoothList _ (coordFun a)).continuous.comp
          ((hc_eval.comp continuous_fst).subtype_mk _)))).mul
      (((continuous_finTwo_exp d₀ d₁).comp continuous_snd).mul
        ((partialDerivSmoothList _ (coordFun b)).continuous.comp
          ((hc_eval.comp continuous_snd).subtype_mk _)))
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.uncurry]
  rw [functionalStarIntegrand_def, seriesCoeff_fieldStarPointwise_eq_sum]
  simp_rw [fieldSlice_witnessDensity, map_smul, smul_apply, smul_eq_mul]
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hfield_le : ∀ (u : Fin 2 → ℝ) (i : Fin 2), |fieldEval witnessField u i| ≤ 1 := fun u i ↦ by
    rw [fieldEval_apply, witnessField_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [sq_nonneg (u i)]
  have hterm (p : Fin k → Fin 2 × Fin 2) :
      ‖(∏ r : Fin k, K (z.1 (p r).1, z.2 (p r).2)) *
          (Real.exp (-(c₀ * (z.1 0) ^ 2 + c₁ * (z.1 1) ^ 2)) *
            (partialDerivSmoothList (List.ofFn fun r ↦ (p r).1) (coordFun a))
              ⟨fieldEval witnessField z.1, trivial⟩) *
          (Real.exp (-(d₀ * (z.2 0) ^ 2 + d₁ * (z.2 1) ^ 2)) *
            (partialDerivSmoothList (List.ofFn fun r ↦ (p r).2) (coordFun b))
              ⟨fieldEval witnessField z.2, trivial⟩)‖ ≤ wf z.1 * wg z.2 := by
    have hKprod : ‖∏ r : Fin k, K (z.1 (p r).1, z.2 (p r).2)‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ hK _ _
    have hfa : ‖Real.exp (-(c₀ * (z.1 0) ^ 2 + c₁ * (z.1 1) ^ 2)) *
        (partialDerivSmoothList (List.ofFn fun r ↦ (p r).1) (coordFun a))
          ⟨fieldEval witnessField z.1, trivial⟩‖ ≤ wf z.1 := by
      rw [norm_mul, norm_finTwo_exp]
      exact mul_le_of_le_one_right (by positivity)
        (norm_partialDerivSmoothList_coordFun_le_one a _ _ (hfield_le z.1))
    have hgb : ‖Real.exp (-(d₀ * (z.2 0) ^ 2 + d₁ * (z.2 1) ^ 2)) *
        (partialDerivSmoothList (List.ofFn fun r ↦ (p r).2) (coordFun b))
          ⟨fieldEval witnessField z.2, trivial⟩‖ ≤ wg z.2 := by
      rw [norm_mul, norm_finTwo_exp]
      exact mul_le_of_le_one_right (by positivity)
        (norm_partialDerivSmoothList_coordFun_le_one b _ _ (hfield_le z.2))
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul hKprod hfa (norm_nonneg _) zero_le_one) hgb (norm_nonneg _)
      (by dsimp only [wf]; positivity)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ hterm p))
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  dsimp only [C]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Integrability of every `k`-th star-product integrand for `witnessSymProp`. -/
theorem integrable_witnessStar_sym (k : ℕ) :
    Integrable (Function.uncurry fun x y : Fin 2 → ℝ ↦
        seriesCoeff k (functionalStarIntegrand witnessSymProp witnessField
          witnessDensityF witnessDensityG x y))
      ((prodMeas 2 (volume : Measure ℝ)).prod (prodMeas 2 (volume : Measure ℝ))) :=
  integrable_witnessStar_gen witnessSymProp
    (fun a b ↦ norm_exp_nonpos_le_one (by nlinarith [sq_nonneg a, sq_nonneg b]))
    one_pos one_pos one_pos two_pos 0 1 k

/-- Integrability of every `k`-th star-product integrand for `witnessAsymProp`. -/
theorem integrable_witnessStar_asym (k : ℕ) :
    Integrable (Function.uncurry fun x y : Fin 2 → ℝ ↦
        seriesCoeff k (functionalStarIntegrand witnessAsymProp witnessField
          witnessDensityF witnessDensityG x y))
      ((prodMeas 2 (volume : Measure ℝ)).prod (prodMeas 2 (volume : Measure ℝ))) :=
  integrable_witnessStar_gen witnessAsymProp
    (fun a b ↦ norm_exp_nonpos_le_one (by nlinarith [sq_nonneg a, sq_nonneg b]))
    one_pos one_pos one_pos two_pos 0 1 k

private lemma integrable_witnessStar_asym_rev (k : ℕ) :
    Integrable (Function.uncurry fun x y : Fin 2 → ℝ ↦
        seriesCoeff k (functionalStarIntegrand witnessAsymProp witnessField
          witnessDensityG witnessDensityF x y))
      ((prodMeas 2 (volume : Measure ℝ)).prod (prodMeas 2 (volume : Measure ℝ))) :=
  integrable_witnessStar_gen witnessAsymProp
    (fun a b ↦ norm_exp_nonpos_le_one (by nlinarith [sq_nonneg a, sq_nonneg b]))
    one_pos two_pos one_pos one_pos 1 0 k

/-- Integrability of the Poisson-bracket integrand for `witnessAsymProp`. -/
theorem integrable_witnessPoisson_asym :
    Integrable (Function.uncurry (functionalPoissonIntegrand witnessAsymProp witnessField
      witnessDensityF witnessDensityG))
      ((prodMeas 2 (volume : Measure ℝ)).prod (prodMeas 2 (volume : Measure ℝ))) := by
  have heq : Function.uncurry (functionalPoissonIntegrand witnessAsymProp witnessField
      witnessDensityF witnessDensityG) = fun z ↦
        seriesCoeff 1 (functionalStarIntegrand witnessAsymProp witnessField
          witnessDensityF witnessDensityG z.1 z.2) -
        seriesCoeff 1 (functionalStarIntegrand witnessAsymProp witnessField
          witnessDensityG witnessDensityF z.2 z.1) :=
    funext fun ⟨x, y⟩ ↦ functionalPoissonIntegrand_eq_star_sub witnessAsymProp witnessField
      witnessDensityF witnessDensityG x y
  rw [heq]; exact (integrable_witnessStar_asym 1).sub (integrable_witnessStar_asym_rev 1).swap

/-- Non-vanishing of `fieldFunctional volume witnessDensityF witnessField`. -/
theorem fieldFunctional_witnessDensityF_ne_zero :
    fieldFunctional (volume : Measure ℝ) witnessDensityF witnessField ≠ 0 := by
  have hfun : (fun x : Fin 2 → ℝ ↦ witnessDensityF (x, fieldEval witnessField x)) =
      fun x ↦ Real.exp (-2 * (x 0) ^ 2) * Real.exp (-1 * (x 1) ^ 2) := funext fun x ↦ by
    rw [witnessDensityF, witnessDensity_eval_eq, ← Real.exp_add]; congr 1; ring
  rw [fieldFunctional_def, hfun, integral_finTwo_gaussian]; positivity

/-- Unconditional commutativity of `functionalStar volume witnessSymProp` on
`(witnessDensityF, witnessDensityG)` at all orders in `ℏ`. -/
theorem functionalStar_witnessSymProp_comm :
    functionalStar (volume : Measure ℝ) witnessSymProp witnessDensityF witnessDensityG
        witnessField =
      functionalStar (volume : Measure ℝ) witnessSymProp witnessDensityG witnessDensityF
        witnessField :=
  powerSeries_ext_seriesCoeff fun k ↦
    functionalStar_comm_of_symm (volume : Measure ℝ) witnessSymProp witnessSymProp_symm
      (integrable_witnessStar_sym k)

/-- Non-vanishing of `functionalPoissonBracket volume witnessAsymProp` on
`(witnessDensityF, witnessDensityG)`. -/
theorem functionalPoissonBracket_witnessAsymProp_ne_zero :
    functionalPoissonBracket (volume : Measure ℝ) witnessAsymProp witnessDensityF witnessDensityG
        witnessField ≠ 0 := by
  have hint_fn (x y : Fin 2 → ℝ) :
      functionalPoissonIntegrand witnessAsymProp witnessField witnessDensityF witnessDensityG
        x y = (Real.exp (-2 * (x 0) ^ 2) * Real.exp (-1 * (x 1) ^ 2)) *
          (Real.exp (-1 * (y 0) ^ 2) * Real.exp (-4 * (y 1) ^ 2)) -
        (Real.exp (-3 * (x 0) ^ 2) * Real.exp (-1 * (x 1) ^ 2)) *
          (Real.exp (-1 * (y 0) ^ 2) * Real.exp (-3 * (y 1) ^ 2)) := by
    rw [functionalPoissonIntegrand_def, fieldPoissonBracketPointwise_def]
    simp only [witnessDensityF, witnessDensityG, fieldSlice_witnessDensity, map_smul,
      partialDerivSmooth_coordFun, smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, one_apply, zero_apply,
      witnessAsymProp_apply, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    rw [sub_mul, sub_mul]; simp_rw [← Real.exp_add]
    exact congr (congrArg HSub.hSub (congrArg Real.exp (by ring))) (congrArg Real.exp (by ring))
  simp_rw [functionalPoissonBracket_def, hint_fn]
  have hA := (integrable_finTwo_gaussian 2 1 two_pos one_pos).mul_prod
    (integrable_finTwo_gaussian 1 4 one_pos (by norm_num))
  have hB := (integrable_finTwo_gaussian 3 1 (by norm_num) one_pos).mul_prod
    (integrable_finTwo_gaussian 1 3 one_pos (by norm_num))
  have hsub := integral_integral_sub hA hB; dsimp only [Function.uncurry] at hsub
  rw [hsub, integral_integral hA, integral_integral hB,
    integral_prod_mul (fun x : Fin 2 → ℝ ↦ Real.exp (-2 * (x 0) ^ 2) * Real.exp (-1 * (x 1) ^ 2))
      (fun y : Fin 2 → ℝ ↦ Real.exp (-1 * (y 0) ^ 2) * Real.exp (-4 * (y 1) ^ 2)),
    integral_prod_mul (fun x : Fin 2 → ℝ ↦ Real.exp (-3 * (x 0) ^ 2) * Real.exp (-1 * (x 1) ^ 2))
      (fun y : Fin 2 → ℝ ↦ Real.exp (-1 * (y 0) ^ 2) * Real.exp (-3 * (y 1) ^ 2)),
    integral_finTwo_gaussian 2 1, integral_finTwo_gaussian 1 4,
    integral_finTwo_gaussian 3 1, integral_finTwo_gaussian 1 3]
  intro heq
  have hpi_ne : Real.sqrt (Real.pi / 1) * Real.sqrt (Real.pi / 1) ≠ 0 := by positivity
  have hfac : Real.sqrt (Real.pi / 1) * Real.sqrt (Real.pi / 1) *
      (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 4) -
        Real.sqrt (Real.pi / 3) * Real.sqrt (Real.pi / 3)) = 0 := by linear_combination heq
  have hsub' : Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 4) =
      Real.sqrt (Real.pi / 3) * Real.sqrt (Real.pi / 3) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpi_ne)
  have hsq := congrArg (· ^ 2) hsub'
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at hsq
  have hpi : 0 < Real.pi := Real.pi_pos; nlinarith

/-- Noncommutativity of the functional star product for the asymmetric propagator
`witnessAsymProp`. -/
theorem functionalStar_witnessAsymProp_noncomm :
    functionalStar (volume : Measure ℝ) witnessAsymProp witnessDensityF witnessDensityG
        witnessField ≠
      functionalStar (volume : Measure ℝ) witnessAsymProp witnessDensityG witnessDensityF
        witnessField := by
  intro hcomm; have h1 := congrArg (seriesCoeff 1) hcomm
  rw [← sub_eq_zero, ← functionalPoissonBracket_eq_star_sub (volume : Measure ℝ) witnessAsymProp
    (integrable_witnessStar_asym 1) (integrable_witnessStar_asym_rev 1)] at h1
  exact functionalPoissonBracket_witnessAsymProp_ne_zero h1

end NonVacuityWitness

end Papers.arxiv_1908_09666
