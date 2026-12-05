module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_1908_09666.FunctionStar

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Properties of Star Products at the Level of Functions

This module formalizes the structural properties in Section 2.2 of `arXiv:1908.09666v4`:
- Commutativity of `FormalStarSeries (starCoeffs K)` and `ordinaryStar K` iff `K` is symmetric
  (Proposition 2.1, `starCoeffs_comm_of_isSymm`, `commute_formalStarSeries_iff_isSymm`).
- The tensor and ordinary Poisson brackets `{f(x), g(y)}_K` and `{f, g}_K` (Eq. (2.10),
  `main.tex`, lines 587–604), identification with `FormalStarSeries.starPoissonBracket`,
  `IsPoissonBracket`, and the three-variable tensor Jacobi identity (`tensorPoissonBracket_jacobi`).
- Multi-factor tensor star product `multiTensorStar` and its pointwise-multiplication equivalence
  with iterated `FormalStarSeries` multiplication (Proposition 2.2, Eq. (2.11)).
- Change of propagator matrix `tensorStar_change_propagator` and the gauge `𝒜`-algebra equivalence
  `starEquiv` when `K - K'` is symmetric (Theorem 2.1, Eq. (2.12)).

## Main declarations
- `Papers.arxiv_1908_09666.starCoeffs_comm_of_isSymm`,
  `commute_formalStarSeries_iff_isSymm`, `commute_ordinaryStar_ofSmoothFun_iff_isSymm`
- `Papers.arxiv_1908_09666.tensorPoissonBracket`, `poissonBracket`,
  `poissonBracket_eq_starPoissonBracket`, `isPoissonBracket_poissonBracket`,
  `nestedTensorPoissonBracket`, `tensorPoissonBracket_jacobi`
- `Papers.arxiv_1908_09666.multiTensorStar`, `mapSeries_tensorMul_multiTensorStar`,
  `mapSeries_tensorMul_multiTensorStar_foldl`
- `Papers.arxiv_1908_09666.tensorStar_change_propagator`, `diffGaugeOp`,
  `propagatorChangeEquiv`, `starEquiv`

## Source correspondence
- Section 2.2 (`main.tex`, lines 582–645): Proposition 2.1, Poisson bracket and Jacobi identity
  (Eq. (2.10)), Proposition 2.2 (Eq. (2.11)), Theorem 2.1 (Eq. (2.12)), and Remark 2.4.
-/

public section

namespace Papers.arxiv_1908_09666

open scoped TensorProduct Papers.arxiv_1908_09666
open TopologicalSpace

section FunctionStarProps

variable {d : ℕ} {𝒜 : Type*} [CommRing 𝒜] [Algebra ℝ 𝒜]

/-! ### Commutativity Criterion (Proposition 2.1) -/

private lemma evalAt_zero_starCoeffs_one_coord (K : Matrix (Fin d) (Fin d) 𝒜) (a b : Fin d) :
    evalAt (𝒜 := 𝒜) 0 (starCoeffs K 1 (ofSmoothFun (coordFun a)) (ofSmoothFun (coordFun b))) =
      K a b := by
  rw [starCoeffs_one_apply]
  simp only [partialDeriv_coordFun, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true })
  · intro u _ hua; exact Finset.sum_eq_zero fun v _ ↦ by simp [hua]
  · exact fun h ↦ (h (Finset.mem_univ a)).elim

/-- When the propagator matrix `K` is symmetric, every bidifferential star-product cochain
`starCoeffs K k` is symmetric in its two function arguments (Proposition 2.1). -/
theorem starCoeffs_comm_of_isSymm (K : Matrix (Fin d) (Fin d) 𝒜) (hK : K.IsSymm) (k : ℕ)
    (f g : SmoothFunAlg d 𝒜) : starCoeffs K k f g = starCoeffs K k g f := by
  let S : TensorSmooth d 𝒜 1 ⊗[𝒜] TensorSmooth d 𝒜 1 →ₗ[𝒜]
      TensorSmooth d 𝒜 1 ⊗[𝒜] TensorSmooth d 𝒜 1 :=
    (TensorProduct.comm 𝒜 (TensorSmooth d 𝒜 1) (TensorSmooth d 𝒜 1)).toLinearMap
  have hS_biv : S.comp (bivectorOp (m := 1) (n := 1) K) =
      (bivectorOp (m := 1) (n := 1) K).comp S := by
    apply TensorProduct.ext'; intro X Y
    simp only [LinearMap.comp_apply, S, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      bivectorOp_tmul, map_sum, map_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hK.apply j i]
  have hS_pow : ∀ m : ℕ, S (((bivectorOp (m := 1) (n := 1) K) ^ m)
      (ofTensor1 f ⊗ₜ[𝒜] ofTensor1 g)) =
      ((bivectorOp (m := 1) (n := 1) K) ^ m) (ofTensor1 g ⊗ₜ[𝒜] ofTensor1 f) := by
    intro m; induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change S ((bivectorOp K) ((bivectorOp K ^ m) (ofTensor1 f ⊗ₜ[𝒜] ofTensor1 g))) =
        (bivectorOp K) ((bivectorOp K ^ m) (ofTensor1 g ⊗ₜ[𝒜] ofTensor1 f))
      rw [← LinearMap.comp_apply S, hS_biv, LinearMap.comp_apply, ih]
  have hS_mul : ∀ T : TensorSmooth d 𝒜 1 ⊗[𝒜] TensorSmooth d 𝒜 1,
      tensorMul (tensorSplitEquiv 1 1 (S T)) = tensorMul (tensorSplitEquiv 1 1 T) := fun T ↦ by
    induction T using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul X Y =>
      simp only [S, LinearEquiv.coe_coe, TensorProduct.comm_tmul, tensorMul_tensorSplitEquiv]
      exact mul_comm (tensorMul Y) (tensorMul X)
  rw [starCoeffs_apply, starCoeffs_apply, ← hS_pow k, hS_mul]

/-- The formal star algebra `FormalStarSeries (starCoeffs K)` is commutative if and only if the
propagator matrix `K` is symmetric (Proposition 2.1). -/
theorem commute_formalStarSeries_iff_isSymm (K : Matrix (Fin d) (Fin d) 𝒜) :
    (∀ f g : FormalStarSeries (starCoeffs K), f * g = g * f) ↔ K.IsSymm := by
  constructor
  · intro hcomm
    refine Matrix.IsSymm.ext fun j i ↦ ?_
    have h1 := congrArg (fun s : FormalStarSeries (starCoeffs K) ↦ s.coeff 1)
      (hcomm (FormalStarSeries.constLinear (starCoeffs K) (ofSmoothFun (coordFun i)))
        (FormalStarSeries.constLinear (starCoeffs K) (ofSmoothFun (coordFun j))))
    have hc (a b : SmoothFunAlg d 𝒜) :
        (FormalStarSeries.constLinear (starCoeffs K) a *
          FormalStarSeries.constLinear (starCoeffs K) b).coeff 1 = starCoeffs K 1 a b := by
      have := congrArg (seriesCoeff 1) (ordinaryStar_eq_toPowerSeries_constLinear_mul K a b)
      rwa [seriesCoeff_ordinaryStar, seriesCoeff_eq_coeff, ← FormalStarSeries.coeff_def,
        eq_comm] at this
    rw [hc, hc] at h1
    have hev := congrArg (evalAt (𝒜 := 𝒜) 0) h1
    rwa [evalAt_zero_starCoeffs_one_coord, evalAt_zero_starCoeffs_one_coord] at hev
  · intro hK f g
    apply FormalStarSeries.ext_coeff; intro n
    rw [FormalStarSeries.coeff_mul, FormalStarSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ starCoeffs K p.1 (f.coeff a)
        (g.coeff b)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ starCoeffs K p.1 (g.coeff a)
        (f.coeff b)),
      ← Finset.sum_range_reflect (fun a ↦ starCoeffs K p.1 (g.coeff a) (f.coeff (p.2 - a)))
        (p.2 + 1)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hap : a ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [show p.2 + 1 - 1 - a = p.2 - a by omega, Nat.sub_sub_self hap,
      starCoeffs_comm_of_isSymm K hK]

/-- Commutativity of `ordinaryStar K` on `C^∞(ℝ^d)` is equivalent to symmetry of `K`
(Proposition 2.1). -/
theorem commute_ordinaryStar_ofSmoothFun_iff_isSymm (K : Matrix (Fin d) (Fin d) 𝒜) :
    (∀ f g : SmoothFun d,
      ordinaryStar K (ofSmoothFun f) (ofSmoothFun g) =
        ordinaryStar K (ofSmoothFun g) (ofSmoothFun f)) ↔ K.IsSymm := by
  constructor
  · intro h
    refine Matrix.IsSymm.ext fun j i ↦ ?_
    have h1 := congrArg (seriesCoeff 1) (h (coordFun i) (coordFun j))
    rw [seriesCoeff_ordinaryStar, seriesCoeff_ordinaryStar] at h1
    have hev := congrArg (evalAt (𝒜 := 𝒜) 0) h1
    rwa [evalAt_zero_starCoeffs_one_coord, evalAt_zero_starCoeffs_one_coord] at hev
  · intro hK f g
    exact powerSeries_ext_seriesCoeff fun k ↦ by
      rw [seriesCoeff_ordinaryStar, seriesCoeff_ordinaryStar, starCoeffs_comm_of_isSymm K hK]

/-! ### Tensor and Ordinary Poisson Brackets (Eq. (2.10), `main.tex`, lines 587–604) -/

/-- The tensor Poisson bracket `{f(x), g(y)}_K = ∑_{i ≠ j} (K_{ij} - K_{ji}) ∂_i f ⊗ ∂_j g`
valued in `SmoothFunAlg d 𝒜 ⊗[𝒜] SmoothFunAlg d 𝒜` (Eq. (2.10)). -/
noncomputable def tensorPoissonBracket (K : Matrix (Fin d) (Fin d) 𝒜) :
    SmoothFunAlg d 𝒜 →ₗ[𝒜] SmoothFunAlg d 𝒜 →ₗ[𝒜]
      (SmoothFunAlg d 𝒜 ⊗[𝒜] SmoothFunAlg d 𝒜) :=
  ∑ i : Fin d, ∑ j : Fin d, (K i j - K j i) •
    ((TensorProduct.mk 𝒜 (SmoothFunAlg d 𝒜) (SmoothFunAlg d 𝒜)).compl₁₂
      (partialDeriv i) (partialDeriv j))

theorem tensorPoissonBracket_apply (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜) :
    tensorPoissonBracket K f g =
      ∑ i : Fin d, ∑ j : Fin d,
        (K i j - K j i) • (partialDeriv i f ⊗ₜ[𝒜] partialDeriv j g) := by
  simp [tensorPoissonBracket]

/-- The tensor Poisson bracket agrees with the sum restricted to `i ≠ j` (Eq. (2.10)). -/
theorem tensorPoissonBracket_apply_filter_ne (K : Matrix (Fin d) (Fin d) 𝒜)
    (f g : SmoothFunAlg d 𝒜) :
    tensorPoissonBracket K f g =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
        (K p.1 p.2 - K p.2 p.1) • (partialDeriv p.1 f ⊗ₜ[𝒜] partialDeriv p.2 g) := by
  rw [tensorPoissonBracket_apply, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rfl
  · obtain rfl : i = j := not_ne_iff.mp h; simp

/-- The ordinary Poisson bracket `{f, g}_K = ∑_{i,j} (K_{ij} - K_{ji}) ∂_i f · ∂_j g`
(Eq. (2.10), `main.tex`, lines 589–595). -/
noncomputable def poissonBracket (K : Matrix (Fin d) (Fin d) 𝒜) :
    SmoothFunAlg d 𝒜 →ₗ[𝒜] SmoothFunAlg d 𝒜 →ₗ[𝒜] SmoothFunAlg d 𝒜 :=
  (tensorPoissonBracket K).compr₂ (LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜))

@[simp]
theorem poissonBracket_apply (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜) :
    poissonBracket K f g =
      ∑ i : Fin d, ∑ j : Fin d,
        (K i j - K j i) • (partialDeriv i f * partialDeriv j g) := by
  simp [poissonBracket, tensorPoissonBracket_apply, map_sum, map_smul]

/-- `poissonBracket K` coincides with `FormalStarSeries.starPoissonBracket (starCoeffs K)`. -/
theorem poissonBracket_eq_starPoissonBracket (K : Matrix (Fin d) (Fin d) 𝒜) :
    poissonBracket K = FormalStarSeries.starPoissonBracket (starCoeffs K) := by
  apply LinearMap.ext; intro f; apply LinearMap.ext; intro g
  rw [poissonBracket_apply, FormalStarSeries.starPoissonBracket_apply, starCoeffs_one_apply,
    starCoeffs_one_apply]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, mul_comm (partialDeriv j g)]

/-- `poissonBracket K` is an algebraic Poisson bracket on `SmoothFunAlg d 𝒜`. -/
theorem isPoissonBracket_poissonBracket (K : Matrix (Fin d) (Fin d) 𝒜) :
    LinearMap.IsPoissonBracket (poissonBracket K) := by
  rw [poissonBracket_eq_starPoissonBracket]
  exact FormalStarSeries.isPoissonBracket_starPoissonBracket

theorem poissonBracket_leibniz_left (K : Matrix (Fin d) (Fin d) 𝒜) (f g h : SmoothFunAlg d 𝒜) :
    poissonBracket K (f * g) h = f * poissonBracket K g h + poissonBracket K f h * g :=
  (isPoissonBracket_poissonBracket K).leibniz_left f g h

theorem tensorPoissonBracket_skew (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜) :
    TensorProduct.comm 𝒜 (SmoothFunAlg d 𝒜) (SmoothFunAlg d 𝒜) (tensorPoissonBracket K f g) =
      -tensorPoissonBracket K g f := by
  simp only [tensorPoissonBracket_apply, map_sum, map_smul, TensorProduct.comm_tmul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [← neg_smul, neg_sub]

theorem tensorPoissonBracket_deriv_right (K : Matrix (Fin d) (Fin d) 𝒜)
    (f g h : SmoothFunAlg d 𝒜) :
    tensorPoissonBracket K f (g * h) =
      LinearMap.mulLeft 𝒜 ((1 : SmoothFunAlg d 𝒜) ⊗ₜ[𝒜] g) (tensorPoissonBracket K f h) +
        LinearMap.mulRight 𝒜 ((1 : SmoothFunAlg d 𝒜) ⊗ₜ[𝒜] h) (tensorPoissonBracket K f g) := by
  simp only [tensorPoissonBracket_apply, partialDeriv_mul, TensorProduct.tmul_add, smul_add,
    Finset.sum_add_distrib, map_sum, map_smul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [add_comm]

theorem tensorPoissonBracket_deriv_left (K : Matrix (Fin d) (Fin d) 𝒜)
    (f g h : SmoothFunAlg d 𝒜) :
    tensorPoissonBracket K (f * g) h =
      LinearMap.mulLeft 𝒜 (f ⊗ₜ[𝒜] (1 : SmoothFunAlg d 𝒜)) (tensorPoissonBracket K g h) +
        LinearMap.mulRight 𝒜 (g ⊗ₜ[𝒜] (1 : SmoothFunAlg d 𝒜)) (tensorPoissonBracket K f h) := by
  simp only [tensorPoissonBracket_apply, partialDeriv_mul, TensorProduct.add_tmul, smul_add,
    Finset.sum_add_distrib, map_sum, map_smul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [add_comm]

/-- Three-variable tensor Poisson bracket `{{f(x), g(y)}, h(z)}_K` in `TensorSmooth d 𝒜 3`. -/
noncomputable def nestedTensorPoissonBracket (K : Matrix (Fin d) (Fin d) 𝒜)
    (f g h : SmoothFunAlg d 𝒜) : TensorSmooth d 𝒜 3 :=
  ∑ u : Fin d, ∑ v : Fin d, (K u v - K v u) •
    tensorSplitEquiv 2 1
      ((tensorSplitEquiv 1 1
        (TensorProduct.map ofTensor1.toLinearMap ofTensor1.toLinearMap
          ((LinearMap.rTensor (SmoothFunAlg d 𝒜) (partialDeriv u)) (tensorPoissonBracket K f g) +
            (LinearMap.lTensor (SmoothFunAlg d 𝒜) (partialDeriv u))
              (tensorPoissonBracket K f g))))
        ⊗ₜ[𝒜] ofTensor1 (partialDeriv v h))

private lemma nestedTensorPoissonBracket_expand (K : Matrix (Fin d) (Fin d) 𝒜)
    (f g h : SmoothFunAlg d 𝒜) :
    nestedTensorPoissonBracket K f g h =
      (∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, ∑ v : Fin d,
        ((K i j - K j i) * (K u v - K v u)) •
          ⨂ₜ[𝒜] k : Fin 3, ![partialDeriv u (partialDeriv i f), partialDeriv j g,
            partialDeriv v h] k) +
      (∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, ∑ v : Fin d,
        ((K i j - K j i) * (K u v - K v u)) •
          ⨂ₜ[𝒜] k : Fin 3, ![partialDeriv i f, partialDeriv u (partialDeriv j g),
            partialDeriv v h] k) := by
  have ht (a b c : SmoothFunAlg d 𝒜) :
      tensorSplitEquiv 2 1 ((tensorSplitEquiv 1 1 (ofTensor1 a ⊗ₜ[𝒜] ofTensor1 b)) ⊗ₜ[𝒜]
        ofTensor1 c) = ⨂ₜ[𝒜] k : Fin 3, ![a, b, c] k := by
    simp only [ofTensor1_apply, tensorSplitEquiv_tmul_tprod]
    congr 1; funext k; fin_cases k <;> rfl
  have hL (u v : Fin d) :
      tensorSplitEquiv 2 1 ((tensorSplitEquiv 1 1
        (TensorProduct.map ofTensor1.toLinearMap ofTensor1.toLinearMap
          ((LinearMap.rTensor (SmoothFunAlg d 𝒜) (partialDeriv u))
            (tensorPoissonBracket K f g)))) ⊗ₜ[𝒜] ofTensor1 (partialDeriv v h)) =
      ∑ i : Fin d, ∑ j : Fin d, (K i j - K j i) • ⨂ₜ[𝒜] k : Fin 3,
        ![partialDeriv u (partialDeriv i f), partialDeriv j g, partialDeriv v h] k := by
    simp only [tensorPoissonBracket_apply, map_sum, map_smul, LinearMap.rTensor_tmul,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.sum_tmul,
      ← TensorProduct.smul_tmul']
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ht]
  have hR (u v : Fin d) :
      tensorSplitEquiv 2 1 ((tensorSplitEquiv 1 1
        (TensorProduct.map ofTensor1.toLinearMap ofTensor1.toLinearMap
          ((LinearMap.lTensor (SmoothFunAlg d 𝒜) (partialDeriv u))
            (tensorPoissonBracket K f g)))) ⊗ₜ[𝒜] ofTensor1 (partialDeriv v h)) =
      ∑ i : Fin d, ∑ j : Fin d, (K i j - K j i) • ⨂ₜ[𝒜] k : Fin 3,
        ![partialDeriv i f, partialDeriv u (partialDeriv j g), partialDeriv v h] k := by
    simp only [tensorPoissonBracket_apply, map_sum, map_smul, LinearMap.lTensor_tmul,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.sum_tmul,
      ← TensorProduct.smul_tmul']
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ht]
  simp only [nestedTensorPoissonBracket, map_add, TensorProduct.add_tmul, smul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ congrArg _ (hL u v)]
    simp only [Finset.smul_sum, smul_smul]; rw [sum4_swap]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [mul_comm (K u v - K v u)]
  · rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ congrArg _ (hR u v)]
    simp only [Finset.smul_sum, smul_smul]; rw [sum4_swap]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [mul_comm (K u v - K v u)]

/-- Three-variable tensor Jacobi identity `{{f(x), g(y)}, h(z)}_K + cycles = 0` (`main.tex`,
lines 599–604). -/
theorem tensorPoissonBracket_jacobi (K : Matrix (Fin d) (Fin d) 𝒜) (f g h : SmoothFunAlg d 𝒜) :
    nestedTensorPoissonBracket K f g h +
      PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finRotate 3)
        (nestedTensorPoissonBracket K g h f) +
      PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finRotate 3).symm
        (nestedTensorPoissonBracket K h f g) = 0 := by
  have hrot1 (a b c : SmoothFunAlg d 𝒜) :
      PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finRotate 3)
        (⨂ₜ[𝒜] k : Fin 3, ![b, c, a] k) = ⨂ₜ[𝒜] k : Fin 3, ![a, b, c] k := by
    rw [PiTensorProduct.reindex_tprod]; congr 1; funext k; fin_cases k <;> rfl
  have hrot2 (a b c : SmoothFunAlg d 𝒜) :
      PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finRotate 3).symm
        (⨂ₜ[𝒜] k : Fin 3, ![c, a, b] k) = ⨂ₜ[𝒜] k : Fin 3, ![a, b, c] k := by
    rw [PiTensorProduct.reindex_tprod]; congr 1; funext k; fin_cases k <;> rfl
  let A (a b c : SmoothFunAlg d 𝒜) : TensorSmooth d 𝒜 3 :=
    ∑ p : (Fin d × Fin d) × (Fin d × Fin d),
      ((K p.1.1 p.1.2 - K p.1.2 p.1.1) * (K p.2.1 p.2.2 - K p.2.2 p.2.1)) •
        ⨂ₜ[𝒜] k : Fin 3, ![partialDeriv p.2.1 (partialDeriv p.1.1 a), partialDeriv p.1.2 b,
          partialDeriv p.2.2 c] k
  let B (a b c : SmoothFunAlg d 𝒜) : TensorSmooth d 𝒜 3 :=
    ∑ p : (Fin d × Fin d) × (Fin d × Fin d),
      ((K p.1.1 p.1.2 - K p.1.2 p.1.1) * (K p.2.1 p.2.2 - K p.2.2 p.2.1)) •
        ⨂ₜ[𝒜] k : Fin 3, ![partialDeriv p.1.1 a, partialDeriv p.2.1 (partialDeriv p.1.2 b),
          partialDeriv p.2.2 c] k
  have hswap (a b c : SmoothFunAlg d 𝒜) : B a b c =
      -∑ p : (Fin d × Fin d) × (Fin d × Fin d),
        ((K p.1.1 p.1.2 - K p.1.2 p.1.1) * (K p.2.1 p.2.2 - K p.2.2 p.2.1)) •
          ⨂ₜ[𝒜] k : Fin 3, ![partialDeriv p.2.2 a, partialDeriv p.2.1 (partialDeriv p.1.1 b),
            partialDeriv p.1.2 c] k := by
    dsimp only [B]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun ⟨(i, j), (u, v)⟩ ↦ ⟨(u, v), (j, i)⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ fun ⟨(i, j), (u, v)⟩ _ ↦ ?_
    · rintro ⟨⟨i₁, j₁⟩, ⟨u₁, v₁⟩⟩ _ ⟨⟨i₂, j₂⟩, ⟨u₂, v₂⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq; obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq; rfl
    · rintro ⟨⟨u, v⟩, ⟨j, i⟩⟩ _; exact ⟨⟨(i, j), (u, v)⟩, Finset.mem_univ _, rfl⟩
    · simp only [← neg_smul, partialDeriv_comm u j]; congr 1; ring
  have hB1 : B f g h = -PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finRotate 3)
      (A g h f) := by rw [hswap f g h]; simp only [A, map_sum, map_smul, hrot1]
  have hB2 : PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finRotate 3) (B g h f) =
      -PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finRotate 3).symm (A h f g) := by
    rw [hswap g h f]; simp only [A, map_sum, map_smul, map_neg, hrot1, hrot2]
  have hB3 : PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finRotate 3).symm (B h f g) =
      -A f g h := by rw [hswap h f g]; simp only [A, map_sum, map_smul, map_neg, hrot2]
  have hexp (a b c : SmoothFunAlg d 𝒜) :
      nestedTensorPoissonBracket K a b c = A a b c + B a b c := by
    rw [nestedTensorPoissonBracket_expand]; simp only [A, B, Fintype.sum_prod_type]
  rw [hexp f g h, hexp g h f, hexp h f g, map_add, map_add, hB1, hB2, hB3]; abel

/-! ### Multi-Factor Tensor Star Product (Proposition 2.2, Eq. (2.11)) -/

/-- The `m`-fold tensor-form star product `(f₁(x₁) ⋆_K ⋯ ⋆_K fₘ(xₘ))_⊗` defined via
`exp(∑_{i < j} 𝒦_{ij})` acting on `⨂ₜ i, f i` (Proposition 2.2, Eq. (2.11)). -/
noncomputable def multiTensorStar {m : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (f : Fin m → SmoothFunAlg d 𝒜) : PowerSeries (TensorSmooth d 𝒜 m) :=
  formalExp (∑ p ∈ upperPairs m, pairBivectorOp K p.1 p.2) (⨂ₜ[𝒜] i, f i)

private lemma multiTensorStar_succ (K : Matrix (Fin d) (Fin d) 𝒜) {m : ℕ}
    (f : Fin (m + 1) → SmoothFunAlg d 𝒜) :
    multiTensorStar K f =
      tensorStarSeries K (multiTensorStar K (fun i : Fin m ↦ f i.castSucc))
        (constSeries (ofTensor1 (f (Fin.last m)))) := by
  have hcast : ∀ i : Fin m, finSumFinEquiv (.inl i) = i.castSucc := fun i ↦ by
    ext; simp [finSumFinEquiv]
  have hlast : finSumFinEquiv (.inr (0 : Fin 1)) = Fin.last m := by ext; simp [finSumFinEquiv]
  have hsplit_tprod :
      tensorSplitEquiv m 1 ((⨂ₜ[𝒜] i, f i.castSucc) ⊗ₜ[𝒜] ofTensor1 (f (Fin.last m))) =
        ⨂ₜ[𝒜] i, f i := by
    rw [ofTensor1_apply, tensorSplitEquiv_tmul_tprod]
    congr 1; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [finSumFinEquiv_symm_last]
    · rw [← hcast j, Equiv.symm_apply_apply]; rfl
  have hsplit_pairs :
      (∑ a : Fin m, ∑ b : Fin 1,
          pairBivectorOp K (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr b))) +
        (∑ p ∈ upperPairs m,
          pairBivectorOp K (finSumFinEquiv (.inl p.1)) (finSumFinEquiv (.inl p.2))) =
        ∑ p ∈ upperPairs (m + 1), pairBivectorOp K p.1 p.2 := by
    have h1 : (∑ a : Fin m, ∑ b : Fin 1,
          pairBivectorOp K (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr b))) =
        ∑ a : Fin m, pairBivectorOp K a.castSucc (Fin.last m) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [Fin.sum_univ_one, hcast, hlast]
    have h2 : (∑ p ∈ upperPairs m,
          pairBivectorOp K (finSumFinEquiv (.inl p.1)) (finSumFinEquiv (.inl p.2))) =
        ∑ p ∈ upperPairs m, pairBivectorOp K p.1.castSucc p.2.castSucc :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hcast, hcast]
    have hR : (∑ p ∈ upperPairs (m + 1), pairBivectorOp K p.1 p.2) =
        (∑ p ∈ upperPairs m, pairBivectorOp K p.1.castSucc p.2.castSucc) +
          ∑ a : Fin m, pairBivectorOp K a.castSucc (Fin.last m) := by
      rw [upperPairs_sum (m + 1) (pairBivectorOp K),
        upperPairs_sum m fun (a b : Fin m) ↦ pairBivectorOp K a.castSucc b.castSucc]
      simp only [Fin.sum_univ_castSucc, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
      have hl : (∑ x : Fin m, if (x : ℕ) < m then
          pairBivectorOp K x.castSucc (Fin.last m) else 0) =
          ∑ x : Fin m, pairBivectorOp K x.castSucc (Fin.last m) :=
        Finset.sum_congr rfl fun x _ ↦ by simp
      have hz : (∑ x : Fin m, if m < (x : ℕ) then
          pairBivectorOp K (Fin.last m) x.castSucc else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [Nat.not_lt.mpr (Nat.le_of_lt x.isLt)]
      simp only [lt_irrefl, ↓reduceIte, add_zero, Finset.sum_add_distrib, hl, hz]
    rw [h1, h2, hR]; exact add_comm _ _
  symm
  rw [tensorStarSeries_apply, cauchyTensorSeries_constSeries_right,
    mapSeries_formalExpSeries (tensorSplitEquiv m 1).toLinearMap (bivectorOp (m := m) (n := 1) K)
      _ (LinearMap.ext (tensorSplitEquiv_bivectorOp K))]
  let R_m : TensorSmooth d 𝒜 m →ₗ[𝒜] TensorSmooth d 𝒜 (m + 1) :=
    (tensorSplitEquiv m 1).toLinearMap.comp
      ((TensorProduct.mk 𝒜 (TensorSmooth d 𝒜 m) (TensorSmooth d 𝒜 1)).flip
        (ofTensor1 (f (Fin.last m))))
  have hRm : R_m.comp (∑ p ∈ upperPairs m, pairBivectorOp K p.1 p.2) =
      (∑ p ∈ upperPairs m,
        pairBivectorOp K (finSumFinEquiv (.inl p.1)) (finSumFinEquiv (.inl p.2))).comp R_m := by
    apply LinearMap.ext; intro X
    simp only [R_m, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦
      split_inl_pairBivectorOp K p.1 p.2 X (ofTensor1 (f (Fin.last m)))
  rw [mapSeries_comp]
  change formalExpSeries _ (mapSeries R_m (multiTensorStar K (fun i ↦ f i.castSucc))) = _
  rw [multiTensorStar, mapSeries_formalExp R_m _ _ hRm,
    formalExpSeries_formalExp (Commute.sum_left _ _ _ fun _ _ ↦ Commute.sum_left _ _ _ fun _ _ ↦
      Commute.sum_right _ _ _ fun _ _ ↦ commute_pairBivectorOp K K _ _ _ _),
    hsplit_pairs]
  change formalExp _ (R_m (⨂ₜ[𝒜] i, f i.castSucc)) = _
  dsimp only [R_m, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe]
  rw [hsplit_tprod]; rfl

/-- Proposition 2.2 (Eq. (2.11)): `mapSeries tensorMul` sends the `m`-fold tensor star product
to `∏ i, f_i` in `FormalStarSeries (starCoeffs K)`. -/
theorem mapSeries_tensorMul_multiTensorStar {m : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (f : Fin m → SmoothFunAlg d 𝒜) :
    mapSeries tensorMul (multiTensorStar K f) =
      (List.ofFn fun i : Fin m ↦
        FormalStarSeries.constLinear (starCoeffs K) (f i)).prod.toPowerSeries := by
  induction m with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, FormalStarSeries.toPowerSeries_one]
    apply powerSeries_ext_seriesCoeff; intro k
    have hup0 : upperPairs 0 = ∅ := by ext ⟨i, _⟩; exact Fin.elim0 i
    have hmul0 : tensorMul (⨂ₜ[𝒜] i : Fin 0, f i) = 1 := by
      rw [tensorMul_tprod, Fin.prod_univ_zero]
    rw [seriesCoeff_mapSeries, multiTensorStar, hup0, Finset.sum_empty, formalExp_zero,
      seriesCoeff_mk]
    rcases k with _ | k
    · simp [hmul0, seriesCoeff_eq_coeff]
    · simp [seriesCoeff_eq_coeff, PowerSeries.coeff_one]
  | succ m ih =>
    rw [List.ofFn_succ', List.prod_concat, multiTensorStar_succ]
    apply powerSeries_ext_seriesCoeff; intro n
    rw [seriesCoeff_mapSeries_tensorStarSeries_left, seriesCoeff_eq_coeff,
      ← FormalStarSeries.coeff_def, FormalStarSeries.coeff_mul]
    have hc : ∀ k, tensorMul (seriesCoeff k (multiTensorStar K (fun i ↦ f i.castSucc))) =
        (List.ofFn fun i : Fin m ↦
          FormalStarSeries.constLinear (starCoeffs K) (f i.castSucc)).prod.coeff k := by
      intro k
      have h := congrArg (seriesCoeff k) (ih fun i ↦ f i.castSucc)
      rwa [seriesCoeff_mapSeries, seriesCoeff_eq_coeff (R := SmoothFunAlg d 𝒜),
        ← FormalStarSeries.coeff_def] at h
    simp_rw [tensorMul_ofTensor1, seriesCoeff_ordinaryStar, hc]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    symm
    rw [sum_antidiag_snd_zero p.2
        (fun u v ↦ starCoeffs K p.1 ((List.ofFn fun i : Fin m ↦
          FormalStarSeries.constLinear (starCoeffs K) (f i.castSucc)).prod.coeff u)
          ((FormalStarSeries.constLinear (starCoeffs K) (f (Fin.last m))).coeff v))
        fun u v ↦ by rw [FormalStarSeries.coeff_succ_constLinear, map_zero],
      FormalStarSeries.coeff_zero_constLinear]

/-- List-fold presentation of Proposition 2.2 (Eq. (2.11)). -/
theorem mapSeries_tensorMul_multiTensorStar_foldl {m : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (f : Fin m → SmoothFunAlg d 𝒜) :
    mapSeries tensorMul (multiTensorStar K f) =
      (List.foldl (· * ·) 1
        (List.ofFn fun i : Fin m ↦
          FormalStarSeries.constLinear (starCoeffs K) (f i))).toPowerSeries := by
  rw [← List.prod_eq_foldl]; exact mapSeries_tensorMul_multiTensorStar K f

/-! ### Change of Propagator Matrix (Theorem 2.1, Eq. (2.12)) -/

/-- Theorem 2.1 (Eq. (2.12)): two tensor-form star products for propagator matrices `K` and `K'`
are related by the gauge operator `exp{ℏ (𝒦 - 𝒦')}`. -/
theorem tensorStar_change_propagator {m n : ℕ} (K K' : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    tensorStar K F G =
      mapSeries (tensorSplitEquiv m n).toLinearMap
        (formalExpSeries (bivectorOp (m := m) (n := n) (K - K'))
          (mapSeries (tensorSplitEquiv m n).symm.toLinearMap (tensorStar K' F G))) := by
  rw [tensorStar_apply, tensorStar_apply, mapSeries_comp, LinearEquiv.comp_coe,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, mapSeries_id, bivectorOp_sub,
    ← formalExp_sub_factor (commute_bivectorOp K K')]

private noncomputable def diffGaugeGen (K : Matrix (Fin d) (Fin d) 𝒜) :
    Module.End 𝒜 (SmoothFunAlg d 𝒜) :=
  (algebraMap ℝ 𝒜 (2 : ℝ)⁻¹) •
    ∑ i : Fin d, ∑ j : Fin d, K i j • ((partialDeriv i).comp (partialDeriv j))

private lemma commute_diffGaugeGen (K K' : Matrix (Fin d) (Fin d) 𝒜) :
    Commute (diffGaugeGen (d := d) (𝒜 := 𝒜) K) (diffGaugeGen K') := by
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun i₁ _ ↦ Commute.sum_left _ _ _ fun j₁ _ ↦
    Commute.sum_right _ _ _ fun i₂ _ ↦ Commute.sum_right _ _ _ fun j₂ _ ↦
    Commute.smul_left (Commute.smul_right ?_ _) _
  change (partialDeriv i₁ ∘ₗ partialDeriv j₁) ∘ₗ (partialDeriv i₂ ∘ₗ partialDeriv j₂) =
    (partialDeriv i₂ ∘ₗ partialDeriv j₂) ∘ₗ (partialDeriv i₁ ∘ₗ partialDeriv j₁)
  apply LinearMap.ext; intro f; simp only [LinearMap.comp_apply]
  rw [partialDeriv_comm j₁ i₂, partialDeriv_comm j₁ j₂, partialDeriv_comm i₁ i₂,
    partialDeriv_comm i₁ j₂]

/-- Differential gauge operator `exp{ℏ/2 ∑_{i,j} K_{ij} ∂_i ∂_j}` on `PowerSeries`. -/
noncomputable def diffGaugeOp (K : Matrix (Fin d) (Fin d) 𝒜) :
    PowerSeries (SmoothFunAlg d 𝒜) →ₗ[𝒜] PowerSeries (SmoothFunAlg d 𝒜) :=
  formalExpSeriesLinear (diffGaugeGen K)

private lemma diffGaugeOp_apply (K : Matrix (Fin d) (Fin d) 𝒜)
    (s : PowerSeries (SmoothFunAlg d 𝒜)) :
    diffGaugeOp K s = formalExpSeries (diffGaugeGen K) s := by
  rw [diffGaugeOp, formalExpSeriesLinear_apply]

private lemma diffGaugeOp_comp_neg (K₁ K₂ : Matrix (Fin d) (Fin d) 𝒜) (h : K₁ + K₂ = 0)
    (s : PowerSeries (SmoothFunAlg d 𝒜)) : diffGaugeOp K₁ (diffGaugeOp K₂ s) = s := by
  rw [diffGaugeOp_apply, diffGaugeOp_apply, formalExpSeries_comp (commute_diffGaugeGen K₁ K₂)]
  have h0 : diffGaugeGen (d := d) (𝒜 := 𝒜) K₁ + diffGaugeGen K₂ = 0 := by
    apply LinearMap.ext; intro f
    simp only [diffGaugeGen, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.zero_apply, ← smul_add, ← Finset.sum_add_distrib, ← add_smul]
    simp [← Matrix.add_apply, h]
  rw [h0, formalExpSeries_zero]

/-- Linear isomorphism `PowerSeries (SmoothFunAlg d 𝒜) ≃ₗ[𝒜] PowerSeries (SmoothFunAlg d 𝒜)`
given by `diffGaugeOp K`, with inverse `diffGaugeOp (-K)`. -/
noncomputable def propagatorChangeEquiv (K : Matrix (Fin d) (Fin d) 𝒜) :
    PowerSeries (SmoothFunAlg d 𝒜) ≃ₗ[𝒜] PowerSeries (SmoothFunAlg d 𝒜) :=
  LinearEquiv.ofLinearMap (diffGaugeOp K) (diffGaugeOp (-K))
    (LinearMap.ext fun s ↦ diffGaugeOp_comp_neg K (-K) (add_neg_cancel K) s)
    (LinearMap.ext fun s ↦ diffGaugeOp_comp_neg (-K) K (neg_add_cancel K) s)

@[simp]
theorem propagatorChangeEquiv_apply (K : Matrix (Fin d) (Fin d) 𝒜)
    (s : PowerSeries (SmoothFunAlg d 𝒜)) :
    propagatorChangeEquiv K s = diffGaugeOp K s := by rfl

private lemma diffGaugeGen_mul_of_isSymm (D : Matrix (Fin d) (Fin d) 𝒜) (hD : D.IsSymm)
    (a b : SmoothFunAlg d 𝒜) :
    diffGaugeGen D (a * b) =
      diffGaugeGen D a * b + a * diffGaugeGen D b +
        (∑ i : Fin d, ∑ j : Fin d, D i j • (partialDeriv i a * partialDeriv j b)) := by
  have hleib (i j : Fin d) :
      partialDeriv i (partialDeriv j (a * b)) =
        partialDeriv i (partialDeriv j a) * b + a * partialDeriv i (partialDeriv j b) +
          (partialDeriv i a * partialDeriv j b + partialDeriv j a * partialDeriv i b) := by
    simp only [partialDeriv_mul, map_add]; ring
  have hhalf : (algebraMap ℝ 𝒜 (2 : ℝ)⁻¹) * (algebraMap ℝ 𝒜 (2 : ℝ)) = 1 := by
    rw [← map_mul]; norm_num
  have hsymm_sum :
      (∑ i : Fin d, ∑ j : Fin d, D i j • (partialDeriv j a * partialDeriv i b)) =
        ∑ i : Fin d, ∑ j : Fin d, D i j • (partialDeriv i a * partialDeriv j b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hD.apply i j]
  simp only [diffGaugeGen, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, D i j • partialDeriv i (partialDeriv j (a * b))) =
      (∑ i : Fin d, ∑ j : Fin d, D i j • partialDeriv i (partialDeriv j a)) * b +
        a * (∑ i : Fin d, ∑ j : Fin d, D i j • partialDeriv i (partialDeriv j b)) +
        (algebraMap ℝ 𝒜 (2 : ℝ)) •
          ∑ i : Fin d, ∑ j : Fin d, D i j • (partialDeriv i a * partialDeriv j b) := by
    simp_rw [hleib, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]
    rw [hsymm_sum]
    have h2 : (∑ i : Fin d, ∑ j : Fin d, D i j • (partialDeriv i a * partialDeriv j b)) +
        (∑ i : Fin d, ∑ j : Fin d, D i j • (partialDeriv i a * partialDeriv j b)) =
        (algebraMap ℝ 𝒜 (2 : ℝ)) •
          ∑ i : Fin d, ∑ j : Fin d, D i j • (partialDeriv i a * partialDeriv j b) := by
      rw [← two_smul 𝒜, ← map_ofNat (algebraMap ℝ 𝒜) 2]
    rw [h2]
  rw [hsum, smul_add, smul_add, smul_smul, hhalf, one_smul, smul_mul_assoc, mul_smul_comm]

private noncomputable def bivOp2 (M : Matrix (Fin d) (Fin d) 𝒜) :
    Module.End 𝒜 (SmoothFunAlg d 𝒜 ⊗[𝒜] SmoothFunAlg d 𝒜) :=
  ∑ i : Fin d, ∑ j : Fin d, M i j • TensorProduct.map (partialDeriv i) (partialDeriv j)

private lemma formalStar_mul_toPowerSeries (M : Matrix (Fin d) (Fin d) 𝒜)
    (X Y : FormalStarSeries (starCoeffs M)) :
    (X * Y).toPowerSeries =
      mapSeries (LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜))
        (formalExpSeries (bivOp2 M) (cauchyTensorSeries X.toPowerSeries Y.toPowerSeries)) := by
  have hmul_c (a b : SmoothFunAlg d 𝒜) (m : ℕ) :
      starCoeffs M m a b =
        algebraMap ℝ 𝒜 ((m.factorial : ℝ)⁻¹) •
          LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜) ((bivOp2 M ^ m) (a ⊗ₜ[𝒜] b)) := by
    have hT : (TensorProduct.map (ofTensor1 (d := d) (𝒜 := 𝒜)).toLinearMap
          ofTensor1.toLinearMap).comp (bivOp2 M) =
        (bivectorOp (m := 1) (n := 1) M).comp
          (TensorProduct.map ofTensor1.toLinearMap ofTensor1.toLinearMap) := by
      apply TensorProduct.ext'; intro u v
      simp only [LinearMap.comp_apply, bivOp2, LinearMap.sum_apply, LinearMap.smul_apply,
        TensorProduct.map_tmul, LinearEquiv.coe_coe, bivectorOp_tmul, map_sum, map_smul,
        tensorPartialDeriv_ofTensor1]
    have hpow : ∀ k, TensorProduct.map (ofTensor1 (d := d) (𝒜 := 𝒜)).toLinearMap
          ofTensor1.toLinearMap ((bivOp2 M ^ k) (a ⊗ₜ[𝒜] b)) =
        ((bivectorOp (m := 1) (n := 1) M) ^ k) (ofTensor1 a ⊗ₜ[𝒜] ofTensor1 b) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          ← LinearMap.comp_apply (TensorProduct.map _ _), hT, LinearMap.comp_apply, ih]
    have hmul_eq : (tensorMul.comp (tensorSplitEquiv 1 1).toLinearMap).comp
        (TensorProduct.map (ofTensor1 (d := d) (𝒜 := 𝒜)).toLinearMap ofTensor1.toLinearMap) =
        LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜) := by
      apply TensorProduct.ext'; intro u v
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        LinearMap.mul'_apply, tensorMul_tensorSplitEquiv, tensorMul_ofTensor1]
    rw [starCoeffs_apply, ← hpow m]; congr 1
    exact LinearMap.congr_fun hmul_eq ((bivOp2 M ^ m) (a ⊗ₜ[𝒜] b))
  apply powerSeries_ext_seriesCoeff; intro n
  rw [seriesCoeff_eq_coeff, ← FormalStarSeries.coeff_def, FormalStarSeries.coeff_mul,
    seriesCoeff_mapSeries, seriesCoeff_formalExpSeries, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hc : seriesCoeff p.2 (cauchyTensorSeries X.toPowerSeries Y.toPowerSeries) =
      ∑ q ∈ Finset.antidiagonal p.2, X.coeff q.1 ⊗ₜ[𝒜] Y.coeff q.2 := by
    rw [seriesCoeff_cauchyTensorSeries]
    simp only [seriesCoeff_eq_coeff, FormalStarSeries.coeff_def]
  rw [hc, map_sum, Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hmul_c, map_smul]

private lemma cauchyTensorSeries_formalExpSeries (D : Matrix (Fin d) (Fin d) 𝒜)
    (s t : PowerSeries (SmoothFunAlg d 𝒜)) :
    cauchyTensorSeries (formalExpSeries (diffGaugeGen D) s)
        (formalExpSeries (diffGaugeGen D) t) =
      formalExpSeries (TensorProduct.map (diffGaugeGen D) LinearMap.id +
        TensorProduct.map LinearMap.id (diffGaugeGen D)) (cauchyTensorSeries s t) := by
  let L : Module.End 𝒜 (SmoothFunAlg d 𝒜 ⊗[𝒜] SmoothFunAlg d 𝒜) :=
    TensorProduct.map (diffGaugeGen D) LinearMap.id
  let R : Module.End 𝒜 (SmoothFunAlg d 𝒜 ⊗[𝒜] SmoothFunAlg d 𝒜) :=
    TensorProduct.map LinearMap.id (diffGaugeGen D)
  have hcomm : Commute L R := by
    change L ∘ₗ R = R ∘ₗ L; apply TensorProduct.ext'; intro a b; simp [L, R]
  have hid (r : ℕ) : (LinearMap.id : Module.End 𝒜 (SmoothFunAlg d 𝒜)) ^ r = LinearMap.id :=
    one_pow r
  have hL (s' t' : PowerSeries (SmoothFunAlg d 𝒜)) :
      cauchyTensorSeries (formalExpSeries (diffGaugeGen D) s') t' =
        formalExpSeries L (cauchyTensorSeries s' t') := by
    apply powerSeries_ext_seriesCoeff; intro n
    simp only [seriesCoeff_cauchyTensorSeries, seriesCoeff_formalExpSeries]
    have h1 : ∑ q ∈ Finset.antidiagonal n,
        (∑ r ∈ Finset.antidiagonal q.1, algebraMap ℝ 𝒜 ((r.1.factorial : ℝ)⁻¹) •
          ((diffGaugeGen D ^ r.1) (seriesCoeff r.2 s'))) ⊗ₜ[𝒜] seriesCoeff q.2 t' =
        ∑ q ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal q.1,
          algebraMap ℝ 𝒜 ((r.1.factorial : ℝ)⁻¹) •
            ((L ^ r.1) (seriesCoeff r.2 s' ⊗ₜ[𝒜] seriesCoeff q.2 t')) :=
      Finset.sum_congr rfl fun q _ ↦ by
        rw [TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← TensorProduct.smul_tmul', TensorProduct.map_pow, hid]; rfl
    have h2 : ∑ p ∈ Finset.antidiagonal n, algebraMap ℝ 𝒜 ((p.1.factorial : ℝ)⁻¹) •
        (L ^ p.1) (∑ q ∈ Finset.antidiagonal p.2, seriesCoeff q.1 s' ⊗ₜ[𝒜] seriesCoeff q.2 t') =
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
          algebraMap ℝ 𝒜 ((p.1.factorial : ℝ)⁻¹) •
            ((L ^ p.1) (seriesCoeff q.1 s' ⊗ₜ[𝒜] seriesCoeff q.2 t')) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [map_sum, Finset.smul_sum]
    rw [h1, h2]
    exact (sum_antidiag_assoc n fun a b c ↦ algebraMap ℝ 𝒜 ((a.factorial : ℝ)⁻¹) •
      ((L ^ a) (seriesCoeff b s' ⊗ₜ[𝒜] seriesCoeff c t'))).symm
  have hR (s' t' : PowerSeries (SmoothFunAlg d 𝒜)) :
      cauchyTensorSeries s' (formalExpSeries (diffGaugeGen D) t') =
        formalExpSeries R (cauchyTensorSeries s' t') := by
    apply powerSeries_ext_seriesCoeff; intro n
    simp only [seriesCoeff_cauchyTensorSeries, seriesCoeff_formalExpSeries]
    have h1 : ∑ q ∈ Finset.antidiagonal n, seriesCoeff q.1 s' ⊗ₜ[𝒜]
        (∑ r ∈ Finset.antidiagonal q.2, algebraMap ℝ 𝒜 ((r.1.factorial : ℝ)⁻¹) •
          ((diffGaugeGen D ^ r.1) (seriesCoeff r.2 t'))) =
        ∑ q ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal q.2,
          algebraMap ℝ 𝒜 ((r.1.factorial : ℝ)⁻¹) •
            ((R ^ r.1) (seriesCoeff q.1 s' ⊗ₜ[𝒜] seriesCoeff r.2 t')) :=
      Finset.sum_congr rfl fun q _ ↦ by
        rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [TensorProduct.tmul_smul, TensorProduct.map_pow, hid]; rfl
    have h2 : ∑ p ∈ Finset.antidiagonal n, algebraMap ℝ 𝒜 ((p.1.factorial : ℝ)⁻¹) •
        (R ^ p.1) (∑ q ∈ Finset.antidiagonal p.2, seriesCoeff q.1 s' ⊗ₜ[𝒜] seriesCoeff q.2 t') =
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
          algebraMap ℝ 𝒜 ((p.1.factorial : ℝ)⁻¹) •
            ((R ^ p.1) (seriesCoeff q.1 s' ⊗ₜ[𝒜] seriesCoeff q.2 t')) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [map_sum, Finset.smul_sum]
    rw [h1, h2]
    exact (sum_antidiag_assoc_right n fun a b c ↦ algebraMap ℝ 𝒜 ((b.factorial : ℝ)⁻¹) •
      ((R ^ b) (seriesCoeff a s' ⊗ₜ[𝒜] seriesCoeff c t'))).symm
  rw [hL, hR, formalExpSeries_comp hcomm]

/-- Theorem 2.1 algebra equivalence: when `K - K'` is symmetric, `FormalStarSeries (starCoeffs K')`
and `FormalStarSeries (starCoeffs K)` are isomorphic as `𝒜`-algebras via
`exp{ℏ/2 ∑_{i,j} (K_{ij} - K'_{ij}) ∂_i ∂_j}`. -/
noncomputable def starEquiv (K K' : Matrix (Fin d) (Fin d) 𝒜) (hK : (K - K').IsSymm) :
    FormalStarSeries (starCoeffs K') ≃ₐ[𝒜] FormalStarSeries (starCoeffs K) := by
  refine AlgEquiv.ofLinearEquiv ((FormalStarSeries.toPowerSeriesEquiv (starCoeffs K')).trans
    ((propagatorChangeEquiv (K - K')).trans
      (FormalStarSeries.toPowerSeriesEquiv (starCoeffs K)).symm)) ?_ ?_
  · apply FormalStarSeries.ext_coeff; intro n
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, FormalStarSeries.toPowerSeriesEquiv_apply,
      FormalStarSeries.toPowerSeriesEquiv_symm_apply, propagatorChangeEquiv_apply,
      diffGaugeOp_apply, FormalStarSeries.toPowerSeries_one, FormalStarSeries.coeff_mk,
      ← seriesCoeff_eq_coeff, seriesCoeff_formalExpSeries]
    have h0 : ∀ u v, algebraMap ℝ 𝒜 ((u + 1).factorial : ℝ)⁻¹ •
        ((diffGaugeGen (K - K')) ^ (u + 1))
          (seriesCoeff v (1 : PowerSeries (SmoothFunAlg d 𝒜))) = 0 := fun u v ↦ by
      have h1 : diffGaugeGen (d := d) (𝒜 := 𝒜) (K - K') 1 = 0 := by simp [diffGaugeGen]
      rcases v with _ | v
      · have hz : seriesCoeff 0 (1 : PowerSeries (SmoothFunAlg d 𝒜)) = 1 := by
          rw [seriesCoeff_eq_coeff, PowerSeries.coeff_zero_one]
        rw [hz, pow_succ, mul_apply_eq_comp, h1, map_zero, smul_zero]
      · have hz : seriesCoeff (v + 1) (1 : PowerSeries (SmoothFunAlg d 𝒜)) = 0 := by
          rw [seriesCoeff_eq_coeff, PowerSeries.coeff_one]; simp
        rw [hz, map_zero, smul_zero]
    rw [sum_antidiag_fst_zero n
        (fun u v ↦ algebraMap ℝ 𝒜 ((u.factorial : ℝ)⁻¹) • ((diffGaugeGen (K - K')) ^ u)
          (seriesCoeff v (1 : PowerSeries (SmoothFunAlg d 𝒜)))) h0,
      pow_zero, one_apply_eq_self, seriesCoeff_eq_coeff, PowerSeries.coeff_one,
      FormalStarSeries.coeff_one]; split_ifs <;> simp
  · intro x y; let D := K - K'
    let L : Module.End 𝒜 (SmoothFunAlg d 𝒜 ⊗[𝒜] SmoothFunAlg d 𝒜) :=
      TensorProduct.map (diffGaugeGen D) LinearMap.id
    let R : Module.End 𝒜 (SmoothFunAlg d 𝒜 ⊗[𝒜] SmoothFunAlg d 𝒜) :=
      TensorProduct.map LinearMap.id (diffGaugeGen D)
    have hcomm_LB (M : Matrix (Fin d) (Fin d) 𝒜) : Commute L (bivOp2 M) := by
      change L ∘ₗ bivOp2 M = bivOp2 M ∘ₗ L; apply TensorProduct.ext'; intro a b
      simp only [LinearMap.comp_apply, L, bivOp2, diffGaugeGen, LinearMap.sum_apply,
        LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_sum, map_smul,
        TensorProduct.sum_tmul, TensorProduct.smul_tmul', Finset.smul_sum]
      rw [sum4_swap]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          simp only [smul_comm (M u v), partialDeriv_comm i u, partialDeriv_comm j u]
    have hcomm_RB (M : Matrix (Fin d) (Fin d) 𝒜) : Commute R (bivOp2 M) := by
      change R ∘ₗ bivOp2 M = bivOp2 M ∘ₗ R; apply TensorProduct.ext'; intro a b
      simp only [LinearMap.comp_apply, R, bivOp2, diffGaugeGen, LinearMap.sum_apply,
        LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_sum, map_smul,
        TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum]
      rw [sum4_swap]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          simp only [smul_comm (M u v), partialDeriv_comm i v, partialDeriv_comm j v]
    have hcomm_B (M N : Matrix (Fin d) (Fin d) 𝒜) : Commute (bivOp2 M) (bivOp2 N) := by
      change bivOp2 M ∘ₗ bivOp2 N = bivOp2 N ∘ₗ bivOp2 M; apply TensorProduct.ext'; intro a b
      simp only [LinearMap.comp_apply, bivOp2, LinearMap.sum_apply, LinearMap.smul_apply,
        TensorProduct.map_tmul, map_sum, map_smul, Finset.smul_sum]
      rw [sum4_swap]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          simp only [smul_smul, partialDeriv_comm i u, partialDeriv_comm j v]; rw [mul_comm]
    have hB_add : bivOp2 D + bivOp2 K' = bivOp2 K := by
      apply TensorProduct.ext'; intro a b; simp [bivOp2, D, ← Finset.sum_add_distrib, ← add_smul]
    have hmul_intertwine : (LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜)).comp (L + R + bivOp2 D) =
        (diffGaugeGen (d := d) (𝒜 := 𝒜) D).comp (LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜)) := by
      apply TensorProduct.ext'; intro a b
      simp only [LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.add_apply, L, R, bivOp2,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        map_add, map_sum, map_smul]; exact (diffGaugeGen_mul_of_isSymm D hK a b).symm
    have goal_ps : formalExpSeries (diffGaugeGen D) (x * y).toPowerSeries =
        (FormalStarSeries.mk (formalExpSeries (diffGaugeGen D) x.toPowerSeries) *
          FormalStarSeries.mk (formalExpSeries (diffGaugeGen D) y.toPowerSeries) :
            FormalStarSeries (starCoeffs K)).toPowerSeries := by
      rw [formalStar_mul_toPowerSeries K' x y, formalStar_mul_toPowerSeries K ⟨_⟩ ⟨_⟩,
        ← mapSeries_formalExpSeries _ _ _ hmul_intertwine,
        cauchyTensorSeries_formalExpSeries D x.toPowerSeries y.toPowerSeries]
      change mapSeries (LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜))
          (formalExpSeries (L + R + bivOp2 D) (formalExpSeries (bivOp2 K') _)) =
        mapSeries (LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜))
          (formalExpSeries (bivOp2 K) (formalExpSeries (L + R) _))
      rw [formalExpSeries_comp (((hcomm_LB K').add_left (hcomm_RB K')).add_left (hcomm_B D K')),
        formalExpSeries_comp (((hcomm_LB K).symm).add_right ((hcomm_RB K).symm)),
        show L + R + bivOp2 D + bivOp2 K' = bivOp2 K + (L + R) by rw [← hB_add]; abel]
    apply FormalStarSeries.ext_coeff; intro n
    have hg := congrArg (seriesCoeff n) goal_ps
    simp only [LinearEquiv.trans_apply, FormalStarSeries.toPowerSeriesEquiv_apply,
      FormalStarSeries.toPowerSeriesEquiv_symm_apply, propagatorChangeEquiv_apply,
      diffGaugeOp_apply]
    rw [FormalStarSeries.coeff_mk, FormalStarSeries.coeff_def, ← seriesCoeff_eq_coeff,
      ← seriesCoeff_eq_coeff]
    exact hg

end FunctionStarProps

end Papers.arxiv_1908_09666
