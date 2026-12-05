module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel

/-!
# Smooth Function Algebras, Tensor Derivations, and Bivector Operators

This module sets up the smooth function algebra `C^∞(ℝ^d)` on `EuclideanSpace ℝ (Fin d)`, its
coefficient extension `C^∞_𝒜 = 𝒜 ⊗[ℝ] C^∞(ℝ^d)`, the `m`-fold tensor spaces
`TensorSmooth d 𝒜 m = ⨂[𝒜] (_ : Fin m), C^∞_𝒜`, the tensor partial derivations `∂_{i, ⊗^m}`
(Eqs. (2.1)–(2.2)), the tensor splitting equivalence, and the propagator bivector operators `𝒦`
and `𝒦_{a, b}` (Definition 2.1, Eqs. (2.3)–(2.4)).

## Main declarations
- `Papers.arxiv_1908_09666.SmoothFun`, `SmoothFun1`, `coordFun`, `coordEmbed`, `derivSmooth`,
  `partialDerivSmooth`
- `Papers.arxiv_1908_09666.SmoothFunAlg`, `ofSmoothFun`, `evalAt`, `partialDeriv`
- `Papers.arxiv_1908_09666.TensorSmooth`, `tensorMul`, `slotPartialDeriv`,
  `tensorPartialDeriv`, `tensorPartialDeriv_ofTensor1`, `tensorSplitEquiv`
- `Papers.arxiv_1908_09666.pairBivectorOp`, `bivectorOp`, `tensorSplitEquiv_bivectorOp`

## Source correspondence
- Section 2.1 (`main.tex`, lines 217–365): `C^∞_𝒜`, Eqs. (2.1)–(2.2), bivector operator `𝒦`
  (Definition 2.1, Eq. (2.3)), and Eq. (2.4) decomposition into `𝒦_{a, b}`.
-/

public section

namespace Papers.arxiv_1908_09666

open scoped TensorProduct
open TopologicalSpace

/-! ### Smooth Functions on `ℝ^d` and `ℝ` -/

/-- The `ℝ`-algebra of smooth real-valued functions `C^∞(ℝ^d)` on `EuclideanSpace ℝ (Fin d)`. -/
abbrev SmoothFun (d : ℕ) : Type :=
  SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ

/-- The `ℝ`-algebra of smooth real-valued functions `C^∞(ℝ)`. -/
abbrev SmoothFun1 : Type :=
  SmoothMap (⊤ : Opens ℝ) ℝ

/-- The smooth identity function `x ↦ x` on `ℝ`. -/
noncomputable def idSmooth1 : SmoothFun1 :=
  SmoothMap.ofContDiff (fun x : ℝ ↦ x) contDiff_id

theorem idSmooth1_def :
    idSmooth1 = SmoothMap.ofContDiff (fun x : ℝ ↦ x) contDiff_id := by rfl

@[simp]
theorem idSmooth1_apply (x : (⊤ : Opens ℝ)) : idSmooth1 x = x.1 := by rfl

/-- The `i`-th coordinate function `x ↦ x i` in `C^∞(ℝ^d)`. -/
noncomputable def coordFun {d : ℕ} (i : Fin d) : SmoothFun d :=
  SmoothMap.ofContDiff (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem coordFun_def {d : ℕ} (i : Fin d) :
    coordFun i = SmoothMap.ofContDiff (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff := by rfl

@[simp]
theorem coordFun_apply {d : ℕ} (i : Fin d) (x : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    coordFun i x = x.1 i := by rfl

/-- Embedding of a univariate smooth function `f ∈ C^∞(ℝ)` into `C^∞(ℝ^d)` via the `i`-th
coordinate `x ↦ f (x i)`. -/
noncomputable def coordEmbed {d : ℕ} (i : Fin d) : SmoothFun1 →ₐ[ℝ] SmoothFun d where
  toFun f := SmoothMap.compCLM ℝ (EuclideanSpace.proj (𝕜 := ℝ) i : _ → ℝ)
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn (Set.mapsTo_univ _ _) f
  map_one' := by ext x; simp [SmoothMap.compCLM_apply]
  map_mul' f g := by ext x; simp [SmoothMap.compCLM_apply]
  map_zero' := by ext x; simp
  map_add' f g := by ext x; simp [SmoothMap.compCLM_apply]
  commutes' r := by ext x; simp [SmoothMap.compCLM_apply, SmoothMap.algebraMap_apply]

@[simp]
theorem coordEmbed_apply {d : ℕ} (i : Fin d) (f : SmoothFun1)
    (x : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    coordEmbed i f x = f ⟨x.1 i, trivial⟩ := by
  simp only [coordEmbed, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    SmoothMap.compCLM_apply]
  rfl

@[simp]
theorem coordEmbed_idSmooth1 {d : ℕ} (i : Fin d) : coordEmbed i idSmooth1 = coordFun i := by
  ext x; simp

/-- Differentiation on `C^∞(ℝ)` as an `ℝ`-linear map. -/
noncomputable def derivSmooth : SmoothFun1 →ₗ[ℝ] SmoothFun1 :=
  (SmoothMap.lineDerivCLM ℝ (1 : ℝ)).toLinearMap

theorem derivSmooth_def :
    derivSmooth = (SmoothMap.lineDerivCLM ℝ (1 : ℝ)).toLinearMap := by rfl

theorem derivSmooth_apply (f : SmoothFun1) (x : (⊤ : Opens ℝ)) :
    derivSmooth f x = deriv f.extend x.1 := by
  change SmoothMap.lineDerivCLM ℝ (1 : ℝ) f x = deriv f.extend x.1
  rw [SmoothMap.lineDerivCLM_apply_eq_fderiv]
  rfl

/-- Leibniz rule for `derivSmooth`. -/
theorem derivSmooth_mul (f g : SmoothFun1) :
    derivSmooth (f * g) = derivSmooth f * g + f * derivSmooth g := by
  have h := SmoothMap.lineDerivCLM_mulLeftCLM (𝕜 := ℝ) (1 : ℝ) f g
  have hmul : SmoothMap.mulLeftCLM f g = f * g := by ext x; simp
  have h1 : SmoothMap.mulLeftCLM (SmoothMap.lineDerivCLM ℝ (1 : ℝ) f) g =
      derivSmooth f * g := by ext x; simp [derivSmooth_def]
  have h2 : SmoothMap.mulLeftCLM f (SmoothMap.lineDerivCLM ℝ (1 : ℝ) g) =
      f * derivSmooth g := by ext x; simp [derivSmooth_def]
  rw [hmul, h1, h2] at h
  exact h

@[simp]
theorem derivSmooth_one : derivSmooth (1 : SmoothFun1) = 0 := by
  ext x
  rw [derivSmooth_apply]
  have h : (1 : SmoothFun1).extend = fun _ ↦ (1 : ℝ) := by
    funext y; exact (1 : SmoothFun1).extend_apply_of_mem (x := y) trivial
  rw [h, deriv_const]
  rfl

@[simp]
theorem derivSmooth_idSmooth1 : derivSmooth idSmooth1 = 1 := by
  ext x
  rw [derivSmooth_apply]
  have h : idSmooth1.extend = fun y : ℝ ↦ y := by
    funext y; exact idSmooth1.extend_apply_of_mem (x := y) trivial
  rw [h, deriv_id'']
  rfl

/-- Iterated differentiation on `C^∞(ℝ)` matches Mathlib's `iteratedDeriv`. -/
theorem derivSmooth_iterate_apply (n : ℕ) (f : SmoothFun1) (x : (⊤ : Opens ℝ)) :
    (derivSmooth^[n] f) x = iteratedDeriv n f.extend x.1 := by
  induction n generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', derivSmooth_apply, iteratedDeriv_succ]
    congr 1
    funext y
    rw [(derivSmooth^[n] f).extend_apply_of_mem (x := y) trivial]
    exact ih ⟨y, trivial⟩

/-- The `i`-th partial derivative on `C^∞(ℝ^d)` as an `ℝ`-linear map. -/
noncomputable def partialDerivSmooth {d : ℕ} (i : Fin d) : SmoothFun d →ₗ[ℝ] SmoothFun d :=
  (SmoothMap.partialDerivCLM ℝ i).toLinearMap

theorem partialDerivSmooth_def {d : ℕ} (i : Fin d) :
    partialDerivSmooth i = (SmoothMap.partialDerivCLM ℝ i).toLinearMap := by rfl

theorem partialDerivSmooth_apply {d : ℕ} (i : Fin d) (f : SmoothFun d)
    (x : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    partialDerivSmooth i f x = fderiv ℝ f.extend x.1 (EuclideanSpace.single i 1) := by
  change SmoothMap.partialDerivCLM ℝ i f x = _
  rw [SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_apply_eq_fderiv]

/-- Directional-derivative formula (Eq. (2.1)): `∂_i f(x) = d/dt f(x + t e_i)|_{t=0}`. -/
theorem partialDerivSmooth_eq_deriv {d : ℕ} (i : Fin d) (f : SmoothFun d)
    (x : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    partialDerivSmooth i f x =
      deriv (fun t : ℝ ↦ f.extend (x.1 + t • EuclideanSpace.single i (1 : ℝ))) 0 := by
  rw [partialDerivSmooth_apply]
  have hf : HasFDerivAt f.extend (fderiv ℝ f.extend x.1)
      (x.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using ((f.contDiffAt_extend (x := x.1) trivial).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x.1 + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add x.1
  have hcomp : HasDerivAt (fun t : ℝ ↦ f.extend (x.1 + t • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ f.extend x.1 (EuclideanSpace.single i (1 : ℝ))) 0 :=
    hf.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

/-- Coordinate partial derivatives on `C^∞(ℝ^d)` commute. -/
theorem partialDerivSmooth_comm {d : ℕ} (i j : Fin d) (f : SmoothFun d) :
    partialDerivSmooth i (partialDerivSmooth j f) =
      partialDerivSmooth j (partialDerivSmooth i f) :=
  SmoothMap.partialDerivCLM_comm ℝ i j f

/-- Leibniz product rule for `partialDerivSmooth`. -/
theorem partialDerivSmooth_mul {d : ℕ} (i : Fin d) (f g : SmoothFun d) :
    partialDerivSmooth i (f * g) = partialDerivSmooth i f * g + f * partialDerivSmooth i g := by
  have h := SmoothMap.lineDerivCLM_mulLeftCLM (𝕜 := ℝ) (EuclideanSpace.single i 1) f g
  have hmul : SmoothMap.mulLeftCLM f g = f * g := by ext x; simp
  have h1 : SmoothMap.mulLeftCLM (SmoothMap.lineDerivCLM ℝ (EuclideanSpace.single i 1) f) g =
      partialDerivSmooth i f * g := by
    ext x; simp [partialDerivSmooth_def, SmoothMap.partialDerivCLM_def]
  have h2 : SmoothMap.mulLeftCLM f (SmoothMap.lineDerivCLM ℝ (EuclideanSpace.single i 1) g) =
      f * partialDerivSmooth i g := by
    ext x; simp [partialDerivSmooth_def, SmoothMap.partialDerivCLM_def]
  rw [hmul, h1, h2] at h
  exact h

@[simp]
theorem partialDerivSmooth_one {d : ℕ} (i : Fin d) :
    partialDerivSmooth i (1 : SmoothFun d) = 0 := by
  ext x
  rw [partialDerivSmooth_apply]
  have h : (1 : SmoothFun d).extend = Function.const _ (1 : ℝ) := by
    funext y; exact (1 : SmoothFun d).extend_apply_of_mem (x := y) trivial
  rw [h, fderiv_const]
  rfl

/-- Partial derivative of an embedded univariate function `x ↦ f (x i)`. -/
theorem partialDerivSmooth_coordEmbed {d : ℕ} (j i : Fin d) (f : SmoothFun1) :
    partialDerivSmooth j (coordEmbed i f) =
      if j = i then coordEmbed i (derivSmooth f) else 0 := by
  ext x
  rw [partialDerivSmooth_apply]
  have hext : (coordEmbed i f).extend = f.extend ∘ (EuclideanSpace.proj (𝕜 := ℝ) i : _ → ℝ) := by
    funext y
    rw [(coordEmbed i f).extend_apply_of_mem (x := y) (Set.mem_univ y), coordEmbed_apply,
      Function.comp_apply]
    exact (f.extend_coe ⟨y i, trivial⟩).symm
  have hf : HasDerivAt f.extend (deriv f.extend (x.1 i)) (x.1 i) :=
    ((f.contDiffAt_extend (x := x.1 i) trivial).differentiableAt (by simp)).hasDerivAt
  have hcomp : HasFDerivAt (f.extend ∘ (EuclideanSpace.proj (𝕜 := ℝ) i : _ → ℝ))
      ((deriv f.extend (x.1 i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      x.1 := by
    have := hf.hasFDerivAt.comp x.1 (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    convert this using 1
    ext v
    simp [mul_comm]
  rw [hext, hcomp.fderiv]
  change deriv f.extend (x.1 i) * (EuclideanSpace.single j (1 : ℝ)).ofLp i = _
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 := by
    simp [EuclideanSpace.single]
  rw [hsingle]
  split_ifs with hij hji hji
  · subst hij; simp [coordEmbed_apply, derivSmooth_apply]
  · exact (hji hij.symm).elim
  · exact (hij hji.symm).elim
  · simp

@[simp]
theorem partialDerivSmooth_coordFun {d : ℕ} (j i : Fin d) :
    partialDerivSmooth j (coordFun i) = if j = i then 1 else 0 := by
  rw [← coordEmbed_idSmooth1, partialDerivSmooth_coordEmbed, derivSmooth_idSmooth1, map_one]

/-! ### The Coefficient-Extended Algebra `C^∞_𝒜 = 𝒜 ⊗[ℝ] C^∞(ℝ^d)` -/

/-- The commutative `𝒜`-algebra `C^∞_𝒜 = 𝒜 ⊗[ℝ] C^∞(ℝ^d)` of smooth functions on `ℝ^d` with
abstract coefficients in a commutative `ℝ`-algebra `𝒜`, wrapped as a nominal structure so
`AddCommMonoid` and `Module` flow uniquely from `CommRing` and `Algebra` without diamonds. -/
@[ext]
structure SmoothFunAlg (d : ℕ) (𝒜 : Type*) [CommRing 𝒜] [Algebra ℝ 𝒜] : Type _ where
  /-- Construct an element of `C^∞_𝒜` from a tensor element in `𝒜 ⊗[ℝ] C^∞(ℝ^d)`. -/
  ofTensor ::
  /-- Underlying tensor element in `𝒜 ⊗[ℝ] C^∞(ℝ^d)`. -/
  toTensor : 𝒜 ⊗[ℝ] SmoothFun d

section SmoothFunAlgAPI

variable {d : ℕ} {𝒜 : Type*} [CommRing 𝒜] [Algebra ℝ 𝒜]

/-- Canonical commutative ring instance on `SmoothFunAlg d 𝒜`. -/
noncomputable instance instCommRingSmoothFunAlg : CommRing (SmoothFunAlg d 𝒜) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.toTensor + y.toTensor⟩
  mul x y := ⟨x.toTensor * y.toTensor⟩
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  nsmul n x := ⟨n • x.toTensor⟩
  zsmul z x := ⟨z • x.toTensor⟩
  npow n x := ⟨x.toTensor ^ n⟩
  natCast n := ⟨(n : 𝒜 ⊗[ℝ] SmoothFun d)⟩
  intCast z := ⟨(z : 𝒜 ⊗[ℝ] SmoothFun d)⟩
  add_assoc x y z := SmoothFunAlg.ext (add_assoc x.toTensor y.toTensor z.toTensor)
  zero_add x := SmoothFunAlg.ext (zero_add x.toTensor)
  add_zero x := SmoothFunAlg.ext (add_zero x.toTensor)
  nsmul_zero x := SmoothFunAlg.ext (zero_nsmul x.toTensor)
  nsmul_succ n x := SmoothFunAlg.ext (succ_nsmul x.toTensor n)
  add_comm x y := SmoothFunAlg.ext (add_comm x.toTensor y.toTensor)
  left_distrib x y z := SmoothFunAlg.ext (left_distrib x.toTensor y.toTensor z.toTensor)
  right_distrib x y z := SmoothFunAlg.ext (right_distrib x.toTensor y.toTensor z.toTensor)
  zero_mul x := SmoothFunAlg.ext (zero_mul x.toTensor)
  mul_zero x := SmoothFunAlg.ext (mul_zero x.toTensor)
  mul_assoc x y z := SmoothFunAlg.ext (mul_assoc x.toTensor y.toTensor z.toTensor)
  one_mul x := SmoothFunAlg.ext (one_mul x.toTensor)
  mul_one x := SmoothFunAlg.ext (mul_one x.toTensor)
  npow_zero x := SmoothFunAlg.ext (pow_zero x.toTensor)
  npow_succ n x := SmoothFunAlg.ext (pow_succ x.toTensor n)
  natCast_zero := SmoothFunAlg.ext Nat.cast_zero
  natCast_succ n := SmoothFunAlg.ext (Nat.cast_succ n)
  intCast_ofNat n := SmoothFunAlg.ext (Int.cast_natCast n)
  intCast_negSucc n := SmoothFunAlg.ext (Int.cast_negSucc n)
  sub_eq_add_neg x y := SmoothFunAlg.ext (sub_eq_add_neg x.toTensor y.toTensor)
  zsmul_zero' x := SmoothFunAlg.ext (SubNegMonoid.zsmul_zero' x.toTensor)
  zsmul_succ' n x := SmoothFunAlg.ext (SubNegMonoid.zsmul_succ' n x.toTensor)
  zsmul_neg' n x := SmoothFunAlg.ext (SubNegMonoid.zsmul_neg' n x.toTensor)
  neg_add_cancel x := SmoothFunAlg.ext (neg_add_cancel x.toTensor)
  mul_comm x y := SmoothFunAlg.ext (mul_comm x.toTensor y.toTensor)

@[simp] theorem SmoothFunAlg.toTensor_zero : (0 : SmoothFunAlg d 𝒜).toTensor = 0 := rfl
@[simp] theorem SmoothFunAlg.toTensor_one : (1 : SmoothFunAlg d 𝒜).toTensor = 1 := rfl
@[simp] theorem SmoothFunAlg.toTensor_add (x y : SmoothFunAlg d 𝒜) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl
@[simp] theorem SmoothFunAlg.toTensor_mul (x y : SmoothFunAlg d 𝒜) :
    (x * y).toTensor = x.toTensor * y.toTensor := rfl
@[simp] theorem SmoothFunAlg.toTensor_neg (x : SmoothFunAlg d 𝒜) :
    (-x).toTensor = -x.toTensor := rfl
@[simp] theorem SmoothFunAlg.toTensor_sub (x y : SmoothFunAlg d 𝒜) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl
@[simp] theorem SmoothFunAlg.ofTensor_zero :
    (⟨0⟩ : SmoothFunAlg d 𝒜) = 0 := rfl
@[simp] theorem SmoothFunAlg.ofTensor_one :
    (⟨1⟩ : SmoothFunAlg d 𝒜) = 1 := rfl

/-- Ring equivalence identifying `SmoothFunAlg d 𝒜` with `𝒜 ⊗[ℝ] SmoothFun d`. -/
noncomputable def SmoothFunAlg.toTensorRingEquiv :
    SmoothFunAlg d 𝒜 ≃+* (𝒜 ⊗[ℝ] SmoothFun d) where
  toFun := SmoothFunAlg.toTensor
  invFun := SmoothFunAlg.ofTensor
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem SmoothFunAlg.toTensor_sum {ι : Type*} (s : Finset ι) (f : ι → SmoothFunAlg d 𝒜) :
    (∑ i ∈ s, f i).toTensor = ∑ i ∈ s, (f i).toTensor :=
  map_sum (SmoothFunAlg.toTensorRingEquiv (d := d) (𝒜 := 𝒜)) f s

/-- Canonical `𝒜`-algebra instance on `SmoothFunAlg d 𝒜`. -/
noncomputable instance instAlgebraSmoothFunAlg : Algebra 𝒜 (SmoothFunAlg d 𝒜) where
  algebraMap :=
    { toFun := fun a ↦ ⟨algebraMap 𝒜 (𝒜 ⊗[ℝ] SmoothFun d) a⟩
      map_one' := SmoothFunAlg.ext (map_one _)
      map_mul' := fun _ _ ↦ SmoothFunAlg.ext (map_mul _ _ _)
      map_zero' := SmoothFunAlg.ext (map_zero _)
      map_add' := fun _ _ ↦ SmoothFunAlg.ext (map_add _ _ _) }
  commutes' _ _ := mul_comm _ _
  smul a x := ⟨a • x.toTensor⟩
  smul_def' a x := SmoothFunAlg.ext (Algebra.smul_def a x.toTensor)

/-- Canonical `ℝ`-algebra instance on `SmoothFunAlg d 𝒜`, compatible with `𝒜 = ℝ`. -/
noncomputable instance (priority := 100) instAlgebraRealSmoothFunAlg :
    Algebra ℝ (SmoothFunAlg d 𝒜) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℝ (𝒜 ⊗[ℝ] SmoothFun d) r⟩
      map_one' := SmoothFunAlg.ext (map_one _)
      map_mul' := fun _ _ ↦ SmoothFunAlg.ext (map_mul _ _ _)
      map_zero' := SmoothFunAlg.ext (map_zero _)
      map_add' := fun _ _ ↦ SmoothFunAlg.ext (map_add _ _ _) }
  commutes' _ _ := mul_comm _ _
  smul r x := ⟨r • x.toTensor⟩
  smul_def' r x := SmoothFunAlg.ext (Algebra.smul_def r x.toTensor)

/-- Scalar tower `ℝ → 𝒜 → SmoothFunAlg d 𝒜`. -/
instance instIsScalarTowerSmoothFunAlg : IsScalarTower ℝ 𝒜 (SmoothFunAlg d 𝒜) where
  smul_assoc r a x := SmoothFunAlg.ext (smul_assoc r a x.toTensor)

@[simp]
theorem SmoothFunAlg.toTensor_smul (a : 𝒜) (x : SmoothFunAlg d 𝒜) :
    (a • x).toTensor = a • x.toTensor := rfl

@[simp]
theorem SmoothFunAlg.toTensor_smul_real (r : ℝ) (x : SmoothFunAlg d 𝒜) :
    (r • x).toTensor = r • x.toTensor := rfl

/-- Canonical `𝒜`-algebra equivalence `SmoothFunAlg d 𝒜 ≃ₐ[𝒜] 𝒜 ⊗[ℝ] SmoothFun d`. -/
noncomputable def SmoothFunAlg.toTensorAlgEquiv :
    SmoothFunAlg d 𝒜 ≃ₐ[𝒜] (𝒜 ⊗[ℝ] SmoothFun d) where
  toRingEquiv := SmoothFunAlg.toTensorRingEquiv
  commutes' _ := rfl

@[simp]
theorem SmoothFunAlg.toTensorAlgEquiv_apply (x : SmoothFunAlg d 𝒜) :
    SmoothFunAlg.toTensorAlgEquiv x = x.toTensor := by
  simp [SmoothFunAlg.toTensorAlgEquiv, SmoothFunAlg.toTensorRingEquiv]

@[simp]
theorem SmoothFunAlg.toTensorAlgEquiv_symm_apply (t : 𝒜 ⊗[ℝ] SmoothFun d) :
    (SmoothFunAlg.toTensorAlgEquiv (d := d) (𝒜 := 𝒜)).symm t = ⟨t⟩ :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- Canonical `ℝ`-algebra equivalence `SmoothFunAlg d 𝒜 ≃ₐ[ℝ] 𝒜 ⊗[ℝ] SmoothFun d`. -/
noncomputable def SmoothFunAlg.toTensorAlgEquivℝ :
    SmoothFunAlg d 𝒜 ≃ₐ[ℝ] (𝒜 ⊗[ℝ] SmoothFun d) where
  toRingEquiv := SmoothFunAlg.toTensorRingEquiv
  commutes' _ := rfl

@[simp]
theorem SmoothFunAlg.toTensorAlgEquivℝ_apply (x : SmoothFunAlg d 𝒜) :
    SmoothFunAlg.toTensorAlgEquivℝ x = x.toTensor := by
  simp [SmoothFunAlg.toTensorAlgEquivℝ, SmoothFunAlg.toTensorRingEquiv]

@[simp]
theorem SmoothFunAlg.toTensorAlgEquivℝ_symm_apply (t : 𝒜 ⊗[ℝ] SmoothFun d) :
    (SmoothFunAlg.toTensorAlgEquivℝ (d := d) (𝒜 := 𝒜)).symm t = ⟨t⟩ :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- Tensor induction principle for `SmoothFunAlg d 𝒜`. -/
theorem SmoothFunAlg.inductionOn {motive : SmoothFunAlg d 𝒜 → Prop} (x : SmoothFunAlg d 𝒜)
    (tmul : ∀ a f, motive ⟨a ⊗ₜ[ℝ] f⟩)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul a f => exact tmul a f
  | add u v hu hv => exact add ⟨u⟩ ⟨v⟩ hu hv

/-- Canonical inclusion `C^∞(ℝ^d) →ₐ[ℝ] C^∞_𝒜`, sending `f ↦ 1 ⊗ₜ f`. -/
noncomputable def ofSmoothFun : SmoothFun d →ₐ[ℝ] SmoothFunAlg d 𝒜 :=
  (SmoothFunAlg.toTensorAlgEquivℝ (d := d) (𝒜 := 𝒜)).symm.toAlgHom.comp
    Algebra.TensorProduct.includeRight

theorem ofSmoothFun_def :
    (ofSmoothFun (d := d) (𝒜 := 𝒜)) =
      (SmoothFunAlg.toTensorAlgEquivℝ (d := d) (𝒜 := 𝒜)).symm.toAlgHom.comp
        Algebra.TensorProduct.includeRight := by rfl

@[simp]
theorem ofSmoothFun_apply (f : SmoothFun d) :
    (ofSmoothFun f : SmoothFunAlg d 𝒜) = ⟨(1 : 𝒜) ⊗ₜ[ℝ] f⟩ := by
  simp [ofSmoothFun]

/-- Pointwise evaluation `ev_x : C^∞_𝒜 →ₐ[𝒜] 𝒜` at `x ∈ ℝ^d`. -/
noncomputable def evalAt (x : EuclideanSpace ℝ (Fin d)) : SmoothFunAlg d 𝒜 →ₐ[𝒜] 𝒜 :=
  (Algebra.TensorProduct.lift (Algebra.ofId 𝒜 𝒜)
    ((Algebra.ofId ℝ 𝒜).comp
      { toFun := fun f : SmoothFun d ↦ f ⟨x, trivial⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl })
    (fun _ _ ↦ Commute.all _ _)).comp
    (SmoothFunAlg.toTensorAlgEquiv (d := d) (𝒜 := 𝒜)).toAlgHom

@[simp]
theorem evalAt_tmul (x : EuclideanSpace ℝ (Fin d)) (a : 𝒜) (f : SmoothFun d) :
    evalAt x ⟨a ⊗ₜ[ℝ] f⟩ = a * algebraMap ℝ 𝒜 (f ⟨x, trivial⟩) := by
  simp [evalAt]
  rfl

theorem evalAt_ofSmoothFun (x : EuclideanSpace ℝ (Fin d)) (f : SmoothFun d) :
    evalAt (𝒜 := 𝒜) x (ofSmoothFun f) = algebraMap ℝ 𝒜 (f ⟨x, trivial⟩) := by
  simp

/-- The `i`-th `𝒜`-linear partial derivation `∂_i` on `C^∞_𝒜`, treating elements of `𝒜` as
constants. -/
noncomputable def partialDeriv (i : Fin d) : SmoothFunAlg d 𝒜 →ₗ[𝒜] SmoothFunAlg d 𝒜 :=
  (SmoothFunAlg.toTensorAlgEquiv (d := d) (𝒜 := 𝒜)).symm.toLinearEquiv.toLinearMap.comp
    (((partialDerivSmooth i).baseChange 𝒜).comp
      (SmoothFunAlg.toTensorAlgEquiv (d := d) (𝒜 := 𝒜)).toLinearEquiv.toLinearMap)

theorem partialDeriv_def (i : Fin d) :
    partialDeriv (𝒜 := 𝒜) i =
      (SmoothFunAlg.toTensorAlgEquiv (d := d) (𝒜 := 𝒜)).symm.toLinearEquiv.toLinearMap.comp
        (((partialDerivSmooth i).baseChange 𝒜).comp
          (SmoothFunAlg.toTensorAlgEquiv (d := d) (𝒜 := 𝒜)).toLinearEquiv.toLinearMap) := by
  rfl

@[simp]
theorem partialDeriv_tmul (i : Fin d) (a : 𝒜) (f : SmoothFun d) :
    partialDeriv i ⟨a ⊗ₜ[ℝ] f⟩ = ⟨a ⊗ₜ[ℝ] partialDerivSmooth i f⟩ := by
  simp [partialDeriv]

theorem partialDeriv_ofSmoothFun (i : Fin d) (f : SmoothFun d) :
    partialDeriv i (ofSmoothFun (𝒜 := 𝒜) f) = ofSmoothFun (partialDerivSmooth i f) := by
  simp

/-- Partial derivative of an embedded univariate function `1 ⊗ (x ↦ f (x i))` in `C^∞_𝒜`. -/
theorem partialDeriv_coordEmbed (j i : Fin d) (f : SmoothFun1) :
    partialDeriv j (ofSmoothFun (𝒜 := 𝒜) (coordEmbed i f)) =
      if j = i then ofSmoothFun (coordEmbed i (derivSmooth f)) else 0 := by
  rw [partialDeriv_ofSmoothFun, partialDerivSmooth_coordEmbed]
  split_ifs <;> simp

/-- Partial derivative of a coordinate function `1 ⊗ x_i` in `C^∞_𝒜`. -/
theorem partialDeriv_coordFun (j i : Fin d) :
    partialDeriv j (ofSmoothFun (𝒜 := 𝒜) (coordFun i)) = if j = i then 1 else 0 := by
  rw [partialDeriv_ofSmoothFun, partialDerivSmooth_coordFun]
  split_ifs <;> simp [SmoothFunAlg.ext_iff, Algebra.TensorProduct.one_def]

/-- Partial derivations on `C^∞_𝒜` commute. -/
theorem partialDeriv_comm (i j : Fin d) (F : SmoothFunAlg d 𝒜) :
    partialDeriv i (partialDeriv j F) = partialDeriv j (partialDeriv i F) := by
  induction F using SmoothFunAlg.inductionOn with
  | tmul a f => simp [partialDerivSmooth_comm]
  | add x y hx hy => simp [hx, hy]

/-- Leibniz product rule for `partialDeriv` on `C^∞_𝒜`. -/
theorem partialDeriv_mul (i : Fin d) (F G : SmoothFunAlg d 𝒜) :
    partialDeriv i (F * G) = partialDeriv i F * G + F * partialDeriv i G := by
  induction F using SmoothFunAlg.inductionOn with
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy]
    abel
  | tmul a f =>
    induction G using SmoothFunAlg.inductionOn with
    | add u v hu hv =>
      simp only [mul_add, map_add, hu, hv]
      abel
    | tmul b g =>
      have hmul : (⟨a ⊗ₜ[ℝ] f⟩ : SmoothFunAlg d 𝒜) * ⟨b ⊗ₜ[ℝ] g⟩ =
          ⟨(a * b) ⊗ₜ[ℝ] (f * g)⟩ :=
        SmoothFunAlg.ext (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _)
      have hadd : (⟨(a * b) ⊗ₜ[ℝ] (partialDerivSmooth i f * g)⟩ : SmoothFunAlg d 𝒜) +
          ⟨(a * b) ⊗ₜ[ℝ] (f * partialDerivSmooth i g)⟩ =
          ⟨(a * b) ⊗ₜ[ℝ] (partialDerivSmooth i f * g + f * partialDerivSmooth i g)⟩ :=
        SmoothFunAlg.ext (TensorProduct.tmul_add _ _ _).symm
      rw [hmul, partialDeriv_tmul, partialDerivSmooth_mul, ← hadd, partialDeriv_tmul,
        partialDeriv_tmul]
      simp [SmoothFunAlg.ext_iff, Algebra.TensorProduct.tmul_mul_tmul]

@[simp]
theorem partialDeriv_one (i : Fin d) : partialDeriv i (1 : SmoothFunAlg d 𝒜) = 0 := by
  change partialDeriv i ⟨(1 : 𝒜) ⊗ₜ[ℝ] (1 : SmoothFun d)⟩ = 0
  simp

theorem partialDeriv_algebraMap (i : Fin d) (a : 𝒜) :
    partialDeriv i (algebraMap 𝒜 (SmoothFunAlg d 𝒜) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, partialDeriv_one, smul_zero]

/-- Leibniz rule for a finite product in `C^∞_𝒜`. -/
theorem partialDeriv_prod {ι : Type*} [DecidableEq ι] (i : Fin d) (s : Finset ι)
    (f : ι → SmoothFunAlg d 𝒜) :
    partialDeriv i (∏ j ∈ s, f j) =
      ∑ j ∈ s, ∏ k ∈ s, if k = j then partialDeriv i (f k) else f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, partialDeriv_mul, ih, Finset.sum_insert ha]
    congr 1
    · rw [Finset.prod_insert ha]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
      simp [hka]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.prod_insert ha]
      have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
      simp [haj]

end SmoothFunAlgAPI

/-! ### Tensor Spaces `TensorSmooth d 𝒜 m` and Tensor Derivations (Eqs. 2.1–2.5) -/

/-- The `m`-fold `𝒜`-tensor product `C^∞_𝒜 ⊗_𝒜 ... ⊗_𝒜 C^∞_𝒜`. -/
abbrev TensorSmooth (d : ℕ) (𝒜 : Type*) [CommRing 𝒜] [Algebra ℝ 𝒜] (m : ℕ) : Type _ :=
  ⨂[𝒜] (_ : Fin m), SmoothFunAlg d 𝒜

section TensorSmoothAPI

variable {d : ℕ} {𝒜 : Type*} [CommRing 𝒜] [Algebra ℝ 𝒜]

/-- Pointwise multiplication map `m : ⨂^m C^∞_𝒜 →ₗ[𝒜] C^∞_𝒜` (Definition 2.2). -/
noncomputable def tensorMul {m : ℕ} : TensorSmooth d 𝒜 m →ₗ[𝒜] SmoothFunAlg d 𝒜 :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra 𝒜 (Fin m) (SmoothFunAlg d 𝒜))

@[simp]
theorem tensorMul_tprod {m : ℕ} (f : Fin m → SmoothFunAlg d 𝒜) :
    tensorMul (⨂ₜ[𝒜] j, f j) = ∏ j, f j := by
  simp [tensorMul]

/-- Canonical `𝒜`-linear equivalence `C^∞_𝒜 ≃ₗ[𝒜] ⨂^1 C^∞_𝒜`. -/
noncomputable def ofTensor1 : SmoothFunAlg d 𝒜 ≃ₗ[𝒜] TensorSmooth d 𝒜 1 :=
  (PiTensorProduct.subsingletonEquiv (R := 𝒜) (s := fun _ : Fin 1 ↦ SmoothFunAlg d 𝒜)
    (0 : Fin 1)).symm

@[simp]
theorem ofTensor1_apply (f : SmoothFunAlg d 𝒜) :
    ofTensor1 f = ⨂ₜ[𝒜] (_ : Fin 1), f := by
  simp [ofTensor1]

@[simp]
theorem ofTensor1_symm_tprod (f : Fin 1 → SmoothFunAlg d 𝒜) :
    (ofTensor1 (d := d) (𝒜 := 𝒜)).symm (⨂ₜ[𝒜] j, f j) = f 0 := by
  simp [ofTensor1]

theorem tensorMul_ofTensor1 (f : SmoothFunAlg d 𝒜) :
    tensorMul (ofTensor1 f) = f := by
  simp [ofTensor1_apply]

/-- Partial derivation `∂_{i, x_k}` acting solely on the `k`-th tensor factor. -/
noncomputable def slotPartialDeriv {m : ℕ} (k : Fin m) (i : Fin d) :
    Module.End 𝒜 (TensorSmooth d 𝒜 m) :=
  PiTensorProduct.map fun j ↦ if j = k then partialDeriv i else LinearMap.id

@[simp]
theorem slotPartialDeriv_tprod {m : ℕ} (k : Fin m) (i : Fin d) (f : Fin m → SmoothFunAlg d 𝒜) :
    slotPartialDeriv k i (⨂ₜ[𝒜] j, f j) =
      ⨂ₜ[𝒜] j, if j = k then partialDeriv i (f j) else f j := by
  simp only [slotPartialDeriv, PiTensorProduct.map_tprod]
  congr 1; funext j; split_ifs <;> rfl

/-- Slot partial derivations commute across all tensor slots and coordinate directions. -/
theorem commute_slotPartialDeriv {m : ℕ} (k₁ k₂ : Fin m) (i₁ i₂ : Fin d) :
    Commute (slotPartialDeriv (d := d) (𝒜 := 𝒜) k₁ i₁) (slotPartialDeriv k₂ i₂) := by
  change slotPartialDeriv k₁ i₁ ∘ₗ slotPartialDeriv k₂ i₂ =
    slotPartialDeriv k₂ i₂ ∘ₗ slotPartialDeriv k₁ i₁
  apply PiTensorProduct.ext
  ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, slotPartialDeriv_tprod]
  congr 1; funext j
  split_ifs
  · exact partialDeriv_comm i₁ i₂ (f j)
  · rfl
  · rfl
  · rfl

/-- The tensor partial derivation `∂_{i, ⊗^m} = ∑_k ∂_{i, x_k}` (Eqs. (2.1)–(2.2)). -/
noncomputable def tensorPartialDeriv {m : ℕ} (i : Fin d) : Module.End 𝒜 (TensorSmooth d 𝒜 m) :=
  ∑ k : Fin m, slotPartialDeriv k i

theorem tensorPartialDeriv_def {m : ℕ} (i : Fin d) :
    tensorPartialDeriv (d := d) (𝒜 := 𝒜) (m := m) i = ∑ k : Fin m, slotPartialDeriv k i := by rfl

theorem tensorPartialDeriv_tprod {m : ℕ} (i : Fin d) (f : Fin m → SmoothFunAlg d 𝒜) :
    tensorPartialDeriv i (⨂ₜ[𝒜] j, f j) =
      ∑ k : Fin m, ⨂ₜ[𝒜] j, if j = k then partialDeriv i (f j) else f j := by
  simp [tensorPartialDeriv]

/-- Action of `tensorPartialDeriv i` on a `1`-fold tensor `ofTensor1 f`. -/
theorem tensorPartialDeriv_ofTensor1 (i : Fin d) (f : SmoothFunAlg d 𝒜) :
    tensorPartialDeriv i (ofTensor1 f) = ofTensor1 (partialDeriv i f) := by
  rw [ofTensor1_apply, tensorPartialDeriv_tprod, Fin.sum_univ_one]
  have hfn : (fun j : Fin 1 ↦ if j = 0 then partialDeriv i f else f) =
      fun _ ↦ partialDeriv i f :=
    funext fun j ↦ ite_eq_left_iff.mpr fun hne ↦ (hne (Subsingleton.elim j 0)).elim
  rw [hfn, ofTensor1_apply]

/-- Tensor partial derivations commute. -/
theorem commute_tensorPartialDeriv {m : ℕ} (i j : Fin d) :
    Commute (tensorPartialDeriv (d := d) (𝒜 := 𝒜) (m := m) i) (tensorPartialDeriv j) := by
  simp only [tensorPartialDeriv]
  exact Commute.sum_left _ _ _ fun k₁ _ ↦
    Commute.sum_right _ _ _ fun k₂ _ ↦ commute_slotPartialDeriv k₁ k₂ i j

/-- Pointwise multiplication intertwines `tensorPartialDeriv` with `partialDeriv`. -/
theorem tensorMul_comp_tensorPartialDeriv {m : ℕ} (i : Fin d) :
    (tensorMul (d := d) (𝒜 := 𝒜) (m := m)).comp (tensorPartialDeriv i) =
      (partialDeriv i).comp tensorMul := by
  apply PiTensorProduct.ext
  ext f
  simp [tensorPartialDeriv_tprod, partialDeriv_prod]

theorem tensorMul_tensorPartialDeriv {m : ℕ} (i : Fin d) (F : TensorSmooth d 𝒜 m) :
    tensorMul (tensorPartialDeriv i F) = partialDeriv i (tensorMul F) :=
  LinearMap.congr_fun (tensorMul_comp_tensorPartialDeriv i) F

/-- Canonical `𝒜`-linear equivalence `(⨂^m C^∞_𝒜) ⊗_𝒜 (⨂^n C^∞_𝒜) ≃ₗ[𝒜] ⨂^{m+n} C^∞_𝒜`. -/
noncomputable def tensorSplitEquiv (m n : ℕ) :
    TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n ≃ₗ[𝒜] TensorSmooth d 𝒜 (m + n) :=
  (PiTensorProduct.tmulEquiv 𝒜 (SmoothFunAlg d 𝒜)).trans
    (PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) finSumFinEquiv)

@[simp]
theorem tensorSplitEquiv_tmul_tprod {m n : ℕ} (f : Fin m → SmoothFunAlg d 𝒜)
    (g : Fin n → SmoothFunAlg d 𝒜) :
    tensorSplitEquiv m n ((⨂ₜ[𝒜] a, f a) ⊗ₜ[𝒜] (⨂ₜ[𝒜] b, g b)) =
      ⨂ₜ[𝒜] k, Sum.elim f g (finSumFinEquiv.symm k) := by
  simp [tensorSplitEquiv]

@[simp]
theorem tensorSplitEquiv_symm_tprod {m n : ℕ} (h : Fin (m + n) → SmoothFunAlg d 𝒜) :
    (tensorSplitEquiv m n).symm (⨂ₜ[𝒜] k, h k) =
      (⨂ₜ[𝒜] a, h (finSumFinEquiv (.inl a))) ⊗ₜ[𝒜] (⨂ₜ[𝒜] b, h (finSumFinEquiv (.inr b))) := by
  simp [tensorSplitEquiv]

/-- Pointwise multiplication sends a split tensor `F ⊗ G` to `tensorMul F * tensorMul G`. -/
theorem tensorMul_tensorSplitEquiv {m n : ℕ} (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    tensorMul (tensorSplitEquiv m n (F ⊗ₜ[𝒜] G)) = tensorMul F * tensorMul G := by
  induction F using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction G using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
        tensorSplitEquiv_tmul_tprod, tensorMul_tprod, smul_mul_assoc, mul_smul_comm]
      congr 2
      rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      simp
    | add u v hu hv => simp [TensorProduct.tmul_add, mul_add, hu, hv]
  | add x y hx hy => simp [TensorProduct.add_tmul, add_mul, hx, hy]

/-- Left-slot transport of `slotPartialDeriv` across `tensorSplitEquiv`. -/
theorem slotPartialDeriv_inl_tensorSplitEquiv {m n : ℕ} (a : Fin m) (i : Fin d)
    (T : TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n) :
    slotPartialDeriv (finSumFinEquiv (.inl a)) i (tensorSplitEquiv m n T) =
      tensorSplitEquiv m n ((slotPartialDeriv a i).rTensor (TensorSmooth d 𝒜 n) T) := by
  induction T using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul F G =>
    induction F using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      induction G using PiTensorProduct.induction_on with
      | smul_tprod s g =>
        simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
          LinearMap.rTensor_tmul, tensorSplitEquiv_tmul_tprod, slotPartialDeriv_tprod]
        congr 3; funext k
        cases hk : finSumFinEquiv.symm k with
        | inl a' =>
          have hkk : k = finSumFinEquiv (.inl a') := by rw [← hk, Equiv.apply_symm_apply]
          subst hkk
          simp
        | inr b' =>
          have hkk : k = finSumFinEquiv (.inr b') := by rw [← hk, Equiv.apply_symm_apply]
          subst hkk
          have hne : Fin.natAdd m b' ≠ Fin.castAdd n a := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
          simp [hne]
      | add u v hu hv =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hu, hv]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hx, hy]

/-- Right-slot transport of `slotPartialDeriv` across `tensorSplitEquiv`. -/
theorem slotPartialDeriv_inr_tensorSplitEquiv {m n : ℕ} (b : Fin n) (i : Fin d)
    (T : TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n) :
    slotPartialDeriv (finSumFinEquiv (.inr b)) i (tensorSplitEquiv m n T) =
      tensorSplitEquiv m n ((slotPartialDeriv b i).lTensor (TensorSmooth d 𝒜 m) T) := by
  induction T using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul F G =>
    induction F using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      induction G using PiTensorProduct.induction_on with
      | smul_tprod s g =>
        simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
          LinearMap.lTensor_tmul, tensorSplitEquiv_tmul_tprod, slotPartialDeriv_tprod]
        congr 3; funext k
        cases hk : finSumFinEquiv.symm k with
        | inl a' =>
          have hkk : k = finSumFinEquiv (.inl a') := by rw [← hk, Equiv.apply_symm_apply]
          subst hkk
          have hne : Fin.castAdd n a' ≠ Fin.natAdd m b := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
          simp [hne]
        | inr b' =>
          have hkk : k = finSumFinEquiv (.inr b') := by rw [← hk, Equiv.apply_symm_apply]
          subst hkk
          simp
      | add u v hu hv =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hu, hv]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hx, hy]

/-- Coproduct splitting of `tensorPartialDeriv` (Eqs. (2.3)–(2.4)):
`∂_{i, ⊗^{m+n}} = ∂_{i, ⊗^m} ⊗ id_n + id_m ⊗ ∂_{i, ⊗^n}`. -/
theorem tensorPartialDeriv_split {m n : ℕ} (i : Fin d)
    (T : TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n) :
    tensorPartialDeriv i (tensorSplitEquiv m n T) =
      tensorSplitEquiv m n
        ((tensorPartialDeriv i).rTensor (TensorSmooth d 𝒜 n) T +
          (tensorPartialDeriv i).lTensor (TensorSmooth d 𝒜 m) T) := by
  have hr : ∀ U : TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n,
      (tensorPartialDeriv i).rTensor (TensorSmooth d 𝒜 n) U =
        ∑ a : Fin m, (slotPartialDeriv a i).rTensor (TensorSmooth d 𝒜 n) U := by
    intro U
    induction U using TensorProduct.inductionOn with
    | tmul F G =>
      simp [tensorPartialDeriv, LinearMap.rTensor_tmul, TensorProduct.sum_tmul]
    | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
  have hl : ∀ U : TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n,
      (tensorPartialDeriv i).lTensor (TensorSmooth d 𝒜 m) U =
        ∑ b : Fin n, (slotPartialDeriv b i).lTensor (TensorSmooth d 𝒜 m) U := by
    intro U
    induction U using TensorProduct.inductionOn with
    | tmul F G =>
      simp [tensorPartialDeriv, LinearMap.lTensor_tmul, TensorProduct.tmul_sum]
    | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
  rw [hr, hl]
  simp only [tensorPartialDeriv, LinearMap.sum_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [slotPartialDeriv_inl_tensorSplitEquiv, slotPartialDeriv_inr_tensorSplitEquiv,
    ← map_sum, ← map_add]

/-- The pairwise bivector operator `𝒦_{a,b} = ∑_{i,j} K_{ij} ∂_{i,x_a} ∂_{j,x_b}` acting on
slots `a` and `b` of `TensorSmooth d 𝒜 m`. -/
noncomputable def pairBivectorOp {m : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) (a b : Fin m) :
    Module.End 𝒜 (TensorSmooth d 𝒜 m) :=
  ∑ i : Fin d, ∑ j : Fin d, K i j • (slotPartialDeriv a i ∘ₗ slotPartialDeriv b j)

theorem pairBivectorOp_def {m : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) (a b : Fin m) :
    pairBivectorOp K a b =
      ∑ i : Fin d, ∑ j : Fin d, K i j • (slotPartialDeriv a i ∘ₗ slotPartialDeriv b j) := by rfl

/-- All pairwise bivector operators commute, even for different propagator matrices. -/
theorem commute_pairBivectorOp {m : ℕ} (K K' : Matrix (Fin d) (Fin d) 𝒜) (a b c e : Fin m) :
    Commute (pairBivectorOp K a b) (pairBivectorOp K' c e) := by
  simp only [pairBivectorOp]
  refine Commute.sum_left _ _ _ fun i₁ _ ↦ Commute.sum_left _ _ _ fun j₁ _ ↦
    Commute.sum_right _ _ _ fun i₂ _ ↦ Commute.sum_right _ _ _ fun j₂ _ ↦ ?_
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  exact (commute_slotPartialDeriv a c i₁ i₂).mul_left
    (commute_slotPartialDeriv b c j₁ i₂) |>.mul_right
    ((commute_slotPartialDeriv a e i₁ j₂).mul_left (commute_slotPartialDeriv b e j₁ j₂))

/-- The bivector operator `𝒦 = ∑_{i,j} K_{ij} ∂_{i,⊗^m} ⊗ ∂_{j,⊗^n}` acting on
`(⨂^m C^∞_𝒜) ⊗_𝒜 (⨂^n C^∞_𝒜)` (Definition 2.1). -/
noncomputable def bivectorOp {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) :
    Module.End 𝒜 (TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n) :=
  ∑ i : Fin d, ∑ j : Fin d,
    K i j • TensorProduct.map (tensorPartialDeriv i) (tensorPartialDeriv j)

theorem bivectorOp_def {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) :
    bivectorOp (m := m) (n := n) K =
      ∑ i : Fin d, ∑ j : Fin d,
        K i j • TensorProduct.map (tensorPartialDeriv i) (tensorPartialDeriv j) := by rfl

theorem bivectorOp_tmul {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    bivectorOp K (F ⊗ₜ[𝒜] G) =
      ∑ i : Fin d, ∑ j : Fin d,
        K i j • (tensorPartialDeriv i F ⊗ₜ[𝒜] tensorPartialDeriv j G) := by
  simp [bivectorOp]

@[simp]
theorem bivectorOp_zero {m n : ℕ} :
    bivectorOp (d := d) (𝒜 := 𝒜) (m := m) (n := n) 0 = 0 := by
  simp [bivectorOp]

theorem bivectorOp_add {m n : ℕ} (K K' : Matrix (Fin d) (Fin d) 𝒜) :
    bivectorOp (m := m) (n := n) (K + K') = bivectorOp K + bivectorOp K' := by
  simp only [bivectorOp, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem bivectorOp_sub {m n : ℕ} (K K' : Matrix (Fin d) (Fin d) 𝒜) :
    bivectorOp (m := m) (n := n) (K - K') = bivectorOp K - bivectorOp K' :=
  LinearMap.ext fun T ↦ by
    simp only [bivectorOp, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Bivector operators for any two propagator matrices commute. -/
theorem commute_bivectorOp {m n : ℕ} (K K' : Matrix (Fin d) (Fin d) 𝒜) :
    Commute (bivectorOp (m := m) (n := n) K) (bivectorOp K') := by
  simp only [bivectorOp]
  refine Commute.sum_left _ _ _ fun i₁ _ ↦ Commute.sum_left _ _ _ fun j₁ _ ↦
    Commute.sum_right _ _ _ fun i₂ _ ↦ Commute.sum_right _ _ _ fun j₂ _ ↦ ?_
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  change TensorProduct.map (tensorPartialDeriv i₁) (tensorPartialDeriv j₁) ∘ₗ
      TensorProduct.map (tensorPartialDeriv i₂) (tensorPartialDeriv j₂) =
    TensorProduct.map (tensorPartialDeriv i₂) (tensorPartialDeriv j₂) ∘ₗ
      TensorProduct.map (tensorPartialDeriv i₁) (tensorPartialDeriv j₁)
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
  have hi : tensorPartialDeriv (d := d) (𝒜 := 𝒜) (m := m) i₁ ∘ₗ tensorPartialDeriv i₂ =
      tensorPartialDeriv i₂ ∘ₗ tensorPartialDeriv i₁ := commute_tensorPartialDeriv i₁ i₂
  have hj : tensorPartialDeriv (d := d) (𝒜 := 𝒜) (m := n) j₁ ∘ₗ tensorPartialDeriv j₂ =
      tensorPartialDeriv j₂ ∘ₗ tensorPartialDeriv j₁ := commute_tensorPartialDeriv j₁ j₂
  rw [hi, hj]

/-- Transport of `bivectorOp K` across `tensorSplitEquiv` produces `∑_{a,b} 𝒦_{a,b}` (Eq. 2.4). -/
theorem tensorSplitEquiv_bivectorOp {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (T : TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n) :
    tensorSplitEquiv m n (bivectorOp K T) =
      (∑ a : Fin m, ∑ b : Fin n,
        pairBivectorOp K (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr b)))
        (tensorSplitEquiv m n T) := by
  have hmap : ∀ (i j : Fin d),
      tensorSplitEquiv m n
          (TensorProduct.map (tensorPartialDeriv (d := d) (𝒜 := 𝒜) (m := m) i)
            (tensorPartialDeriv (m := n) j) T) =
        ∑ a : Fin m, ∑ b : Fin n,
          slotPartialDeriv (finSumFinEquiv (.inl a)) i
            (slotPartialDeriv (finSumFinEquiv (.inr b)) j (tensorSplitEquiv m n T)) := by
    intro i j
    have hT : TensorProduct.map (tensorPartialDeriv (d := d) (𝒜 := 𝒜) (m := m) i)
          (tensorPartialDeriv (m := n) j) T =
        ∑ a : Fin m, ∑ b : Fin n,
          (slotPartialDeriv a i).rTensor (TensorSmooth d 𝒜 n)
            ((slotPartialDeriv b j).lTensor (TensorSmooth d 𝒜 m) T) := by
      induction T using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [map_add, hx, hy, Finset.sum_add_distrib]
      | tmul F G =>
        simp only [TensorProduct.map_tmul, tensorPartialDeriv, LinearMap.sum_apply,
          TensorProduct.sum_tmul, TensorProduct.tmul_sum, LinearMap.lTensor_tmul,
          LinearMap.rTensor_tmul]
        rw [Finset.sum_comm]
    rw [hT, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← slotPartialDeriv_inl_tensorSplitEquiv, ← slotPartialDeriv_inr_tensorSplitEquiv]
  simp only [bivectorOp, pairBivectorOp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, LinearMap.comp_apply, hmap, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]

end TensorSmoothAPI

end Papers.arxiv_1908_09666
