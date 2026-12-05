module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian-Horia Vasilescu, "Quaternionic
   Regularity via Analytic Functional Calculus", arXiv:1905.13051 (v1),
   https://arxiv.org/abs/1905.13051. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Quaternion
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Hamilton's Algebra and Its Associated Complex $C^*$-Algebra $\mathbb{M}$

This module formalizes Section 2.1 and Section 2.2 of Florian-Horia Vasilescu,
*Quaternionic Regularity via Analytic Functional Calculus* (`arXiv:1905.13051v1`):

1. **Hamilton's algebra $\mathbb{H}$ (`\label{HA}`)**: basic algebraic, conjugation, norm,
   inversion, and real $C^*$-algebra identities on `Quaternion ℝ` ($\mathbb{H}$).
2. **Complexified quaternions $\mathbb{M} = \mathbb{H} + i\mathbb{H}$**: the associative complex
   $*$-algebra `ComplexQuaternion` with multiplication
   $(x_1 + i x_2)(y_1 + i y_2) = (x_1 y_1 - x_2 y_2) + i(x_1 y_2 + x_2 y_1)$,
   $C^*$-involution $(x_1 + i x_2)^* = x_1^* - i x_2^*$, multiplicative complexification
   conjugation $\overline{x_1 + i x_2} = x_1 - i x_2$ (`conjM`), canonical linear equivalences with
   `TauCeti.Complexification ℍ` and `ℂ ⊗[ℝ] ℍ`, and central embedding of $\mathbb{C}$ and
   real $*$-embedding of $\mathbb{H}$.
3. **$C^*$-algebra structure and uniqueness (`\label{HinM}`)**: explicit complex
   $*$-algebra isomorphism `toMatrixTwo : ComplexQuaternion ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`,
   the induced `CStarAlgebra ComplexQuaternion` structure making `ofQuat : ℍ →+* ComplexQuaternion`
   an isometric real $*$-embedding, and uniqueness of any $C^*$-algebra norm on $\mathbb{M}$.

## Main declarations

- `ComplexQuaternion`: the complexified quaternion algebra $\mathbb{M} = \mathbb{H} + i\mathbb{H}$.
- `ComplexQuaternion.ofQuat`: canonical real $*$-algebra embedding
  $\mathbb{H} \hookrightarrow \mathbb{M}$.
- `ComplexQuaternion.conjM`: multiplicative complexification conjugation
  $\overline{x + i y} = x - i y$, characterizing $\mathbb{H}$ as
  $\{a \in \mathbb{M} \mid \bar{a} = a\}$.
- `ComplexQuaternion.toMatrixTwo`: explicit complex $*$-algebra isomorphism
  $\mathbb{M} \simeq⋆ₐ[\mathbb{C}] M_2(\mathbb{C})$.
- `ComplexQuaternion.instCStarAlgebra`, `ComplexQuaternion.norm_ofQuat`,
  `ComplexQuaternion.cstar_norm_unique`: existence and uniqueness of the $C^*$-algebra structure
  on $\mathbb{M}$ containing $\mathbb{H}$ as a real $C^*$-subalgebra (`\label{HinM}`).

## Source correspondence

- `main.tex` Section 2.1 (`\label{HA}`):
  `quat_inv_eq_normSq_inv_mul_star`, `quat_re_eq_half_add_star`, `quat_im_eq_half_sub_star`,
  `quat_norm_star_mul_self`, `quat_norm_star_mul_self_le_add`.
- `main.tex` Section 2.2, Theorem 1 (`\label{HinM}`):
  `ComplexQuaternion`, `ComplexQuaternion.ofQuat`, `ComplexQuaternion.conjM`,
  `ComplexQuaternion.conjM_eq_self_iff`, `ComplexQuaternion.toMatrixTwo`,
  `ComplexQuaternion.instCStarAlgebra`, `ComplexQuaternion.norm_ofQuat`,
  `ComplexQuaternion.cstar_norm_unique`.
-/

@[expose] public section

open scoped Quaternion TensorProduct Matrix.Norms.L2Operator

namespace Papers.arxiv_1905_13051

/-! ### 1. Hamilton's algebra $\mathbb{H}$ (`\label{HA}`) -/

section HamiltonAlgebra

/-- Inversion formula $x^{-1} = \|x\|^{-2} x^*$ for quaternions $x \in \mathbb{H}$. -/
theorem quat_inv_eq_normSq_inv_mul_star (x : ℍ) :
    x⁻¹ = (‖x‖ ^ 2)⁻¹ • star x := by
  have hnsq : Quaternion.normSq x = ‖x‖ ^ 2 := by
    rw [Quaternion.normSq_eq_norm_mul_self, sq]
  rw [Quaternion.inv_def, hnsq]

/-- Real part formula $\mathrm{Re}(x) = \frac{1}{2}(x + x^*)$ in $\mathbb{H}$. -/
theorem quat_re_eq_half_add_star (x : ℍ) :
    (x.re : ℍ) = (2⁻¹ : ℝ) • (x + star x) := by
  ext <;> simp
  ring

/-- Imaginary part formula $\mathrm{Im}(x) = \frac{1}{2}(x - x^*)$ in $\mathbb{H}$. -/
theorem quat_im_eq_half_sub_star (x : ℍ) :
    x.im = (2⁻¹ : ℝ) • (x - star x) := by
  ext <;> simp <;> ring

/-- The real $C^*$-identity $\|x^* x\| = \|x\|^2$ in $\mathbb{H}$. -/
theorem quat_norm_star_mul_self (x : ℍ) : ‖star x * x‖ = ‖x‖ ^ 2 := by
  rw [norm_mul, norm_star, sq]

/-- Positivity inequality $\|x^* x\| \le \|x^* x + y^* y\|$ for all $x, y \in \mathbb{H}$. -/
theorem quat_norm_star_mul_self_le_add (x y : ℍ) :
    ‖star x * x‖ ≤ ‖star x * x + star y * y‖ := by
  have hx : star x * x = ((‖x‖ ^ 2 : ℝ) : ℍ) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  have hy : star y * y = ((‖y‖ ^ 2 : ℝ) : ℍ) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  rw [hx, hy, ← Quaternion.coe_add, Quaternion.norm_coe, Quaternion.norm_coe,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact le_add_of_nonneg_right (sq_nonneg _)

end HamiltonAlgebra

/-! ### 2. Complexified quaternion algebra $\mathbb{M} = \mathbb{H} + i\mathbb{H}$ -/

/-- The complexified quaternion algebra $\mathbb{M} = \mathbb{H} + i\mathbb{H}$, with elements
represented by their real quaternion part `re : ℍ` and imaginary quaternion part `im : ℍ`. -/
@[ext]
structure ComplexQuaternion where
  /-- Real quaternion component $x_1 \in \mathbb{H}$ of $x_1 + i x_2 \in \mathbb{M}$. -/
  re : ℍ
  /-- Imaginary quaternion component $x_2 \in \mathbb{H}$ of $x_1 + i x_2 \in \mathbb{M}$. -/
  im : ℍ

namespace ComplexQuaternion

/-- Embed a quaternion $x \in \mathbb{H}$ into $\mathbb{M}$ as $x + i \cdot 0$. -/
def ofQuat (x : ℍ) : ComplexQuaternion := ⟨x, 0⟩

/-- Unfolding identity for `ComplexQuaternion.ofQuat`. -/
theorem ofQuat_def (x : ℍ) : ofQuat x = ⟨x, 0⟩ := rfl

@[simp, grind =]
theorem ofQuat_re (x : ℍ) : (ofQuat x).re = x := rfl

@[simp, grind =]
theorem ofQuat_im (x : ℍ) : (ofQuat x).im = 0 := rfl

theorem ofQuat_injective : Function.Injective ofQuat := by
  intro x y h
  exact congrArg re h

@[simp, grind =]
theorem ofQuat_inj {x y : ℍ} : ofQuat x = ofQuat y ↔ x = y :=
  ofQuat_injective.eq_iff

instance : Zero ComplexQuaternion := ⟨⟨0, 0⟩⟩
instance : One ComplexQuaternion := ⟨⟨1, 0⟩⟩
instance : Add ComplexQuaternion := ⟨fun a b ↦ ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg ComplexQuaternion := ⟨fun a ↦ ⟨-a.re, -a.im⟩⟩
instance : Sub ComplexQuaternion := ⟨fun a b ↦ ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul ComplexQuaternion :=
  ⟨fun a b ↦ ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Star ComplexQuaternion := ⟨fun a ↦ ⟨star a.re, -star a.im⟩⟩
instance : SMul ℕ ComplexQuaternion := ⟨fun n a ↦ ⟨n • a.re, n • a.im⟩⟩
instance : SMul ℤ ComplexQuaternion := ⟨fun n a ↦ ⟨n • a.re, n • a.im⟩⟩
instance : SMul ℝ ComplexQuaternion := ⟨fun r a ↦ ⟨r • a.re, r • a.im⟩⟩
instance : SMul ℂ ComplexQuaternion :=
  ⟨fun c a ↦ ⟨c.re • a.re - c.im • a.im, c.im • a.re + c.re • a.im⟩⟩
instance : NatCast ComplexQuaternion := ⟨fun n ↦ ⟨(n : ℍ), 0⟩⟩
instance : IntCast ComplexQuaternion := ⟨fun n ↦ ⟨(n : ℍ), 0⟩⟩

@[simp, grind =] theorem zero_re : (0 : ComplexQuaternion).re = 0 := rfl
@[simp, grind =] theorem zero_im : (0 : ComplexQuaternion).im = 0 := rfl
@[simp, grind =] theorem one_re : (1 : ComplexQuaternion).re = 1 := rfl
@[simp, grind =] theorem one_im : (1 : ComplexQuaternion).im = 0 := rfl
@[simp, grind =] theorem add_re (a b : ComplexQuaternion) : (a + b).re = a.re + b.re := rfl
@[simp, grind =] theorem add_im (a b : ComplexQuaternion) : (a + b).im = a.im + b.im := rfl
@[simp, grind =] theorem neg_re (a : ComplexQuaternion) : (-a).re = -a.re := rfl
@[simp, grind =] theorem neg_im (a : ComplexQuaternion) : (-a).im = -a.im := rfl
@[simp, grind =] theorem sub_re (a b : ComplexQuaternion) : (a - b).re = a.re - b.re := rfl
@[simp, grind =] theorem sub_im (a b : ComplexQuaternion) : (a - b).im = a.im - b.im := rfl
@[simp, grind =] theorem mul_re (a b : ComplexQuaternion) :
    (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp, grind =] theorem mul_im (a b : ComplexQuaternion) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp, grind =] theorem star_re (a : ComplexQuaternion) : (star a).re = star a.re := rfl
@[simp, grind =] theorem star_im (a : ComplexQuaternion) : (star a).im = -star a.im := rfl
@[simp, grind =] theorem nsmul_re (n : ℕ) (a : ComplexQuaternion) : (n • a).re = n • a.re := rfl
@[simp, grind =] theorem nsmul_im (n : ℕ) (a : ComplexQuaternion) : (n • a).im = n • a.im := rfl
@[simp, grind =] theorem zsmul_re (n : ℤ) (a : ComplexQuaternion) : (n • a).re = n • a.re := rfl
@[simp, grind =] theorem zsmul_im (n : ℤ) (a : ComplexQuaternion) : (n • a).im = n • a.im := rfl
@[simp, grind =] theorem rsmul_re (r : ℝ) (a : ComplexQuaternion) : (r • a).re = r • a.re := rfl
@[simp, grind =] theorem rsmul_im (r : ℝ) (a : ComplexQuaternion) : (r • a).im = r • a.im := rfl
@[simp, grind =] theorem csmul_re (c : ℂ) (a : ComplexQuaternion) :
    (c • a).re = c.re • a.re - c.im • a.im := rfl
@[simp, grind =] theorem csmul_im (c : ℂ) (a : ComplexQuaternion) :
    (c • a).im = c.im • a.re + c.re • a.im := rfl
@[simp, grind =] theorem natCast_re (n : ℕ) : (n : ComplexQuaternion).re = n := rfl
@[simp, grind =] theorem natCast_im (n : ℕ) : (n : ComplexQuaternion).im = 0 := rfl
@[simp, grind =] theorem intCast_re (n : ℤ) : (n : ComplexQuaternion).re = n := rfl
@[simp, grind =] theorem intCast_im (n : ℤ) : (n : ComplexQuaternion).im = 0 := rfl

instance instAddCommGroup : AddCommGroup ComplexQuaternion where
  add_assoc a b c := by apply ComplexQuaternion.ext <;> simp [add_assoc]
  zero_add a := by apply ComplexQuaternion.ext <;> simp
  add_zero a := by apply ComplexQuaternion.ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by apply ComplexQuaternion.ext <;> simp
  nsmul_succ n a := by apply ComplexQuaternion.ext <;> simp [add_mul]
  zsmul := (· • ·)
  zsmul_zero' a := by apply ComplexQuaternion.ext <;> simp
  zsmul_succ' n a := by apply ComplexQuaternion.ext <;> simp [add_mul, add_comm]
  zsmul_neg' n a := by
    apply ComplexQuaternion.ext <;> simp [Int.negSucc_eq, add_mul, add_comm]
  neg_add_cancel a := by apply ComplexQuaternion.ext <;> simp
  add_comm a b := by apply ComplexQuaternion.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply ComplexQuaternion.ext <;> simp [sub_eq_add_neg]

instance instRing : Ring ComplexQuaternion where
  mul_assoc a b c := by
    apply ComplexQuaternion.ext
    · simp only [mul_re, mul_im]; noncomm_ring
    · simp only [mul_re, mul_im]; noncomm_ring
  one_mul a := by apply ComplexQuaternion.ext <;> simp
  mul_one a := by apply ComplexQuaternion.ext <;> simp
  left_distrib a b c := by
    apply ComplexQuaternion.ext
    · simp only [mul_re, add_re, add_im]; noncomm_ring
    · simp only [mul_im, add_re, add_im]; noncomm_ring
  right_distrib a b c := by
    apply ComplexQuaternion.ext
    · simp only [mul_re, add_re, add_im]; noncomm_ring
    · simp only [mul_im, add_re, add_im]; noncomm_ring
  zero_mul a := by apply ComplexQuaternion.ext <;> simp
  mul_zero a := by apply ComplexQuaternion.ext <;> simp
  natCast_zero := by apply ComplexQuaternion.ext <;> simp
  natCast_succ n := by apply ComplexQuaternion.ext <;> simp
  intCast_ofNat n := by apply ComplexQuaternion.ext <;> simp
  intCast_negSucc n := by apply ComplexQuaternion.ext <;> simp

instance instStarRing : StarRing ComplexQuaternion where
  star_involutive a := by apply ComplexQuaternion.ext <;> simp
  star_mul a b := by
    apply ComplexQuaternion.ext
    · simp only [star_re, mul_re, star_sub, star_mul, star_im, neg_mul, mul_neg, neg_neg]
    · simp only [star_im, mul_im, star_add, star_mul, neg_add_rev, mul_neg, neg_mul]
      abel
  star_add a b := by apply ComplexQuaternion.ext <;> simp [add_comm]

instance instModuleComplex : Module ℂ ComplexQuaternion where
  one_smul a := by apply ComplexQuaternion.ext <;> simp
  mul_smul c d a := by
    apply ComplexQuaternion.ext
    · simp only [csmul_re, csmul_im, Complex.mul_re, Complex.mul_im]
      module
    · simp only [csmul_re, csmul_im, Complex.mul_re, Complex.mul_im]
      module
  smul_zero c := by apply ComplexQuaternion.ext <;> simp
  smul_add c a b := by
    apply ComplexQuaternion.ext
    · simp only [csmul_re, add_re, add_im]; module
    · simp only [csmul_im, add_re, add_im]; module
  add_smul c d a := by
    apply ComplexQuaternion.ext
    · simp only [csmul_re, add_re, Complex.add_re, Complex.add_im, add_smul]
      abel
    · simp only [csmul_im, add_im, Complex.add_re, Complex.add_im, add_smul]
      abel
  zero_smul a := by apply ComplexQuaternion.ext <;> simp

instance instAlgebraComplex : Algebra ℂ ComplexQuaternion where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : ComplexQuaternion)
      map_one' := by apply ComplexQuaternion.ext <;> simp
      map_mul' c d := by
        apply ComplexQuaternion.ext
        · simp only [csmul_re, csmul_im, mul_re, one_re, one_im, Complex.mul_re, Algebra.smul_def,
            mul_one, mul_zero, sub_zero, add_zero, ← map_mul, ← map_sub]
        · simp only [csmul_re, csmul_im, mul_im, one_re, one_im, Complex.mul_im, Algebra.smul_def,
            mul_one, mul_zero, sub_zero, add_zero, ← map_mul, ← map_add]
      map_zero' := by apply ComplexQuaternion.ext <;> simp
      map_add' c d := add_smul c d (1 : ComplexQuaternion) }
  commutes' c a := by
    apply ComplexQuaternion.ext
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_re, csmul_re, csmul_im,
        one_re, one_im, Algebra.smul_def, mul_one, mul_zero, sub_zero, add_zero]
      rw [Algebra.commutes c.re a.re, Algebra.commutes c.im a.im]
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_im, csmul_re, csmul_im,
        one_re, one_im, Algebra.smul_def, mul_one, mul_zero, sub_zero, add_zero]
      rw [Algebra.commutes c.re a.im, Algebra.commutes c.im a.re]
      abel
  smul_def' c a := by
    apply ComplexQuaternion.ext
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, csmul_re, csmul_im, mul_re,
        one_re, one_im, Algebra.smul_def, mul_one, mul_zero, sub_zero, add_zero]
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, csmul_re, csmul_im, mul_im,
        one_re, one_im, Algebra.smul_def, mul_one, mul_zero, sub_zero, zero_add, add_comm]

instance instAlgebraReal : Algebra ℝ ComplexQuaternion where
  algebraMap :=
    { toFun := fun r ↦ ofQuat (r : ℍ)
      map_one' := by apply ComplexQuaternion.ext <;> simp
      map_mul' r s := by apply ComplexQuaternion.ext <;> simp
      map_zero' := by apply ComplexQuaternion.ext <;> simp
      map_add' r s := by apply ComplexQuaternion.ext <;> simp }
  commutes' r a := by
    apply ComplexQuaternion.ext
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_re, ofQuat_re, ofQuat_im,
        zero_mul, sub_zero, mul_zero]
      exact Algebra.commutes r a.re
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_im, ofQuat_re, ofQuat_im,
        zero_mul, add_zero, mul_zero, zero_add]
      exact Algebra.commutes r a.im
  smul_def' r a := by
    apply ComplexQuaternion.ext
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, rsmul_re, mul_re, ofQuat_re,
        ofQuat_im, zero_mul, sub_zero, Algebra.smul_def]
      rfl
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, rsmul_im, mul_im, ofQuat_re,
        ofQuat_im, zero_mul, add_zero, Algebra.smul_def]
      rfl

instance : IsScalarTower ℝ ℂ ComplexQuaternion where
  smul_assoc r c a := by
    apply ComplexQuaternion.ext
    · simp only [rsmul_re, csmul_re, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, smul_sub, smul_smul]
    · simp only [rsmul_im, csmul_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, smul_add, smul_smul]

instance : StarModule ℂ ComplexQuaternion where
  star_smul c a := by
    apply ComplexQuaternion.ext
    · simp [RCLike.star_def, sub_eq_add_neg]
    · simp [RCLike.star_def]
      abel

/-- Decomposition $a = \mathrm{ofQuat}(a.\mathrm{re}) + i \cdot \mathrm{ofQuat}(a.\mathrm{im})$. -/
theorem eq_ofQuat_add_I_smul (a : ComplexQuaternion) :
    a = ofQuat a.re + Complex.I • ofQuat a.im := by
  apply ComplexQuaternion.ext <;> simp

@[simp, grind =]
theorem algebraMap_complex_re (c : ℂ) : (algebraMap ℂ ComplexQuaternion c).re = (c.re : ℍ) := by
  change (c • (1 : ComplexQuaternion)).re = (c.re : ℍ)
  rw [csmul_re, one_re, one_im, smul_zero, sub_zero, Algebra.smul_def, mul_one]
  rfl

@[simp, grind =]
theorem algebraMap_complex_im (c : ℂ) : (algebraMap ℂ ComplexQuaternion c).im = (c.im : ℍ) := by
  change (c • (1 : ComplexQuaternion)).im = (c.im : ℍ)
  rw [csmul_im, one_re, one_im, smul_zero, add_zero, Algebra.smul_def, mul_one]
  rfl

@[simp, grind =]
theorem algebraMap_real_eq_ofQuat (r : ℝ) :
    algebraMap ℝ ComplexQuaternion r = ofQuat (r : ℍ) := rfl

/-- `ComplexQuaternion.ofQuat` bundled as a unital real $*$-algebra homomorphism
$\mathbb{H} \to⋆ₐ[\mathbb{R}] \mathbb{M}$. -/
def ofQuatStarAlgHom : ℍ →⋆ₐ[ℝ] ComplexQuaternion where
  toFun := ofQuat
  map_one' := by apply ComplexQuaternion.ext <;> simp
  map_mul' x y := by apply ComplexQuaternion.ext <;> simp
  map_zero' := by apply ComplexQuaternion.ext <;> simp
  map_add' x y := by apply ComplexQuaternion.ext <;> simp
  commutes' _ := rfl
  map_star' x := by apply ComplexQuaternion.ext <;> simp

@[simp, grind =]
theorem coe_ofQuatStarAlgHom : ⇑ofQuatStarAlgHom = ofQuat := rfl

/-- Canonical $\mathbb{C}$-linear equivalence between `ComplexQuaternion` and
`TauCeti.Complexification ℍ`. -/
def toTauCetiComplexification : ComplexQuaternion ≃ₗ[ℂ] TauCeti.Complexification ℍ where
  toFun a := ⟨a.re, a.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toTauCetiComplexification_apply (a : ComplexQuaternion) :
    toTauCetiComplexification a = ⟨a.re, a.im⟩ := rfl

@[simp, grind =]
theorem toTauCetiComplexification_symm_apply (z : TauCeti.Complexification ℍ) :
    toTauCetiComplexification.symm z = ⟨z.re, z.im⟩ := rfl

/-- Canonical $\mathbb{C}$-linear equivalence between $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{H}$
and `ComplexQuaternion`. -/
noncomputable def ofTensorProduct : (ℂ ⊗[ℝ] ℍ) ≃ₗ[ℂ] ComplexQuaternion :=
  (TauCeti.tensorEquivComplexification ℍ).trans toTauCetiComplexification.symm

/-! ### 3. Multiplicative complexification conjugation $\overline{x + i y} = x - i y$ -/

/-- Multiplicative complexification conjugation $\overline{x + i y} = x - i y$ on $\mathbb{M}$
(distinct from the $C^*$-involution $(x + i y)^* = x^* - i y^*$). -/
def conjM : ComplexQuaternion →+* ComplexQuaternion where
  toFun a := ⟨a.re, -a.im⟩
  map_one' := by apply ComplexQuaternion.ext <;> simp
  map_mul' a b := by
    apply ComplexQuaternion.ext
    · simp only [mul_re, neg_mul, mul_neg, neg_neg]
    · simp only [mul_im, mul_neg, neg_mul, neg_add_rev, add_comm]
  map_zero' := by apply ComplexQuaternion.ext <;> simp
  map_add' a b := by apply ComplexQuaternion.ext <;> simp [neg_add_rev, add_comm]

@[simp, grind =]
theorem conjM_re (a : ComplexQuaternion) : (conjM a).re = a.re := rfl

@[simp, grind =]
theorem conjM_im (a : ComplexQuaternion) : (conjM a).im = -a.im := rfl

@[simp, grind =]
theorem conjM_conjM (a : ComplexQuaternion) : conjM (conjM a) = a := by
  apply ComplexQuaternion.ext <;> simp

theorem conjM_involutive : Function.Involutive conjM := conjM_conjM

@[simp, grind =]
theorem conjM_ofQuat (x : ℍ) : conjM (ofQuat x) = ofQuat x := by
  apply ComplexQuaternion.ext <;> simp

@[simp, grind =]
theorem conjM_smul (c : ℂ) (a : ComplexQuaternion) :
    conjM (c • a) = star c • conjM a := by
  apply ComplexQuaternion.ext
  · simp only [conjM_re, csmul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im, conjM_im,
      neg_smul, smul_neg, sub_eq_add_neg, neg_neg]
  · simp only [conjM_im, csmul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im, conjM_re,
      neg_smul, smul_neg, neg_add_rev, add_comm]

@[simp, grind =]
theorem conjM_algebraMap (c : ℂ) :
    conjM (algebraMap ℂ ComplexQuaternion c) = algebraMap ℂ ComplexQuaternion (star c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, conjM_smul, map_one]

/-- Characterization of quaternions inside $\mathbb{M}$: $\bar{a} = a \iff a \in \mathbb{H}$. -/
theorem conjM_eq_self_iff (a : ComplexQuaternion) :
    conjM a = a ↔ ∃ x : ℍ, ofQuat x = a := by
  constructor
  · intro h
    have him : a.im = 0 := by
      have h1 : -a.im = a.im := congrArg im h
      have h2 : a.im + a.im = 0 := by
        nth_rw 1 [← h1]
        exact neg_add_cancel a.im
      have h3 : (2 : ℝ) • a.im = 0 := by
        rwa [two_smul]
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    exact ⟨a.re, by apply ComplexQuaternion.ext <;> simp [him]⟩
  · rintro ⟨x, rfl⟩
    exact conjM_ofQuat x

/-! ### 4. Explicit complex $*$-algebra isomorphism
$\mathbb{M} \simeq⋆ₐ[\mathbb{C}] M_2(\mathbb{C})$ -/

/-- Forward map $\mathbb{M} \to M_2(\mathbb{C})$ identifying $x + i y$ with a $2 \times 2$
complex matrix (proof sketch of Theorem 1 `\label{HinM}`). -/
def toMatrixTwoFun (a : ComplexQuaternion) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ⟨a.re.re, a.re.imI⟩ + Complex.I * ⟨a.im.re, a.im.imI⟩
    | 0, 1 => ⟨a.re.imJ, a.re.imK⟩ + Complex.I * ⟨a.im.imJ, a.im.imK⟩
    | 1, 0 => ⟨-a.re.imJ, a.re.imK⟩ + Complex.I * ⟨-a.im.imJ, a.im.imK⟩
    | 1, 1 => ⟨a.re.re, -a.re.imI⟩ + Complex.I * ⟨a.im.re, -a.im.imI⟩

/-- Inverse map $M_2(\mathbb{C}) \to \mathbb{M}$ reconstructing $x + i y$ from matrix entries. -/
noncomputable def ofMatrixTwoFun (M : Matrix (Fin 2) (Fin 2) ℂ) : ComplexQuaternion :=
  let z0 := (2 : ℂ)⁻¹ * (M 0 0 + M 1 1)
  let z1 := -(2 : ℂ)⁻¹ * Complex.I * (M 0 0 - M 1 1)
  let z2 := (2 : ℂ)⁻¹ * (M 0 1 - M 1 0)
  let z3 := -(2 : ℂ)⁻¹ * Complex.I * (M 0 1 + M 1 0)
  ⟨⟨z0.re, z1.re, z2.re, z3.re⟩, ⟨z0.im, z1.im, z2.im, z3.im⟩⟩

/-- Unfolding identity for `ComplexQuaternion.ofMatrixTwoFun`. -/
theorem ofMatrixTwoFun_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ofMatrixTwoFun M =
      let z0 := (2 : ℂ)⁻¹ * (M 0 0 + M 1 1)
      let z1 := -(2 : ℂ)⁻¹ * Complex.I * (M 0 0 - M 1 1)
      let z2 := (2 : ℂ)⁻¹ * (M 0 1 - M 1 0)
      let z3 := -(2 : ℂ)⁻¹ * Complex.I * (M 0 1 + M 1 0)
      ⟨⟨z0.re, z1.re, z2.re, z3.re⟩, ⟨z0.im, z1.im, z2.im, z3.im⟩⟩ := rfl

theorem toMatrixTwoFun_ofMatrixTwoFun (M : Matrix (Fin 2) (Fin 2) ℂ) :
    toMatrixTwoFun (ofMatrixTwoFun M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [toMatrixTwoFun, ofMatrixTwoFun, Matrix.of_apply]
      apply Complex.ext <;> simp <;> ring

theorem ofMatrixTwoFun_toMatrixTwoFun (a : ComplexQuaternion) :
    ofMatrixTwoFun (toMatrixTwoFun a) = a := by
  rcases a with ⟨⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩⟩
  apply ComplexQuaternion.ext <;> ext <;> simp [toMatrixTwoFun, ofMatrixTwoFun] <;> ring

theorem toMatrixTwoFun_add (a b : ComplexQuaternion) :
    toMatrixTwoFun (a + b) = toMatrixTwoFun a + toMatrixTwoFun b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [toMatrixTwoFun, Matrix.of_apply, Matrix.add_apply]
      apply Complex.ext <;> simp <;> ring

theorem toMatrixTwoFun_mul (a b : ComplexQuaternion) :
    toMatrixTwoFun (a * b) = toMatrixTwoFun a * toMatrixTwoFun b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [toMatrixTwoFun, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
      apply Complex.ext <;> simp <;> ring

theorem toMatrixTwoFun_star (a : ComplexQuaternion) :
    toMatrixTwoFun (star a) = star (toMatrixTwoFun a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [toMatrixTwoFun, Matrix.of_apply, Matrix.star_apply, RCLike.star_def]
      apply Complex.ext <;> simp

theorem toMatrixTwoFun_smul (c : ℂ) (a : ComplexQuaternion) :
    toMatrixTwoFun (c • a) = c • toMatrixTwoFun a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [toMatrixTwoFun, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      apply Complex.ext <;> simp <;> ring

/-- Explicit unital complex $*$-algebra isomorphism
$\mathbb{M} \simeq⋆ₐ[\mathbb{C}] M_2(\mathbb{C})$ (proof sketch of Theorem 1 `\label{HinM}`). -/
noncomputable def toMatrixTwo : ComplexQuaternion ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := toMatrixTwoFun
  invFun := ofMatrixTwoFun
  left_inv := ofMatrixTwoFun_toMatrixTwoFun
  right_inv := toMatrixTwoFun_ofMatrixTwoFun
  map_mul' := toMatrixTwoFun_mul
  map_add' := toMatrixTwoFun_add
  map_smul' := toMatrixTwoFun_smul
  map_star' := toMatrixTwoFun_star

/-! ### 5. Existence and uniqueness of the $C^*$-algebra structure on $\mathbb{M}$
(`\label{HinM}`) -/

noncomputable instance instNormedRing : NormedRing ComplexQuaternion :=
  NormedRing.induced ComplexQuaternion (Matrix (Fin 2) (Fin 2) ℂ)
    toMatrixTwo.toRingHom toMatrixTwo.injective

theorem norm_def (a : ComplexQuaternion) : ‖a‖ = ‖toMatrixTwo a‖ := rfl

theorem isometry_toMatrixTwo :
    Isometry (toMatrixTwo : ComplexQuaternion → Matrix (Fin 2) (Fin 2) ℂ) :=
  fun _ _ ↦ rfl

noncomputable instance instCompleteSpace : CompleteSpace ComplexQuaternion := by
  have huniv :
      (toMatrixTwo : ComplexQuaternion → Matrix (Fin 2) (Fin 2) ℂ) '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact toMatrixTwo.surjective.range_eq
  exact completeSpace_iff_isComplete_univ.mpr
    (isometry_toMatrixTwo.isUniformEmbedding.isComplete_iff.mp (huniv ▸ isComplete_univ))

noncomputable instance instCStarRing : CStarRing ComplexQuaternion where
  norm_mul_self_le a := by
    change ‖toMatrixTwo a‖ * ‖toMatrixTwo a‖ ≤ ‖toMatrixTwo (star a * a)‖
    rw [map_mul, map_star]
    exact CStarRing.norm_mul_self_le (toMatrixTwo a)

noncomputable instance instNormedAlgebraComplex : NormedAlgebra ℂ ComplexQuaternion where
  norm_smul_le c a := by
    change ‖toMatrixTwo (c • a)‖ ≤ ‖c‖ * ‖toMatrixTwo a‖
    rw [map_smul]
    exact norm_smul_le c (toMatrixTwo a)

noncomputable instance instCStarAlgebra : CStarAlgebra ComplexQuaternion where

/-- Continuous complex $*$-algebra isomorphism `toMatrixTwo` as a continuous linear equivalence. -/
noncomputable def toMatrixTwoCLE : ComplexQuaternion ≃L[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toLinearEquiv :=
    { toFun := toMatrixTwo
      invFun := toMatrixTwo.symm
      left_inv := toMatrixTwo.left_inv
      right_inv := toMatrixTwo.right_inv
      map_add' := map_add toMatrixTwo
      map_smul' := map_smul toMatrixTwo }
  continuous_toFun := isometry_toMatrixTwo.continuous
  continuous_invFun := by
    have hinv : Isometry (toMatrixTwo.symm : Matrix (Fin 2) (Fin 2) ℂ → ComplexQuaternion) := by
      intro x y
      change edist (toMatrixTwo (toMatrixTwo.symm x)) (toMatrixTwo (toMatrixTwo.symm y)) = edist x y
      simp
    exact hinv.continuous

/-- The canonical embedding `ofQuat : ℍ → ComplexQuaternion` preserves norms:
$\|\mathrm{ofQuat}(x)\| = \|x\|$ for all $x \in \mathbb{H}$, making $\mathbb{H}$ a real
$C^*$-subalgebra of $\mathbb{M}$ (Theorem 1 `\label{HinM}`). -/
@[simp, grind =]
theorem norm_ofQuat (x : ℍ) : ‖ofQuat x‖ = ‖x‖ := by
  have h1 : ‖star (ofQuat x) * ofQuat x‖ = ‖ofQuat x‖ ^ 2 := by
    rw [CStarRing.norm_star_mul_self, sq]
  have h2 : star (ofQuat x) * ofQuat x = algebraMap ℝ ComplexQuaternion (‖x‖ ^ 2) := by
    calc star (ofQuat x) * ofQuat x = ofQuat (star x * x) := by
            rw [← coe_ofQuatStarAlgHom, ← map_star, ← map_mul]
      _ = ofQuat ((‖x‖ ^ 2 : ℝ) : ℍ) := by
            rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
      _ = algebraMap ℝ ComplexQuaternion (‖x‖ ^ 2) := rfl
  have h3 : ‖algebraMap ℝ ComplexQuaternion (‖x‖ ^ 2)‖ = ‖x‖ ^ 2 := by
    have h0 : algebraMap ℝ ComplexQuaternion (‖x‖ ^ 2) =
        ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : ComplexQuaternion) :=
      IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion _
    have hmat : toMatrixTwo (algebraMap ℝ ComplexQuaternion (‖x‖ ^ 2)) =
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (‖x‖ ^ 2) := by
      rw [h0, map_smul, map_one, Algebra.smul_def, mul_one]
      rfl
    rw [norm_def, hmat, norm_algebraMap', Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : ‖ofQuat x‖ ^ 2 = ‖x‖ ^ 2 := by
    calc ‖ofQuat x‖ ^ 2 = ‖star (ofQuat x) * ofQuat x‖ := h1.symm
      _ = ‖algebraMap ℝ ComplexQuaternion (‖x‖ ^ 2)‖ := congrArg norm h2
      _ = ‖x‖ ^ 2 := h3
  have hn1 : 0 ≤ ‖ofQuat x‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

/-- Isometric real-linear embedding `ℍ →ₗᵢ[ℝ] ComplexQuaternion`. -/
noncomputable def ofQuatLI : ℍ →ₗᵢ[ℝ] ComplexQuaternion where
  toLinearMap :=
    { toFun := ofQuat
      map_add' := fun x y ↦ by apply ComplexQuaternion.ext <;> simp
      map_smul' := fun r x ↦ by
        have hsmul : @HSMul.hSMul ℝ ComplexQuaternion ComplexQuaternion
            (@instHSMul ℝ ComplexQuaternion NormedSpace.complexToReal.toModule.toSMul)
            ((RingHom.id ℝ) r) (ofQuat x) = r • ofQuat x := by
          change (r : ℂ) • ofQuat x = r • ofQuat x
          have h1 : (r • (1 : ℂ)) = (r : ℂ) := by rw [Complex.real_smul, mul_one]
          rw [← h1, smul_assoc, one_smul]
        rw [hsmul]
        exact map_smul ofQuatStarAlgHom r x }
  norm_map' := norm_ofQuat

private noncomputable def spectralRadius_of_CStar {A : Type*}
    (inst : CStarAlgebra A) (a : A) : ENNReal :=
  @spectralRadius ℂ A _ inst.toRing.toNonUnitalRing inst.toAlgebra.toModule
    (@Mul.mul A inst.toMul (@Star.star A inst.toStar a) a)

private theorem norm_sq_eq_spectralRadius_of_CStar {A : Type*}
    (inst : CStarAlgebra A) (x : A) :
    ENNReal.ofReal (@norm A inst.toNorm x) ^ 2 = spectralRadius_of_CStar inst x := by
  let _ : CStarAlgebra A := inst
  rw [← ENNReal.ofReal_pow (norm_nonneg x), sq, ← CStarRing.norm_star_mul_self]
  have hcoe : ENNReal.ofReal ‖star x * x‖ = ENNReal.ofNNReal ‖star x * x‖₊ :=
    congrArg ENNReal.ofNNReal (Subtype.ext (max_eq_left (norm_nonneg (star x * x))))
  rw [hcoe]
  exact (IsSelfAdjoint.star_mul_self x).spectralRadius_eq_nnNorm.symm

private theorem spectralRadius_nonunital_congr {A : Type*}
    (R1 R2 : NonUnitalRing A) (M1 : @Module ℂ A _ R1.toAddCommMonoid)
    (M2 : @Module ℂ A _ R2.toAddCommMonoid)
    (hR : R1 = R2) (hM : HEq M1 M2) (x y : A) (hxy : x = y) :
    @spectralRadius ℂ A _ R1 M1 x =
    @spectralRadius ℂ A _ R2 M2 y := by
  subst hR
  subst hxy
  cases eq_of_heq hM
  rfl

private theorem algebra_toModule_heq {A : Type*}
    (R1 R2 : Ring A) (Alg1 : @Algebra ℂ A _ R1.toSemiring) (Alg2 : @Algebra ℂ A _ R2.toSemiring)
    (hR : R1 = R2) (hAlg : HEq Alg1 Alg2) :
    HEq Alg1.toModule Alg2.toModule := by
  subst hR
  cases eq_of_heq hAlg
  rfl

private theorem mul_star_congr {A : Type*} (M1 M2 : Mul A) (S1 S2 : Star A)
    (hM : M1 = M2) (hS : S1 = S2) (a : A) :
    @Mul.mul A M1 (@Star.star A S1 a) a = @Mul.mul A M2 (@Star.star A S2 a) a := by
  subst hM
  subst hS
  rfl

private theorem cstar_norm_eq_of_eq_alg_aux {A : Type*}
    (inst1 inst2 : CStarAlgebra A)
    (R1 R2 : Ring A) (hR1 : inst1.toRing = R1) (hR2 : inst2.toRing = R2)
    (hRing : R1 = R2)
    (hStar : inst1.toStar = inst2.toStar)
    (hAlg : HEq inst1.toAlgebra inst2.toAlgebra)
    (a : A) :
    @norm A inst1.toNorm a = @norm A inst2.toNorm a := by
  subst hRing
  have hRingEq : inst1.toRing = inst2.toRing := hR1.trans hR2.symm
  have h1 : ENNReal.ofReal (@norm A inst1.toNorm a) ^ 2 = spectralRadius_of_CStar inst1 a :=
    norm_sq_eq_spectralRadius_of_CStar inst1 a
  have h2 : ENNReal.ofReal (@norm A inst2.toNorm a) ^ 2 = spectralRadius_of_CStar inst2 a :=
    norm_sq_eq_spectralRadius_of_CStar inst2 a
  have hM : inst1.toMul = inst2.toMul := by
    have hm1 : inst1.toMul = R1.toMul := congrArg (fun r : Ring A ↦ r.toMul) hR1
    have hm2 : inst2.toMul = R1.toMul := congrArg (fun r : Ring A ↦ r.toMul) hR2
    exact hm1.trans hm2.symm
  have hNR : inst1.toRing.toNonUnitalRing = inst2.toRing.toNonUnitalRing := by
    have hn1 : inst1.toRing.toNonUnitalRing = R1.toNonUnitalRing :=
      congrArg (fun r : Ring A ↦ r.toNonUnitalRing) hR1
    have hn2 : inst2.toRing.toNonUnitalRing = R1.toNonUnitalRing :=
      congrArg (fun r : Ring A ↦ r.toNonUnitalRing) hR2
    exact hn1.trans hn2.symm
  have hMod : HEq inst1.toAlgebra.toModule inst2.toAlgebra.toModule :=
    algebra_toModule_heq inst1.toRing inst2.toRing inst1.toAlgebra inst2.toAlgebra hRingEq hAlg
  have hxy :
      @Mul.mul A inst1.toMul (@Star.star A inst1.toStar a) a =
      @Mul.mul A inst2.toMul (@Star.star A inst2.toStar a) a :=
    mul_star_congr inst1.toMul inst2.toMul inst1.toStar inst2.toStar hM hStar a
  have hspec : spectralRadius_of_CStar inst1 a = spectralRadius_of_CStar inst2 a :=
    spectralRadius_nonunital_congr inst1.toRing.toNonUnitalRing inst2.toRing.toNonUnitalRing
      inst1.toAlgebra.toModule inst2.toAlgebra.toModule hNR hMod _ _ hxy
  have hn1 : 0 ≤ @norm A inst1.toNorm a := by
    let _ : CStarAlgebra A := inst1
    exact norm_nonneg a
  have hn2 : 0 ≤ @norm A inst2.toNorm a := by
    let _ : CStarAlgebra A := inst2
    exact norm_nonneg a
  have hsq_ofReal : ENNReal.ofReal ((@norm A inst1.toNorm a) ^ 2) =
      ENNReal.ofReal ((@norm A inst2.toNorm a) ^ 2) := by
    rw [ENNReal.ofReal_pow hn1, ENNReal.ofReal_pow hn2]
    exact h1.trans (hspec.trans h2.symm)
  have hsq : (@norm A inst1.toNorm a) ^ 2 = (@norm A inst2.toNorm a) ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hsq_ofReal
  nlinarith

/-- **Theorem 1 (`\label{HinM}`, uniqueness)**: any $C^*$-algebra structure on the complex
$*$-algebra $\mathbb{M}$ has the exact same norm as the canonical $C^*$-algebra structure
`ComplexQuaternion.instCStarAlgebra`. -/
theorem cstar_norm_unique
    (inst : CStarAlgebra ComplexQuaternion)
    (hRing : inst.toRing = instRing)
    (hStar : inst.toStar = instStar)
    (hAlg : HEq inst.toAlgebra instAlgebraComplex)
    (a : ComplexQuaternion) :
    @norm ComplexQuaternion inst.toNorm a = ‖a‖ :=
  cstar_norm_eq_of_eq_alg_aux inst instCStarAlgebra
    inst.toRing instRing rfl rfl hRing hStar hAlg a

end ComplexQuaternion

end Papers.arxiv_1905_13051
