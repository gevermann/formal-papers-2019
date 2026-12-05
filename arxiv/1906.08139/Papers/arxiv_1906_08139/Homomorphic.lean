/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Kanth Nagesh, K N Hemanth Rao,
   Anjan K Koundinya, "Secure Handshake Mechanism for Autonomous Flying Agents Using Robust
   Cryptosystem", arXiv:1906.08139, https://arxiv.org/abs/1906.08139, DOI:
   https://doi.org/10.1109/CSITSS.2017.8447729. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import CslibFrontier.Crypto.Computational.RSATrapdoor
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Computational.RSAAttacks

/-!
# Group Homomorphisms and Multiplicative Homomorphic RSA (Section 3.2)

Formalization of Section 3.2 ("Homomorphic Encryption") of Nagesh, Rao, and Koundinya,
*Secure Handshake Mechanism for Autonomous Flying Agents Using Robust Cryptosystem*
(`arXiv:1906.08139`, Section 3.2), connecting the abstract group homomorphism axiom
`f (x * y) = f x * f y` (`MonoidHom`) to the multiplicative homomorphic structure of RSA
encryption and decryption on `ZMod N` and on the unit group `(ZMod N)ˣ`.

## Main definitions

* `Papers.arxiv_1906_08139.groupHomOfMul`: constructs a Mathlib `MonoidHom` `G →* H` from any
  map between groups satisfying `∀ x y, f (x * y) = f x * f y` (Section 3.2).
* `Papers.arxiv_1906_08139.rsaPowHom`: the multiplicative monoid endomorphism `x ↦ x ^ e` on
  `ZMod N`.
* `Papers.arxiv_1906_08139.rsaMulEquiv`: the multiplicative monoid isomorphism
  `ZMod desc.modulus ≃* ZMod desc.modulus` given by textbook RSA encryption and decryption.
* `Papers.arxiv_1906_08139.rsaUnitsMulEquiv`: the group isomorphism
  `(ZMod desc.modulus)ˣ ≃* (ZMod desc.modulus)ˣ` instantiating Section 3.2's homomorphic encryption
  between multiplicative groups.

## Main results

* `Papers.arxiv_1906_08139.rsaEval_homomorphic`,
  `Papers.arxiv_1906_08139.rsaInvert_rsaEval_homomorphic`: natural-number multiplicative
  homomorphism of `Cslib.Crypto.rsaEval` and `Cslib.Crypto.rsaInvert`.
-/

namespace Papers.arxiv_1906_08139

open Cslib.Crypto

/-! ### Group Homomorphisms (Section 3.2) -/

/-- Any mapping `f : G → H` between groups satisfying Section 3.2's homomorphism law
`∀ x y : G, f (x * y) = f x * f y` defines a canonical Mathlib group
homomorphism `G →* H`. -/
def groupHomOfMul {G H : Type*} [Group G] [Group H] (f : G → H)
    (hf : ∀ x y : G, f (x * y) = f x * f y) : G →* H :=
  MonoidHom.mk' f hf

/-- Evaluating `groupHomOfMul f hf` at `x` returns `f x`. -/
@[simp] theorem groupHomOfMul_apply {G H : Type*} [Group G] [Group H] (f : G → H)
    (hf : ∀ x y : G, f (x * y) = f x * f y) (x : G) :
    groupHomOfMul f hf x = f x := by
  rfl

/-- Every group homomorphism preserves the product operation (Section 3.2). -/
theorem groupHom_map_mul {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (x * y) = f x * f y :=
  f.map_mul x y

/-- Every group homomorphism preserves the identity element (`f 1 = 1`). -/
theorem groupHom_map_one {G H : Type*} [Group G] [Group H] (f : G →* H) :
    f 1 = 1 :=
  f.map_one

/-- Every group homomorphism preserves inverses (`f x⁻¹ = (f x)⁻¹`). -/
theorem groupHom_map_inv {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) :
    f x⁻¹ = (f x)⁻¹ :=
  f.map_inv x

/-! ### Multiplicative Homomorphic Structure of Textbook RSA -/

/-- Power-map monoid homomorphism `x ↦ x ^ e` on `ZMod N`, expressing the multiplicative
homomorphic property `(x * y) ^ e = x ^ e * y ^ e` of textbook RSA encryption. -/
def rsaPowHom (N e : ℕ) : ZMod N →* ZMod N where
  toFun x := x ^ e
  map_one' := one_pow e
  map_mul' x y := mul_pow x y e

/-- Evaluating `rsaPowHom N e` at `x` yields `x ^ e`. -/
@[simp] theorem rsaPowHom_apply (N e : ℕ) (x : ZMod N) :
    rsaPowHom N e x = x ^ e := by
  rfl

private theorem zmod_pow_rsa_mul (desc : RSADesc) (x : ZMod desc.modulus) :
    x ^ (desc.e * desc.d) = x := by
  have hmod := rsa_pow_mul_modEq desc x.val
  rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val] at hmod

/-- Textbook RSA encryption `x ↦ x ^ e` and decryption `y ↦ y ^ d` form a multiplicative monoid
isomorphism on `ZMod desc.modulus`. -/
def rsaMulEquiv (desc : RSADesc) : ZMod desc.modulus ≃* ZMod desc.modulus where
  toFun x := x ^ desc.e
  invFun y := y ^ desc.d
  left_inv x := by
    dsimp only
    rw [← pow_mul]
    exact zmod_pow_rsa_mul desc x
  right_inv y := by
    dsimp only
    rw [← pow_mul, mul_comm]
    exact zmod_pow_rsa_mul desc y
  map_mul' x y := mul_pow x y desc.e

/-- Applying `rsaMulEquiv desc` evaluates `x ^ desc.e`. -/
@[simp] theorem rsaMulEquiv_apply (desc : RSADesc) (x : ZMod desc.modulus) :
    rsaMulEquiv desc x = x ^ desc.e := by
  rfl

/-- Applying `(rsaMulEquiv desc).symm` evaluates `y ^ desc.d`. -/
@[simp] theorem rsaMulEquiv_symm_apply (desc : RSADesc) (y : ZMod desc.modulus) :
    (rsaMulEquiv desc).symm y = y ^ desc.d := by
  rfl

/-- Textbook RSA encryption and decryption restrict to a group isomorphism on the multiplicative
unit group `(ZMod desc.modulus)ˣ`, directly instantiating Section 3.2's group homomorphism
definition. -/
def rsaUnitsMulEquiv (desc : RSADesc) :
    (ZMod desc.modulus)ˣ ≃* (ZMod desc.modulus)ˣ where
  toFun u := u ^ desc.e
  invFun v := v ^ desc.d
  left_inv u := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, ← pow_mul] using
      zmod_pow_rsa_mul desc (u : ZMod desc.modulus)
  right_inv v := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm desc.d] using
      zmod_pow_rsa_mul desc (v : ZMod desc.modulus)
  map_mul' u v := mul_pow u v desc.e

/-- Applying `rsaUnitsMulEquiv desc` evaluates `u ^ desc.e`. -/
@[simp] theorem rsaUnitsMulEquiv_apply (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    rsaUnitsMulEquiv desc u = u ^ desc.e := by
  rfl

/-- Applying `(rsaUnitsMulEquiv desc).symm` evaluates `v ^ desc.d`. -/
@[simp] theorem rsaUnitsMulEquiv_symm_apply (desc : RSADesc) (v : (ZMod desc.modulus)ˣ) :
    (rsaUnitsMulEquiv desc).symm v = v ^ desc.d := by
  rfl

/-- Natural-number multiplicative homomorphic property of `Cslib.Crypto.rsaEval`:
`rsaEval N e (m * s) = rsaEval N e m * rsaEval N e s % N`. -/
theorem rsaEval_homomorphic (N e m s : ℕ) :
    rsaEval N e (m * s) = rsaEval N e m * rsaEval N e s % N :=
  rsaEval_mul N e m s

/-- Decrypting the modular product of two RSA ciphertexts yields the modular product of the
plaintexts (`Cslib.Crypto.rsaInvert_rsaEval_mul`). -/
theorem rsaInvert_rsaEval_homomorphic (desc : RSADesc) (m s : ℕ) :
    rsaInvert desc.modulus desc.d
      (rsaEval desc.modulus desc.e m * rsaEval desc.modulus desc.e s % desc.modulus) =
      m * s % desc.modulus :=
  rsaInvert_rsaEval_mul desc m s

end Papers.arxiv_1906_08139
