module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunil Kumar, Sandeep Kumar, Gaurav Mittal,
   Shiv Narain, "A Vector Space Approach to Generate Dynamic Keys for Hill Cipher",
   arXiv:1909.06781, https://arxiv.org/abs/1909.06781. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Preliminaries and Classical Hill Cipher (`arXiv:1909.06781`, Section 2 & Subsection 3.1)

This module formalizes Section 2 (Preliminaries, Definitions 1–2, Subsection 2.1 on the classical
Hill cipher, its known-plaintext attack, and the ring comparison between `ℤ/26ℤ` and `ℤ/pℤ`) and
Subsection 3.1 (correspondence between `n × n` matrices and linear transformations on `𝔽ⁿ` under
the paper's row-vector convention `v ↦ v A`) of Sunil Kumar, Sandeep Kumar, Gaurav Mittal, and
Shiv Narain, *A Vector Space Approach to Generate Dynamic Keys for Hill Cipher*
(`arXiv:1909.06781`).

## Main definitions

* `Papers.arxiv_1909_06781.IsLinearTransformation`: Definition 1 (`main.tex:89-93`).
* `Papers.arxiv_1909_06781.IsNonSingular`: Definition 2 (`main.tex:94-96`).
* `Papers.arxiv_1909_06781.rowLinEquiv`: vector space isomorphism `Mₙ(𝔽) ≃ₗ[𝔽] End_𝔽(𝔽ⁿ)`
  sending `A` to `v ↦ v ᵥ* A` (`main.tex:122`).
* `Papers.arxiv_1909_06781.hillEncrypt`, `Papers.arxiv_1909_06781.hillDecrypt`, and
  `Papers.arxiv_1909_06781.hillEncScheme`: classical Hill cipher over a commutative ring `R`,
  specialized to `ZMod 26` and `ZMod p` (`main.tex:98-105`), wrapped in Cslib's
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
* `Papers.arxiv_1909_06781.invertibleMatrixProb`,
  `Papers.arxiv_1909_06781.nonUnitDetProb`: probability that a uniformly random `m × m` matrix
  over a finite ring `R` has a unit (respectively, non-unit) determinant (`main.tex:107, 204-209`).

## Main results

* `Papers.arxiv_1909_06781.isLinearTransformation_iff_exists_linearMap`: Definition 1 is
  equivalent to Mathlib's `LinearMap`.
* `Papers.arxiv_1909_06781.isNonSingular_iff_ker_eq_bot`,
  `Papers.arxiv_1909_06781.isNonSingular_iff_bijective`,
  `Papers.arxiv_1909_06781.isNonSingular_rowLin_iff_isUnit`: characterizations of
  non-singular linear transformations and their correspondence with `GL (Fin n) 𝔽`.
* `Papers.arxiv_1909_06781.nonSingular_maps_basis`: a non-singular linear transformation on a
  finite-dimensional vector space maps every basis to a basis (`main.tex:213`).
* `Papers.arxiv_1909_06781.hillDecrypt_hillEncrypt`,
  `Papers.arxiv_1909_06781.hill_knownPlaintext_recover`: correctness and known-plaintext key
  recovery for the classical Hill cipher (`main.tex:103, 108`).
* `Papers.arxiv_1909_06781.invertibleMatrixProb_zmod_26_lt_prime` and
  `Papers.arxiv_1909_06781.nonUnitDetProb_prime_lt_zmod_26`: for every prime `p` and `m ≥ 1`,
  replacing `ℤ/26ℤ` by `ℤ/pℤ` strictly *increases* the probability of a unit determinant and
  strictly *decreases* the probability of a non-unit determinant (clarifying the literal wording
  at `main.tex:107`), and for prime `p > 26` strictly increases the key space size
  (`card_GL_zmod_26_lt_prime`).
-/

public section

namespace Papers.arxiv_1909_06781

open Cslib.Crypto.Protocols.PerfectSecrecy
open scoped Matrix

section LinearTransformations

/-- Definition 1 (`main.tex:89-93`): a map `T : V₁ → V₂` between vector spaces over a field `𝔽`
is a linear transformation if `T (c₁ • α₁ + c₂ • α₂) = c₁ • T α₁ + c₂ • T α₂` for all
`c₁, c₂ ∈ 𝔽` and `α₁, α₂ ∈ V₁`. -/
def IsLinearTransformation (𝔽 : Type*) [Field 𝔽]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module 𝔽 V₁] [AddCommGroup V₂] [Module 𝔽 V₂]
    (T : V₁ → V₂) : Prop :=
  ∀ (c₁ c₂ : 𝔽) (α₁ α₂ : V₁), T (c₁ • α₁ + c₂ • α₂) = c₁ • T α₁ + c₂ • T α₂

variable {𝔽 V₁ V₂ V : Type*} [Field 𝔽]
  [AddCommGroup V₁] [Module 𝔽 V₁]
  [AddCommGroup V₂] [Module 𝔽 V₂]
  [AddCommGroup V] [Module 𝔽 V]

/-- Every Mathlib `LinearMap` satisfies Definition 1. -/
theorem LinearMap.isLinearTransformation (T : V₁ →ₗ[𝔽] V₂) :
    IsLinearTransformation 𝔽 T := by
  intro c₁ c₂ α₁ α₂
  simp only [map_add, map_smul]

/-- Definition 1 is equivalent to being the underlying function of a Mathlib `LinearMap`. -/
theorem isLinearTransformation_iff_exists_linearMap (T : V₁ → V₂) :
    IsLinearTransformation 𝔽 T ↔ ∃ L : V₁ →ₗ[𝔽] V₂, (L : V₁ → V₂) = T := by
  constructor
  · intro hT
    refine ⟨{
      toFun := T
      map_add' := fun x y ↦ by
        simpa only [one_smul] using hT 1 1 x y
      map_smul' := fun c x ↦ by
        have h0 : T 0 = 0 := by
          have := hT 0 0 0 0
          simpa only [zero_smul, add_zero] using this
        have := hT c 0 x 0
        simpa only [zero_smul, add_zero, h0, RingHom.id_apply] using this
    }, rfl⟩
  · rintro ⟨L, rfl⟩
    exact LinearMap.isLinearTransformation L

/-- Definition 2 (`main.tex:94-96`): a linear transformation `T : V →ₗ[𝔽] V` is non-singular if
`T v = 0` implies `v = 0` for all `v ∈ V`. -/
def IsNonSingular (T : V →ₗ[𝔽] V) : Prop :=
  ∀ v : V, T v = 0 → v = 0

/-- A linear transformation is non-singular if and only if its kernel is trivial. -/
theorem isNonSingular_iff_ker_eq_bot (T : V →ₗ[𝔽] V) :
    IsNonSingular T ↔ LinearMap.ker T = ⊥ :=
  LinearMap.ker_eq_bot'.symm

/-- A linear transformation is non-singular if and only if it is injective. -/
theorem isNonSingular_iff_injective (T : V →ₗ[𝔽] V) :
    IsNonSingular T ↔ Function.Injective T :=
  (isNonSingular_iff_ker_eq_bot T).trans LinearMap.ker_eq_bot

/-- On a finite-dimensional vector space over a field, a linear transformation is non-singular if
and only if it is bijective. -/
theorem isNonSingular_iff_bijective [FiniteDimensional 𝔽 V] (T : V →ₗ[𝔽] V) :
    IsNonSingular T ↔ Function.Bijective T := by
  rw [isNonSingular_iff_injective]
  exact ⟨fun hinj ↦ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩, fun hbij ↦ hbij.1⟩

/-- The linear equivalence induced by a non-singular linear transformation on a finite-dimensional
vector space. -/
noncomputable def nonSingularLinearEquiv [FiniteDimensional 𝔽 V] (T : V →ₗ[𝔽] V)
    (hT : IsNonSingular T) : V ≃ₗ[𝔽] V :=
  LinearEquiv.ofBijective T ((isNonSingular_iff_bijective T).mp hT)

@[simp]
theorem nonSingularLinearEquiv_apply [FiniteDimensional 𝔽 V] (T : V →ₗ[𝔽] V)
    (hT : IsNonSingular T) (v : V) :
    nonSingularLinearEquiv T hT v = T v := by
  simp only [nonSingularLinearEquiv, LinearEquiv.ofBijective_apply]

/-- A non-singular linear transformation on a finite-dimensional vector space maps any basis to a
basis (`main.tex:213`). -/
noncomputable def nonSingularMapBasis [FiniteDimensional 𝔽 V] {ι : Type*}
    (T : V →ₗ[𝔽] V) (hT : IsNonSingular T) (b : Module.Basis ι 𝔽 V) : Module.Basis ι 𝔽 V :=
  b.map (nonSingularLinearEquiv T hT)

@[simp]
theorem nonSingularMapBasis_apply [FiniteDimensional 𝔽 V] {ι : Type*}
    (T : V →ₗ[𝔽] V) (hT : IsNonSingular T) (b : Module.Basis ι 𝔽 V) (i : ι) :
    nonSingularMapBasis T hT b i = T (b i) := by
  simp only [nonSingularMapBasis, Module.Basis.map_apply, nonSingularLinearEquiv_apply]

/-- A non-singular linear transformation maps linearly independent families to linearly independent
families, and spanning families to spanning families when finite-dimensional. -/
theorem nonSingular_maps_basis [FiniteDimensional 𝔽 V] {ι : Type*}
    (T : V →ₗ[𝔽] V) (hT : IsNonSingular T) (b : Module.Basis ι 𝔽 V) :
    ∃ b' : Module.Basis ι 𝔽 V, ∀ i, b' i = T (b i) :=
  ⟨nonSingularMapBasis T hT b, nonSingularMapBasis_apply T hT b⟩

end LinearTransformations

section RowLinearEquiv

/-- The vector-space isomorphism `Mₙ(𝔽) ≃ₗ[𝔽] End_𝔽(𝔽ⁿ)` matching the paper's row-vector
convention `T(v) = v A` (`main.tex:122, 126-130`). It is obtained by composing matrix transpose
with Mathlib's column-vector isomorphism `Matrix.toLin'`. -/
def rowLinEquiv (n : ℕ) (𝔽 : Type*) [Field 𝔽] :
    Matrix (Fin n) (Fin n) 𝔽 ≃ₗ[𝔽] ((Fin n → 𝔽) →ₗ[𝔽] (Fin n → 𝔽)) :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) 𝔽 𝔽).trans Matrix.toLin'

variable {𝔽 : Type*} [Field 𝔽] {n : ℕ}

@[simp]
theorem rowLinEquiv_apply (A : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) :
    rowLinEquiv n 𝔽 A v = v ᵥ* A := by
  change Aᵀ *ᵥ v = v ᵥ* A
  exact Matrix.mulVec_transpose A v

theorem rowLinEquiv_eq_vecMulLinear (A : Matrix (Fin n) (Fin n) 𝔽) :
    rowLinEquiv n 𝔽 A = Matrix.vecMulLinear A :=
  LinearMap.ext fun v ↦ by
    simp only [rowLinEquiv_apply, Matrix.vecMulLinear_apply]

/-- An `n × n` matrix `A` over a field `𝔽` is invertible (`IsUnit A`) if and only if the
associated row-vector linear transformation `v ↦ v ᵥ* A` is non-singular (`main.tex:111, 122`). -/
theorem isNonSingular_rowLin_iff_isUnit (A : Matrix (Fin n) (Fin n) 𝔽) :
    IsNonSingular (rowLinEquiv n 𝔽 A) ↔ IsUnit A := by
  have hrow : rowLinEquiv n 𝔽 A = Matrix.toLin' Aᵀ :=
    LinearMap.ext fun v ↦ by
      simp only [rowLinEquiv_apply, Matrix.toLin'_apply, Matrix.mulVec_transpose]
  rw [hrow, isNonSingular_iff_ker_eq_bot]
  constructor
  · intro hker
    have hbij : Function.Bijective (Matrix.toLin' Aᵀ) := by
      have hinj : Function.Injective (Matrix.toLin' Aᵀ) := LinearMap.ker_eq_bot.mp hker
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' Aᵀ) hbij
    have hunit : IsUnit (Matrix.toLin' Aᵀ) := by
      rw [isUnit_iff_exists]
      refine ⟨e.symm.toLinearMap, ?_, ?_⟩
      · exact LinearMap.ext fun v ↦ e.apply_symm_apply v
      · exact LinearMap.ext fun v ↦ e.symm_apply_apply v
    have hunitT : IsUnit Aᵀ := Matrix.isUnit_toLin'_iff.mp hunit
    rw [Matrix.isUnit_iff_isUnit_det] at hunitT ⊢
    rwa [Matrix.det_transpose] at hunitT
  · intro hunit
    have hunitT : IsUnit Aᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det] at hunit ⊢
      rwa [Matrix.det_transpose]
    obtain ⟨u, hu⟩ := Matrix.isUnit_toLin'_iff.mpr hunitT
    refine LinearMap.ker_eq_bot.mpr fun x y hxy ↦ ?_
    have h1 := congrArg (u⁻¹.val) hxy
    have hmul : u⁻¹.val * u.val = 1 := Units.inv_mul u
    have hcomp : ∀ z, u⁻¹.val (Matrix.toLin' Aᵀ z) = z := fun z ↦ by
      rw [← hu]
      exact congrFun (congrArg DFunLike.coe hmul) z
    simpa only [hcomp] using h1

/-- An element `A ∈ GL (Fin n) 𝔽` induces a non-singular row-vector linear transformation. -/
theorem isNonSingular_rowLin_of_gl (A : GL (Fin n) 𝔽) :
    IsNonSingular (rowLinEquiv n 𝔽 A.val) :=
  (isNonSingular_rowLin_iff_isUnit A.val).mpr A.isUnit

/-- The linear equivalence on `𝔽ⁿ` given by right multiplication `v ↦ v ᵥ* A` for `A ∈ GL(n, 𝔽)`. -/
def glRowLinearEquiv (A : GL (Fin n) 𝔽) : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽) where
  toLinearMap := Matrix.vecMulLinear A.val
  invFun := fun v ↦ v ᵥ* A⁻¹.val
  left_inv v := by
    change (v ᵥ* A.val) ᵥ* A⁻¹.val = v
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  right_inv v := by
    change (v ᵥ* A⁻¹.val) ᵥ* A.val = v
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]

@[simp]
theorem glRowLinearEquiv_apply (A : GL (Fin n) 𝔽) (v : Fin n → 𝔽) :
    glRowLinearEquiv A v = v ᵥ* A.val := by
  simp only [glRowLinearEquiv, LinearEquiv.coe_mk, Matrix.vecMulLinear_apply]

@[simp]
theorem glRowLinearEquiv_symm_apply (A : GL (Fin n) 𝔽) (v : Fin n → 𝔽) :
    (glRowLinearEquiv A).symm v = v ᵥ* A⁻¹.val := by
  rw [LinearEquiv.symm_apply_eq, glRowLinearEquiv_apply, Matrix.vecMul_vecMul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.vecMul_one]

end RowLinearEquiv

section ClassicalHillCipher

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Classical Hill cipher encryption `E(K, x) = x K` (`main.tex:103`), generalized to any
commutative ring `R` (the classical paper sets `R = ZMod 26`). -/
def hillEncrypt (K : GL (Fin m) R) (x : Fin m → R) : Fin m → R :=
  x ᵥ* K.val

/-- Classical Hill cipher decryption `D(K, y) = y K⁻¹` (`main.tex:103`). -/
def hillDecrypt (K : GL (Fin m) R) (y : Fin m → R) : Fin m → R :=
  y ᵥ* K⁻¹.val

/-- Decryption inverts encryption for the classical Hill cipher (`main.tex:98, 103`). -/
theorem hillDecrypt_hillEncrypt (K : GL (Fin m) R) (x : Fin m → R) :
    hillDecrypt K (hillEncrypt K x) = x := by
  simp only [hillDecrypt, hillEncrypt, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.vecMul_one]

/-- Encryption inverts decryption for the classical Hill cipher (`main.tex:103`). -/
theorem hillEncrypt_hillDecrypt (K : GL (Fin m) R) (y : Fin m → R) :
    hillEncrypt K (hillDecrypt K y) = y := by
  simp only [hillEncrypt, hillDecrypt, Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.vecMul_one]

/-- The classical Hill cipher packaged as a Cslib `EncScheme` for any key distribution `gen`. -/
noncomputable def hillEncScheme (gen : PMF (GL (Fin m) R)) :
    EncScheme (Fin m → R) (GL (Fin m) R) (Fin m → R) :=
  EncScheme.ofPure gen hillEncrypt hillDecrypt hillDecrypt_hillEncrypt

/-- Classical Hill cipher over `ℤ/26ℤ` (`main.tex:100-104`). -/
abbrev classicalHillEncrypt (K : GL (Fin m) (ZMod 26)) (x : Fin m → ZMod 26) : Fin m → ZMod 26 :=
  hillEncrypt K x

/-- Classical Hill cipher decryption over `ℤ/26ℤ` (`main.tex:100-104`). -/
abbrev classicalHillDecrypt (K : GL (Fin m) (ZMod 26)) (y : Fin m → ZMod 26) : Fin m → ZMod 26 :=
  hillDecrypt K y

/-- Known-plaintext attack on the classical Hill cipher (`main.tex:108`): given `m`
plaintext-ciphertext pairs forming matrices `X` and `Y` (whose rows satisfy `Y_s = E(K, X_s)`),
if `X` is invertible (`X ∈ GL (Fin m) R`), then `X⁻¹ Y = K` uniquely recovers the secret key. -/
theorem hill_knownPlaintext_recover (K X : GL (Fin m) R) (Y : Matrix (Fin m) (Fin m) R)
    (hpair : ∀ s : Fin m, Y.row s = hillEncrypt K (X.val.row s)) :
    X⁻¹.val * Y = K.val := by
  have hYXK : Y = X.val * K.val := by
    ext s j
    have hs := congrFun (hpair s) j
    simpa only [Matrix.row_apply, hillEncrypt, Matrix.vecMul, dotProduct, Matrix.mul_apply] using hs
  rw [hYXK, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

end ClassicalHillCipher

section RingComparison

/-- The probability that a uniformly random `m × m` matrix over a finite ring `R` is invertible
(equivalently, has a unit determinant). -/
noncomputable def invertibleMatrixProb (m : ℕ) (R : Type*) [CommRing R] : ℝ :=
  (Nat.card (GL (Fin m) R) : ℝ) / (Nat.card (Matrix (Fin m) (Fin m) R) : ℝ)

/-- The probability that a uniformly random `m × m` matrix over a finite ring `R` has a non-unit
determinant (is non-invertible), i.e. `1 - invertibleMatrixProb m R`. -/
noncomputable def nonUnitDetProb (m : ℕ) (R : Type*) [CommRing R] : ℝ :=
  1 - invertibleMatrixProb m R

private def glProdEquiv (m : ℕ) (R S : Type*) [CommRing R] [CommRing S] :
    GL (Fin m) (R × S) ≃* GL (Fin m) R × GL (Fin m) S where
  toFun A :=
    (Matrix.GeneralLinearGroup.map (RingHom.fst R S) A,
     Matrix.GeneralLinearGroup.map (RingHom.snd R S) A)
  invFun p :=
    { val := Matrix.of fun i j ↦ (p.1.val i j, p.2.val i j)
      inv := Matrix.of fun i j ↦ (p.1⁻¹.val i j, p.2⁻¹.val i j)
      val_inv := by
        ext i j
        · simp only [Matrix.mul_apply, Matrix.of_apply, Prod.fst_sum, Prod.fst_mul,
            Matrix.one_apply, apply_ite Prod.fst, Prod.fst_one, Prod.fst_zero]
          have h := congrFun (congrFun (Units.mul_inv p.1) i) j
          simpa only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] using h
        · simp only [Matrix.mul_apply, Matrix.of_apply, Prod.snd_sum, Prod.snd_mul,
            Matrix.one_apply, apply_ite Prod.snd, Prod.snd_one, Prod.snd_zero]
          have h := congrFun (congrFun (Units.mul_inv p.2) i) j
          simpa only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] using h
      inv_val := by
        ext i j
        · simp only [Matrix.mul_apply, Matrix.of_apply, Prod.fst_sum, Prod.fst_mul,
            Matrix.one_apply, apply_ite Prod.fst, Prod.fst_one, Prod.fst_zero]
          have h := congrFun (congrFun (Units.inv_mul p.1) i) j
          simpa only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] using h
        · simp only [Matrix.mul_apply, Matrix.of_apply, Prod.snd_sum, Prod.snd_mul,
            Matrix.one_apply, apply_ite Prod.snd, Prod.snd_one, Prod.snd_zero]
          have h := congrFun (congrFun (Units.inv_mul p.2) i) j
          simpa only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] using h }
  left_inv A := by
    ext i j
    · rfl
    · rfl
  right_inv p := by
    ext i j
    · rfl
    · rfl
  map_mul' A B := by
    ext i j <;> simp only [map_mul, Prod.fst_mul, Prod.snd_mul]

/-- Exact cardinality of `GL (Fin m) (ZMod p)` for a prime `p`, via Mathlib's
`Matrix.card_GL_field`. -/
theorem card_GL_zmod_prime (m p : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin m) (ZMod p)) = ∏ i : Fin m, (p ^ m - p ^ (i : ℕ)) := by
  have h := Matrix.card_GL_field (𝔽 := ZMod p) m
  simpa only [ZMod.card] using h

/-- Exact cardinality of `GL (Fin m) (ZMod 26)` via the Chinese Remainder Theorem
`ℤ/26ℤ ≃+* ℤ/2ℤ × ℤ/13ℤ`. -/
theorem card_GL_zmod_26 (m : ℕ) :
    Nat.card (GL (Fin m) (ZMod 26)) =
      Nat.card (GL (Fin m) (ZMod 2)) * Nat.card (GL (Fin m) (ZMod 13)) := by
  have hcop : Nat.Coprime 2 13 := by decide
  have eRing : ZMod 26 ≃+* ZMod 2 × ZMod 13 := ZMod.chineseRemainder hcop
  have eGL : GL (Fin m) (ZMod 26) ≃* GL (Fin m) (ZMod 2) × GL (Fin m) (ZMod 13) :=
    (Matrix.GeneralLinearGroup.mapEquiv (Fin m) eRing).trans (glProdEquiv m (ZMod 2) (ZMod 13))
  rw [Nat.card_congr eGL.toEquiv, Nat.card_prod]

/-- Closed-form product formula for `invertibleMatrixProb m (ZMod p)` (`main.tex:204-209`). -/
theorem invertibleMatrixProb_zmod_prime (m p : ℕ) [Fact p.Prime] :
    invertibleMatrixProb m (ZMod p) =
      ∏ i : Fin m, (1 - (1 : ℝ) / (p : ℝ) ^ (m - (i : ℕ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold invertibleMatrixProb
  rw [card_GL_zmod_prime m p, Matrix.card_matrix]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  have hden : ((p ^ (m * m) : ℕ) : ℝ) = ∏ _i : Fin m, ((p : ℝ) ^ m) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, Nat.cast_pow]
  rw [Nat.cast_prod, hden, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : p ^ (i : ℕ) ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (le_of_lt i.2)
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_div, div_self (pow_pos hp_pos m).ne']
  congr 1
  have hpow : (p : ℝ) ^ m = (p : ℝ) ^ (i : ℕ) * (p : ℝ) ^ (m - (i : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
  rw [hpow, div_mul_eq_div_div, div_self (pow_pos hp_pos (i : ℕ)).ne']

/-- Reindexed product formula `∏ j ∈ Icc 1 m, (1 - 1 / p ^ j)` (`main.tex:208`). -/
theorem invertibleMatrixProb_zmod_prime_eq_Icc (m p : ℕ) [Fact p.Prime] :
    invertibleMatrixProb m (ZMod p) =
      ∏ j ∈ Finset.Icc 1 m, (1 - (1 : ℝ) / (p : ℝ) ^ j) := by
  rw [invertibleMatrixProb_zmod_prime m p]
  refine Finset.prod_bij (fun (i : Fin m) _ ↦ m - (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    ext
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨⟨m - j, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro i _
    rfl

/-- Multiplicativity of `invertibleMatrixProb` over `ℤ/26ℤ ≅ ℤ/2ℤ × ℤ/13ℤ`. -/
theorem invertibleMatrixProb_zmod_26 (m : ℕ) :
    invertibleMatrixProb m (ZMod 26) =
      invertibleMatrixProb m (ZMod 2) * invertibleMatrixProb m (ZMod 13) := by
  unfold invertibleMatrixProb
  rw [card_GL_zmod_26 m, Matrix.card_matrix, Matrix.card_matrix, Matrix.card_matrix]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h26 : ((26 : ℝ) ^ (m * m)) = (2 : ℝ) ^ (m * m) * (13 : ℝ) ^ (m * m) := by
    rw [← mul_pow]
    norm_num
  rw [h26, mul_div_mul_comm]

/-- For every prime `p` and block size `m ≥ 1`, the probability of selecting an invertible matrix
over `ℤ/pℤ` is strictly greater than over `ℤ/26ℤ` (clarifying `main.tex:107`). -/
theorem invertibleMatrixProb_zmod_26_lt_prime {m p : ℕ} (hm : 1 ≤ m) [Fact p.Prime] :
    invertibleMatrixProb m (ZMod 26) < invertibleMatrixProb m (ZMod p) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [invertibleMatrixProb_zmod_26 m]
  have h2_pos : 0 < invertibleMatrixProb m (ZMod 2) := by
    rw [invertibleMatrixProb_zmod_prime_eq_Icc]
    refine Finset.prod_pos fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hpow : (1 : ℝ) < (2 : ℝ) ^ j := one_lt_pow₀ (by norm_num) (by omega)
    have hdiv : (1 : ℝ) / (2 : ℝ) ^ j < 1 := (div_lt_one (by positivity)).mpr hpow
    simp only [Nat.cast_ofNat]
    linarith
  have h13_lt : invertibleMatrixProb m (ZMod 13) < 1 := by
    rw [invertibleMatrixProb_zmod_prime_eq_Icc]
    simp only [Nat.cast_ofNat]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    have hsplit : ∏ j ∈ Finset.Icc 1 m, (1 - (1 : ℝ) / (13 : ℝ) ^ j) =
        (1 - (1 : ℝ) / (13 : ℝ) ^ 1) *
          ∏ j ∈ (Finset.Icc 1 m).erase 1, (1 - (1 : ℝ) / (13 : ℝ) ^ j) :=
      (Finset.mul_prod_erase _ _ h1mem).symm
    rw [hsplit]
    have hrest : ∏ j ∈ (Finset.Icc 1 m).erase 1, (1 - (1 : ℝ) / (13 : ℝ) ^ j) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · have hpow : (1 : ℝ) ≤ (13 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hdiv : (1 : ℝ) / (13 : ℝ) ^ j ≤ 1 := (div_le_one (by positivity)).mpr hpow
        linarith
      · have : (0 : ℝ) ≤ (1 : ℝ) / (13 : ℝ) ^ j := by positivity
        linarith
    have hfirst_lt : (1 - (1 : ℝ) / (13 : ℝ) ^ 1) < 1 := by norm_num
    have hfirst_pos : 0 < (1 - (1 : ℝ) / (13 : ℝ) ^ 1) := by norm_num
    calc
      (1 - (1 : ℝ) / (13 : ℝ) ^ 1) *
          ∏ j ∈ (Finset.Icc 1 m).erase 1, (1 - (1 : ℝ) / (13 : ℝ) ^ j)
        ≤ (1 - (1 : ℝ) / (13 : ℝ) ^ 1) * 1 := mul_le_mul_of_nonneg_left hrest hfirst_pos.le
      _ < 1 := by linarith
  have h2_le_p : invertibleMatrixProb m (ZMod 2) ≤ invertibleMatrixProb m (ZMod p) := by
    rw [invertibleMatrixProb_zmod_prime_eq_Icc, invertibleMatrixProb_zmod_prime_eq_Icc]
    simp only [Nat.cast_ofNat]
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hdiv : (1 : ℝ) / (2 : ℝ) ^ j ≤ 1 := (div_le_one (by positivity)).mpr hpow
      linarith
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hpow : (2 : ℝ) ^ j ≤ (p : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) hp2 j
      have hdiv : (1 : ℝ) / (p : ℝ) ^ j ≤ (1 : ℝ) / (2 : ℝ) ^ j :=
        one_div_le_one_div_of_le (by positivity) hpow
      linarith
  calc
    invertibleMatrixProb m (ZMod 2) * invertibleMatrixProb m (ZMod 13)
      < invertibleMatrixProb m (ZMod 2) * 1 := mul_lt_mul_of_pos_left h13_lt h2_pos
    _ = invertibleMatrixProb m (ZMod 2) := mul_one _
    _ ≤ invertibleMatrixProb m (ZMod p) := h2_le_p

/-- Refutation of the literal wording at `main.tex:107`: replacing `ℤ/26ℤ` by `ℤ/pℤ` (for any
prime `p` and block size `m ≥ 1`) strictly *decreases* — rather than increases — the probability of
choosing a matrix whose determinant is a non-unit. -/
theorem nonUnitDetProb_prime_lt_zmod_26 {m p : ℕ} (hm : 1 ≤ m) [Fact p.Prime] :
    nonUnitDetProb m (ZMod p) < nonUnitDetProb m (ZMod 26) := by
  unfold nonUnitDetProb
  linarith [invertibleMatrixProb_zmod_26_lt_prime (m := m) (p := p) hm]

/-- Concrete witness at `m = 1, p = 29` for `nonUnitDetProb_prime_lt_zmod_26`. -/
theorem nonUnitDetProb_zmod29_lt_zmod26_one :
    nonUnitDetProb 1 (ZMod 29) < nonUnitDetProb 1 (ZMod 26) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact nonUnitDetProb_prime_lt_zmod_26 (m := 1) (p := 29) le_rfl

/-- For every prime `p > 26` and block size `m ≥ 1`, passing from `ℤ/26ℤ` to `ℤ/pℤ` strictly
increases the classical Hill key space cardinality `|GL(m, R)|` (`main.tex:107`). -/
theorem card_GL_zmod_26_lt_prime {m p : ℕ} (hm : 1 ≤ m) (hp : 26 < p) [Fact p.Prime] :
    Nat.card (GL (Fin m) (ZMod 26)) < Nat.card (GL (Fin m) (ZMod p)) := by
  have hprob := invertibleMatrixProb_zmod_26_lt_prime (m := m) (p := p) hm
  unfold invertibleMatrixProb at hprob
  rw [Matrix.card_matrix, Matrix.card_matrix] at hprob
  have h26m : Nat.card (ZMod 26) ^ (Nat.card (Fin m) * Nat.card (Fin m)) = 26 ^ (m * m) := by
    simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  have hpm : Nat.card (ZMod p) ^ (Nat.card (Fin m) * Nat.card (Fin m)) = p ^ (m * m) := by
    simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  rw [h26m, hpm] at hprob
  have h26_pos : (0 : ℝ) < (26 : ℝ) ^ (m * m) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (m * m) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hpow_le : (26 : ℝ) ^ (m * m) ≤ (p : ℝ) ^ (m * m) :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.le) (m * m)
  have hreal : (Nat.card (GL (Fin m) (ZMod 26)) : ℝ) < (Nat.card (GL (Fin m) (ZMod p)) : ℝ) := by
    have h1 : (Nat.card (GL (Fin m) (ZMod 26)) : ℝ) / (26 : ℝ) ^ (m * m) <
        (Nat.card (GL (Fin m) (ZMod p)) : ℝ) / (p : ℝ) ^ (m * m) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hprob
    have h2 : (Nat.card (GL (Fin m) (ZMod 26)) : ℝ) <
        (Nat.card (GL (Fin m) (ZMod p)) : ℝ) / (p : ℝ) ^ (m * m) * (26 : ℝ) ^ (m * m) :=
      (div_lt_iff₀ h26_pos).mp h1
    have h3 : (Nat.card (GL (Fin m) (ZMod p)) : ℝ) / (p : ℝ) ^ (m * m) * (26 : ℝ) ^ (m * m) ≤
        (Nat.card (GL (Fin m) (ZMod p)) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
      exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    linarith
  exact_mod_cast hreal

end RingComparison

end Papers.arxiv_1909_06781
