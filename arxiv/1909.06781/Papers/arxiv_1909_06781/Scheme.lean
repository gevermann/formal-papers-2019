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
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_1909_06781.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Monoid

/-!
# The Dynamic-Key Hill Cipher Scheme (`arXiv:1909.06781`, Section 3)

This module formalizes Section 3 (Subsections 3.2–3.7 and Figures 1–3) of Sunil Kumar, Sandeep
Kumar, Gaurav Mittal, and Shiv Narain, *A Vector Space Approach to Generate Dynamic Keys for Hill
Cipher* (`arXiv:1909.06781`).

Blocks are 0-indexed in Lean (`i = 0` corresponds to block 1 in the source paper, `i = 1` to
block 2, and in general index `i : ℕ` corresponds to block `i + 1`).

## Main definitions

* `Papers.arxiv_1909_06781.DynamicKey`: the shared symmetric key `(I₁, T, A₁)` consisting of
  initial whitening vector `initVec`, non-singular transformation `trans ∈ GL(n, R)`, and seed
  invertible key matrix `initKey ∈ GL(n, R)` (`main.tex:217-223, 362`).
* `Papers.arxiv_1909_06781.DynamicKey.whiteningVec`,
  `Papers.arxiv_1909_06781.DynamicKey.whitenBlock`: recursive whitening vector sequence
  `I_{i+1} = T(I_i)` and whitened block `m'_i = m_i + I_i` (`main.tex:136-202`, Fig. 1).
* `Papers.arxiv_1909_06781.DynamicKey.dynamicBasis`,
  `Papers.arxiv_1909_06781.DynamicKey.dynamicKeyMatrix`,
  `Papers.arxiv_1909_06781.DynamicKey.dynamicKey`: basis-to-basis key generation
  `B_{i+1} = T(B_i)` and dynamic key matrices `A_i = A_1 M_T^i ∈ GL(n, R)`
  (`main.tex:203-213`, Fig. 2).
* `Papers.arxiv_1909_06781.encryptBlock`, `Papers.arxiv_1909_06781.decryptBlock`,
  `Papers.arxiv_1909_06781.encryptBlocks`, `Papers.arxiv_1909_06781.decryptBlocks`, and
  `Papers.arxiv_1909_06781.dynamicHillEncScheme`: single-block and multi-block encryption and
  decryption, packaged as a Cslib `EncScheme` (`main.tex:214-354`, Fig. 3).

## Main results

* `Papers.arxiv_1909_06781.DynamicKey.whiteningVec_eq_pow` and
  `Papers.arxiv_1909_06781.DynamicKey.whiteningVec_ne_zero`: closed-form and non-vanishing of
  the whitening sequence when `I₁ ≠ 0`.
* `Papers.arxiv_1909_06781.DynamicKey.dynamicKeyMatrix_eq_dynamicKey`: the matrix whose rows are
  the iterated basis `B_i = T^i(B_0)` equals `(A_1 M_T^i).val`, proving every dynamic key is
  invertible (`main.tex:213, 359`).
* `Papers.arxiv_1909_06781.tendsto_invertibleProb_prod_one`: the invertibility probability
  `∏ j ∈ Icc 1 n, (1 - 1 / p^j)` approaches `1` as `p → ∞` for fixed `n` (`main.tex:208-210`).
* `Papers.arxiv_1909_06781.decryptBlock_encryptBlock`,
  `Papers.arxiv_1909_06781.encryptBlock_decryptBlock`,
  `Papers.arxiv_1909_06781.decryptBlocks_encryptBlocks`: exact invertibility of encryption and
  decryption (`main.tex:214-216, 353-354`).
* `Papers.arxiv_1909_06781.DynamicKey.dynamicKey_eq_iff_modEq`,
  `Papers.arxiv_1909_06781.DynamicKey.dynamicKey_injOn_Iio_orderOf`,
  `Papers.arxiv_1909_06781.DynamicKey.dynamicKey_repeats_before_of_orderOf_lt`: exact
  periodicity of dynamic keys governed by `orderOf key.trans` in `GL(n, R)` (`main.tex:355-356`).
-/

public section

namespace Papers.arxiv_1909_06781

open Cslib.Crypto.Protocols.PerfectSecrecy Filter
open scoped Matrix Topology

/-- Shared symmetric key `(I₁, T, A₁)` of the proposed dynamic-key Hill cipher
(`main.tex:217-223, 362`): initial whitening vector `initVec`, non-singular linear transformation
matrix `trans ∈ GL(n, R)`, and initial invertible key matrix `initKey ∈ GL(n, R)` whose rows form
the initial basis `B₁`. -/
@[ext]
structure DynamicKey (n : ℕ) (R : Type*) [Ring R] where
  /-- Initial whitening vector `I₁ ∈ Rⁿ` (`main.tex:137, 220`). -/
  initVec : Fin n → R
  /-- Matrix of the non-singular linear transformation `T ∈ GL(n, R)` (`main.tex:111, 221`). -/
  trans : GL (Fin n) R
  /-- Initial key matrix `A₁ ∈ GL(n, R)` whose rows form the seed basis `B₁`
  (`main.tex:210, 222`). -/
  initKey : GL (Fin n) R

section WhiteningAndKeys

variable {n : ℕ} {R : Type*} [Ring R]

/-- The `i`-th whitening vector (0-indexed, so `i = 0` is `I₁`, `i + 1` applies `T` to the
previous whitening vector: `I_{i+2} = T(I_{i+1})`, `main.tex:137`, Fig. 1). -/
def DynamicKey.whiteningVec (key : DynamicKey n R) : ℕ → (Fin n → R)
  | 0 => key.initVec
  | i + 1 => key.whiteningVec i ᵥ* key.trans.val

@[simp]
theorem DynamicKey.whiteningVec_zero (key : DynamicKey n R) :
    key.whiteningVec 0 = key.initVec := by
  simp only [DynamicKey.whiteningVec]

@[simp]
theorem DynamicKey.whiteningVec_succ (key : DynamicKey n R) (i : ℕ) :
    key.whiteningVec (i + 1) = key.whiteningVec i ᵥ* key.trans.val := by
  simp only [DynamicKey.whiteningVec]

/-- Closed-form expression for the `i`-th whitening vector: `I_{i+1} = I₁ Tⁱ`. -/
theorem DynamicKey.whiteningVec_eq_pow (key : DynamicKey n R) (i : ℕ) :
    key.whiteningVec i = key.initVec ᵥ* (key.trans ^ i).val := by
  induction i with
  | zero =>
    simp only [whiteningVec_zero, pow_zero, Units.val_one, Matrix.vecMul_one]
  | succ i ih =>
    rw [whiteningVec_succ, ih, Matrix.vecMul_vecMul, ← Units.val_mul, ← pow_succ]

/-- If the initial vector `I₁` is nonzero (`main.tex:137`), then every subsequent whitening vector
is nonzero because `T` is invertible. -/
theorem DynamicKey.whiteningVec_ne_zero (key : DynamicKey n R) (hI : key.initVec ≠ 0) (i : ℕ) :
    key.whiteningVec i ≠ 0 := by
  rw [key.whiteningVec_eq_pow]
  intro hzero
  apply hI
  have h1 := congrArg (fun v ↦ v ᵥ* ((key.trans ^ i)⁻¹).val) hzero
  simp only [Matrix.zero_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.vecMul_one] at h1
  exact h1

/-- Whitened `i`-th plaintext block `m'_i = m_i + I_i` (`main.tex:137`, Fig. 1). -/
def DynamicKey.whitenBlock (key : DynamicKey n R) (i : ℕ) (m : Fin n → R) : Fin n → R :=
  m + key.whiteningVec i

/-- The whitened block equals the plaintext block plus the `i`-th whitening vector. -/
theorem DynamicKey.whitenBlock_eq_add (key : DynamicKey n R) (i : ℕ) (m : Fin n → R) :
    key.whitenBlock i m = m + key.whiteningVec i := by
  simp only [DynamicKey.whitenBlock]

/-- The `i`-th dynamic key matrix as an element of `GL(n, R)`: `A_{i+1} = A₁ Tⁱ`
(`main.tex:210-213`, Fig. 2). -/
def DynamicKey.dynamicKey (key : DynamicKey n R) (i : ℕ) : GL (Fin n) R :=
  key.initKey * key.trans ^ i

/-- Closed-form formula for the `i`-th dynamic key matrix: `A_{i+1} = A₁ Tⁱ`. -/
theorem DynamicKey.dynamicKey_eq_mul_pow (key : DynamicKey n R) (i : ℕ) :
    key.dynamicKey i = key.initKey * key.trans ^ i := by
  simp only [DynamicKey.dynamicKey]

@[simp]
theorem DynamicKey.dynamicKey_zero (key : DynamicKey n R) :
    key.dynamicKey 0 = key.initKey := by
  simp only [DynamicKey.dynamicKey, pow_zero, mul_one]

/-- The second dynamic key matrix (index `1`) equals `A₁ T`. -/
theorem DynamicKey.dynamicKey_one (key : DynamicKey n R) :
    key.dynamicKey 1 = key.initKey * key.trans := by
  simp only [DynamicKey.dynamicKey, pow_one]

@[simp]
theorem DynamicKey.dynamicKey_succ (key : DynamicKey n R) (i : ℕ) :
    key.dynamicKey (i + 1) = key.dynamicKey i * key.trans := by
  simp only [DynamicKey.dynamicKey, pow_succ, mul_assoc]

/-- Inverse of the `i`-th dynamic key matrix: `A_{i+1}⁻¹ = (T⁻¹)ⁱ A₁⁻¹`. -/
theorem DynamicKey.dynamicKey_inv (key : DynamicKey n R) (i : ℕ) :
    (key.dynamicKey i)⁻¹ = key.trans⁻¹ ^ i * key.initKey⁻¹ := by
  simp only [DynamicKey.dynamicKey, mul_inv_rev, inv_pow]

end WhiteningAndKeys

section BasisGeneration

variable {n : ℕ} {𝔽 : Type*} [Field 𝔽]

/-- The ordered basis of `𝔽ⁿ` formed by the rows of an invertible matrix `A ∈ GL(n, 𝔽)`
(`main.tex:210`). -/
noncomputable def rowBasisOfGL (A : GL (Fin n) 𝔽) : Module.Basis (Fin n) 𝔽 (Fin n → 𝔽) :=
  (Pi.basisFun 𝔽 (Fin n)).map (glRowLinearEquiv A)

@[simp]
theorem rowBasisOfGL_apply (A : GL (Fin n) 𝔽) (r : Fin n) :
    rowBasisOfGL A r = A.val.row r := by
  simp only [rowBasisOfGL, Module.Basis.map_apply, Pi.basisFun_apply, glRowLinearEquiv_apply,
    Matrix.single_one_vecMul]

/-- Recursive sequence of bases `B_0 = rows(A_1)`, `B_{i+1} = T(B_i)` generated by iterating the
non-singular linear transformation `T` on the seed basis (`main.tex:213`, Fig. 2). -/
noncomputable def DynamicKey.dynamicBasis (key : DynamicKey n 𝔽) :
    ℕ → Module.Basis (Fin n) 𝔽 (Fin n → 𝔽)
  | 0 => rowBasisOfGL key.initKey
  | i + 1 => (key.dynamicBasis i).map (glRowLinearEquiv key.trans)

@[simp]
theorem DynamicKey.dynamicBasis_zero (key : DynamicKey n 𝔽) :
    key.dynamicBasis 0 = rowBasisOfGL key.initKey := by
  simp only [DynamicKey.dynamicBasis]

@[simp]
theorem DynamicKey.dynamicBasis_succ (key : DynamicKey n 𝔽) (i : ℕ) :
    key.dynamicBasis (i + 1) = (key.dynamicBasis i).map (glRowLinearEquiv key.trans) := by
  simp only [DynamicKey.dynamicBasis]

/-- The `i`-th dynamic key matrix formed by placing the elements of the `i`-th basis `B_i` as its
rows (`main.tex:213`, Fig. 2). -/
noncomputable def DynamicKey.dynamicKeyMatrix (key : DynamicKey n 𝔽) (i : ℕ) :
    Matrix (Fin n) (Fin n) 𝔽 :=
  Matrix.of fun r ↦ key.dynamicBasis i r

/-- The matrix obtained by putting the rows of the iterated basis `B_i = T^i(B_0)` equals
`(A₁ Tⁱ).val` (`main.tex:213`). -/
theorem DynamicKey.dynamicKeyMatrix_eq_dynamicKey (key : DynamicKey n 𝔽) (i : ℕ) :
    key.dynamicKeyMatrix i = (key.dynamicKey i).val := by
  induction i with
  | zero =>
    ext r c
    simp only [dynamicKeyMatrix, Matrix.of_apply, dynamicBasis_zero, rowBasisOfGL_apply,
      Matrix.row_apply, dynamicKey_zero]
  | succ i ih =>
    ext r c
    simp only [dynamicKeyMatrix, Matrix.of_apply, dynamicBasis_succ, Module.Basis.map_apply,
      glRowLinearEquiv_apply, dynamicKey_succ, Units.val_mul]
    have hrow : key.dynamicBasis i r = (key.dynamicKey i).val.row r := by
      ext j
      have hij := congrFun (congrFun ih r) j
      simpa only [dynamicKeyMatrix, Matrix.of_apply, Matrix.row_apply] using hij
    rw [hrow]
    simp only [Matrix.vecMul, dotProduct, Matrix.row_apply, Matrix.mul_apply]

/-- Every dynamic key matrix produced by basis iteration has a unit determinant (is invertible)
(`main.tex:213, 359`). -/
theorem DynamicKey.isUnit_det_dynamicKeyMatrix (key : DynamicKey n 𝔽) (i : ℕ) :
    IsUnit (key.dynamicKeyMatrix i).det := by
  rw [key.dynamicKeyMatrix_eq_dynamicKey, ← Matrix.isUnit_iff_isUnit_det]
  exact (key.dynamicKey i).isUnit

end BasisGeneration

section InvertibilityLimit

/-- For fixed block size `n`, the matrix invertibility probability
`∏ j ∈ Icc 1 n, (1 - 1 / p^j)` approaches `1` as `p → ∞` (`main.tex:208-210`). -/
theorem tendsto_invertibleProb_prod_one (n : ℕ) :
    Tendsto (fun p : ℕ ↦ ∏ j ∈ Finset.Icc 1 n, (1 - (1 : ℝ) / (p : ℝ) ^ j)) atTop (𝓝 1) := by
  classical
  have hprod : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ j) →
      Tendsto (fun p : ℕ ↦ ∏ j ∈ s, (1 - (1 : ℝ) / (p : ℝ) ^ j)) atTop (𝓝 1) := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
      simpa only [Finset.prod_empty] using tendsto_const_nhds
    | @insert a s ha ih =>
      have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
      have hpow : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ a) atTop atTop :=
        (tendsto_pow_atTop (by omega : a ≠ 0)).comp tendsto_natCast_atTop_atTop
      have hterm : Tendsto (fun p : ℕ ↦ 1 - (1 : ℝ) / (p : ℝ) ^ a) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow)
      have hih := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.prod_insert ha, one_mul] using hterm.mul hih
  exact hprod (Finset.Icc 1 n) (fun j hj ↦ (Finset.mem_Icc.mp hj).1)

end InvertibilityLimit

section EncryptionDecryption

variable {n k : ℕ} {R : Type*} [Ring R]

/-- Single-block encryption `c_i = (m_i + I_i) A_i` (`main.tex:215-216`, Fig. 3). -/
def encryptBlock (key : DynamicKey n R) (i : ℕ) (m : Fin n → R) : Fin n → R :=
  key.whitenBlock i m ᵥ* (key.dynamicKey i).val

/-- Single-block decryption `m_i = c_i A_i⁻¹ - I_i` (`main.tex:354`). -/
def decryptBlock (key : DynamicKey n R) (i : ℕ) (c : Fin n → R) : Fin n → R :=
  c ᵥ* (key.dynamicKey i)⁻¹.val - key.whiteningVec i

/-- Algebraic formula for single-block encryption: `c_i = (m + I_i) A_i`. -/
theorem encryptBlock_eq (key : DynamicKey n R) (i : ℕ) (m : Fin n → R) :
    encryptBlock key i m = (m + key.whiteningVec i) ᵥ* (key.dynamicKey i).val := by
  simp only [encryptBlock, DynamicKey.whitenBlock]

/-- Algebraic formula for single-block decryption: `m_i = c A_i⁻¹ - I_i`. -/
theorem decryptBlock_eq (key : DynamicKey n R) (i : ℕ) (c : Fin n → R) :
    decryptBlock key i c = c ᵥ* (key.dynamicKey i)⁻¹.val - key.whiteningVec i := by
  simp only [decryptBlock]

/-- Encryption of the zero plaintext block equals `I_i A_i`. -/
theorem encryptBlock_zero (key : DynamicKey n R) (i : ℕ) :
    encryptBlock key i 0 = key.whiteningVec i ᵥ* (key.dynamicKey i).val := by
  simp only [encryptBlock, DynamicKey.whitenBlock, zero_add]

/-- Adding a perturbation `δ` to a plaintext block shifts the ciphertext by `δ A_i`. -/
theorem encryptBlock_add_right (key : DynamicKey n R) (i : ℕ) (m δ : Fin n → R) :
    encryptBlock key i (m + δ) = encryptBlock key i m + δ ᵥ* (key.dynamicKey i).val := by
  simp only [encryptBlock, DynamicKey.whitenBlock, add_right_comm, Matrix.add_vecMul]

/-- Difference of two ciphertext blocks at the same index cancels the whitening vector:
`E_i(m₁) - E_i(m₂) = (m₁ - m₂) A_i`. -/
theorem encryptBlock_sub_encryptBlock (key : DynamicKey n R) (i : ℕ) (m₁ m₂ : Fin n → R) :
    encryptBlock key i m₁ - encryptBlock key i m₂ = (m₁ - m₂) ᵥ* (key.dynamicKey i).val := by
  simp only [encryptBlock, DynamicKey.whitenBlock, Matrix.add_vecMul, add_sub_add_right_eq_sub,
    Matrix.sub_vecMul]

/-- Single-block decryption recovers the original plaintext block (`main.tex:354`). -/
theorem decryptBlock_encryptBlock (key : DynamicKey n R) (i : ℕ) (m : Fin n → R) :
    decryptBlock key i (encryptBlock key i m) = m := by
  simp only [decryptBlock, encryptBlock, DynamicKey.whitenBlock, Matrix.vecMul_vecMul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one, add_sub_cancel_right]

/-- Single-block encryption inverts decryption (`main.tex:215-216, 354`). -/
theorem encryptBlock_decryptBlock (key : DynamicKey n R) (i : ℕ) (c : Fin n → R) :
    encryptBlock key i (decryptBlock key i c) = c := by
  simp only [encryptBlock, decryptBlock, DynamicKey.whitenBlock, sub_add_cancel,
    Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]

/-- Multi-block encryption of a `k`-block message (`main.tex:214-216`, Fig. 3). -/
def encryptBlocks (key : DynamicKey n R) (m : Fin k → (Fin n → R)) : Fin k → (Fin n → R) :=
  fun i ↦ encryptBlock key i.val (m i)

/-- Multi-block decryption of a `k`-block ciphertext (`main.tex:353-354`). -/
def decryptBlocks (key : DynamicKey n R) (c : Fin k → (Fin n → R)) : Fin k → (Fin n → R) :=
  fun i ↦ decryptBlock key i.val (c i)

/-- Multi-block decryption recovers every plaintext block (`main.tex:353-354`). -/
theorem decryptBlocks_encryptBlocks (key : DynamicKey n R) (m : Fin k → (Fin n → R)) :
    decryptBlocks key (encryptBlocks key m) = m := by
  ext i j
  exact congrFun (decryptBlock_encryptBlock key i.val (m i)) j

/-- Multi-block encryption inverts multi-block decryption. -/
theorem encryptBlocks_decryptBlocks (key : DynamicKey n R) (c : Fin k → (Fin n → R)) :
    encryptBlocks key (decryptBlocks key c) = c := by
  ext i j
  exact congrFun (encryptBlock_decryptBlock key i.val (c i)) j

/-- The dynamic-key Hill cipher for `k`-block messages packaged as a Cslib `EncScheme`. -/
noncomputable def dynamicHillEncScheme (gen : PMF (DynamicKey n R)) (k : ℕ) :
    EncScheme (Fin k → (Fin n → R)) (DynamicKey n R) (Fin k → (Fin n → R)) :=
  EncScheme.ofPure gen (encryptBlocks (k := k)) (decryptBlocks (k := k))
    (fun key ↦ decryptBlocks_encryptBlocks key)

end EncryptionDecryption

section KeyPeriodicity

variable {n : ℕ} {R : Type*} [Ring R]

/-- Two dynamic keys `A_i` and `A_j` coincide if and only if `i ≡ j [MOD orderOf key.trans]`
(`main.tex:355-356`). -/
theorem DynamicKey.dynamicKey_eq_iff_modEq (key : DynamicKey n R)
    (hfin : IsOfFinOrder key.trans) (i j : ℕ) :
    key.dynamicKey i = key.dynamicKey j ↔ i ≡ j [MOD orderOf key.trans] := by
  unfold DynamicKey.dynamicKey
  rw [mul_right_inj]
  exact hfin.pow_eq_pow_iff_modEq

/-- Dynamic key matrices are periodic with period `orderOf key.trans` (`main.tex:355-356`). -/
theorem DynamicKey.dynamicKey_add_orderOf (key : DynamicKey n R) (i : ℕ) :
    key.dynamicKey (i + orderOf key.trans) = key.dynamicKey i := by
  simp only [DynamicKey.dynamicKey, pow_add, pow_orderOf_eq_one, mul_one]

/-- The first `orderOf key.trans` dynamic keys are pairwise distinct (`main.tex:355-356`). -/
theorem DynamicKey.dynamicKey_injOn_Iio_orderOf (key : DynamicKey n R)
    (hfin : IsOfFinOrder key.trans) :
    Set.InjOn key.dynamicKey (Set.Iio (orderOf key.trans)) := by
  intro i hi j hj heq
  have hmod : i ≡ j [MOD orderOf key.trans] :=
    (key.dynamicKey_eq_iff_modEq hfin i j).mp heq
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  exact hmod

/-- Rationale behind choosing `T` of large order (`main.tex:355-356`): over a finite ring `R`
(such as `𝔽_p`), if `orderOf key.trans < t`, then the key matrices repeat strictly before
encrypting `t` blocks (specifically `A_0 = A_{orderOf T}`). -/
theorem DynamicKey.dynamicKey_repeats_before_of_orderOf_lt [Finite R]
    (key : DynamicKey n R) {t : ℕ} (ht : orderOf key.trans < t) :
    ∃ i < t, ∃ j < t, i < j ∧ key.dynamicKey i = key.dynamicKey j := by
  have hpos : 0 < orderOf key.trans := orderOf_pos key.trans
  refine ⟨0, Nat.lt_trans hpos ht, orderOf key.trans, ht, hpos, ?_⟩
  have h := key.dynamicKey_add_orderOf 0
  simpa only [zero_add] using h.symm

end KeyPeriodicity

end Papers.arxiv_1909_06781
