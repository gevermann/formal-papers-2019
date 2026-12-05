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

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_1909_06781.Preliminaries
public import Papers.arxiv_1909_06781.Scheme
public import Papers.arxiv_1909_06781.Security

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Concrete Witnesses (`arXiv:1909.06781`, Example 1 & Section 6 Example 2)

This module formalizes both worked examples from Sunil Kumar, Sandeep Kumar, Gaurav Mittal, and
Shiv Narain, *A Vector Space Approach to Generate Dynamic Keys for Hill Cipher*
(`arXiv:1909.06781`):

* **Example 1** (`main.tex:123-132`): the `2 × 2` invertible matrix `A = [[4, 2], [0, 3]]` over
  `𝔽₅` and its row-action linear transformation `T(a, b) = (4a, 2a + 3b)`.
* **Example 2** (`main.tex:408-424`): the full 6-block encryption example over `𝔽₂₉³` with
  `T(v₁, v₂, v₃) = (v₁ + v₂, 3v₂ + v₃, v₁ - v₂ + v₃)`, `I₁ = (2, 1, 5)`, and
  `B₁ = {(1, 2, 0), (3, 1, 0), (1, 28, 4)}`.

All six whitening vectors `I₁, …, I₆`, all six whitened blocks `m₁', …, m₆'`, all six dynamic key
matrices `A₁, …, A₆`, and five of the six ciphertext blocks (`c₁, c₂, c₄, c₅, c₆`) match
`main.tex:411-423` identically. For block 3, exact arithmetic modulo `29` gives
`c₃ = m₃' A₃ = (26, 18, 11)` rather than the printed `(26, 26, 11)` at `main.tex:423`
(`example2_ciphertexts` and `example2_c3_ne_paper`).

## Main definitions

* `Papers.arxiv_1909_06781.example1Matrix`, `Papers.arxiv_1909_06781.example1GL`: Example 1
  matrix in `GL(2, 𝔽₅)`.
* `Papers.arxiv_1909_06781.example2TransGL`, `Papers.arxiv_1909_06781.example2InitKeyGL`,
  `Papers.arxiv_1909_06781.example2Key`, `Papers.arxiv_1909_06781.example2Msg`: Example 2
  parameters and 6-block plaintext over `𝔽₂₉³`.

## Main results

* `Papers.arxiv_1909_06781.example1_vecMul_apply`,
  `Papers.arxiv_1909_06781.example1_ker_trivial`,
  `Papers.arxiv_1909_06781.example1_bijective`: Example 1 verification (`main.tex:123-132`).
* `Papers.arxiv_1909_06781.example2_whiteningVecs`,
  `Papers.arxiv_1909_06781.example2_whitenedMsgs`,
  `Papers.arxiv_1909_06781.example2_dynamicKeys`: exact verification of all six whitening
  vectors, whitened blocks, and dynamic key matrices in Example 2 (`main.tex:411-423`).
* `Papers.arxiv_1909_06781.example2_ciphertexts`,
  `Papers.arxiv_1909_06781.example2_c3_ne_paper`,
  `Papers.arxiv_1909_06781.example2_decrypt_encrypt`: exact ciphertext values, disproof of the
  printed `c₃ = (26, 26, 11)` entry, and full round-trip decryption (`main.tex:423-424`).
* `Papers.arxiv_1909_06781.example2_block0_not_complete` and
  `Papers.arxiv_1909_06781.example2_joint_nonvacuity`: concrete completeness counterexample on
  Example 2's own key matrix `A₁`, and a non-degenerate intended-domain joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_1909_06781

open scoped Matrix

section Example1

/-- Matrix `A = [[4, 2], [0, 3]]` over `𝔽₅` from Example 1 (`main.tex:124-126`). -/
def example1Matrix : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 4
    | 0, 1 => 2
    | 1, 0 => 0
    | 1, 1 => 3

/-- Inverse of `example1Matrix` over `𝔽₅`: `[[4, 4], [0, 2]]`. -/
private def example1MatrixInv : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 4
    | 0, 1 => 4
    | 1, 0 => 0
    | 1, 1 => 2

/-- Example 1 matrix as an element of `GL(2, 𝔽₅)` (`main.tex:124-126`). -/
def example1GL : GL (Fin 2) (ZMod 5) where
  val := example1Matrix
  inv := example1MatrixInv
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Explicit action `T(a, b) = (4a, 2a + 3b)` from Example 1 (`main.tex:126-130`). -/
theorem example1_vecMul_apply (a b : ZMod 5) :
    example1Matrix.vecMulLinear ![a, b] = ![4 * a, 2 * a + 3 * b] := by
  ext j
  fin_cases j
  · simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      example1Matrix, Matrix.of_apply]
    change a * 4 + b * 0 = 4 * a
    ring
  · simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      example1Matrix, Matrix.of_apply]
    change a * 2 + b * 3 = 2 * a + 3 * b
    ring

/-- The linear transformation of Example 1 has trivial kernel (`T(v) = 0 → v = 0`, Definition 2)
(`main.tex:130`). -/
theorem example1_ker_trivial (v : Fin 2 → ZMod 5) (hv : example1Matrix.vecMulLinear v = 0) :
    v = 0 := by
  have h1 := congrArg (fun w ↦ w ᵥ* example1GL⁻¹.val) hv
  rw [Matrix.vecMulLinear_apply, Matrix.zero_vecMul, Matrix.vecMul_vecMul] at h1
  have hmul : example1Matrix * example1GL⁻¹.val = 1 := example1GL.val_inv
  rw [hmul, Matrix.vecMul_one] at h1
  exact h1

/-- The linear transformation of Example 1 is bijective (invertible) (`main.tex:130`). -/
theorem example1_bijective : Function.Bijective example1Matrix.vecMulLinear := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ⟨w ᵥ* example1GL⁻¹.val, ?_⟩⟩
  · have hsub : example1Matrix.vecMulLinear (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    exact sub_eq_zero.mp (example1_ker_trivial (u - v) hsub)
  · rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    have hmul : example1GL⁻¹.val * example1Matrix = 1 := example1GL.inv_val
    rw [hmul, Matrix.vecMul_one]

end Example1

section Example2

/-- Row-action matrix of `T(v₁, v₂, v₃) = (v₁ + v₂, 3v₂ + v₃, v₁ - v₂ + v₃)` over `𝔽₂₉` from
Example 2 (`main.tex:411`). -/
def example2TransMat : Matrix (Fin 3) (Fin 3) (ZMod 29) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 3
    | 1, 2 => -1
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 1

private def example2TransMatInv : Matrix (Fin 3) (Fin 3) (ZMod 29) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 24
    | 0, 1 => 6
    | 0, 2 => 11
    | 1, 0 => 23
    | 1, 1 => 6
    | 1, 2 => 12
    | 2, 0 => 6
    | 2, 1 => 23
    | 2, 2 => 18

/-- The non-singular linear transformation `T` of Example 2 as an element of `GL(3, 𝔽₂₉)`. -/
def example2TransGL : GL (Fin 3) (ZMod 29) where
  val := example2TransMat
  inv := example2TransMatInv
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Verification that `v ᵥ* example2TransMat = (v₁ + v₂, 3v₂ + v₃, v₁ - v₂ + v₃)`
(`main.tex:411`). -/
theorem example2Trans_apply (v₁ v₂ v₃ : ZMod 29) :
    ![v₁, v₂, v₃] ᵥ* example2TransMat = ![v₁ + v₂, 3 * v₂ + v₃, v₁ - v₂ + v₃] := by
  ext j
  fin_cases j
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, example2TransMat, Matrix.of_apply]
    change v₁ * 1 + v₂ * 1 + v₃ * 0 = v₁ + v₂
    ring
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, example2TransMat, Matrix.of_apply]
    change v₁ * 0 + v₂ * 3 + v₃ * 1 = 3 * v₂ + v₃
    ring
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, example2TransMat, Matrix.of_apply]
    change v₁ * 1 + v₂ * (-1) + v₃ * 1 = v₁ - v₂ + v₃
    ring

/-- Initial key matrix `A₁ = [[1, 2, 0], [3, 1, 0], [1, -1, 4]]` over `𝔽₂₉` from Example 2
(`main.tex:411-413`). -/
def example2InitKeyMat : Matrix (Fin 3) (Fin 3) (ZMod 29) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 2
    | 0, 2 => 0
    | 1, 0 => 3
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => 1
    | 2, 1 => -1
    | 2, 2 => 4

private def example2InitKeyMatInv : Matrix (Fin 3) (Fin 3) (ZMod 29) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 23
    | 0, 1 => 12
    | 0, 2 => 0
    | 1, 0 => 18
    | 1, 1 => 23
    | 1, 2 => 0
    | 2, 0 => 6
    | 2, 1 => 10
    | 2, 2 => 22

/-- The initial key matrix `A₁` of Example 2 as an element of `GL(3, 𝔽₂₉)`. -/
def example2InitKeyGL : GL (Fin 3) (ZMod 29) where
  val := example2InitKeyMat
  inv := example2InitKeyMatInv
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Complete symmetric key `(I₁, T, A₁)` for Example 2 (`main.tex:411-413`). -/
def example2Key : DynamicKey 3 (ZMod 29) where
  initVec := ![2, 1, 5]
  trans := example2TransGL
  initKey := example2InitKeyGL

/-- The six plaintext blocks `m₁, …, m₆` of Example 2 (`main.tex:411`). -/
def example2Msg : Fin 6 → (Fin 3 → ZMod 29)
  | 0 => ![12, 0, 17]
  | 1 => ![2, 7, 5]
  | 2 => ![14, 17, 22]
  | 3 => ![0, 17, 3]
  | 4 => ![0, 19, 5]
  | 5 => ![8, 21, 4]

/-- Verification of the six whitening vectors `I₁, …, I₆` in Example 2. -/
theorem example2_whiteningVecs :
    example2Key.whiteningVec 0 = ![2, 1, 5] ∧
    example2Key.whiteningVec 1 = ![3, 8, 6] ∧
    example2Key.whiteningVec 2 = ![11, 1, 1] ∧
    example2Key.whiteningVec 3 = ![12, 4, 11] ∧
    example2Key.whiteningVec 4 = ![16, 23, 19] ∧
    example2Key.whiteningVec 5 = ![10, 1, 12] := by
  have h0 : example2Key.whiteningVec 0 = ![2, 1, 5] := by
    rw [DynamicKey.whiteningVec_zero]
    rfl
  have h1 : example2Key.whiteningVec 1 = ![3, 8, 6] := by
    rw [DynamicKey.whiteningVec_succ, h0]
    ext j; fin_cases j <;> decide
  have h2 : example2Key.whiteningVec 2 = ![11, 1, 1] := by
    rw [DynamicKey.whiteningVec_succ, h1]
    ext j; fin_cases j <;> decide
  have h3 : example2Key.whiteningVec 3 = ![12, 4, 11] := by
    rw [DynamicKey.whiteningVec_succ, h2]
    ext j; fin_cases j <;> decide
  have h4 : example2Key.whiteningVec 4 = ![16, 23, 19] := by
    rw [DynamicKey.whiteningVec_succ, h3]
    ext j; fin_cases j <;> decide
  have h5 : example2Key.whiteningVec 5 = ![10, 1, 12] := by
    rw [DynamicKey.whiteningVec_succ, h4]
    ext j; fin_cases j <;> decide
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Verification of all six whitened message blocks `m₁', …, m₆'` matching `main.tex:411`. -/
theorem example2_whitenedMsgs :
    example2Key.whitenBlock 0 (example2Msg 0) = ![14, 1, 22] ∧
    example2Key.whitenBlock 1 (example2Msg 1) = ![5, 15, 11] ∧
    example2Key.whitenBlock 2 (example2Msg 2) = ![25, 18, 23] ∧
    example2Key.whitenBlock 3 (example2Msg 3) = ![12, 21, 14] ∧
    example2Key.whitenBlock 4 (example2Msg 4) = ![16, 13, 24] ∧
    example2Key.whitenBlock 5 (example2Msg 5) = ![18, 22, 16] := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := example2_whiteningVecs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DynamicKey.whitenBlock_eq_add, h0]; ext j; fin_cases j <;> decide
  · rw [DynamicKey.whitenBlock_eq_add, h1]; ext j; fin_cases j <;> decide
  · rw [DynamicKey.whitenBlock_eq_add, h2]; ext j; fin_cases j <;> decide
  · rw [DynamicKey.whitenBlock_eq_add, h3]; ext j; fin_cases j <;> decide
  · rw [DynamicKey.whitenBlock_eq_add, h4]; ext j; fin_cases j <;> decide
  · rw [DynamicKey.whitenBlock_eq_add, h5]; ext j; fin_cases j <;> decide

/-- Helper constructor for explicit `3 × 3` matrices over `𝔽₂₉` from their nine entries. -/
def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZMod 29) :
    Matrix (Fin 3) (Fin 3) (ZMod 29) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

/-- Verification of all six dynamic key matrices `A₁, …, A₆` matching `main.tex:411-423`. -/
theorem example2_dynamicKeys :
    (example2Key.dynamicKey 0).val = mat3 1 2 0 3 1 0 1 (-1) 4 ∧
    (example2Key.dynamicKey 1).val = mat3 3 6 (-1) 4 3 2 0 1 6 ∧
    (example2Key.dynamicKey 2).val = mat3 9 17 (-4) 7 11 3 1 9 5 ∧
    (example2Key.dynamicKey 3).val = mat3 26 18 (-12) 18 7 (-1) 10 3 (-3) ∧
    (example2Key.dynamicKey 4).val = mat3 15 13 (-4) 25 20 10 13 6 4 ∧
    (example2Key.dynamicKey 5).val = mat3 (-1) 6 (-2) 16 12 15 19 22 11 := by
  have h0 : (example2Key.dynamicKey 0).val = mat3 1 2 0 3 1 0 1 (-1) 4 := by
    rw [DynamicKey.dynamicKey_zero]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h1 : (example2Key.dynamicKey 1).val = mat3 3 6 (-1) 4 3 2 0 1 6 := by
    rw [DynamicKey.dynamicKey_succ, Units.val_mul, h0]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h2 : (example2Key.dynamicKey 2).val = mat3 9 17 (-4) 7 11 3 1 9 5 := by
    rw [DynamicKey.dynamicKey_succ, Units.val_mul, h1]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h3 : (example2Key.dynamicKey 3).val = mat3 26 18 (-12) 18 7 (-1) 10 3 (-3) := by
    rw [DynamicKey.dynamicKey_succ, Units.val_mul, h2]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h4 : (example2Key.dynamicKey 4).val = mat3 15 13 (-4) 25 20 10 13 6 4 := by
    rw [DynamicKey.dynamicKey_succ, Units.val_mul, h3]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h5 : (example2Key.dynamicKey 5).val = mat3 (-1) 6 (-2) 16 12 15 19 22 11 := by
    rw [DynamicKey.dynamicKey_succ, Units.val_mul, h4]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Exact ciphertext blocks `c₁, …, c₆` for Example 2 (`main.tex:423`): blocks `c₁, c₂, c₄, c₅, c₆`
agree with the paper, while exact arithmetic modulo `29` gives `c₃ = (26, 18, 11)`. -/
theorem example2_ciphertexts :
    encryptBlock example2Key 0 (example2Msg 0) = ![10, 7, 1] ∧
    encryptBlock example2Key 1 (example2Msg 1) = ![17, 28, 4] ∧
    encryptBlock example2Key 2 (example2Msg 2) = ![26, 18, 11] ∧
    encryptBlock example2Key 3 (example2Msg 3) = ![18, 28, 25] ∧
    encryptBlock example2Key 4 (example2Msg 4) = ![7, 3, 17] ∧
    encryptBlock example2Key 5 (example2Msg 5) = ![0, 28, 6] := by
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := example2_whitenedMsgs
  obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := example2_dynamicKeys
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [encryptBlock_eq, ← DynamicKey.whitenBlock_eq_add, hw0, hk0]; ext j; fin_cases j <;> decide
  · rw [encryptBlock_eq, ← DynamicKey.whitenBlock_eq_add, hw1, hk1]; ext j; fin_cases j <;> decide
  · rw [encryptBlock_eq, ← DynamicKey.whitenBlock_eq_add, hw2, hk2]; ext j; fin_cases j <;> decide
  · rw [encryptBlock_eq, ← DynamicKey.whitenBlock_eq_add, hw3, hk3]; ext j; fin_cases j <;> decide
  · rw [encryptBlock_eq, ← DynamicKey.whitenBlock_eq_add, hw4, hk4]; ext j; fin_cases j <;> decide
  · rw [encryptBlock_eq, ← DynamicKey.whitenBlock_eq_add, hw5, hk5]; ext j; fin_cases j <;> decide

/-- Arithmetic discrepancy in Example 2 (`main.tex:423`): `c₃ = (26, 18, 11) ≠ (26, 26, 11)` in
`𝔽₂₉³` (since `25·17 + 18·11 + 23·9 = 830 = 28·29 + 18 ≡ 18 (mod 29)`). -/
theorem example2_c3_ne_paper :
    encryptBlock example2Key 2 (example2Msg 2) ≠ ![26, 26, 11] := by
  rw [example2_ciphertexts.2.2.1]
  intro h
  have h1 := congrFun h 1
  revert h1
  decide

/-- Round-trip multi-block decryption recovers all six plaintext blocks of Example 2
(`main.tex:423-424`). -/
theorem example2_decrypt_encrypt :
    decryptBlocks example2Key (encryptBlocks example2Key example2Msg) = example2Msg :=
  decryptBlocks_encryptBlocks example2Key example2Msg

/-- Concrete witness of completeness failure on Example 2's own key matrix `A₁` (`main.tex:368,
411-413`): because `(A₁)_{0, 2} = 0`, changing the first entry of block 1 leaves the third entry
of `c₁` completely unchanged. -/
theorem example2_block0_not_complete (δ : ZMod 29) :
    encryptBlock example2Key 0 (example2Msg 0 + Pi.single 0 δ) 2 =
      encryptBlock example2Key 0 (example2Msg 0) 2 := by
  rw [encryptBlock_add_single_apply, DynamicKey.dynamicKey_zero]
  have hz : example2Key.initKey.val 0 2 = 0 := by decide
  rw [hz, mul_zero, add_zero]

/-- Non-degenerate intended-domain joint-hypothesis witness: `example2Key` over `𝔽₂₉³` satisfies
all standing assumptions of the scheme (`p = 29` prime `> 26`, `n = 3 ≥ 2`, `I₁ ≠ 0`, `T ≠ 1`,
invertible dynamic keys, and exact decryption/encryption round-trip). -/
theorem example2_joint_nonvacuity :
    Nat.Prime 29 ∧ 26 < 29 ∧ 2 ≤ (3 : ℕ) ∧
    example2Key.initVec ≠ 0 ∧ example2Key.trans ≠ 1 ∧
    encryptBlock example2Key 0 0 ≠ 0 ∧
    decryptBlocks example2Key (encryptBlocks example2Key example2Msg) = example2Msg := by
  have hI : example2Key.initVec ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    revert h0
    decide
  have hT : example2Key.trans ≠ 1 := by
    intro h
    have h02 := congrArg (fun g : GL (Fin 3) (ZMod 29) ↦ g.val 0 2) h
    revert h02
    decide
  exact ⟨by decide, by decide, by decide, hI, hT, encryptBlock_zero_ne_zero example2Key hI 0,
    example2_decrypt_encrypt⟩

end Example2

end Papers.arxiv_1909_06781
