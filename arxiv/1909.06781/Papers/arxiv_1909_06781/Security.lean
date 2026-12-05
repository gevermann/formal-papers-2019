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
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_1909_06781.Preliminaries
public import Papers.arxiv_1909_06781.Scheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

/-!
# Security Analysis (`arXiv:1909.06781`, Section 4 & Conclusion)

This module formalizes Section 4 (Security Analysis: zero-block non-preservation, initial-vector
sensitivity, Subsection 4.1 brute-force attack complexity, Subsection 4.2 known-plaintext and
chosen-plaintext analysis, and Subsection 4.3 completeness effect) and the key-pair count in
Section 7 (`main.tex:452`) of Sunil Kumar, Sandeep Kumar, Gaurav Mittal, and Shiv Narain,
*A Vector Space Approach to Generate Dynamic Keys for Hill Cipher* (`arXiv:1909.06781`).

## Main definitions

* `Papers.arxiv_1909_06781.dynamicKeyEquivProd`: bijection between `DynamicKey n R` and
  `(Fin n → R) × GL(n, R) × GL(n, R)`.
* `Papers.arxiv_1909_06781.singleBlockMatrixSolEquiv`: bijection parametrizing the matrix
  solutions to a single-block equation `v ᵥ* A = c` by `n - 1` free rows.
* `Papers.arxiv_1909_06781.cpaRecoverKey`: constructive key-recovery algorithm recovering the
  full symmetric key `(I₁, T, A₁)` from `n + 1` two-block chosen-plaintext queries under a fixed
  key.

## Main results

* `Papers.arxiv_1909_06781.encryptBlock_zero_ne_zero`: when `I₁ ≠ 0`, an all-zero plaintext
  block is never encrypted to the all-zero ciphertext block (`main.tex:360`).
* `Papers.arxiv_1909_06781.encryptBlock_ne_of_initVec_ne` and
  `Papers.arxiv_1909_06781.exists_initVec_change_preserves_entry`: modifying any entry of `I₁`
  changes every ciphertext block `c_i`, though not necessarily every individual entry of a block
  (`main.tex:360`).
* `Papers.arxiv_1909_06781.card_orderedBasis_zmod_prime`,
  `Papers.arxiv_1909_06781.card_dynamicKey_zmod_prime`,
  `Papers.arxiv_1909_06781.card_dynamicKey_nonzero_zmod_prime`,
  `Papers.arxiv_1909_06781.card_keyPairs_zmod_prime`,
  `Papers.arxiv_1909_06781.card_dynamicKey_128_29_gt`,
  `Papers.arxiv_1909_06781.card_dynamicKey_gt_classicalHill_prime`: exact key-space counts
  `N = ∏ (pⁿ - pᵏ)`, `L = pⁿ N²`, the concrete bound `L(128, 29) > 2⁸⁷⁷`, and comparison against
  the classical Hill cipher (`main.tex:361-362, 452`).
* `Papers.arxiv_1909_06781.card_singleBlock_matrixSolutions`,
  `Papers.arxiv_1909_06781.card_singleBlock_glSolutions`,
  `Papers.arxiv_1909_06781.finite_singleBlock_matrixSolutions`,
  `Papers.arxiv_1909_06781.one_lt_card_singleBlock_matrixSolutions`: exact solution counts
  `p^(n(n-1))` (all matrices) and `∏_{k=1}^{n-1} (pⁿ - pᵏ)` (invertible matrices) for a single
  isolated block equation `m'_j A_j = c_j` over `𝔽_p`, clarifying the "infinitely many solutions"
  claim at `main.tex:366`.
* `Papers.arxiv_1909_06781.cpaRecoverKey_eq` and
  `Papers.arxiv_1909_06781.kpa_multiMessage_recover`: exact recovery of the full symmetric key
  `(I₁, T, A₁)` under multi-message chosen-plaintext or known-plaintext key reuse, refuting the
  unqualified chosen-plaintext security claim at `main.tex:366`.
* `Papers.arxiv_1909_06781.ciphertext_entry_depends_iff`,
  `Papers.arxiv_1909_06781.completeness_of_all_entries_ne_zero`, and
  `Papers.arxiv_1909_06781.exists_key_not_complete`: exact entrywise characterization of the
  completeness effect (`main.tex:367-368`), showing it holds if and only if every entry of `A_i`
  is nonzero.
-/

public section

namespace Papers.arxiv_1909_06781

open scoped Matrix

section ZeroBlockAndInitVec

variable {n : ℕ} {R : Type*} [Ring R]

/-- Zero-block non-preservation (`main.tex:360`): when the initial vector `I₁` is nonzero, an
all-zero plaintext block is never encrypted to the all-zero ciphertext block. -/
theorem encryptBlock_zero_ne_zero (key : DynamicKey n R) (hI : key.initVec ≠ 0) (i : ℕ) :
    encryptBlock key i 0 ≠ 0 := by
  intro hc
  have hw : key.whiteningVec i = 0 := by
    have h1 := congrArg (fun v ↦ v ᵥ* (key.dynamicKey i)⁻¹.val) hc
    rw [encryptBlock_zero, Matrix.zero_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.vecMul_one] at h1
    exact h1
  exact key.whiteningVec_ne_zero hI i hw

/-- Block-level initial-vector sensitivity (`main.tex:360`): changing the initial vector `I₁`
(even in a single entry) while keeping `T` and `A₁` fixed changes every ciphertext block `c_i`. -/
theorem encryptBlock_ne_of_initVec_ne (key₁ key₂ : DynamicKey n R)
    (htrans : key₁.trans = key₂.trans) (hinit : key₁.initKey = key₂.initKey)
    (hvec : key₁.initVec ≠ key₂.initVec) (i : ℕ) (m : Fin n → R) :
    encryptBlock key₁ i m ≠ encryptBlock key₂ i m := by
  intro heq
  have hdk : key₁.dynamicKey i = key₂.dynamicKey i := by
    rw [DynamicKey.dynamicKey_eq_mul_pow, DynamicKey.dynamicKey_eq_mul_pow, htrans, hinit]
  have h1 := congrArg (fun v ↦ v ᵥ* (key₁.dynamicKey i)⁻¹.val) heq
  rw [encryptBlock_eq, encryptBlock_eq, ← hdk, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one, Matrix.vecMul_one] at h1
  have hw : key₁.whiteningVec i = key₂.whiteningVec i := add_left_cancel h1
  rw [key₁.whiteningVec_eq_pow, key₂.whiteningVec_eq_pow, htrans] at hw
  have h2 := congrArg (fun v ↦ v ᵥ* ((key₂.trans ^ i)⁻¹).val) hw
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.vecMul_one, Matrix.vecMul_one] at h2
  exact hvec h2

/-- Entry-level counterexample for `main.tex:360`: for `n ≥ 2` over any nontrivial ring `R`,
changing entry `0` of `I₁` does not necessarily change every entry of each ciphertext block (for
example when `T = 1` and `A₁ = 1`, entry `1` of every ciphertext block is unchanged). -/
theorem exists_initVec_change_preserves_entry [Nontrivial R] (hn : 2 ≤ n) :
    ∃ (key₁ key₂ : DynamicKey n R) (m : Fin n → R),
      key₁.trans = key₂.trans ∧ key₁.initKey = key₂.initKey ∧
      key₁.initVec ≠ 0 ∧ key₂.initVec ≠ 0 ∧
      key₁.initVec ⟨0, by omega⟩ ≠ key₂.initVec ⟨0, by omega⟩ ∧
      (∀ r : Fin n, r ≠ ⟨0, by omega⟩ → key₁.initVec r = key₂.initVec r) ∧
      ∀ i : ℕ, encryptBlock key₁ i m ⟨1, by omega⟩ = encryptBlock key₂ i m ⟨1, by omega⟩ := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx1 ≠ idx0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [idx0, idx1] at hv
    omega
  let key₁ : DynamicKey n R := ⟨Pi.single idx1 1, 1, 1⟩
  let key₂ : DynamicKey n R := ⟨Pi.single idx0 1 + Pi.single idx1 1, 1, 1⟩
  refine ⟨key₁, key₂, 0, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h idx1
    simp only [key₁, Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  · intro h
    have h1 := congrFun h idx1
    simp only [key₂, Pi.add_apply, Pi.single_eq_of_ne h01, Pi.single_eq_same, zero_add,
      Pi.zero_apply] at h1
    exact one_ne_zero h1
  · change key₁.initVec idx0 ≠ key₂.initVec idx0
    simp only [key₁, key₂, Pi.add_apply, Pi.single_eq_of_ne h01.symm, Pi.single_eq_same, add_zero]
    exact zero_ne_one
  · intro r hr
    have hr' : r ≠ idx0 := hr
    simp only [key₁, key₂, Pi.add_apply, Pi.single_eq_of_ne hr', zero_add]
  · intro i
    change encryptBlock key₁ i 0 idx1 = encryptBlock key₂ i 0 idx1
    rw [encryptBlock_zero, encryptBlock_zero, DynamicKey.whiteningVec_eq_pow,
      DynamicKey.whiteningVec_eq_pow, DynamicKey.dynamicKey_eq_mul_pow,
      DynamicKey.dynamicKey_eq_mul_pow]
    simp only [key₁, key₂, one_pow, mul_one, Units.val_one, Matrix.vecMul_one,
      Pi.add_apply, Pi.single_eq_of_ne h01, zero_add]

end ZeroBlockAndInitVec

section BruteForceComplexity

/-- Equivalence between `DynamicKey n R` and the triple `(I, T, A) ∈ Rⁿ × GL(n, R) × GL(n, R)`
(`main.tex:362`). -/
def dynamicKeyEquivProd (n : ℕ) (R : Type*) [Ring R] :
    DynamicKey n R ≃ (Fin n → R) × GL (Fin n) R × GL (Fin n) R where
  toFun k := (k.initVec, k.trans, k.initKey)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { x : α // x ≠ a } = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (fun x ↦ x = a), Fintype.card_unique (α := { x : α // x = a })]

/-- Exact number of ordered bases of `𝔽_pⁿ` (`main.tex:362`):
`N = (pⁿ - 1)(pⁿ - p)⋯(pⁿ - pⁿ⁻¹)`. -/
theorem card_orderedBasis_zmod_prime (n p : ℕ) [Fact p.Prime] :
    Nat.card (Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) =
      ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  classical
  have eBasis :
      Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p) ≃
        { s : Fin n → Fin n → ZMod p // LinearIndependent (ZMod p) s } :=
    { toFun := fun b ↦ ⟨fun i ↦ b i, b.linearIndependent⟩
      invFun := fun s ↦ basisOfPiSpaceOfLinearIndependent s.2
      left_inv := fun b ↦ by
        ext i j
        exact congrFun (congrFun (coe_basisOfPiSpaceOfLinearIndependent b.linearIndependent) i) j
      right_inv := fun s ↦ by
        ext i j
        exact congrFun (congrFun (coe_basisOfPiSpaceOfLinearIndependent s.2) i) j }
  rw [Nat.card_congr eBasis, ← Nat.card_congr (Matrix.equiv_GL_linearindependent (𝔽 := ZMod p) n),
    card_GL_zmod_prime]

/-- Total number of symmetric key triplets `(I, B, T) ∈ V × GL(n, 𝔽_p) × GL(n, 𝔽_p)`
(`main.tex:362`): `L = pⁿ · N²`. -/
theorem card_dynamicKey_zmod_prime (n p : ℕ) [Fact p.Prime] :
    Nat.card (DynamicKey n (ZMod p)) =
      p ^ n * (∏ i : Fin n, (p ^ n - p ^ (i : ℕ))) ^ 2 := by
  rw [Nat.card_congr (dynamicKeyEquivProd n (ZMod p)), Nat.card_prod, Nat.card_prod,
    card_GL_zmod_prime, sq]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fin, ZMod.card,
    Finset.prod_const, Finset.card_univ]

/-- Number of symmetric keys with nonzero initial vector `I₁ ≠ 0` (`main.tex:137, 362`):
`(pⁿ - 1) · N²`. -/
theorem card_dynamicKey_nonzero_zmod_prime (n p : ℕ) [Fact p.Prime] :
    Nat.card { k : DynamicKey n (ZMod p) // k.initVec ≠ 0 } =
      (p ^ n - 1) * (∏ i : Fin n, (p ^ n - p ^ (i : ℕ))) ^ 2 := by
  let e : { k : DynamicKey n (ZMod p) // k.initVec ≠ 0 } ≃
      { v : Fin n → ZMod p // v ≠ 0 } × GL (Fin n) (ZMod p) × GL (Fin n) (ZMod p) :=
    { toFun := fun k ↦ (⟨k.1.initVec, k.2⟩, k.1.trans, k.1.initKey)
      invFun := fun t ↦ ⟨⟨t.1.1, t.2.1, t.2.2⟩, t.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, card_GL_zmod_prime, sq]
  congr 1
  classical
  rw [Nat.card_eq_fintype_card, card_subtype_ne (0 : Fin n → ZMod p)]
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ]

/-- Number of key pairs `(B, T) ∈ GL(n, 𝔽_p) × GL(n, 𝔽_p)` when the initial vector is known
(`main.tex:452`): `N²`. -/
theorem card_keyPairs_zmod_prime (n p : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin n) (ZMod p) × GL (Fin n) (ZMod p)) =
      (∏ i : Fin n, (p ^ n - p ^ (i : ℕ))) ^ 2 := by
  rw [Nat.card_prod, card_GL_zmod_prime, sq]

private theorem two_pow_511_le_29_pow_128_sub_one : 2 ^ 511 ≤ 29 ^ 128 - 1 := by
  have h16 : 2 ^ 4 ≤ 29 := by norm_num
  have h512 : 2 ^ 512 ≤ 29 ^ 128 := by
    calc
      2 ^ 512 = (2 ^ 4) ^ 128 := by rw [← pow_mul]
      _ ≤ 29 ^ 128 := Nat.pow_le_pow_left h16 128
  have h511_lt : 2 ^ 511 < 2 ^ 512 :=
    pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 511 < 512)
  exact Nat.le_sub_one_of_lt (lt_of_lt_of_le h511_lt h512)

private theorem two_pow_511_le_card_GL_128_29 :
    2 ^ 511 ≤ ∏ i : Fin 128, (29 ^ 128 - 29 ^ (i : ℕ)) := by
  have hfactor_pos : ∀ i ∈ (Finset.univ : Finset (Fin 128)), 1 ≤ 29 ^ 128 - 29 ^ (i : ℕ) := by
    intro i _
    have hlt : 29 ^ (i : ℕ) < 29 ^ 128 := Nat.pow_lt_pow_right (by decide : 1 < 29) i.2
    exact Nat.sub_pos_of_lt hlt
  have h0 : 29 ^ 128 - 29 ^ (0 : ℕ) ≤ ∏ i : Fin 128, (29 ^ 128 - 29 ^ (i : ℕ)) := by
    have hprod := Finset.single_le_prod hfactor_pos (Finset.mem_univ (⟨0, by decide⟩ : Fin 128))
    simpa only [Fin.val_mk] using hprod
  have h0' : 29 ^ 128 - 1 ≤ ∏ i : Fin 128, (29 ^ 128 - 29 ^ (i : ℕ)) := by
    simpa only [pow_zero] using h0
  exact le_trans two_pow_511_le_29_pow_128_sub_one h0'

/-- Numerical brute-force bound from Subsection 4.1 (`main.tex:362`): for `n = 128` and `p = 29`,
the key space size `L = 29¹²⁸ · N²` strictly exceeds `2⁸⁷⁷` (even restricting to `I₁ ≠ 0`). -/
theorem card_dynamicKey_nonzero_128_29_gt :
    2 ^ 877 < Nat.card { k : DynamicKey 128 (ZMod 29) // k.initVec ≠ 0 } := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  rw [card_dynamicKey_nonzero_zmod_prime 128 29]
  have hI := two_pow_511_le_29_pow_128_sub_one
  have hN := two_pow_511_le_card_GL_128_29
  have hN2 : (2 ^ 511) ^ 2 ≤ (∏ i : Fin 128, (29 ^ 128 - 29 ^ (i : ℕ))) ^ 2 :=
    Nat.pow_le_pow_left hN 2
  have hprod : 2 ^ 1533 ≤
      (29 ^ 128 - 1) * (∏ i : Fin 128, (29 ^ 128 - 29 ^ (i : ℕ))) ^ 2 := by
    calc
      2 ^ 1533 = 2 ^ 511 * (2 ^ 511) ^ 2 := by rw [← pow_mul, ← pow_add]
      _ ≤ (29 ^ 128 - 1) * (∏ i : Fin 128, (29 ^ 128 - 29 ^ (i : ℕ))) ^ 2 :=
        Nat.mul_le_mul hI hN2
  have hlt : 2 ^ 877 < 2 ^ 1533 :=
    pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 877 < 1533)
  exact lt_of_lt_of_le hlt hprod

/-- Numerical brute-force bound from Subsection 4.1 (`main.tex:362`): for `n = 128` and `p = 29`,
`L = Nat.card (DynamicKey 128 (ZMod 29)) > 2⁸⁷⁷`. -/
theorem card_dynamicKey_128_29_gt :
    2 ^ 877 < Nat.card (DynamicKey 128 (ZMod 29)) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hle : Nat.card { k : DynamicKey 128 (ZMod 29) // k.initVec ≠ 0 } ≤
      Nat.card (DynamicKey 128 (ZMod 29)) := by
    rw [card_dynamicKey_nonzero_zmod_prime, card_dynamicKey_zmod_prime]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  exact lt_of_lt_of_le card_dynamicKey_nonzero_128_29_gt hle

/-- The brute-force key space of the proposed scheme strictly exceeds that of the classical Hill
cipher over `𝔽_p` for every `n ≥ 1` and every prime `p` (`main.tex:362`). -/
theorem card_dynamicKey_gt_classicalHill_prime {n p : ℕ} (hn : 1 ≤ n) [Fact p.Prime] :
    Nat.card (GL (Fin n) (ZMod p)) < Nat.card (DynamicKey n (ZMod p)) := by
  rw [card_GL_zmod_prime, card_dynamicKey_zmod_prime]
  set N := ∏ i : Fin n, (p ^ n - p ^ (i : ℕ))
  have hN_pos : 1 ≤ N := by
    refine Finset.one_le_prod fun i _ ↦ ?_
    have hlt : p ^ (i : ℕ) < p ^ n := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt i.2
    omega
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpn : 2 ≤ p ^ n := by
    calc
      2 ≤ p := hp_ge2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
  calc
    N = 1 * N := (one_mul N).symm
    _ ≤ 1 * (N * N) := Nat.mul_le_mul_left 1 (Nat.le_mul_of_pos_right N hN_pos)
    _ < p ^ n * (N * N) :=
      Nat.mul_lt_mul_of_pos_right (by omega : 1 < p ^ n) (Nat.mul_pos hN_pos hN_pos)
    _ = p ^ n * N ^ 2 := by rw [sq]

/-- For every `n ≥ 1` and prime `p > 26`, the key space of the proposed scheme over `𝔽_p` strictly
exceeds that of the classical Hill cipher over `ℤ/26ℤ` (`main.tex:362`). -/
theorem card_dynamicKey_gt_classicalHill_zmod_26 {n p : ℕ} (hn : 1 ≤ n) (hp : 26 < p)
    [Fact p.Prime] :
    Nat.card (GL (Fin n) (ZMod 26)) < Nat.card (DynamicKey n (ZMod p)) :=
  lt_trans (card_GL_zmod_26_lt_prime hn hp) (card_dynamicKey_gt_classicalHill_prime hn)

end BruteForceComplexity

section KnownAndChosenPlaintext

section SingleBlockSolutions

variable {n : ℕ} {𝔽 : Type*} [Field 𝔽]

/-- Explicit bijection showing that for any nonzero row vector `v ∈ 𝔽ⁿ` and target `c ∈ 𝔽ⁿ`,
solving `v ᵥ* A = c` for `A ∈ Mₙ(𝔽)` fixes one row uniquely in terms of the remaining `n - 1`
free rows (`main.tex:366`). -/
noncomputable def singleBlockMatrixSolEquiv {v : Fin n → 𝔽} (hv : v ≠ 0) (c : Fin n → 𝔽) :
    { A : Matrix (Fin n) (Fin n) 𝔽 // v ᵥ* A = c } ≃
      ({ i : Fin n // i ≠ Classical.choose (Function.ne_iff.mp hv) } → Fin n → 𝔽) := by
  classical
  let i₀ : Fin n := Classical.choose (Function.ne_iff.mp hv)
  have hi₀ : v i₀ ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hv)
  refine
    { toFun := fun A i j ↦ A.1 i.1 j
      invFun := fun B ↦
        ⟨Matrix.of fun i j ↦
          if h : i = i₀ then
            (v i₀)⁻¹ * (c j - ∑ r : { k : Fin n // k ≠ i₀ }, v r.1 * B r j)
          else B ⟨i, h⟩ j, ?_⟩
      left_inv := fun A ↦ ?_
      right_inv := fun B ↦ ?_ }
  · ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceDIte]
    have hsum :
        ∑ x ∈ Finset.univ.erase i₀,
          v x * (if h : x = i₀ then
            (v i₀)⁻¹ * (c j - ∑ r : { k : Fin n // k ≠ i₀ }, v r.1 * B r j)
          else B ⟨x, h⟩ j) =
        ∑ r : { k : Fin n // k ≠ i₀ }, v r.1 * B r j := by
      refine (Finset.sum_bij (fun (x : Fin n) hx ↦ (⟨x, (Finset.mem_erase.mp hx).1⟩ :
          { k : Fin n // k ≠ i₀ })) ?_ ?_ ?_ ?_)
      · intro x _
        exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        exact congrArg Subtype.val h
      · intro r _
        exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩
      · intro x hx
        have hne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
        simp only [hne, ↓reduceDIte]
    rw [hsum, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul, sub_add_cancel]
  · ext i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · rw [h]
      have hcol' := congrFun A.2 j
      simp only [Matrix.vecMul, dotProduct] at hcol'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hcol'
      have hsum :
          ∑ r : { k : Fin n // k ≠ i₀ }, v r.1 * A.1 r.1 j =
          ∑ r ∈ Finset.univ.erase i₀, v r * A.1 r j := by
        refine (Finset.sum_bij (fun (r : { k : Fin n // k ≠ i₀ }) _ ↦ r.1) ?_ ?_ ?_ ?_)
        · intro r _
          exact Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩
        · intro r₁ _ r₂ _ h
          exact Subtype.ext h
        · intro x hx
          exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _
          rfl
      rw [hsum]
      have hsub : v i₀ * A.1 i₀ j = c j - ∑ r ∈ Finset.univ.erase i₀, v r * A.1 r j :=
        eq_sub_of_add_eq hcol'
      rw [← hsub, ← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
    · rfl
  · ext i j
    have hne : i.1 ≠ i₀ := i.2
    simp only [Matrix.of_apply, hne, ↓reduceDIte]

/-- Exact cardinality of the matrix solution set `{ A ∈ Mₙ(𝔽_p) | v ᵥ* A = c }` for a single
isolated block equation with nonzero whitened vector `v ≠ 0` (`main.tex:366`): `p^(n(n - 1))`. -/
theorem card_singleBlock_matrixSolutions {p : ℕ} [Fact p.Prime]
    {v : Fin n → ZMod p} (hv : v ≠ 0) (c : Fin n → ZMod p) :
    Nat.card { A : Matrix (Fin n) (Fin n) (ZMod p) // v ᵥ* A = c } = p ^ (n * (n - 1)) := by
  classical
  rw [Nat.card_congr (singleBlockMatrixSolEquiv hv c)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, card_subtype_ne, Fintype.card_fin,
    ZMod.card, Finset.prod_const, Finset.card_univ, ← pow_mul]

/-- Refutation of the literal "infinitely many solutions" wording at `main.tex:366`: over the
finite field `𝔽_p`, the single-block linear system `v ᵥ* A = c` has finitely many solutions. -/
theorem finite_singleBlock_matrixSolutions {p : ℕ} [Fact p.Prime]
    (v c : Fin n → ZMod p) :
    Finite { A : Matrix (Fin n) (Fin n) (ZMod p) // v ᵥ* A = c } :=
  inferInstance

/-- For `n = 1` and `v ≠ 0`, the single-block linear system `v ᵥ* A = c` has a unique solution. -/
theorem card_singleBlock_matrixSolutions_one {p : ℕ} [Fact p.Prime]
    {v : Fin 1 → ZMod p} (hv : v ≠ 0) (c : Fin 1 → ZMod p) :
    Nat.card { A : Matrix (Fin 1) (Fin 1) (ZMod p) // v ᵥ* A = c } = 1 := by
  rw [card_singleBlock_matrixSolutions hv c]
  simp only [Nat.sub_self, mul_zero, pow_zero]

/-- For `n ≥ 2` and `v ≠ 0`, the single-block linear system `v ᵥ* A = c` is strictly
underdetermined over `𝔽_p` (`p^(n(n - 1)) > 1`) (`main.tex:366`). -/
theorem one_lt_card_singleBlock_matrixSolutions {p : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    {v : Fin n → ZMod p} (hv : v ≠ 0) (c : Fin n → ZMod p) :
    1 < Nat.card { A : Matrix (Fin n) (Fin n) (ZMod p) // v ᵥ* A = c } := by
  rw [card_singleBlock_matrixSolutions hv c]
  have hexp : 1 ≤ n * (n - 1) := by
    have h1 : 1 ≤ n - 1 := by omega
    nlinarith
  exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)

/-- Elementary invertible matrix sending the standard basis vector `e_i` to a vector `u` with
`u i ≠ 0` under right multiplication `e_i ᵥ* M = u`. -/
private def rowReplaceGL {i : Fin n} {u : Fin n → 𝔽} (hu : u i ≠ 0) : GL (Fin n) 𝔽 := by
  classical
  let u' : Fin n → 𝔽 := fun j ↦ if j = i then (u i)⁻¹ else -((u i)⁻¹ * u j)
  exact
    { val := Matrix.of fun r c ↦ if r = i then u c else if r = c then 1 else 0
      inv := Matrix.of fun r c ↦ if r = i then u' c else if r = c then 1 else 0
      val_inv := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases hri : r = i
        · subst hri
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          simp only [↓reduceIte]
          by_cases hrc : r = c
          · subst hrc
            have hsum : ∑ x ∈ Finset.univ.erase r,
                u x * (if x = r then u' r else if x = r then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              have hne : x ≠ r := (Finset.mem_erase.mp hx).1
              simp only [hne, ↓reduceIte, mul_zero]
            rw [hsum, add_zero]
            simp only [u', ↓reduceIte, mul_inv_cancel₀ hu]
          · have hcmem : c ∈ Finset.univ.erase r :=
              Finset.mem_erase.mpr ⟨Ne.symm hrc, Finset.mem_univ c⟩
            rw [Finset.sum_eq_single c]
            · simp only [Ne.symm hrc, ↓reduceIte, mul_one, u']
              rw [← mul_neg, ← mul_assoc, mul_inv_cancel₀ hu, one_mul, neg_add_cancel]
              simp only [hrc, ↓reduceIte]
            · intro x hx hxc
              have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
              simp only [hxr, hxc, ↓reduceIte, mul_zero]
            · intro hc
              exact absurd hcmem hc
        · rw [Finset.sum_eq_single r]
          · simp only [hri, ↓reduceIte, one_mul]
          · intro x _ hxr
            simp only [hri, Ne.symm hxr, ↓reduceIte, zero_mul]
          · intro hr
            exact absurd (Finset.mem_univ r) hr
      inv_val := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases hri : r = i
        · subst hri
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          simp only [↓reduceIte]
          by_cases hrc : r = c
          · subst hrc
            have hsum : ∑ x ∈ Finset.univ.erase r,
                u' x * (if x = r then u r else if x = r then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              have hne : x ≠ r := (Finset.mem_erase.mp hx).1
              simp only [hne, ↓reduceIte, mul_zero]
            rw [hsum, add_zero]
            simp only [u', ↓reduceIte, inv_mul_cancel₀ hu]
          · have hcmem : c ∈ Finset.univ.erase r :=
              Finset.mem_erase.mpr ⟨Ne.symm hrc, Finset.mem_univ c⟩
            rw [Finset.sum_eq_single c]
            · simp only [Ne.symm hrc, ↓reduceIte, mul_one, u']
              rw [add_neg_cancel]
              simp only [hrc, ↓reduceIte]
            · intro x hx hxc
              have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
              simp only [hxr, hxc, ↓reduceIte, mul_zero]
            · intro hc
              exact absurd hcmem hc
        · rw [Finset.sum_eq_single r]
          · simp only [hri, ↓reduceIte, one_mul]
          · intro x _ hxr
            simp only [hri, Ne.symm hxr, ↓reduceIte, zero_mul]
          · intro hr
            exact absurd (Finset.mem_univ r) hr }

private theorem single_vecMul_rowReplaceGL {i : Fin n} {u : Fin n → 𝔽} (hu : u i ≠ 0) :
    Pi.single i 1 ᵥ* (rowReplaceGL hu).val = u := by
  ext c
  rw [Matrix.single_one_vecMul]
  simp only [Matrix.row_apply, rowReplaceGL, Matrix.of_apply, ↓reduceIte]

private def swapPermGL (i j : Fin n) : GL (Fin n) 𝔽 := by
  classical
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  exact
    { val := Matrix.of fun r c ↦ if σ r = c then 1 else 0
      inv := Matrix.of fun r c ↦ if σ r = c then 1 else 0
      val_inv := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ r)]
        · simp only [↓reduceIte, one_mul, σ, Equiv.swap_apply_self]
        · intro x _ hx
          simp only [Ne.symm hx, ↓reduceIte, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      inv_val := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ r)]
        · simp only [↓reduceIte, one_mul, σ, Equiv.swap_apply_self]
        · intro x _ hx
          simp only [Ne.symm hx, ↓reduceIte, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h }

private theorem single_vecMul_swapPermGL (i j : Fin n) :
    Pi.single i (1 : 𝔽) ᵥ* (swapPermGL (𝔽 := 𝔽) i j).val = Pi.single j 1 := by
  classical
  ext c
  rw [Matrix.single_one_vecMul]
  simp only [Matrix.row_apply, swapPermGL, Matrix.of_apply, Equiv.swap_apply_left,
    Pi.single_apply, eq_comm]

/-- Transitivity of `GL(n, 𝔽)` acting on nonzero row vectors in `𝔽ⁿ`. -/
theorem exists_gl_vecMul_eq {u w : Fin n → 𝔽} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ G : GL (Fin n) 𝔽, u ᵥ* G.val = w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  refine ⟨(rowReplaceGL hi)⁻¹ * swapPermGL i j * rowReplaceGL hj, ?_⟩
  rw [Units.val_mul, Units.val_mul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  have h1 : u ᵥ* (rowReplaceGL hi)⁻¹.val = Pi.single i 1 := by
    have h0 := congrArg (fun x ↦ x ᵥ* (rowReplaceGL hi)⁻¹.val) (single_vecMul_rowReplaceGL hi)
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.vecMul_one] at h0
    exact h0.symm
  rw [h1, single_vecMul_swapPermGL, single_vecMul_rowReplaceGL hj]

/-- Exact number of invertible matrix solutions `A ∈ GL(n, 𝔽_p)` to a single isolated block
equation `v ᵥ* A = c` with `v ≠ 0` and `c ≠ 0` (`main.tex:366`):
`∏_{k = 1}^{n - 1} (pⁿ - pᵏ)`. -/
theorem card_singleBlock_glSolutions {p : ℕ} [Fact p.Prime]
    {v c : Fin n → ZMod p} (hv : v ≠ 0) (hc : c ≠ 0) :
    Nat.card { A : GL (Fin n) (ZMod p) // v ᵥ* A.val = c } =
      ∏ k ∈ Finset.Ico 1 n, (p ^ n - p ^ k) := by
  classical
  have hn : 1 ≤ n := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hv
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)
  have hfiber_eq : ∀ w : { x : Fin n → ZMod p // x ≠ 0 },
      Nat.card { A : GL (Fin n) (ZMod p) // v ᵥ* A.val = w.1 } =
        Nat.card { A : GL (Fin n) (ZMod p) // v ᵥ* A.val = c } := by
    intro w
    obtain ⟨G, hG⟩ := exists_gl_vecMul_eq w.2 hc
    refine Nat.card_congr
      { toFun := fun A ↦ ⟨A.1 * G, by
          rw [Units.val_mul, ← Matrix.vecMul_vecMul, A.2, hG]⟩
        invFun := fun A ↦ ⟨A.1 * G⁻¹, by
          rw [Units.val_mul, ← Matrix.vecMul_vecMul, A.2, ← hG, Matrix.vecMul_vecMul,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]⟩
        left_inv := fun A ↦ by ext; simp only [mul_inv_cancel_right]
        right_inv := fun A ↦ by ext; simp only [inv_mul_cancel_right] }
  have hne : ∀ A : GL (Fin n) (ZMod p), v ᵥ* A.val ≠ 0 := by
    intro A h0
    apply hv
    have h1 := congrArg (fun u ↦ u ᵥ* A⁻¹.val) h0
    simp only [Matrix.zero_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.vecMul_one] at h1
    exact h1
  let eSigma : GL (Fin n) (ZMod p) ≃
      Σ w : { x : Fin n → ZMod p // x ≠ 0 },
        { A : GL (Fin n) (ZMod p) // v ᵥ* A.val = w.1 } :=
    { toFun := fun A ↦ ⟨⟨v ᵥ* A.val, hne A⟩, ⟨A, rfl⟩⟩
      invFun := fun s ↦ s.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨w, hw⟩, ⟨A, hA⟩⟩ ↦ by
        cases hA
        rfl }
  have htotal : Nat.card (GL (Fin n) (ZMod p)) =
      (p ^ n - 1) * Nat.card { A : GL (Fin n) (ZMod p) // v ᵥ* A.val = c } := by
    rw [Nat.card_congr eSigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum :
        ∑ w : { x : Fin n → ZMod p // x ≠ 0 },
          Fintype.card { A : GL (Fin n) (ZMod p) // v ᵥ* A.val = w.1 } =
        ∑ _w : { x : Fin n → ZMod p // x ≠ 0 },
          Nat.card { A : GL (Fin n) (ZMod p) // v ᵥ* A.val = c } := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, hfiber_eq w]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_subtype_ne (0 : Fin n → ZMod p)]
    simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ]
  have hGL_split :
      Nat.card (GL (Fin n) (ZMod p)) =
        (p ^ n - 1) * ∏ k ∈ Finset.Ico 1 n, (p ^ n - p ^ k) := by
    rw [card_GL_zmod_prime]
    have hfin :
        ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) = ∏ k ∈ Finset.range n, (p ^ n - p ^ k) :=
      Fin.prod_univ_eq_prod_range (fun k ↦ p ^ n - p ^ k) n
    rw [hfin]
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega), pow_zero]
  have hpos : 0 < p ^ n - 1 := by
    have hlt : 1 < p ^ n := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
    omega
  exact Nat.eq_of_mul_eq_mul_left hpos (htotal.symm.trans hGL_split)

/-- For `n ≥ 2` and `v ≠ 0, c ≠ 0`, there are strictly more than one invertible matrix
`A ∈ GL(n, 𝔽_p)` solving `v ᵥ* A = c`. -/
theorem one_lt_card_singleBlock_glSolutions {p : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    {v c : Fin n → ZMod p} (hv : v ≠ 0) (hc : c ≠ 0) :
    1 < Nat.card { A : GL (Fin n) (ZMod p) // v ᵥ* A.val = c } := by
  rw [card_singleBlock_glSolutions hv hc]
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hge1 : ∀ k ∈ Finset.Ico 1 n, 1 ≤ p ^ n - p ^ k := by
    intro k hk
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have hlt : p ^ k < p ^ n := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hkn
    omega
  have hle : p ^ n - p ^ 1 ≤ ∏ k ∈ Finset.Ico 1 n, (p ^ n - p ^ k) :=
    Finset.single_le_prod hge1 h1mem
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h2 : 2 ≤ p ^ n - p ^ 1 := by
    have hsq : p * p ≤ p ^ n := by
      rw [← sq]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    have hge : p + 2 ≤ p * p := by nlinarith
    rw [pow_one]
    omega
  omega

end SingleBlockSolutions

section MultiMessageKeyRecovery

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Multi-message chosen-plaintext key recovery (refuting the unqualified CPA security claim at
`main.tex:366` when a symmetric key `(I₁, T, A₁)` is reused across messages): given the block-0
and block-1 ciphertexts of `(0, 0)` and of the `n` unit-vector 2-block messages
`(e_r, e_r)` (`r : Fin n`), this recovers `(A₁, A₂, T, I₁)` in closed form. -/
noncomputable def cpaRecoverKey
    (cZero0 cZero1 : Fin n → R)
    (cUnit0 cUnit1 : Fin n → (Fin n → R))
    (h0 : IsUnit (Matrix.of fun r ↦ cUnit0 r - cZero0))
    (h1 : IsUnit (Matrix.of fun r ↦ cUnit1 r - cZero1)) :
    DynamicKey n R :=
  let A0 : GL (Fin n) R := h0.unit
  let A1 : GL (Fin n) R := h1.unit
  { initVec := cZero0 ᵥ* A0⁻¹.val
    trans := A0⁻¹ * A1
    initKey := A0 }

/-- Full key-recovery theorem under a deterministic chosen-plaintext attack (`main.tex:366`):
querying `n + 1` two-block plaintexts `(0, 0)` and `(e_r, e_r)` (`r : Fin n`) under any key
`key : DynamicKey n R` uniquely and exactly recovers the entire symmetric key
`(key.initVec, key.trans, key.initKey)`. -/
theorem cpaRecoverKey_eq (key : DynamicKey n R) :
    ∃ (h0 : IsUnit (Matrix.of fun r ↦
          encryptBlock key 0 (Pi.single r 1) - encryptBlock key 0 0))
      (h1 : IsUnit (Matrix.of fun r ↦
          encryptBlock key 1 (Pi.single r 1) - encryptBlock key 1 0)),
      cpaRecoverKey (encryptBlock key 0 0) (encryptBlock key 1 0)
        (fun r ↦ encryptBlock key 0 (Pi.single r 1))
        (fun r ↦ encryptBlock key 1 (Pi.single r 1)) h0 h1 = key := by
  have hM0 : (Matrix.of fun r ↦ encryptBlock key 0 (Pi.single r 1) - encryptBlock key 0 0) =
      key.initKey.val := by
    ext r j
    rw [Matrix.of_apply, encryptBlock_sub_encryptBlock, sub_zero, DynamicKey.dynamicKey_zero,
      Matrix.single_one_vecMul, Matrix.row_apply]
  have hM1 : (Matrix.of fun r ↦ encryptBlock key 1 (Pi.single r 1) - encryptBlock key 1 0) =
      (key.initKey * key.trans).val := by
    ext r j
    rw [Matrix.of_apply, encryptBlock_sub_encryptBlock, sub_zero, DynamicKey.dynamicKey_one,
      Matrix.single_one_vecMul, Matrix.row_apply]
  have h0 : IsUnit (Matrix.of fun r ↦ encryptBlock key 0 (Pi.single r 1) - encryptBlock key 0 0) :=
    hM0 ▸ key.initKey.isUnit
  have h1 : IsUnit (Matrix.of fun r ↦ encryptBlock key 1 (Pi.single r 1) - encryptBlock key 1 0) :=
    hM1 ▸ (key.initKey * key.trans).isUnit
  refine ⟨h0, h1, ?_⟩
  have hU0 : h0.unit = key.initKey := Units.ext (by simp only [IsUnit.unit_spec, hM0])
  have hU1 : h1.unit = key.initKey * key.trans :=
    Units.ext (by simp only [IsUnit.unit_spec, hM1])
  apply DynamicKey.ext
  · change encryptBlock key 0 0 ᵥ* h0.unit⁻¹.val = key.initVec
    rw [hU0, encryptBlock_zero, DynamicKey.whiteningVec_zero, DynamicKey.dynamicKey_zero,
      Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  · change h0.unit⁻¹ * h1.unit = key.trans
    rw [hU0, hU1, inv_mul_cancel_left]
  · change h0.unit = key.initKey
    exact hU0

/-- General multi-message known-plaintext key recovery: given a baseline 2-block
plaintext-ciphertext pair `(mBase0, mBase1)` and `n` additional pairs `(m0 r, m1 r)` encrypted
under the same key `key`, if the block-0 and block-1 plaintext-difference matrices `D₀` and `D₁`
are invertible, then `A₁`, `T`, and `I₁` are uniquely recovered from the plaintext-ciphertext
differences alone. -/
theorem kpa_multiMessage_recover (key : DynamicKey n R)
    (mBase0 mBase1 : Fin n → R) (m0 m1 : Fin n → (Fin n → R))
    (D0 D1 : GL (Fin n) R)
    (hD0 : D0.val = Matrix.of fun r ↦ m0 r - mBase0)
    (hD1 : D1.val = Matrix.of fun r ↦ m1 r - mBase1) :
    let C0 : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun r ↦ encryptBlock key 0 (m0 r) - encryptBlock key 0 mBase0
    let C1 : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun r ↦ encryptBlock key 1 (m1 r) - encryptBlock key 1 mBase1
    D0⁻¹.val * C0 = key.initKey.val ∧
    key.initKey⁻¹.val * (D1⁻¹.val * C1) = key.trans.val ∧
    encryptBlock key 0 mBase0 ᵥ* (D0⁻¹.val * C0)⁻¹ - mBase0 = key.initVec := by
  intro C0 C1
  have hC0 : C0 = D0.val * key.initKey.val := by
    ext r j
    have hdiff : encryptBlock key 0 (m0 r) - encryptBlock key 0 mBase0 =
        (m0 r - mBase0) ᵥ* key.initKey.val := by
      rw [encryptBlock_sub_encryptBlock, DynamicKey.dynamicKey_zero]
    have hj := congrFun hdiff j
    simpa only [C0, hD0, Matrix.of_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hj
  have hC1 : C1 = D1.val * (key.initKey * key.trans).val := by
    ext r j
    have hdiff : encryptBlock key 1 (m1 r) - encryptBlock key 1 mBase1 =
        (m1 r - mBase1) ᵥ* (key.initKey * key.trans).val := by
      rw [encryptBlock_sub_encryptBlock, DynamicKey.dynamicKey_one]
    have hj := congrFun hdiff j
    simpa only [C1, hD1, Matrix.of_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hj
  have hA0 : D0⁻¹.val * C0 = key.initKey.val := by
    rw [hC0, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hA1 : D1⁻¹.val * C1 = (key.initKey * key.trans).val := by
    rw [hC1, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  refine ⟨hA0, ?_, ?_⟩
  · rw [hA1, Units.val_mul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
  · rw [hA0, Matrix.inv_eq_right_inv (Units.mul_inv key.initKey), encryptBlock_eq,
      DynamicKey.dynamicKey_zero, DynamicKey.whiteningVec_zero, Matrix.vecMul_vecMul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one, add_sub_cancel_left]

end MultiMessageKeyRecovery

end KnownAndChosenPlaintext

section CompletenessEffect

variable {n : ℕ} {R : Type*}

/-- Perturbing the `k`-th plaintext entry by `δ` shifts the `j`-th ciphertext entry of block `i`
by `δ * (A_i)_{k, j}` (`main.tex:367-368`). -/
theorem encryptBlock_add_single_apply [Ring R] (key : DynamicKey n R) (i : ℕ)
    (m : Fin n → R) (k j : Fin n) (δ : R) :
    encryptBlock key i (m + Pi.single k δ) j =
      encryptBlock key i m j + δ * (key.dynamicKey i).val k j := by
  classical
  rw [encryptBlock_add_right, Pi.add_apply, Matrix.single_vecMul, Pi.smul_apply, smul_eq_mul,
    Matrix.row_apply]

/-- Exact characterization of the completeness effect over a field `𝔽` (`main.tex:367-368`):
perturbing plaintext entry `k` by `δ` changes ciphertext entry `j` of block `i` if and only if
`δ ≠ 0` and `(A_i)_{k, j} ≠ 0`. -/
theorem ciphertext_entry_depends_iff {𝔽 : Type*} [Field 𝔽] (key : DynamicKey n 𝔽) (i : ℕ)
    (m : Fin n → 𝔽) (k j : Fin n) (δ : 𝔽) :
    encryptBlock key i (m + Pi.single k δ) j ≠ encryptBlock key i m j ↔
      δ ≠ 0 ∧ (key.dynamicKey i).val k j ≠ 0 := by
  rw [encryptBlock_add_single_apply, ne_eq, add_eq_left, mul_eq_zero, not_or]

/-- Sharp completeness theorem (`main.tex:367-368`): if every entry of the `i`-th dynamic key
matrix `A_i` is nonzero, then every ciphertext letter of block `i` depends on every plaintext
letter of block `i`. -/
theorem completeness_of_all_entries_ne_zero {𝔽 : Type*} [Field 𝔽] (key : DynamicKey n 𝔽) (i : ℕ)
    (hall : ∀ k j : Fin n, (key.dynamicKey i).val k j ≠ 0)
    (m : Fin n → 𝔽) (k j : Fin n) {δ : 𝔽} (hδ : δ ≠ 0) :
    encryptBlock key i (m + Pi.single k δ) j ≠ encryptBlock key i m j :=
  (ciphertext_entry_depends_iff key i m k j δ).mpr ⟨hδ, hall k j⟩

/-- Counterexample to unconditional completeness (`main.tex:367-368`): for `n ≥ 2` over any
nontrivial ring `R`, an invertible key matrix can have zero entries (e.g. `A₁ = 1, T = 1`),
leaving ciphertext entry `1` completely independent of plaintext entry `0`. -/
theorem exists_key_not_complete [Ring R] [Nontrivial R] (hn : 2 ≤ n) :
    ∃ (key : DynamicKey n R) (m : Fin n → R) (k j : Fin n) (δ : R),
      key.initVec ≠ 0 ∧ δ ≠ 0 ∧
      ∀ i : ℕ, encryptBlock key i (m + Pi.single k δ) j = encryptBlock key i m j := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [idx0, idx1] at hv
    omega
  refine ⟨⟨Pi.single idx0 1, 1, 1⟩, 0, idx0, idx1, 1, ?_, one_ne_zero, ?_⟩
  · intro h
    have h0 := congrFun h idx0
    simp only [Pi.single_eq_same, Pi.zero_apply] at h0
    exact one_ne_zero h0
  · intro i
    rw [encryptBlock_add_single_apply, DynamicKey.dynamicKey_eq_mul_pow]
    simp only [one_pow, mul_one, Units.val_one, Matrix.one_apply, h01, ↓reduceIte, mul_zero,
      add_zero]

end CompletenessEffect

end Papers.arxiv_1909_06781
