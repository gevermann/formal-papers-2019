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

public import CslibFrontier.Computability.RAM.Cost
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_1909_06781.Scheme

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Computational Costs and Operation-Count Analysis (`arXiv:1909.06781`, Section 5 & Table 1)

This module formalizes Section 5 (Computational Costs, Equations 5.1–5.7) and Table 1
(`main.tex:369-407, 426-450`) of Sunil Kumar, Sandeep Kumar, Gaurav Mittal, and Shiv Narain,
*A Vector Space Approach to Generate Dynamic Keys for Hill Cipher* (`arXiv:1909.06781`).

Rather than hardcoding operation-count formulas by fiat, we define cost-instrumented linear
algebra primitives (`vecAddC`, `vecSubC`, `vecMulC`, `matMulC`) and a verified full-width
Gauss–Jordan matrix inversion algorithm (`gaussJordanInvC`) over any field, prove both their
exact algebraic correctness (`(gaussJordanInvC A).1 = A⁻¹.val`) and their exact field-operation
counts, and derive Equations (5.1), (5.2), (5.6), (5.7), the asymptotic consequences of
Equations (5.3)–(5.5), and the Table 1 comparisons.

## Main definitions

* `Papers.arxiv_1909_06781.primeBitLength`: bit length `λ = ⌊log₂(p - 1)⌋ + 1` via
  `Cslib.RAM.bitLength` (`main.tex:370, 385`).
* `Papers.arxiv_1909_06781.FieldOpCost`: exact counts of field additions/subtractions,
  multiplications, and inversions, with weighted running time `FieldOpCost.weightedTime`.
* `Papers.arxiv_1909_06781.vecAddC`, `Papers.arxiv_1909_06781.vecSubC`,
  `Papers.arxiv_1909_06781.vecMulC`, `Papers.arxiv_1909_06781.matMulC`, and
  `Papers.arxiv_1909_06781.gaussJordanInvC`: cost-instrumented linear algebra routines.
* `Papers.arxiv_1909_06781.encryptFirstBlockC`, `Papers.arxiv_1909_06781.encryptNextBlockC`,
  `Papers.arxiv_1909_06781.decryptFirstBlockC`, `Papers.arxiv_1909_06781.decryptNextBlockC`:
  cost-instrumented block encryption and decryption matching the paper's algorithms.
* `Papers.arxiv_1909_06781.numBlocks`, `Papers.arxiv_1909_06781.encryptTotalCost`,
  `Papers.arxiv_1909_06781.decryptTotalCost`: total message costs for plaintext length `wp`
  (`main.tex:397-406`).

## Main results

* `Papers.arxiv_1909_06781.bitLength_zmod_val_le`,
  `Papers.arxiv_1909_06781.primeBitLength_eq_floor_logb`: bit-length characterization of
  `λ = ⌊log₂(p - 1)⌋ + 1` (`main.tex:370, 385`).
* `Papers.arxiv_1909_06781.gaussJordanInvC_val` and
  `Papers.arxiv_1909_06781.gaussJordanInvC_cost`: full-width Gauss–Jordan inversion computes
  `A⁻¹` using exactly `2n³ - 2n²` additions, `2n³` multiplications, and `n` inversions.
* `Papers.arxiv_1909_06781.encryptFirstBlockC_cost`,
  `Papers.arxiv_1909_06781.encryptNextBlockC_cost` (Eq. 5.1),
  `Papers.arxiv_1909_06781.decryptFirstBlockC_cost`,
  `Papers.arxiv_1909_06781.decryptNextBlockC_cost` (Eq. 5.2),
  `Papers.arxiv_1909_06781.encryptTotalCost_weightedTime` (Eq. 5.6), and
  `Papers.arxiv_1909_06781.decryptTotalCost_weightedTime` (Eq. 5.7).
* `Papers.arxiv_1909_06781.isBigO_encryptNextBlock_time` and
  `Papers.arxiv_1909_06781.isBigO_decryptNextBlock_time`: asymptotic `O(λ²)` encryption and
  `O(λ³)` decryption complexity consequences of Equations (5.3)–(5.5).
* `Papers.arxiv_1909_06781.table1_proposed_dominates` and
  `Papers.arxiv_1909_06781.classicalHill_adds_ne_table1`: Table 1 comparisons (`main.tex:407,
  431-450`), including the note that exact classical Hill vector-matrix multiplication uses
  `n(n - 1)` additions rather than the printed `n² - 1` for `n ≥ 2`.
-/

public section

namespace Papers.arxiv_1909_06781

open Asymptotics Filter
open scoped Matrix

section BitLength

/-- Worst-case bit length `λ = ⌊log₂(p - 1)⌋ + 1` of elements in `𝔽_p = {0, …, p - 1}`
(`main.tex:370, 385`), reusing CslibFrontier's `Cslib.RAM.bitLength`. -/
abbrev primeBitLength (p : ℕ) : ℕ :=
  Cslib.RAM.bitLength (p - 1)

/-- Every residue in `ZMod p` has bit length at most `primeBitLength p` (`main.tex:370`). -/
theorem bitLength_zmod_val_le {p : ℕ} [NeZero p] (x : ZMod p) :
    Cslib.RAM.bitLength x.val ≤ primeBitLength p :=
  Cslib.RAM.bitLength_mono (Nat.le_sub_one_of_lt (ZMod.val_lt x))

/-- Agreement of `primeBitLength p` with `⌊log₂(p - 1)⌋₊ + 1` for `p ≥ 2` (`main.tex:370, 385`). -/
theorem primeBitLength_eq_floor_logb {p : ℕ} (hp : 2 ≤ p) :
    primeBitLength p = ⌊Real.logb 2 ((p - 1 : ℕ) : ℝ)⌋₊ + 1 := by
  have hm : 0 < p - 1 := by omega
  have hlog : Nat.log 2 (p - 1) = ⌊Real.logb 2 ((p - 1 : ℕ) : ℝ)⌋₊ := by
    have hle : (2 : ℝ) ^ (Nat.log 2 (p - 1)) ≤ ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
    have hlt : ((p - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (p - 1) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
    have hpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    have h1 : (Nat.log 2 (p - 1) : ℝ) ≤ Real.logb 2 ((p - 1 : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast]
      exact hle
    have h2 : Real.logb 2 ((p - 1 : ℕ) : ℝ) < ((Nat.log 2 (p - 1) + 1 : ℕ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos, Real.rpow_natCast]
      exact hlt
    exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h1)).mpr ⟨h1, by
      simpa only [Nat.cast_add, Nat.cast_one] using h2⟩ |>.symm
  simp only [primeBitLength, Cslib.RAM.bitLength, hlog]

end BitLength

section FieldOpCost

/-- Exact field-operation count `(T_Add, T_Mul, T_Inv)` in `𝔽_p` (`main.tex:379-385`). -/
@[ext]
structure FieldOpCost where
  /-- Number of field additions or subtractions (`T^{+_p}`). -/
  adds : ℕ
  /-- Number of field multiplications (`T^{×_p}`). -/
  muls : ℕ
  /-- Number of field inversions (`T^{-1_p}`). -/
  invs : ℕ
  deriving DecidableEq

/-- Zero field operations. -/
instance : Zero FieldOpCost := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition of field-operation counts. -/
instance : Add FieldOpCost :=
  ⟨fun c₁ c₂ ↦ ⟨c₁.adds + c₂.adds, c₁.muls + c₂.muls, c₁.invs + c₂.invs⟩⟩

/-- Scalar multiplication of a field-operation count by a repetition factor `k : ℕ`. -/
instance : SMul ℕ FieldOpCost :=
  ⟨fun k c ↦ ⟨k * c.adds, k * c.muls, k * c.invs⟩⟩

@[simp]
theorem FieldOpCost.zero_adds : (0 : FieldOpCost).adds = 0 := rfl

@[simp]
theorem FieldOpCost.zero_muls : (0 : FieldOpCost).muls = 0 := rfl

@[simp]
theorem FieldOpCost.zero_invs : (0 : FieldOpCost).invs = 0 := rfl

@[simp]
theorem FieldOpCost.add_adds (c₁ c₂ : FieldOpCost) : (c₁ + c₂).adds = c₁.adds + c₂.adds := rfl

@[simp]
theorem FieldOpCost.add_muls (c₁ c₂ : FieldOpCost) : (c₁ + c₂).muls = c₁.muls + c₂.muls := rfl

@[simp]
theorem FieldOpCost.add_invs (c₁ c₂ : FieldOpCost) : (c₁ + c₂).invs = c₁.invs + c₂.invs := rfl

@[simp]
theorem FieldOpCost.smul_adds (k : ℕ) (c : FieldOpCost) : (k • c).adds = k * c.adds := rfl

@[simp]
theorem FieldOpCost.smul_muls (k : ℕ) (c : FieldOpCost) : (k • c).muls = k * c.muls := rfl

@[simp]
theorem FieldOpCost.smul_invs (k : ℕ) (c : FieldOpCost) : (k • c).invs = k * c.invs := rfl

/-- Total running time weighted by the unit costs `tAdd`, `tMul`, `tInv` of field addition,
multiplication, and inversion (`main.tex:380, 383`). -/
def FieldOpCost.weightedTime (c : FieldOpCost) (tAdd tMul tInv : ℝ) : ℝ :=
  (c.adds : ℝ) * tAdd + (c.muls : ℝ) * tMul + (c.invs : ℝ) * tInv

/-- Additivity of `FieldOpCost.weightedTime`. -/
theorem FieldOpCost.weightedTime_add (c₁ c₂ : FieldOpCost) (tAdd tMul tInv : ℝ) :
    (c₁ + c₂).weightedTime tAdd tMul tInv =
      c₁.weightedTime tAdd tMul tInv + c₂.weightedTime tAdd tMul tInv := by
  simp only [FieldOpCost.weightedTime, FieldOpCost.add_adds, FieldOpCost.add_muls,
    FieldOpCost.add_invs, Nat.cast_add]
  ring

/-- Scaling of `FieldOpCost.weightedTime` by a repetition count `k : ℕ`. -/
theorem FieldOpCost.weightedTime_smul (k : ℕ) (c : FieldOpCost) (tAdd tMul tInv : ℝ) :
    (k • c).weightedTime tAdd tMul tInv = (k : ℝ) * c.weightedTime tAdd tMul tInv := by
  simp only [FieldOpCost.weightedTime, FieldOpCost.smul_adds, FieldOpCost.smul_muls,
    FieldOpCost.smul_invs, Nat.cast_mul]
  ring

end FieldOpCost

section LinearAlgebraPrimitives

variable {R : Type*} [Ring R]

/-- Cost-instrumented vector addition of length `n`: performs `n` additions. -/
def vecAddC {n : ℕ} (u v : Fin n → R) : (Fin n → R) × FieldOpCost :=
  (u + v, ⟨n, 0, 0⟩)

/-- Cost-instrumented vector subtraction of length `n`: performs `n` subtractions. -/
def vecSubC {n : ℕ} (u v : Fin n → R) : (Fin n → R) × FieldOpCost :=
  (u - v, ⟨n, 0, 0⟩)

/-- Cost-instrumented dot product of length `n`, recursively accumulating `n` multiplications and
`n - 1` additions (0 operations for `n = 0`). -/
def dotProdC : {n : ℕ} → (Fin n → R) → (Fin n → R) → R × FieldOpCost
  | 0, _, _ => (0, 0)
  | 1, u, v => (u 0 * v 0, ⟨0, 1, 0⟩)
  | n + 2, u, v =>
    let r := dotProdC (n := n + 1) (fun i ↦ u i.castSucc) (fun i ↦ v i.castSucc)
    (r.1 + u (Fin.last (n + 1)) * v (Fin.last (n + 1)), r.2 + ⟨1, 1, 0⟩)

/-- Algebraic correctness of `dotProdC`: its computed value equals `u ⬝ᵥ v`. -/
theorem dotProdC_val : ∀ {n : ℕ} (u v : Fin n → R), (dotProdC u v).1 = u ⬝ᵥ v
  | 0, u, v => by
    simp only [dotProdC, dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
  | 1, u, v => by
    simp only [dotProdC, dotProduct, Fin.sum_univ_one]
  | n + 2, u, v => by
    simp only [dotProdC, dotProdC_val (n := n + 1), dotProduct, Fin.sum_univ_castSucc]

/-- Exact field-operation count of `dotProdC`: `n - 1` additions and `n` multiplications. -/
theorem dotProdC_cost : ∀ {n : ℕ} (u v : Fin n → R), (dotProdC u v).2 = ⟨n - 1, n, 0⟩
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n + 2, u, v => by
    simp only [dotProdC, dotProdC_cost (n := n + 1)]
    ext
    · simp only [FieldOpCost.add_adds]; omega
    · simp only [FieldOpCost.add_muls]
    · simp only [FieldOpCost.add_invs, add_zero]

/-- Cost-instrumented row-vector times square-matrix product `v ᵥ* A`: executes `n` dot products of
length `n`. -/
def vecMulC {n : ℕ} (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) : (Fin n → R) × FieldOpCost :=
  let cols : Fin n → R × FieldOpCost := fun j ↦ dotProdC v (fun i ↦ A i j)
  (fun j ↦ (cols j).1,
   ⟨∑ j : Fin n, (cols j).2.adds, ∑ j : Fin n, (cols j).2.muls, ∑ j : Fin n, (cols j).2.invs⟩)

/-- Algebraic correctness of `vecMulC`: its computed vector equals `v ᵥ* A`. -/
theorem vecMulC_val {n : ℕ} (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    (vecMulC v A).1 = v ᵥ* A := by
  ext j
  simp only [vecMulC, dotProdC_val, Matrix.vecMul]

/-- Exact field-operation count of `vecMulC`: `n * (n - 1)` additions and `n * n`
multiplications. -/
theorem vecMulC_cost {n : ℕ} (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    (vecMulC v A).2 = ⟨n * (n - 1), n * n, 0⟩ := by
  ext <;> simp only [vecMulC, dotProdC_cost, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_zero]

/-- Cost-instrumented matrix multiplication `A * B`: executes `vecMulC` on each of the `n` rows of
`A`. -/
def matMulC {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R × FieldOpCost :=
  let rows : Fin n → (Fin n → R) × FieldOpCost := fun i ↦ vecMulC (A.row i) B
  (Matrix.of fun i ↦ (rows i).1,
   ⟨∑ i : Fin n, (rows i).2.adds, ∑ i : Fin n, (rows i).2.muls, ∑ i : Fin n, (rows i).2.invs⟩)

/-- Algebraic correctness of `matMulC`: its computed matrix equals `A * B`. -/
theorem matMulC_val {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (matMulC A B).1 = A * B := by
  ext i j
  simp only [matMulC, Matrix.of_apply, vecMulC_val, Matrix.vecMul, dotProduct, Matrix.row_apply,
    Matrix.mul_apply]

/-- Exact field-operation count of `matMulC`: `n * (n * (n - 1))` additions and `n ^ 3`
multiplications. -/
theorem matMulC_cost {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (matMulC A B).2 = ⟨n * (n * (n - 1)), n ^ 3, 0⟩ := by
  ext
  · simp only [matMulC, vecMulC_cost, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · simp only [matMulC, vecMulC_cost, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  · simp only [matMulC, vecMulC_cost, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_zero]

end LinearAlgebraPrimitives

section GaussJordanInversion

variable {n : ℕ} {𝔽 : Type*} [Field 𝔽]

/-- Elementary matrix swapping rows `p` and `q`. -/
private def swapMat (p q : Fin n) : Matrix (Fin n) (Fin n) 𝔽 :=
  Matrix.of fun i j ↦ if Equiv.swap p q i = j then 1 else 0

private theorem swapMat_mul_apply (p q : Fin n) (M : Matrix (Fin n) (Fin n) 𝔽) (i j : Fin n) :
    (swapMat (𝔽 := 𝔽) p q * M) i j = M (Equiv.swap p q i) j := by
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap p q i)]
  · simp only [↓reduceIte, one_mul]
  · intro x _ hx
    simp only [Ne.symm hx, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem swapMat_isUnit (p q : Fin n) : IsUnit (swapMat (𝔽 := 𝔽) p q) := by
  have hsq : swapMat (𝔽 := 𝔽) p q * swapMat (𝔽 := 𝔽) p q = 1 := by
    ext i j
    rw [swapMat_mul_apply]
    simp only [swapMat, Matrix.of_apply, Equiv.swap_apply_self, Matrix.one_apply]
  exact isUnit_iff_exists.mpr ⟨swapMat p q, hsq, hsq⟩

/-- Elementary matrix scaling row `k` by `s`. -/
private def scaleRowMat (k : Fin n) (s : 𝔽) : Matrix (Fin n) (Fin n) 𝔽 :=
  Matrix.of fun i j ↦ if i = j then (if i = k then s else 1) else 0

private theorem scaleRowMat_mul_apply (k : Fin n) (s : 𝔽) (M : Matrix (Fin n) (Fin n) 𝔽)
    (i j : Fin n) :
    (scaleRowMat k s * M) i j = if i = k then s * M i j else M i j := by
  simp only [Matrix.mul_apply, scaleRowMat, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hik : i = k <;> simp only [↓reduceIte, hik, one_mul]
  · intro x _ hxi
    simp only [Ne.symm hxi, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem scaleRowMat_isUnit (k : Fin n) {s : 𝔽} (hs : s ≠ 0) :
    IsUnit (scaleRowMat k s) := by
  refine isUnit_iff_exists.mpr ⟨scaleRowMat k s⁻¹, ?_, ?_⟩
  · ext i j
    rw [scaleRowMat_mul_apply]
    by_cases hik : i = k
    · subst hik
      by_cases hij : i = j
      · subst hij
        simp only [scaleRowMat, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_inv_cancel₀ hs]
      · simp only [scaleRowMat, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, mul_zero]
    · by_cases hij : i = j
      · subst hij
        simp only [scaleRowMat, Matrix.of_apply, Matrix.one_apply, hik, ↓reduceIte]
      · simp only [scaleRowMat, Matrix.of_apply, Matrix.one_apply, hik, hij, ↓reduceIte]
  · ext i j
    rw [scaleRowMat_mul_apply]
    by_cases hik : i = k
    · subst hik
      by_cases hij : i = j
      · subst hij
        simp only [scaleRowMat, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, inv_mul_cancel₀ hs]
      · simp only [scaleRowMat, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte, mul_zero]
    · by_cases hij : i = j
      · subst hij
        simp only [scaleRowMat, Matrix.of_apply, Matrix.one_apply, hik, ↓reduceIte]
      · simp only [scaleRowMat, Matrix.of_apply, Matrix.one_apply, hik, hij, ↓reduceIte]

/-- Elementary matrix subtracting `f i` times row `k` from every row `i ≠ k`. -/
private def clearColMat (k : Fin n) (f : Fin n → 𝔽) : Matrix (Fin n) (Fin n) 𝔽 :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - if i ≠ k ∧ j = k then f i else 0

private theorem clearColMat_mul_apply (k : Fin n) (f : Fin n → 𝔽) (M : Matrix (Fin n) (Fin n) 𝔽)
    (i j : Fin n) :
    (clearColMat k f * M) i j = if i = k then M i j else M i j - f i * M k j := by
  simp only [Matrix.mul_apply, clearColMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin n, (if i = x then (1 : 𝔽) else 0) * M x j = M i j := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
    · intro x _ hxi
      simp only [Ne.symm hxi, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  by_cases hik : i = k
  · have h2 : ∑ x : Fin n, (if i ≠ k ∧ x = k then f i else 0) * M x j = 0 := by
      simp only [hik, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul,
        Finset.sum_const_zero]
    rw [h1, h2, sub_zero]
    simp only [hik, ↓reduceIte]
  · have h2 : ∑ x : Fin n, (if i ≠ k ∧ x = k then f i else 0) * M x j = f i * M k j := by
      rw [Finset.sum_eq_single k]
      · simp only [hik, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      · intro x _ hxk
        simp only [hxk, and_false, ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [hik, ↓reduceIte, h1, h2]

private theorem clearColMat_isUnit (k : Fin n) (f : Fin n → 𝔽) :
    IsUnit (clearColMat k f) := by
  refine isUnit_iff_exists.mpr ⟨clearColMat k (-f), ?_, ?_⟩
  · ext i j
    rw [clearColMat_mul_apply]
    by_cases hik : i = k
    · subst hik
      simp only [clearColMat, Matrix.of_apply, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        sub_zero, Matrix.one_apply]
    · by_cases hjk : j = k
      · subst hjk
        simp only [clearColMat, Matrix.of_apply, Pi.neg_apply, hik, ne_eq, not_false_eq_true,
          not_true_eq_false, and_self, false_and, ↓reduceIte, sub_zero, mul_one, sub_neg_eq_add,
          zero_add, sub_self, Matrix.one_apply]
      · have hkj : k ≠ j := Ne.symm hjk
        simp only [clearColMat, Matrix.of_apply, hik, hjk, hkj, and_false, ↓reduceIte, sub_zero,
          mul_zero, Matrix.one_apply]
  · ext i j
    rw [clearColMat_mul_apply]
    by_cases hik : i = k
    · subst hik
      simp only [clearColMat, Matrix.of_apply, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        sub_zero, Matrix.one_apply]
    · by_cases hjk : j = k
      · subst hjk
        simp only [clearColMat, Matrix.of_apply, Pi.neg_apply, hik, ne_eq, not_false_eq_true,
          not_true_eq_false, and_self, false_and, ↓reduceIte, sub_zero, zero_sub, mul_one,
          sub_neg_eq_add, neg_add_cancel, Matrix.one_apply]
      · have hkj : k ≠ j := Ne.symm hjk
        simp only [clearColMat, Matrix.of_apply, hik, hjk, hkj, and_false, ↓reduceIte, sub_zero,
          mul_zero, Matrix.one_apply]

/-- Invariant after `k` stages of full-width Gauss–Jordan inversion on `[A | I]`:
`L = R * A`, `R` is invertible, and the first `k` columns of `L` match the identity matrix. -/
private def GJInv (A : GL (Fin n) 𝔽) (k : ℕ) (L R : Matrix (Fin n) (Fin n) 𝔽) : Prop :=
  L = R * A.val ∧ IsUnit R ∧ ∀ i j : Fin n, j.val < k → L i j = if i = j then 1 else 0

private theorem exists_pivot_ge {A : GL (Fin n) 𝔽} {k : ℕ} (hk : k < n)
    {L R : Matrix (Fin n) (Fin n) 𝔽} (hinv : GJInv A k L R) :
    ∃ p : Fin n, k ≤ p.val ∧ L p ⟨k, hk⟩ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  let kk : Fin n := ⟨k, hk⟩
  let v : Fin n → 𝔽 := fun j ↦ if j.val < k then L j kk else if j = kk then -1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have hkk := congrFun h0 kk
    simp only [v, kk, lt_self_iff_false, ↓reduceIte, Pi.zero_apply, neg_eq_zero] at hkk
    exact one_ne_zero hkk
  have hLv : L *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum :
        ∑ j : Fin n, L i j * v j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), L i j * L j kk) +
            L i kk * (-1) := by
      have hsplit :
          ∑ j : Fin n, L i j * v j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), L i j * v j) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), L i j * v j :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < k) _).symm
      rw [hsplit]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j.val < k := (Finset.mem_filter.mp hj).2
        simp only [v, hlt, ↓reduceIte]
      · rw [Finset.sum_eq_single kk]
        · simp only [v, kk, lt_self_iff_false, ↓reduceIte]
        · intro j hj hne
          have hge : ¬ j.val < k := (Finset.mem_filter.mp hj).2
          simp only [v, hge, hne, ↓reduceIte, mul_zero]
        · intro hkk'
          have : kk ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [kk]⟩
          exact absurd this hkk'
    rw [hsum]
    by_cases hik : i.val < k
    · have himem : i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
      rw [Finset.sum_eq_single i]
      · rw [hinv.2.2 i i hik]
        simp only [↓reduceIte, one_mul, mul_neg, mul_one, add_neg_cancel]
      · intro j hj hji
        have hjk : j.val < k := (Finset.mem_filter.mp hj).2
        rw [hinv.2.2 i j hjk]
        simp only [Ne.symm hji, ↓reduceIte, zero_mul]
      · intro h
        exact absurd himem h
    · have hzero1 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), L i j * L j kk = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j.val < k := (Finset.mem_filter.mp hj).2
        have hij : i ≠ j := by
          intro h
          subst h
          exact hik hjk
        rw [hinv.2.2 i j hjk]
        simp only [hij, ↓reduceIte, zero_mul]
      rw [hzero1, zero_add, hnone i (Nat.not_lt.mp hik), zero_mul]
  have hunitL : IsUnit L := hinv.1 ▸ hinv.2.1.mul A.isUnit
  obtain ⟨u, hu⟩ := hunitL
  have hv0 : v = 0 := by
    have h1 := congrArg (fun w ↦ u⁻¹.val *ᵥ w) hLv
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← hu, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec] at h1
    exact h1
  exact hv_ne hv0

/-- Cost of one full-width Gauss–Jordan stage on an `n × 2n` augmented matrix `[L | R]`:
1 pivot inversion, `2n` multiplications to scale row `k`, and `(n - 1) * 2n` multiplications plus
`(n - 1) * 2n` subtractions to eliminate the remaining `n - 1` rows. -/
private def gjStageCost (n : ℕ) : FieldOpCost :=
  ⟨(n - 1) * (2 * n), 2 * n + (n - 1) * (2 * n), 1⟩

/-- One verified stage of full-width Gauss–Jordan inversion at column `k`. -/
private def gjStage [DecidableEq 𝔽] (k : Fin n) (L R : Matrix (Fin n) (Fin n) 𝔽) :
    (Matrix (Fin n) (Fin n) 𝔽 × Matrix (Fin n) (Fin n) 𝔽) × FieldOpCost :=
  let cands := Finset.univ.filter fun p : Fin n ↦ k.val ≤ p.val ∧ L p k ≠ 0
  let p : Fin n := if h : cands.Nonempty then cands.min' h else k
  let L₁ := swapMat p k * L
  let R₁ := swapMat p k * R
  let dInv := (L₁ k k)⁻¹
  let L₂ := scaleRowMat k dInv * L₁
  let R₂ := scaleRowMat k dInv * R₁
  let f : Fin n → 𝔽 := fun i ↦ L₂ i k
  let L₃ := clearColMat k f * L₂
  let R₃ := clearColMat k f * R₂
  ((L₃, R₃), gjStageCost n)

private theorem gjStage_preserves [DecidableEq 𝔽] {A : GL (Fin n) 𝔽} {k : ℕ} (hk : k < n)
    {L R : Matrix (Fin n) (Fin n) 𝔽} (hinv : GJInv A k L R) :
    GJInv A (k + 1) (gjStage ⟨k, hk⟩ L R).1.1 (gjStage ⟨k, hk⟩ L R).1.2 := by
  let kk : Fin n := ⟨k, hk⟩
  let cands := Finset.univ.filter fun p : Fin n ↦ k ≤ p.val ∧ L p kk ≠ 0
  have hcands : cands.Nonempty := by
    obtain ⟨p, hkp, hpne⟩ := exists_pivot_ge hk hinv
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkp, hpne⟩⟩
  let p : Fin n := cands.min' hcands
  have hp_mem : p ∈ cands := Finset.min'_mem cands hcands
  have hkp : k ≤ p.val := (Finset.mem_filter.mp hp_mem).2.1
  have hpne : L p kk ≠ 0 := (Finset.mem_filter.mp hp_mem).2.2
  have hp_eq : (if h : cands.Nonempty then cands.min' h else kk) = p := dite_eq_left hcands
  unfold gjStage
  dsimp only
  change GJInv A (k + 1)
    (let p' : Fin n := if h : cands.Nonempty then cands.min' h else kk
     let L₁ := swapMat p' kk * L
     let dInv := (L₁ kk kk)⁻¹
     let L₂ := scaleRowMat kk dInv * L₁
     clearColMat kk (fun i ↦ L₂ i kk) * L₂)
    (let p' : Fin n := if h : cands.Nonempty then cands.min' h else kk
     let L₁ := swapMat p' kk * L
     let R₁ := swapMat p' kk * R
     let dInv := (L₁ kk kk)⁻¹
     let L₂ := scaleRowMat kk dInv * L₁
     let R₂ := scaleRowMat kk dInv * R₁
     clearColMat kk (fun i ↦ L₂ i kk) * R₂)
  simp only [hp_eq]
  let L₁ := swapMat p kk * L
  let R₁ := swapMat p kk * R
  have hdne : L₁ kk kk ≠ 0 := by
    simpa only [L₁, swapMat_mul_apply, Equiv.swap_apply_right] using hpne
  let dInv := (L₁ kk kk)⁻¹
  have hdInv_ne : dInv ≠ 0 := inv_ne_zero hdne
  let L₂ := scaleRowMat kk dInv * L₁
  let R₂ := scaleRowMat kk dInv * R₁
  let f : Fin n → 𝔽 := fun i ↦ L₂ i kk
  let L₃ := clearColMat kk f * L₂
  let R₃ := clearColMat kk f * R₂
  change GJInv A (k + 1) L₃ R₃
  have hL₁_cols : ∀ i j : Fin n, j.val < k → L₁ i j = if i = j then 1 else 0 := by
    intro i j hj
    dsimp only [L₁]
    rw [swapMat_mul_apply, hinv.2.2 _ j hj]
    have hjp : j ≠ p := fun h ↦ by omega
    have hjk : j ≠ kk := fun h ↦ by
      have := congrArg Fin.val h
      simp only [kk] at this
      omega
    have hiff : Equiv.swap p kk i = j ↔ i = j := by
      constructor
      · intro h
        have h' := congrArg (Equiv.swap p kk) h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hjp hjk] at h'
        exact h'
      · intro h
        rw [h, Equiv.swap_apply_of_ne_of_ne hjp hjk]
    simp only [hiff]
  have hL₂_cols : ∀ i j : Fin n, j.val < k → L₂ i j = if i = j then 1 else 0 := by
    intro i j hj
    dsimp only [L₂]
    rw [scaleRowMat_mul_apply, hL₁_cols i j hj]
    by_cases hik : i = kk
    · subst hik
      have hne : kk ≠ j := fun h ↦ by
        have := congrArg Fin.val h
        simp only [kk] at this
        omega
      simp only [hne, ↓reduceIte, mul_zero]
    · simp only [hik, ↓reduceIte]
  have hL₂_kk : L₂ kk kk = 1 := by
    dsimp only [L₂]
    rw [scaleRowMat_mul_apply]
    simp only [↓reduceIte, dInv, inv_mul_cancel₀ hdne]
  refine ⟨?_, ?_, ?_⟩
  · simp only [L₃, R₃, L₂, R₂, L₁, R₁, hinv.1, Matrix.mul_assoc]
  · exact (clearColMat_isUnit kk f).mul
      ((scaleRowMat_isUnit kk hdInv_ne).mul ((swapMat_isUnit p kk).mul hinv.2.1))
  · intro i j hj
    dsimp only [L₃]
    rw [clearColMat_mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · have hne : kk ≠ j := fun h ↦ by
        have := congrArg Fin.val h
        simp only [kk] at this
        omega
      have hkj : L₂ kk j = 0 := by
        rw [hL₂_cols kk j hlt]
        simp only [hne, ↓reduceIte]
      by_cases hik : i = kk
      · subst hik
        simp only [hne, hkj, ↓reduceIte]
      · simp only [hik, hkj, mul_zero, sub_zero, ↓reduceIte, hL₂_cols i j hlt]
    · have hjk : j = kk := Fin.ext heq
      subst hjk
      by_cases hik : i = kk
      · subst hik
        simp only [↓reduceIte, hL₂_kk]
      · simp only [hik, ↓reduceIte, hL₂_kk, mul_one, f, sub_self]

/-- Run the first `k` stages of full-width Gauss–Jordan inversion. -/
private def gjLoop [DecidableEq 𝔽] (A : Matrix (Fin n) (Fin n) 𝔽) :
    ℕ → (Matrix (Fin n) (Fin n) 𝔽 × Matrix (Fin n) (Fin n) 𝔽) × FieldOpCost
  | 0 => ((A, 1), 0)
  | k + 1 =>
    let prev := gjLoop A k
    if h : k < n then
      let step := gjStage ⟨k, h⟩ prev.1.1 prev.1.2
      (step.1, prev.2 + step.2)
    else prev

private theorem gjLoop_inv [DecidableEq 𝔽] (A : GL (Fin n) 𝔽) :
    ∀ k ≤ n, GJInv A k (gjLoop A.val k).1.1 (gjLoop A.val k).1.2
  | 0, _ => ⟨(Matrix.one_mul A.val).symm, isUnit_one, fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    have hklt : k < n := Nat.lt_of_succ_le hk
    have hprev := gjLoop_inv A k (Nat.le_of_succ_le hk)
    simpa only [gjLoop, hklt, ↓reduceDIte] using gjStage_preserves hklt hprev

private theorem gjLoop_cost [DecidableEq 𝔽] (A : Matrix (Fin n) (Fin n) 𝔽) :
    ∀ k ≤ n, (gjLoop A k).2 = k • gjStageCost n
  | 0, _ => by
    ext <;> simp only [gjLoop, FieldOpCost.zero_adds, FieldOpCost.zero_muls, FieldOpCost.zero_invs,
      FieldOpCost.smul_adds, FieldOpCost.smul_muls, FieldOpCost.smul_invs, zero_mul]
  | k + 1, hk => by
    have hklt : k < n := Nat.lt_of_succ_le hk
    have hprev := gjLoop_cost A k (Nat.le_of_succ_le hk)
    simp only [gjLoop, hklt, ↓reduceDIte, hprev, gjStage]
    ext <;>
      simp only [FieldOpCost.add_adds, FieldOpCost.add_muls, FieldOpCost.add_invs,
        FieldOpCost.smul_adds, FieldOpCost.smul_muls, FieldOpCost.smul_invs] <;>
      ring

/-- Cost-instrumented full-width Gauss–Jordan matrix inversion over a field `𝔽`
(`main.tex:383-385, 446-447`). -/
def gaussJordanInvC [DecidableEq 𝔽] (A : GL (Fin n) 𝔽) : Matrix (Fin n) (Fin n) 𝔽 × FieldOpCost :=
  let res := gjLoop A.val n
  (res.1.2, res.2)

/-- Correctness of `gaussJordanInvC`: it computes the exact matrix inverse `A⁻¹.val`. -/
theorem gaussJordanInvC_val [DecidableEq 𝔽] (A : GL (Fin n) 𝔽) :
    (gaussJordanInvC A).1 = A⁻¹.val := by
  have hinv := gjLoop_inv A n le_rfl
  have hL_one : (gjLoop A.val n).1.1 = 1 := by
    ext i j
    rw [hinv.2.2 i j j.2, Matrix.one_apply]
  have hRA : (gjLoop A.val n).1.2 * A.val = 1 := hinv.1.symm.trans hL_one
  have h1 := congrArg (fun M ↦ M * A⁻¹.val) hRA
  rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one,
    Matrix.one_mul] at h1
  exact h1

/-- Exact field-operation count of full-width Gauss–Jordan matrix inversion on an `n × n` matrix:
`2n³ - 2n²` additions/subtractions, `2n³` multiplications, and `n` inversions
(`main.tex:383, 404, 446-447`). -/
theorem gaussJordanInvC_cost [DecidableEq 𝔽] (A : GL (Fin n) 𝔽) :
    (gaussJordanInvC A).2 = ⟨2 * n ^ 3 - 2 * n ^ 2, 2 * n ^ 3, n⟩ := by
  simp only [gaussJordanInvC, gjLoop_cost A.val n le_rfl, gjStageCost]
  cases n with
  | zero =>
    ext <;> simp only [FieldOpCost.smul_adds, FieldOpCost.smul_muls, FieldOpCost.smul_invs] <;>
      norm_num
  | succ m =>
    ext
    · simp only [FieldOpCost.smul_adds]
      have hsub : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
      have hle : 2 * (m + 1) ^ 2 ≤ 2 * (m + 1) ^ 3 := by nlinarith [sq_nonneg (m + 1)]
      rw [hsub]
      zify [hle]
      ring
    · simp only [FieldOpCost.smul_muls]
      have hsub : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      ring
    · simp only [FieldOpCost.smul_invs, mul_one]

end GaussJordanInversion

section SchemeCostAnalysis

variable {n : ℕ} {𝔽 : Type*} [Field 𝔽]

/-- Cost-instrumented first-block encryption: whitening `m₁' = m₁ + I₁` followed by `c₁ = m₁' A₁`
(`main.tex:399, 444`). -/
def encryptFirstBlockC (key : DynamicKey n 𝔽) (m : Fin n → 𝔽) : (Fin n → 𝔽) × FieldOpCost :=
  let w := vecAddC m key.initVec
  let c := vecMulC w.1 key.initKey.val
  (c.1, w.2 + c.2)

/-- Algebraic correctness of `encryptFirstBlockC`. -/
theorem encryptFirstBlockC_val (key : DynamicKey n 𝔽) (m : Fin n → 𝔽) :
    (encryptFirstBlockC key m).1 = encryptBlock key 0 m := by
  simp only [encryptFirstBlockC, vecAddC, vecMulC_val, encryptBlock_eq,
    DynamicKey.whiteningVec_zero, DynamicKey.dynamicKey_zero]

/-- Exact operation count of first-block encryption for `n ≥ 1` (`main.tex:399, 444`):
`n²` additions and `n²` multiplications. -/
theorem encryptFirstBlockC_cost (hn : 1 ≤ n) (key : DynamicKey n 𝔽) (m : Fin n → 𝔽) :
    (encryptFirstBlockC key m).2 = ⟨n ^ 2, n ^ 2, 0⟩ := by
  simp only [encryptFirstBlockC, vecAddC, vecMulC_cost]
  ext
  · simp only [FieldOpCost.add_adds]
    zify [hn]
    ring
  · simp only [FieldOpCost.add_muls, zero_add, sq]
  · simp only [FieldOpCost.add_invs, add_zero]

/-- Cost-instrumented block `t > 1` encryption given `(I_{t-1}, A_{t-1})` (`main.tex:373-381, 445`):
updates `I_t = I_{t-1} T`, whitens `m'_t = m_t + I_t`, updates `A_t = A_{t-1} T`, and computes
`c_t = m'_t A_t`. -/
def encryptNextBlockC (trans : GL (Fin n) 𝔽) (prevI : Fin n → 𝔽) (prevA : GL (Fin n) 𝔽)
    (m : Fin n → 𝔽) : ((Fin n → 𝔽) × Matrix (Fin n) (Fin n) 𝔽 × (Fin n → 𝔽)) × FieldOpCost :=
  let nextI := vecMulC prevI trans.val
  let whitened := vecAddC m nextI.1
  let nextA := matMulC prevA.val trans.val
  let cipher := vecMulC whitened.1 nextA.1
  ((nextI.1, nextA.1, cipher.1), nextI.2 + whitened.2 + nextA.2 + cipher.2)

/-- Algebraic correctness of `encryptNextBlockC`: starting from `(I_t, A_t)`, it outputs
`(I_{t+1}, A_{t+1}, encryptBlock key (t + 1) m)`. -/
theorem encryptNextBlockC_val (key : DynamicKey n 𝔽) (t : ℕ) (m : Fin n → 𝔽) :
    (encryptNextBlockC key.trans (key.whiteningVec t) (key.dynamicKey t) m).1 =
      (key.whiteningVec (t + 1), (key.dynamicKey (t + 1)).val, encryptBlock key (t + 1) m) := by
  simp only [encryptNextBlockC, vecMulC_val, vecAddC, matMulC_val, DynamicKey.whiteningVec_succ,
    DynamicKey.dynamicKey_succ, Units.val_mul, encryptBlock_eq]

/-- Exact operation count of block `t > 1` encryption for `n ≥ 1` (Equation 5.1, `main.tex:380,
445`): `n³ + n² - n` additions and `n³ + 2n²` multiplications. -/
theorem encryptNextBlockC_cost (hn : 1 ≤ n) (trans : GL (Fin n) 𝔽) (prevI : Fin n → 𝔽)
    (prevA : GL (Fin n) 𝔽) (m : Fin n → 𝔽) :
    (encryptNextBlockC trans prevI prevA m).2 = ⟨n ^ 3 + n ^ 2 - n, n ^ 3 + 2 * n ^ 2, 0⟩ := by
  simp only [encryptNextBlockC, vecMulC_cost, vecAddC, matMulC_cost]
  ext
  · simp only [FieldOpCost.add_adds]
    have hle : n ≤ n ^ 3 + n ^ 2 := by nlinarith
    zify [hn, hle]
    ring
  · simp only [FieldOpCost.add_muls]
    ring
  · simp only [FieldOpCost.add_invs, add_zero]

/-- Cost-instrumented first-block decryption: inverts `A₁` via Gauss–Jordan elimination, multiplies
`c₁ A₁⁻¹`, and subtracts `I₁` (`main.tex:404, 446`). -/
def decryptFirstBlockC [DecidableEq 𝔽] (key : DynamicKey n 𝔽) (c : Fin n → 𝔽) :
    (Fin n → 𝔽) × FieldOpCost :=
  let invA := gaussJordanInvC key.initKey
  let unmasked := vecMulC c invA.1
  let plain := vecSubC unmasked.1 key.initVec
  (plain.1, invA.2 + unmasked.2 + plain.2)

/-- Algebraic correctness of `decryptFirstBlockC`. -/
theorem decryptFirstBlockC_val [DecidableEq 𝔽] (key : DynamicKey n 𝔽) (c : Fin n → 𝔽) :
    (decryptFirstBlockC key c).1 = decryptBlock key 0 c := by
  simp only [decryptFirstBlockC, gaussJordanInvC_val, vecMulC_val, vecSubC, decryptBlock_eq,
    DynamicKey.dynamicKey_zero, DynamicKey.whiteningVec_zero]

/-- Exact operation count of first-block decryption for `n ≥ 1` (`main.tex:404, 446`):
`n²(2n - 1)` additions, `n²(2n + 1)` multiplications, and `n` inversions. -/
theorem decryptFirstBlockC_cost [DecidableEq 𝔽] (hn : 1 ≤ n) (key : DynamicKey n 𝔽)
    (c : Fin n → 𝔽) :
    (decryptFirstBlockC key c).2 = ⟨n ^ 2 * (2 * n - 1), n ^ 2 * (2 * n + 1), n⟩ := by
  simp only [decryptFirstBlockC, gaussJordanInvC_cost, vecMulC_cost, vecSubC]
  ext
  · simp only [FieldOpCost.add_adds]
    have h1 : 2 * n ^ 2 ≤ 2 * n ^ 3 := by nlinarith
    have h2 : 1 ≤ 2 * n := by omega
    zify [hn, h1, h2]
    ring
  · simp only [FieldOpCost.add_muls]
    ring
  · simp only [FieldOpCost.add_invs, add_zero]

/-- Cost-instrumented block `t > 1` decryption given `(I_{t-1}, A_{t-1})` (`main.tex:383, 447`):
updates `I_t = I_{t-1} T` and `A_t = A_{t-1} T`, inverts `A_t` via Gauss–Jordan elimination,
computes `c_t A_t⁻¹`, and subtracts `I_t`. -/
def decryptNextBlockC [DecidableEq 𝔽] (trans : GL (Fin n) 𝔽) (prevI : Fin n → 𝔽)
    (prevA : GL (Fin n) 𝔽) (c : Fin n → 𝔽) :
    ((Fin n → 𝔽) × Matrix (Fin n) (Fin n) 𝔽 × (Fin n → 𝔽)) × FieldOpCost :=
  let nextI := vecMulC prevI trans.val
  let nextA := matMulC prevA.val trans.val
  let invA := gaussJordanInvC (prevA * trans)
  let unmasked := vecMulC c invA.1
  let plain := vecSubC unmasked.1 nextI.1
  ((nextI.1, nextA.1, plain.1), nextI.2 + nextA.2 + invA.2 + unmasked.2 + plain.2)

/-- Algebraic correctness of `decryptNextBlockC`. -/
theorem decryptNextBlockC_val [DecidableEq 𝔽] (key : DynamicKey n 𝔽) (t : ℕ) (c : Fin n → 𝔽) :
    (decryptNextBlockC key.trans (key.whiteningVec t) (key.dynamicKey t) c).1 =
      (key.whiteningVec (t + 1), (key.dynamicKey (t + 1)).val, decryptBlock key (t + 1) c) := by
  simp only [decryptNextBlockC, vecMulC_val, matMulC_val, gaussJordanInvC_val, vecSubC,
    DynamicKey.whiteningVec_succ, DynamicKey.dynamicKey_succ, Units.val_mul, decryptBlock_eq]

/-- Exact operation count of block `t > 1` decryption for `n ≥ 1` (Equation 5.2, `main.tex:383,
447`): `3n³ - n² - n` additions, `3n³ + 2n²` multiplications, and `n` inversions. -/
theorem decryptNextBlockC_cost [DecidableEq 𝔽] (hn : 1 ≤ n) (trans : GL (Fin n) 𝔽)
    (prevI : Fin n → 𝔽) (prevA : GL (Fin n) 𝔽) (c : Fin n → 𝔽) :
    (decryptNextBlockC trans prevI prevA c).2 =
      ⟨3 * n ^ 3 - n ^ 2 - n, 3 * n ^ 3 + 2 * n ^ 2, n⟩ := by
  simp only [decryptNextBlockC, vecMulC_cost, matMulC_cost, gaussJordanInvC_cost, vecSubC]
  ext
  · simp only [FieldOpCost.add_adds]
    have h1 : 2 * n ^ 2 ≤ 2 * n ^ 3 := by nlinarith
    have h2 : n ^ 2 ≤ 3 * n ^ 3 := by nlinarith
    have h3 : n ≤ 3 * n ^ 3 - n ^ 2 := by
      have : n + n ^ 2 ≤ 3 * n ^ 3 := by nlinarith
      omega
    zify [hn, h1, h2, h3]
    ring
  · simp only [FieldOpCost.add_muls]
    ring
  · simp only [FieldOpCost.add_invs, zero_add, add_zero]

/-- Number of blocks `⌈wp / n⌉` for a plaintext of length `wp` and block size `n`
(`main.tex:399, 404`). -/
def numBlocks (wp n : ℕ) : ℕ :=
  (wp + n - 1) / n

/-- Agreement of `numBlocks wp n` with the real ceiling `⌈(wp : ℝ) / n⌉₊` for `n ≥ 1`. -/
theorem numBlocks_eq_ceil {wp n : ℕ} (hn : 1 ≤ n) :
    numBlocks wp n = ⌈(wp : ℝ) / (n : ℝ)⌉₊ := by
  by_cases hwp : wp = 0
  · subst hwp
    have h0 : numBlocks 0 n = 0 := Nat.div_eq_of_lt (by omega)
    simp only [h0, Nat.cast_zero, zero_div, Nat.ceil_zero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_pos : 1 ≤ numBlocks wp n := Nat.div_pos (by omega) (by omega)
    symm
    rw [Nat.ceil_eq_iff (by omega : numBlocks wp n ≠ 0)]
    constructor
    · have hmul : (numBlocks wp n - 1) * n < wp := by
        have hdiv : numBlocks wp n * n ≤ wp + n - 1 := Nat.div_mul_le_self (wp + n - 1) n
        have hsub : (numBlocks wp n - 1) * n = numBlocks wp n * n - n :=
          (Nat.sub_mul _ 1 n).trans (by rw [one_mul])
        have hge : n ≤ numBlocks wp n * n := by
          calc
            n = 1 * n := (one_mul n).symm
            _ ≤ numBlocks wp n * n := Nat.mul_le_mul_right n hq_pos
        omega
      have hreal : (((numBlocks wp n - 1 : ℕ) : ℝ)) * (n : ℝ) < (wp : ℝ) := by
        exact_mod_cast hmul
      exact (lt_div_iff₀ hn_pos).mpr hreal
    · have hle : wp ≤ numBlocks wp n * n := by
        have hmod := Nat.div_add_mod (wp + n - 1) n
        have hrem : (wp + n - 1) % n < n := Nat.mod_lt _ (by omega)
        rw [mul_comm] at hmod
        change numBlocks wp n * n + (wp + n - 1) % n = wp + n - 1 at hmod
        omega
      have hreal : (wp : ℝ) ≤ ((numBlocks wp n : ℕ) : ℝ) * (n : ℝ) := by
        exact_mod_cast hle
      exact (div_le_iff₀ hn_pos).mpr hreal

/-- Per-block encryption cost for block `t > 1` (Eq. 5.1). -/
def encryptNextBlockCost (n : ℕ) : FieldOpCost :=
  ⟨n ^ 3 + n ^ 2 - n, n ^ 3 + 2 * n ^ 2, 0⟩

/-- Per-block decryption cost for block `t > 1` (Eq. 5.2). -/
def decryptNextBlockCost (n : ℕ) : FieldOpCost :=
  ⟨3 * n ^ 3 - n ^ 2 - n, 3 * n ^ 3 + 2 * n ^ 2, n⟩

/-- Total encryption cost for a plaintext of length `wp` with block size `n` (Eq. 5.6,
`main.tex:399`): first block plus `(⌈wp / n⌉ - 1)` subsequent blocks. -/
def encryptTotalCost (n wp : ℕ) : FieldOpCost :=
  ⟨n ^ 2, n ^ 2, 0⟩ + (numBlocks wp n - 1) • encryptNextBlockCost n

/-- Total decryption cost for a ciphertext of length `wp` with block size `n` (Eq. 5.7,
`main.tex:404`): first block plus `(⌈wp / n⌉ - 1)` subsequent blocks. -/
def decryptTotalCost (n wp : ℕ) : FieldOpCost :=
  ⟨n ^ 2 * (2 * n - 1), n ^ 2 * (2 * n + 1), n⟩ + (numBlocks wp n - 1) • decryptNextBlockCost n

/-- Equation (5.1) (`main.tex:380`): weighted running time for encrypting block `t > 1`. -/
theorem encryptNextBlock_weightedTime (hn : 1 ≤ n) (tAdd tMul tInv : ℝ) :
    (encryptNextBlockCost n).weightedTime tAdd tMul tInv =
      ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (n : ℝ)) * tAdd +
        ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2) * tMul := by
  have hle : n ≤ n ^ 3 + n ^ 2 := by nlinarith
  simp only [encryptNextBlockCost, FieldOpCost.weightedTime, Nat.cast_sub hle, Nat.cast_add,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]

/-- Equation (5.2) (`main.tex:383`): weighted running time for decrypting block `t > 1`. -/
theorem decryptNextBlock_weightedTime (hn : 1 ≤ n) (tAdd tMul tInv : ℝ) :
    (decryptNextBlockCost n).weightedTime tAdd tMul tInv =
      (3 * (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - (n : ℝ)) * tAdd +
        (3 * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2) * tMul + (n : ℝ) * tInv := by
  have h1 : n ^ 2 ≤ 3 * n ^ 3 := by nlinarith
  have h2 : n ≤ 3 * n ^ 3 - n ^ 2 := by
    have : n + n ^ 2 ≤ 3 * n ^ 3 := by nlinarith
    omega
  simp only [decryptNextBlockCost, FieldOpCost.weightedTime, Nat.cast_sub h2, Nat.cast_sub h1,
    Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- Equation (5.6) (`main.tex:399`): total encryption running time for plaintext length `wp ≥ 1`. -/
theorem encryptTotalCost_weightedTime (hn : 1 ≤ n) (wp : ℕ) (tAdd tMul tInv : ℝ) :
    (encryptTotalCost n wp).weightedTime tAdd tMul tInv =
      (n : ℝ) ^ 2 * tAdd + (n : ℝ) ^ 2 * tMul +
        ((numBlocks wp n - 1 : ℕ) : ℝ) *
          (((n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (n : ℝ)) * tAdd +
            ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2) * tMul) := by
  unfold encryptTotalCost
  rw [FieldOpCost.weightedTime_add, FieldOpCost.weightedTime_smul,
    encryptNextBlock_weightedTime hn]
  simp only [FieldOpCost.weightedTime, Nat.cast_pow, Nat.cast_zero, zero_mul, add_zero]

/-- Equation (5.7) (`main.tex:404`): total decryption running time for ciphertext length
`wp ≥ 1`. -/
theorem decryptTotalCost_weightedTime (hn : 1 ≤ n) (wp : ℕ) (tAdd tMul tInv : ℝ) :
    (decryptTotalCost n wp).weightedTime tAdd tMul tInv =
      (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1) * tAdd + (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * tMul +
        (n : ℝ) * tInv +
        ((numBlocks wp n - 1 : ℕ) : ℝ) *
          ((3 * (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - (n : ℝ)) * tAdd +
            (3 * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2) * tMul + (n : ℝ) * tInv) := by
  unfold decryptTotalCost
  rw [FieldOpCost.weightedTime_add, FieldOpCost.weightedTime_smul,
    decryptNextBlock_weightedTime hn]
  have h2n : 1 ≤ 2 * n := by omega
  simp only [FieldOpCost.weightedTime, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h2n, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]

end SchemeCostAnalysis

section AsymptoticComplexity

/-- Asymptotic consequence of Equations (5.1) and (5.3)–(5.4) (`main.tex:380-395`):
if `T^{+_p}(λ) = O(λ)` and `T^{×_p}(λ) = O(λ²)`, then for fixed block size `n`, single-block
encryption runs in `O(λ²)` bit operations. -/
theorem isBigO_encryptNextBlock_time (n : ℕ) {tAdd tMul tInv : ℕ → ℝ}
    (hAdd : tAdd =O[atTop] fun l : ℕ ↦ (l : ℝ))
    (hMul : tMul =O[atTop] fun l : ℕ ↦ (l : ℝ) ^ 2) :
    (fun l : ℕ ↦ (encryptNextBlockCost n).weightedTime (tAdd l) (tMul l) (tInv l))
      =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 2) := by
  have h1 : (fun l : ℕ ↦ (l : ℝ)) =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    nlinarith
  have hAdd2 : tAdd =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 2) := hAdd.trans h1
  have hterm1 : (fun l : ℕ ↦ ((encryptNextBlockCost n).adds : ℝ) * tAdd l)
      =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 2) :=
    hAdd2.const_mul_left _
  have hterm2 : (fun l : ℕ ↦ ((encryptNextBlockCost n).muls : ℝ) * tMul l)
      =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 2) :=
    hMul.const_mul_left _
  simpa only [FieldOpCost.weightedTime, encryptNextBlockCost, Nat.cast_zero, zero_mul, add_zero]
    using hterm1.add hterm2

/-- Asymptotic consequence of Equations (5.2) and (5.3)–(5.5) (`main.tex:383-395`):
if `T^{+_p}(λ) = O(λ)`, `T^{×_p}(λ) = O(λ²)`, and `T^{-1_p}(λ) = O(λ³)`, then for fixed block
size `n`, single-block decryption runs in `O(λ³)` bit operations. -/
theorem isBigO_decryptNextBlock_time (n : ℕ) {tAdd tMul tInv : ℕ → ℝ}
    (hAdd : tAdd =O[atTop] fun l : ℕ ↦ (l : ℝ))
    (hMul : tMul =O[atTop] fun l : ℕ ↦ (l : ℝ) ^ 2)
    (hInv : tInv =O[atTop] fun l : ℕ ↦ (l : ℝ) ^ 3) :
    (fun l : ℕ ↦ (decryptNextBlockCost n).weightedTime (tAdd l) (tMul l) (tInv l))
      =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 3) := by
  have h13 : (fun l : ℕ ↦ (l : ℝ)) =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 3) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    nlinarith [sq_nonneg ((l : ℝ) - 1)]
  have h23 : (fun l : ℕ ↦ (l : ℝ) ^ 2) =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 3) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    nlinarith [sq_nonneg (l : ℝ)]
  have hterm1 : (fun l : ℕ ↦ ((decryptNextBlockCost n).adds : ℝ) * tAdd l)
      =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 3) :=
    (hAdd.trans h13).const_mul_left _
  have hterm2 : (fun l : ℕ ↦ ((decryptNextBlockCost n).muls : ℝ) * tMul l)
      =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 3) :=
    (hMul.trans h23).const_mul_left _
  have hterm3 : (fun l : ℕ ↦ ((decryptNextBlockCost n).invs : ℝ) * tInv l)
      =O[atTop] (fun l : ℕ ↦ (l : ℝ) ^ 3) :=
    hInv.const_mul_left _
  simpa only [FieldOpCost.weightedTime] using (hterm1.add hterm2).add hterm3

end AsymptoticComplexity

section Table1Comparison

/-- Discrepancy note on Table 1 (`main.tex:436-437`): exact vector-matrix multiplication `x ᵥ* K`
for the original Hill cipher uses `n * (n - 1)` additions, which strictly differs from the printed
`n² - 1` for every block size `n ≥ 2`. -/
theorem classicalHill_adds_ne_table1 {n : ℕ} (hn : 2 ≤ n) :
    n * (n - 1) ≠ n ^ 2 - 1 := by
  have h1 : n * (n - 1) + n = n ^ 2 := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
    exact Nat.sub_add_cancel (by nlinarith)
  have h2 : 1 ≤ n ^ 2 := by nlinarith
  omega

/-- Table 1 operation-count comparison (`main.tex:407, 431-450`): for every block size `n ≥ 2`,
the proposed scheme's subsequent-block encryption (`n³ + 2n²` muls, `n³ + n² - n` adds) and both
first-block and subsequent-block decryption strictly exceed Original Hill, Affine Hill, Lin et al.,
and Toorani–Falahati in every nonzero operation category. -/
theorem table1_proposed_dominates {n : ℕ} (hn : 2 ≤ n) :
    (n ^ 2 + n + 3 < n ^ 3 + 2 * n ^ 2 ∧
     n ^ 2 + 2 * n < n ^ 3 + 2 * n ^ 2) ∧
    (n ^ 2 + 4 < n ^ 3 + n ^ 2 - n ∧
     n ^ 2 + n + 1 < n ^ 3 + n ^ 2 - n) ∧
    (n ^ 2 + n + 3 < n ^ 2 * (2 * n + 1) ∧
     n ^ 2 + 2 * n < n ^ 2 * (2 * n + 1) ∧
     n ^ 2 + 4 < n ^ 2 * (2 * n - 1) ∧
     n ^ 2 + n + 1 < n ^ 2 * (2 * n - 1) ∧
     1 < n) ∧
    (n ^ 3 + 2 * n ^ 2 < 3 * n ^ 3 + 2 * n ^ 2 ∧
     n ^ 3 + n ^ 2 - n < 3 * n ^ 3 - n ^ 2 - n) := by
  have h1 : n ≤ n ^ 3 + n ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 * n := by omega
  have h3 : n ^ 2 ≤ 3 * n ^ 3 := by nlinarith
  have h4 : n ≤ 3 * n ^ 3 - n ^ 2 := by
    have : n + n ^ 2 ≤ 3 * n ^ 3 := by nlinarith
    omega
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩, ⟨by nlinarith, by nlinarith, ?_, ?_, by omega⟩,
    ⟨by nlinarith, ?_⟩⟩
  · zify [h1]; nlinarith
  · zify [h1]; nlinarith
  · zify [h2]; nlinarith
  · zify [h2]; nlinarith
  · zify [h1, h3, h4]; nlinarith

/-- Nuance on Table 1 (`main.tex:407, 444`): for the *first* block, encryption in the proposed
scheme uses `n²` multiplications and `n²` additions, matching Affine Hill and strictly using fewer
operations than Lin et al. (`n² + n + 3` muls, `n² + 4` adds) and Toorani–Falahati (`n² + 2n`
muls, `n² + n + 1` adds) for all `n ≥ 1`. -/
theorem table1_firstBlock_enc_lt_lin_and_toorani {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (hn : 1 ≤ n) (key : DynamicKey n 𝔽) (m : Fin n → 𝔽) :
    (encryptFirstBlockC key m).2.muls < n ^ 2 + n + 3 ∧
    (encryptFirstBlockC key m).2.adds < n ^ 2 + 4 ∧
    (encryptFirstBlockC key m).2.muls < n ^ 2 + 2 * n ∧
    (encryptFirstBlockC key m).2.adds < n ^ 2 + n + 1 := by
  rw [encryptFirstBlockC_cost hn]
  simp only
  omega

end Table1Comparison

end Papers.arxiv_1909_06781
