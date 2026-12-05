module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrihari Sridharan, Sharvari Neetin
   Tikekar, "A Laplacian on the Full Shift Space", arXiv:1907.09139v5 (updated 2021-05-25),
   https://arxiv.org/abs/1907.09139. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09139.ShiftSpace
public import PaperLib.Analysis.PotentialTheory.ResistanceForm.HarmonicStructure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Difference Operators on Nested Finite Subsets

This module formalizes Section 3 of Sridharan and Tikekar, *A Laplacian on the Full Shift Space*
(`arXiv:1907.09139v5`, updated 2021-05-25):

1. **Difference operators `diffOp` (`H_m`)**: the inductive linear operator `H_m` on `VSet N m → ℝ`
   defined explicitly in terms of deleted neighbourhoods `delNbhd N i p` (`birthLevel N p ≤ i ≤ m`)
   together with its recursive decomposition `H_{m+1} u p = H_m u p + ...` and its restriction to
   `VNew N m` (`-(N - 1) u(p) + ∑ q ∈ delNbhd N m p, u(q)`).
2. **Matrix representation and block decomposition**: `HMat N m`, its restriction `HMatOnVSet N m`
   satisfying `Analysis.IsDiscreteLaplacian`, its blocks `TMat`, `JMat`, `XMat`, the inverse
   `GMat` of `-XMat`, and the Schur complement relation `T_m = H_{m-1} + J_m^T X_m^{-1} J_m`.
3. **Spectral and algebraic properties (Lemma 3.2)**: symmetry of `HMat N m`, zero row sums,
   off-diagonal entries in `{0, 1}`, negative semi-definiteness (`∑ p ∈ VSet N m, u p * diffOp N m
   u p ≤ 0`), characterization of the kernel (`diffOp N m u p = 0` on `VSet N m` iff `u` is
   constant on `VSet N m`), and rank `N ^ (m + 1) - 1` (for `1 ≤ N`).

## Main declarations

- `Papers.arxiv_1907_09139.diffOp`, `diffOp_def`, `diffOp_succ_of_mem`, `diffOp_of_mem_VNew_succ`.
- `Papers.arxiv_1907_09139.HMat`, `HMatOnVSet`, `isDiscreteLaplacian_HMatOnVSet`, `TMat`, `JMat`,
  `XMat`, `GMat`, `diffOpLinear`.
- `Papers.arxiv_1907_09139.HMat_symm`, `sum_HMat_row`, `HMat_ne_eq_one_iff`.
- `Papers.arxiv_1907_09139.diffOp_eq_zero_iff_const`, `XMat_mul_neg_GMat`,
  `schur_complement_TMat`, `finrank_range_diffOp`.

## Source correspondence

- Compiled source: `main.tex` (`arXiv:1907.09139v5`, Section 3: Remark 3.1, Lemma 3.2).
-/

@[expose] public section

open Finset PaperLib

namespace Papers.arxiv_1907_09139

/-! ### Difference Operator `H_m` and Matrix Entries -/

section DifferenceOperator

/-- The difference operator `H_m` on `ShiftSpace N → ℝ`, evaluated at `p : ShiftSpace N`.
For `p ∈ VSet N m` with birth level `n = birthLevel N p`,
`H_m u(p) = -(m - n + 1) * (N - 1) * u(p) + ∑ i ∈ Icc n m, ∑ q ∈ delNbhd N i p, u(q)`
(and `0` outside `VSet N m`). -/
noncomputable def diffOp (N m : ℕ) (u : ShiftSpace N → ℝ) (p : ShiftSpace N) : ℝ := by
  classical
  exact if p ∈ VSet N m then
    -((m - birthLevel N p + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * u p +
      ∑ i ∈ Finset.Icc (birthLevel N p) m, ∑ q ∈ delNbhd N i p, u q
  else 0

/-- Definitional expansion of `diffOp`. -/
theorem diffOp_def (N m : ℕ) (u : ShiftSpace N → ℝ) (p : ShiftSpace N) :
    diffOp N m u p = by
      classical
      exact if p ∈ VSet N m then
        -((m - birthLevel N p + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * u p +
          ∑ i ∈ Finset.Icc (birthLevel N p) m, ∑ q ∈ delNbhd N i p, u q
      else 0 :=
  rfl

/-- Alternative symmetric-difference form: for `p ∈ VSet N m`,
`diffOp N m u p = ∑ i ∈ Icc (birthLevel N p) m, ∑ q ∈ delNbhd N i p, (u q - u p)`. -/
theorem diffOp_eq_sum_sub {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) :
    diffOp N m u p =
      ∑ i ∈ Finset.Icc (birthLevel N p) m, ∑ q ∈ delNbhd N i p, (u q - u p) := by
  classical
  have hn : birthLevel N p ≤ m := birthLevel_le hp
  have hcard : ∀ i ∈ Finset.Icc (birthLevel N p) m,
      (delNbhd N i p).card = N - 1 := by
    intro i hi
    have hbi : birthLevel N p ≤ i := (Finset.mem_Icc.mp hi).1
    have hp_star : p ∈ VStar N := mem_VStar_iff.mpr ⟨m, hp⟩
    exact card_delNbhd (VSet_mono hbi (mem_VSet_birthLevel hp_star))
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [diffOp_def, ite_eq_left hp]
  have hsum_card : (∑ i ∈ Finset.Icc (birthLevel N p) m, ((delNbhd N i p).card : ℝ) * u p) =
      ((m - birthLevel N p + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * u p := by
    calc
      ∑ i ∈ Finset.Icc (birthLevel N p) m, ((delNbhd N i p).card : ℝ) * u p
        = ∑ _i ∈ Finset.Icc (birthLevel N p) m, ((N - 1 : ℕ) : ℝ) * u p := by
          refine Finset.sum_congr rfl fun i hi ↦ by rw [hcard i hi]
      _ = ((Finset.Icc (birthLevel N p) m).card : ℝ) * (((N - 1 : ℕ) : ℝ) * u p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((m - birthLevel N p + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * u p := by
          rw [Nat.card_Icc, show m + 1 - birthLevel N p = m - birthLevel N p + 1 by omega]
          ring
  rw [hsum_card]
  ring

/-- Base case `m = 0`: for `p ∈ VSet N 0`, `diffOp N 0 u p = ∑ q ∈ VSet N 0, (u q - u p)`. -/
theorem diffOp_zero {N : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N} (hp : p ∈ VSet N 0) :
    diffOp N 0 u p = ∑ q ∈ VSet N 0, (u q - u p) := by
  classical
  have hb0 : birthLevel N p = 0 := Nat.eq_zero_of_le_zero (birthLevel_le hp)
  rw [diffOp_eq_sum_sub u hp, hb0, Finset.Icc_self, Finset.sum_singleton]
  have hdel : delNbhd N 0 p = (VSet N 0).erase p := by
    ext q
    simp [Finset.mem_erase, mem_delNbhd_iff, and_comm]
  rw [hdel, ← Finset.add_sum_erase (VSet N 0) (fun q ↦ u q - u p) hp, sub_self, zero_add]

/-- Inductive step for `p ∈ VSet N m`:
`diffOp N (m + 1) u p = diffOp N m u p + (-(N - 1) * u p + ∑ q ∈ delNbhd N (m + 1) p, u q)`. -/
theorem diffOp_succ_of_mem {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) :
    diffOp N (m + 1) u p =
      diffOp N m u p + (-((N - 1 : ℕ) : ℝ) * u p + ∑ q ∈ delNbhd N (m + 1) p, u q) := by
  have hp1 : p ∈ VSet N (m + 1) := VSet_subset_succ N m hp
  have hn : birthLevel N p ≤ m := birthLevel_le hp
  rw [diffOp_eq_sum_sub u hp1, diffOp_eq_sum_sub u hp]
  have hsplit : Finset.Icc (birthLevel N p) (m + 1) =
      insert (m + 1) (Finset.Icc (birthLevel N p) m) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc (birthLevel N p) m := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnot, add_comm]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_delNbhd hp1]
  ring

/-- On new vertices `p ∈ VNew N (m + 1) = VSet N (m + 1) \ VSet N m`,
`diffOp N (m + 1) u p = -(N - 1) * u p + ∑ q ∈ delNbhd N (m + 1) p, u q`. -/
theorem diffOp_of_mem_VNew_succ {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VNew N (m + 1)) :
    diffOp N (m + 1) u p =
      -((N - 1 : ℕ) : ℝ) * u p + ∑ q ∈ delNbhd N (m + 1) p, u q := by
  classical
  have hb : birthLevel N p = m + 1 := birthLevel_eq_iff hp
  rw [diffOp_def, ite_eq_left (VNew_subset_VSet N (m + 1) hp), hb, Nat.sub_self, zero_add,
    Finset.Icc_self, Finset.sum_singleton]
  norm_num

/-- The symmetric difference-operator matrix `H_m` indexed by `ShiftSpace N × ShiftSpace N`
(supported on `VSet N m × VSet N m`). -/
noncomputable def HMat (N m : ℕ) (p q : ShiftSpace N) : ℝ := by
  classical
  exact if p ∈ VSet N m then
    if q ∈ VSet N m then
      if p = q then -((m - birthLevel N p + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)
      else if ∃ i ∈ Finset.Icc (birthLevel N p) m, q ∈ delNbhd N i p then 1
      else 0
    else 0
  else 0

/-- Definitional expansion of `HMat`. -/
theorem HMat_def (N m : ℕ) (p q : ShiftSpace N) :
    HMat N m p q = by
      classical
      exact if p ∈ VSet N m then
        if q ∈ VSet N m then
          if p = q then -((m - birthLevel N p + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)
          else if ∃ i ∈ Finset.Icc (birthLevel N p) m, q ∈ delNbhd N i p then 1
          else 0
        else 0
      else 0 :=
  rfl

/-- Diagonal entry of `HMat N m` at `p ∈ VSet N m`. -/
theorem HMat_diag {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VSet N m) :
    HMat N m p p = -((m - birthLevel N p + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) := by
  classical
  rw [HMat, ite_eq_left hp, ite_eq_left hp, ite_eq_left rfl]

/-- Off-diagonal entry characterization: for `p, q ∈ VSet N m` with `p ≠ q`,
`HMat N m p q = 1` iff `∃ i ∈ Icc (birthLevel N p) m, q ∈ delNbhd N i p`. -/
theorem HMat_ne_eq_one_iff {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ VSet N m) (hne : p ≠ q) :
    HMat N m p q = 1 ↔ ∃ i ∈ Finset.Icc (birthLevel N p) m, q ∈ delNbhd N i p := by
  classical
  rw [HMat, ite_eq_left hp, ite_eq_left hq, ite_eq_right hne]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by norm_num at h0, fun hex ↦ (h hex).elim⟩

/-- Auxiliary characterization of `∃ i ∈ Icc (birthLevel N p) m, q ∈ delNbhd N i p` symmetric in
`p` and `q` when `p, q ∈ VSet N m`. -/
theorem exists_mem_delNbhd_symm {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ VSet N m) :
    (∃ i ∈ Finset.Icc (birthLevel N p) m, q ∈ delNbhd N i p) ↔
      (∃ i ∈ Finset.Icc (birthLevel N q) m, p ∈ delNbhd N i q) := by
  have symm_dir : ∀ {a b : ShiftSpace N}, a ∈ VSet N m → b ∈ VSet N m →
      (∃ i ∈ Finset.Icc (birthLevel N a) m, b ∈ delNbhd N i a) →
      (∃ i ∈ Finset.Icc (birthLevel N b) m, a ∈ delNbhd N i b) := by
    intro a b ha hb ⟨i, hi, hba⟩
    have hi_le : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hbi : birthLevel N a ≤ i := (Finset.mem_Icc.mp hi).1
    have ha_i : a ∈ VSet N i := VSet_mono hbi (mem_VSet_birthLevel (mem_VStar_iff.mpr ⟨m, ha⟩))
    have hb_i : b ∈ VSet N i := (mem_delNbhd_iff.mp hba).1
    refine ⟨i, Finset.mem_Icc.mpr ⟨birthLevel_le hb_i, hi_le⟩, ?_⟩
    exact (mem_delNbhd_comm ha_i hb_i).mp hba
  exact ⟨symm_dir hp hq, symm_dir hq hp⟩

/-- `HMat N m` is symmetric: `HMat N m p q = HMat N m q p`. -/
theorem HMat_symm (N m : ℕ) (p q : ShiftSpace N) : HMat N m p q = HMat N m q p := by
  classical
  by_cases hp : p ∈ VSet N m
  · by_cases hq : q ∈ VSet N m
    · rcases eq_or_ne p q with rfl | hne
      · rfl
      · simp only [HMat, ite_eq_left hp, ite_eq_left hq, ite_eq_right hne, ite_eq_right hne.symm]
        simp_rw [exists_mem_delNbhd_symm hp hq]
    · simp [HMat, hp, hq]
  · simp [HMat, hp]

/-- Matrix entries of `HMat N m` on off-diagonals inside `VSet N m`. -/
theorem HMat_offDiag {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ VSet N m) (hne : p ≠ q) :
    HMat N m p q = by
      classical
      exact if ∃ i ∈ Finset.Icc (birthLevel N p) m, q ∈ delNbhd N i p then 1 else 0 := by
  classical
  rw [HMat, ite_eq_left hp, ite_eq_left hq, ite_eq_right hne]

/-- Non-diagonal entries of `HMat N m` are either `0` or `1` (hence nonnegative). -/
theorem HMat_offDiag_zero_or_one {N m : ℕ} {p q : ShiftSpace N} (hne : p ≠ q) :
    HMat N m p q = 0 ∨ HMat N m p q = 1 := by
  classical
  by_cases hp : p ∈ VSet N m
  · by_cases hq : q ∈ VSet N m
    · rw [HMat_offDiag hp hq hne]
      split_ifs <;> simp
    · simp [HMat, hp, hq]
  · simp [HMat, hp]

/-- Non-diagonal entries of `HMat N m` are nonnegative. -/
theorem HMat_offDiag_nonneg {N m : ℕ} {p q : ShiftSpace N} (hne : p ≠ q) :
    0 ≤ HMat N m p q := by
  rcases HMat_offDiag_zero_or_one (N := N) (m := m) hne with h | h <;> simp [h]

/-- Action of `diffOp N m` is given by matrix multiplication with `HMat N m`:
for `p ∈ VSet N m`, `diffOp N m u p = ∑ q ∈ VSet N m, HMat N m p q * u q`. -/
theorem diffOp_eq_sum_HMat {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) :
    diffOp N m u p = ∑ q ∈ VSet N m, HMat N m p q * u q := by
  classical
  have hn : birthLevel N p ≤ m := birthLevel_le hp
  have hdiag : HMat N m p p = -((m - birthLevel N p + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) :=
    HMat_diag hp
  rw [← Finset.add_sum_erase (VSet N m) (fun q ↦ HMat N m p q * u q) hp, hdiag]
  rw [diffOp_def, ite_eq_left hp]
  congr 1
  have hdisj : ∀ i ∈ Finset.Icc (birthLevel N p) m, ∀ j ∈ Finset.Icc (birthLevel N p) m,
      i ≠ j → Disjoint (delNbhd N i p) (delNbhd N j p) := by
    intro i hi j hj hij
    have hp_star : p ∈ VStar N := mem_VStar_iff.mpr ⟨m, hp⟩
    exact disjoint_delNbhd_of_ne hij
      (VSet_mono (Finset.mem_Icc.mp hi).1 (mem_VSet_birthLevel hp_star))
      (VSet_mono (Finset.mem_Icc.mp hj).1 (mem_VSet_birthLevel hp_star))
  have hunion : (Finset.Icc (birthLevel N p) m).biUnion (fun i ↦ delNbhd N i p) ⊆
      (VSet N m).erase p := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨i, hi, hqi⟩
    rw [Finset.mem_erase]
    exact ⟨(mem_delNbhd_iff.mp hqi).2.1, mem_VSet_of_mem_delNbhd (Finset.mem_Icc.mp hi).2 hqi⟩
  rw [← Finset.sum_biUnion hdisj]
  have hfilter : ∀ q ∈ (VSet N m).erase p,
      HMat N m p q * u q =
        if q ∈ (Finset.Icc (birthLevel N p) m).biUnion (fun i ↦ delNbhd N i p) then u q else 0 := by
    intro q hq
    have hq' := Finset.mem_erase.mp hq
    rw [HMat_offDiag hp hq'.2 hq'.1.symm]
    simp only [Finset.mem_biUnion]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hfilter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext q
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨hunion h, h⟩, fun h ↦ h.2⟩

/-- Every row of `HMat N m` over `VSet N m` sums to zero. -/
theorem sum_HMat_row {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VSet N m) :
    ∑ q ∈ VSet N m, HMat N m p q = 0 := by
  have h := (diffOp_eq_sum_HMat (fun _ ↦ 1) hp).symm
  simp only [mul_one] at h
  rw [h, diffOp_eq_sum_sub (fun _ ↦ 1) hp]
  simp

/-- Every column of `HMat N m` over `VSet N m` sums to zero. -/
theorem sum_HMat_col {N m : ℕ} {q : ShiftSpace N} (hq : q ∈ VSet N m) :
    ∑ p ∈ VSet N m, HMat N m p q = 0 := by
  simp_rw [HMat_symm N m _ q]
  exact sum_HMat_row hq

/-- Matrix-product form of `diffOp N m`: `-(∑ p ∈ VSet N m, u p * diffOp N m v p) =
  (1/2) * ∑ p ∈ VSet N m, ∑ q ∈ VSet N m, HMat N m p q * (u p - u q) * (v p - v q)`. -/
theorem neg_sum_mul_diffOp_eq {N m : ℕ} (u v : ShiftSpace N → ℝ) :
    -(∑ p ∈ VSet N m, u p * diffOp N m v p) =
      (1 / 2 : ℝ) * ∑ p ∈ VSet N m, ∑ q ∈ VSet N m,
        HMat N m p q * (u p - u q) * (v p - v q) := by
  have expand : ∀ p q : ShiftSpace N,
      HMat N m p q * (u p - u q) * (v p - v q) =
        u p * v p * HMat N m p q + u q * v q * HMat N m p q -
          u p * (HMat N m p q * v q) - u q * (HMat N m p q * v p) := by
    intro p q
    ring
  simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : (∑ p ∈ VSet N m, ∑ q ∈ VSet N m, u p * v p * HMat N m p q) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [← Finset.mul_sum, sum_HMat_row hp, mul_zero]
  have s2 : (∑ p ∈ VSet N m, ∑ q ∈ VSet N m, u q * v q * HMat N m p q) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [← Finset.mul_sum, sum_HMat_col hq, mul_zero]
  have s3 : (∑ p ∈ VSet N m, ∑ q ∈ VSet N m, u p * (HMat N m p q * v q)) =
      ∑ p ∈ VSet N m, u p * diffOp N m v p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mul_sum, ← diffOp_eq_sum_HMat v hp]
  have s4 : (∑ p ∈ VSet N m, ∑ q ∈ VSet N m, u q * (HMat N m p q * v p)) =
      ∑ q ∈ VSet N m, u q * diffOp N m v q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [HMat_symm N m _ q]
    exact (diffOp_eq_sum_HMat v hq).symm
  rw [s1, s2, s3, s4]
  ring

/-- `H_m` is non-positive definite: `∑ p ∈ VSet N m, u p * diffOp N m u p ≤ 0`. -/
theorem sum_mul_diffOp_nonpos (N m : ℕ) (u : ShiftSpace N → ℝ) :
    ∑ p ∈ VSet N m, u p * diffOp N m u p ≤ 0 := by
  have h := neg_sum_mul_diffOp_eq (N := N) (m := m) u u
  have hnonneg : 0 ≤ ∑ p ∈ VSet N m, ∑ q ∈ VSet N m,
      HMat N m p q * (u p - u q) * (u p - u q) := by
    refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
    rcases eq_or_ne p q with rfl | hne
    · simp
    · have hsq : 0 ≤ (u p - u q) * (u p - u q) := mul_self_nonneg _
      rw [mul_assoc]
      exact mul_nonneg (HMat_offDiag_nonneg hne) hsq
  linarith

/-- Characterization of the kernel of `H_m`: `diffOp N m u p = 0` for all `p ∈ VSet N m` if and
only if `u` is constant on `VSet N m`. -/
theorem diffOp_eq_zero_iff_const (N m : ℕ) (u : ShiftSpace N → ℝ) :
    (∀ p ∈ VSet N m, diffOp N m u p = 0) ↔
      ∃ c : ℝ, ∀ p ∈ VSet N m, u p = c := by
  constructor
  · intro h
    rcases (VSet N m).eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
    · exact ⟨0, fun p hp ↦ absurd (hemp ▸ hp) (Finset.notMem_empty p)⟩
    · have hsum0 : ∑ p ∈ VSet N m, u p * diffOp N m u p = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by rw [h p hp, mul_zero]
      have hquad : ∑ p ∈ VSet N m, ∑ q ∈ VSet N m,
          HMat N m p q * (u p - u q) * (u p - u q) = 0 := by
        have h1 := neg_sum_mul_diffOp_eq (N := N) (m := m) u u
        rw [hsum0, neg_zero] at h1
        linarith
      have hterm0 : ∀ p ∈ VSet N m, ∀ q ∈ VSet N m,
          HMat N m p q * (u p - u q) * (u p - u q) = 0 := by
        intro p hp q hq
        have hrow : ∑ q' ∈ VSet N m, HMat N m p q' * (u p - u q') * (u p - u q') = 0 := by
          refine (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦ ?_).mp hquad p hp
          refine Finset.sum_nonneg fun q' _ ↦ ?_
          rcases eq_or_ne p' q' with rfl | hne
          · simp
          · rw [mul_assoc]
            exact mul_nonneg (HMat_offDiag_nonneg hne) (mul_self_nonneg _)
        refine (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ ?_).mp hrow q hq
        rcases eq_or_ne p q' with rfl | hne
        · simp
        · rw [mul_assoc]
          exact mul_nonneg (HMat_offDiag_nonneg hne) (mul_self_nonneg _)
      have hconst_del : ∀ i ≤ m, ∀ p ∈ VSet N i, ∀ q ∈ delNbhd N i p, u q = u p := by
        intro i hi p hp q hq
        have hp_m : p ∈ VSet N m := VSet_mono hi hp
        have hq_m : q ∈ VSet N m := mem_VSet_of_mem_delNbhd hi hq
        have hne : p ≠ q := (mem_delNbhd_iff.mp hq).2.1.symm
        have hbi : birthLevel N p ≤ i := birthLevel_le hp
        have hH1 : HMat N m p q = 1 :=
          (HMat_ne_eq_one_iff hp_m hq_m hne).mpr ⟨i, Finset.mem_Icc.mpr ⟨hbi, hi⟩, hq⟩
        have ht := hterm0 p hp_m q hq_m
        rw [hH1, one_mul] at ht
        rcases mul_eq_zero.mp ht with hz | hz <;> linarith
      have hr0_V0 : fixedPt (r₀ 0) ∈ VSet N 0 := mem_VSet_zero.mpr ⟨r₀ 0, rfl⟩
      refine ⟨u (fixedPt (r₀ 0)), fun p hp ↦ ?_⟩
      exact eq_const_on_VSet_of_eq_delNbhd hconst_del p hp _ hr0_V0
  · rintro ⟨c, hc⟩ p hp
    rw [diffOp_eq_sum_sub u hp]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    have hqm : q ∈ VSet N m := mem_VSet_of_mem_delNbhd (Finset.mem_Icc.mp hi).2 hq
    rw [hc q hqm, hc p hp, sub_self]

/-! ### Block Decomposition, `X_m^{-1} = -G_m`, and Schur Complement -/

/-- The top-left block `T_m` on `V_{m-1} × V_{m-1}` (`1 ≤ m`): restriction of `HMat N m`
to `VSet N (m - 1)`. -/
noncomputable def TMat (N m : ℕ) (p q : ShiftSpace N) : ℝ := by
  classical exact if p ∈ VSet N (m - 1) ∧ q ∈ VSet N (m - 1) then HMat N m p q else 0

/-- Definitional expansion of `TMat`. -/
theorem TMat_def (N m : ℕ) (p q : ShiftSpace N) :
    TMat N m p q =
      by classical exact if p ∈ VSet N (m - 1) ∧ q ∈ VSet N (m - 1) then HMat N m p q else 0 :=
  rfl

/-- The bottom-left block `J_m` on `(V_m \ V_{m-1}) × V_{m-1}` (`1 ≤ m`):
entry at `(p, q)` is `1` if `q ∈ delNbhd N m p` (equivalently `q = mParent m p`), else `0`. -/
noncomputable def JMat (N m : ℕ) (p q : ShiftSpace N) : ℝ := by
  classical exact if p ∈ VNew N m ∧ q ∈ VSet N (m - 1) then HMat N m p q else 0

/-- Definitional expansion of `JMat`. -/
theorem JMat_def (N m : ℕ) (p q : ShiftSpace N) :
    JMat N m p q =
      by classical exact if p ∈ VNew N m ∧ q ∈ VSet N (m - 1) then HMat N m p q else 0 :=
  rfl

/-- The bottom-right block `X_m` on `(V_m \ V_{m-1}) × (V_m \ V_{m-1})` (`1 ≤ m`):
diagonal `-(N - 1)`, `1` on `newDelNbhd N m p`, `0` elsewhere. -/
noncomputable def XMat (N m : ℕ) (p q : ShiftSpace N) : ℝ := by
  classical exact if p ∈ VNew N m ∧ q ∈ VNew N m then HMat N m p q else 0

/-- Definitional expansion of `XMat`. -/
theorem XMat_def (N m : ℕ) (p q : ShiftSpace N) :
    XMat N m p q =
      by classical exact if p ∈ VNew N m ∧ q ∈ VNew N m then HMat N m p q else 0 :=
  rfl

/-- Symmetry of `XMat N m`. -/
theorem XMat_symm (N m : ℕ) (p q : ShiftSpace N) :
    XMat N m p q = XMat N m q p := by
  classical
  by_cases hp : p ∈ VNew N m
  · by_cases hq : q ∈ VNew N m
    · simp only [XMat_def, hp, hq, and_self, ↓reduceIte, HMat_symm N m p q]
    · simp [XMat_def, hq]
  · simp [XMat_def, hp]

/-- The matrix `G_m` on `(V_m \ V_{m-1}) × (V_m \ V_{m-1})` (`1 ≤ m`) with
diagonal `2 / N`, `1 / N` on `newDelNbhd N m p`, and `0` elsewhere. -/
noncomputable def GMat (N m : ℕ) (p q : ShiftSpace N) : ℝ := by
  classical
  exact if p ∈ VNew N m ∧ q ∈ VNew N m then
    if p = q then (2 : ℝ) / N
    else if q ∈ newDelNbhd N m p then (1 : ℝ) / N
    else 0
  else 0

/-- Definitional expansion of `GMat`. -/
theorem GMat_def (N m : ℕ) (p q : ShiftSpace N) :
    GMat N m p q =
      by
        classical
        exact if p ∈ VNew N m ∧ q ∈ VNew N m then
          if p = q then (2 : ℝ) / N
          else if q ∈ newDelNbhd N m p then (1 : ℝ) / N
          else 0
        else 0 :=
  rfl

/-- Explicit entries of `XMat N (m + 1)` on `VNew N (m + 1)`. -/
theorem XMat_apply {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VNew N (m + 1)) (hq : q ∈ VNew N (m + 1)) :
    XMat N (m + 1) p q =
      by classical
      exact if p = q then -((N - 1 : ℕ) : ℝ)
        else if q ∈ newDelNbhd N (m + 1) p then 1
        else 0 := by
  classical
  have hpV : p ∈ VSet N (m + 1) := VNew_subset_VSet N (m + 1) hp
  have hqV : q ∈ VSet N (m + 1) := VNew_subset_VSet N (m + 1) hq
  have hbp : birthLevel N p = m + 1 := birthLevel_eq_iff hp
  rw [XMat_def, ite_eq_left ⟨hp, hq⟩]
  rcases eq_or_ne p q with rfl | hne
  · rw [HMat_diag hpV, ite_eq_left rfl, hbp]
    simp
  · rw [HMat_offDiag hpV hqV hne, ite_eq_right hne]
    simp only [hbp, Finset.Icc_self, Finset.mem_singleton, exists_eq_left]
    have hqm : q ∉ VSet N m := (mem_VNew_succ_iff.mp hq).2
    have hiff : q ∈ delNbhd N (m + 1) p ↔ q ∈ newDelNbhd N (m + 1) p := by
      simp [mem_newDelNbhd_iff, hqm]
    simp only [hiff]

/-- Explicit entries of `JMat N (m + 1)` on `VNew N (m + 1) × VSet N m`:
`JMat N (m + 1) p q = 1` iff `q = mParent (m + 1) p`, else `0`. -/
theorem JMat_apply {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VNew N (m + 1)) (hq : q ∈ VSet N m) :
    JMat N (m + 1) p q = by classical exact if q = mParent (m + 1) p then 1 else 0 := by
  classical
  have hpV : p ∈ VSet N (m + 1) := VNew_subset_VSet N (m + 1) hp
  have hqV : q ∈ VSet N (m + 1) := VSet_subset_succ N m hq
  have hbp : birthLevel N p = m + 1 := birthLevel_eq_iff hp
  have hne : p ≠ q := fun h ↦ (mem_VNew_succ_iff.mp hp).2 (h ▸ hq)
  rw [JMat_def, ite_eq_left ⟨hp, hq⟩, HMat_offDiag hpV hqV hne]
  simp only [hbp, Finset.Icc_self, Finset.mem_singleton, exists_eq_left]
  have hiff : q ∈ delNbhd N (m + 1) p ↔ q = mParent (m + 1) p := by
    have hpar_eq := delNbhd_eq_insert_newDelNbhd (Nat.succ_pos m) (mem_VNew_succ_iff.mp hp)
    rw [hpar_eq]
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hnew)
      · rfl
      · exact absurd hq (mem_newDelNbhd_iff.mp hnew).2
    · rintro rfl
      exact Or.inl rfl
  by_cases h1 : q ∈ delNbhd N (m + 1) p
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hiff.mpr h2))]

/-- Outside `VNew N m × VNew N m`, `GMat N m p q = 0`. -/
theorem GMat_of_notMem {N m : ℕ} {p q : ShiftSpace N}
    (h : ¬ (p ∈ VNew N m ∧ q ∈ VNew N m)) :
    GMat N m p q = 0 := by
  classical
  rw [GMat_def, ite_eq_right h]

/-- Nonnegativity of `GMat N m r s`. -/
theorem GMat_nonneg (N m : ℕ) (r s : ShiftSpace N) : 0 ≤ GMat N m r s := by
  classical
  rw [GMat_def]
  split_ifs <;> positivity

/-- Upper bound `GMat N m r s ≤ 2 / N`. -/
theorem GMat_le_two_div (N m : ℕ) (r s : ShiftSpace N) :
    GMat N m r s ≤ (2 : ℝ) / N := by
  classical
  rw [GMat_def]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)
  · exact div_nonneg zero_le_two (Nat.cast_nonneg N)
  · exact div_nonneg zero_le_two (Nat.cast_nonneg N)

/-- Diagonal entry of `GMat N m` at `p ∈ VNew N m`. -/
theorem GMat_diag_of_mem {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VNew N m) :
    GMat N m p p = (2 : ℝ) / N := by
  classical
  rw [GMat_def, ite_eq_left ⟨hp, hp⟩, ite_eq_left rfl]

/-- Off-diagonal entry of `GMat N m` at a `newDelNbhd` neighbour. -/
theorem GMat_of_mem_newDelNbhd_of_mem {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VNew N m) (hq : q ∈ VNew N m)
    (hne : p ≠ q) (hnb : q ∈ newDelNbhd N m p) :
    GMat N m p q = (1 : ℝ) / N := by
  classical
  rw [GMat_def, ite_eq_left ⟨hp, hq⟩, ite_eq_right hne, ite_eq_left hnb]

/-- Off-diagonal entry of `GMat N m` away from `newDelNbhd`. -/
theorem GMat_of_notMem_newDelNbhd_of_mem {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VNew N m) (hq : q ∈ VNew N m)
    (hne : p ≠ q) (hnb : q ∉ newDelNbhd N m p) :
    GMat N m p q = 0 := by
  classical
  rw [GMat_def, ite_eq_left ⟨hp, hq⟩, ite_eq_right hne, ite_eq_right hnb]

/-- Diagonal entry of `GMat N (m + 1)` at `p ∈ VNew N (m + 1)`. -/
theorem GMat_diag {N m : ℕ} {p : ShiftSpace N} (hp : p ∈ VNew N (m + 1)) :
    GMat N (m + 1) p p = (2 : ℝ) / N :=
  GMat_diag_of_mem hp

/-- Off-diagonal entry of `GMat N (m + 1)` at a `newDelNbhd` neighbour. -/
theorem GMat_of_mem_newDelNbhd {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VNew N (m + 1)) (hq : q ∈ VNew N (m + 1))
    (hne : p ≠ q) (hnb : q ∈ newDelNbhd N (m + 1) p) :
    GMat N (m + 1) p q = (1 : ℝ) / N :=
  GMat_of_mem_newDelNbhd_of_mem hp hq hne hnb

/-- Off-diagonal entry of `GMat N (m + 1)` away from `newDelNbhd`. -/
theorem GMat_of_notMem_newDelNbhd {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VNew N (m + 1)) (hq : q ∈ VNew N (m + 1))
    (hne : p ≠ q) (hnb : q ∉ newDelNbhd N (m + 1) p) :
    GMat N (m + 1) p q = 0 :=
  GMat_of_notMem_newDelNbhd_of_mem hp hq hne hnb

/-- Symmetry of `GMat N m` for arbitrary `m`. -/
theorem GMat_symm_eq (N m : ℕ) (p q : ShiftSpace N) :
    GMat N m p q = GMat N m q p := by
  cases m with
  | zero =>
    by_cases hp : p ∈ VNew N 0
    · by_cases hq : q ∈ VNew N 0
      · rcases eq_or_ne p q with rfl | hne
        · rfl
        · have hp0 : p ∈ VSet N 0 := VNew_subset_VSet N 0 hp
          have hq0 : q ∈ VSet N 0 := VNew_subset_VSet N 0 hq
          have hqp0 : q ∉ newDelNbhd N 0 p := fun h ↦ (mem_newDelNbhd_iff.mp h).2 hq0
          have hpq0 : p ∉ newDelNbhd N 0 q := fun h ↦ (mem_newDelNbhd_iff.mp h).2 hp0
          rw [GMat_of_notMem_newDelNbhd_of_mem hp hq hne hqp0,
            GMat_of_notMem_newDelNbhd_of_mem hq hp hne.symm hpq0]
      · rw [GMat_of_notMem (fun h ↦ hq h.2), GMat_of_notMem (fun h ↦ hq h.1)]
    · rw [GMat_of_notMem (fun h ↦ hp h.1), GMat_of_notMem (fun h ↦ hp h.2)]
  | succ m =>
    by_cases hp : p ∈ VNew N (m + 1)
    · by_cases hq : q ∈ VNew N (m + 1)
      · rcases eq_or_ne p q with rfl | hne
        · rfl
        · by_cases hnb : q ∈ newDelNbhd N (m + 1) p
          · have hnb' := (mem_newDelNbhd_comm (mem_VNew_succ_iff.mp hp)
              (mem_VNew_succ_iff.mp hq)).mp hnb
            rw [GMat_of_mem_newDelNbhd hp hq hne hnb,
              GMat_of_mem_newDelNbhd hq hp hne.symm hnb']
          · have hnb' : p ∉ newDelNbhd N (m + 1) q := by
              intro h
              exact hnb ((mem_newDelNbhd_comm (mem_VNew_succ_iff.mp hp)
                (mem_VNew_succ_iff.mp hq)).mpr h)
            rw [GMat_of_notMem_newDelNbhd hp hq hne hnb,
              GMat_of_notMem_newDelNbhd hq hp hne.symm hnb']
      · rw [GMat_of_notMem (fun h ↦ hq h.2), GMat_of_notMem (fun h ↦ hq h.1)]
    · rw [GMat_of_notMem (fun h ↦ hp h.1), GMat_of_notMem (fun h ↦ hp h.2)]

/-- Symmetry of `GMat N (m + 1)`. -/
theorem GMat_symm (N m : ℕ) (p q : ShiftSpace N) :
    GMat N (m + 1) p q = GMat N (m + 1) q p :=
  GMat_symm_eq N (m + 1) p q

/-- Matrix inverse identity `X_{m+1} * (-G_{m+1}) = I` on `VNew N (m + 1)` for `2 ≤ N`. -/
theorem XMat_mul_neg_GMat {N : ℕ} (hN : 2 ≤ N) (m : ℕ) {p q : ShiftSpace N}
    (hp : p ∈ VNew N (m + 1)) (hq : q ∈ VNew N (m + 1)) :
    ∑ r ∈ VNew N (m + 1), XMat N (m + 1) p r * (-GMat N (m + 1) r q) =
      by classical exact if p = q then 1 else 0 := by
  classical
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_p : (newDelNbhd N (m + 1) p).card = N - 2 := by
    have hp' := mem_VNew_succ_iff.mp hp
    simpa [Nat.add_one_sub_one] using card_newDelNbhd (Nat.succ_pos m) hp'
  rcases eq_or_ne p q with rfl | hpq
  · rw [ite_eq_left rfl]
    have hsplit := (Finset.add_sum_erase (VNew N (m + 1))
      (fun r ↦ XMat N (m + 1) p r * (-GMat N (m + 1) r p)) hp).symm
    rw [hsplit]
    have hdiag : XMat N (m + 1) p p * (-GMat N (m + 1) p p) =
        ((N - 1 : ℕ) : ℝ) * (2 / N) := by
      rw [XMat_apply hp hp, ite_eq_left rfl, GMat_diag hp]
      ring
    have hoff : ∑ r ∈ (VNew N (m + 1)).erase p,
        XMat N (m + 1) p r * (-GMat N (m + 1) r p) =
        ∑ _r ∈ newDelNbhd N (m + 1) p, (-(1 : ℝ) / N) := by
      have hsub : newDelNbhd N (m + 1) p ⊆ (VNew N (m + 1)).erase p := by
        intro r hr
        rw [Finset.mem_erase]
        refine ⟨?_, newDelNbhd_subset_VNew (Nat.succ_pos m) p hr⟩
        intro hEq
        subst hEq
        have hdel := (mem_newDelNbhd_iff.mp hr).1
        exact (mem_delNbhd_iff.mp hdel).2.1 rfl
      have hterm : ∀ r ∈ (VNew N (m + 1)).erase p,
          XMat N (m + 1) p r * (-GMat N (m + 1) r p) =
            if r ∈ newDelNbhd N (m + 1) p then -(1 : ℝ) / N else 0 := by
        intro r hr
        rcases Finset.mem_erase.mp hr with ⟨hrp, hrV⟩
        rw [XMat_apply hp hrV, ite_eq_right hrp.symm]
        by_cases hnb : r ∈ newDelNbhd N (m + 1) p
        · have hnb' := (mem_newDelNbhd_comm (mem_VNew_succ_iff.mp hp)
            (mem_VNew_succ_iff.mp hrV)).mp hnb
          rw [ite_eq_left hnb, ite_eq_left hnb, GMat_of_mem_newDelNbhd hrV hp hrp hnb']
          ring
        · rw [ite_eq_right hnb, ite_eq_right hnb, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext r
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hr ↦ hsub hr
    rw [hdiag, hoff, Finset.sum_const, nsmul_eq_mul, hcard_p]
    rw [Nat.cast_sub (by omega), Nat.cast_sub hN]
    field_simp [hNr]
    ring
  · rw [ite_eq_right hpq]
    have hsplit : ∑ r ∈ VNew N (m + 1), XMat N (m + 1) p r * (-GMat N (m + 1) r q) =
        XMat N (m + 1) p p * (-GMat N (m + 1) p q) +
        XMat N (m + 1) p q * (-GMat N (m + 1) q q) +
        ∑ r ∈ ((VNew N (m + 1)).erase p).erase q,
          XMat N (m + 1) p r * (-GMat N (m + 1) r q) := by
      have hq_mem : q ∈ (VNew N (m + 1)).erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
      rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq_mem]
      ring
    rw [hsplit]
    by_cases hqp_nb : q ∈ newDelNbhd N (m + 1) p
    · have hN3 : 3 ≤ N := by
        have hpos : 0 < (newDelNbhd N (m + 1) p).card := Finset.card_pos.mpr ⟨q, hqp_nb⟩
        omega
      have hpq_nb : p ∈ newDelNbhd N (m + 1) q :=
        (mem_newDelNbhd_comm (mem_VNew_succ_iff.mp hp) (mem_VNew_succ_iff.mp hq)).mp hqp_nb
      have hterm1 : XMat N (m + 1) p p * (-GMat N (m + 1) p q) = ((N - 1 : ℕ) : ℝ) / N := by
        rw [XMat_apply hp hp, ite_eq_left rfl, GMat_of_mem_newDelNbhd hp hq hpq hqp_nb]
        ring
      have hterm2 : XMat N (m + 1) p q * (-GMat N (m + 1) q q) = -(2 : ℝ) / N := by
        rw [XMat_apply hp hq, ite_eq_right hpq, ite_eq_left hqp_nb, GMat_diag hq]
        ring
      have hsub : (newDelNbhd N (m + 1) p).erase q ⊆ ((VNew N (m + 1)).erase p).erase q := by
        intro r hr
        rcases Finset.mem_erase.mp hr with ⟨hrq, hrnb⟩
        refine Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨?_,
          newDelNbhd_subset_VNew (Nat.succ_pos m) p hrnb⟩⟩
        intro hrp
        subst hrp
        exact (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hrnb).1).2.1 rfl
      have hrel_pq : mRel (m + 1) p q := (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hqp_nb).1).2.2
      have hterm3 : ∀ r ∈ ((VNew N (m + 1)).erase p).erase q,
          XMat N (m + 1) p r * (-GMat N (m + 1) r q) =
            if r ∈ (newDelNbhd N (m + 1) p).erase q then -(1 : ℝ) / N else 0 := by
        intro r hr
        rcases Finset.mem_erase.mp hr with ⟨hrq, hr'⟩
        rcases Finset.mem_erase.mp hr' with ⟨hrp, hrV⟩
        rw [XMat_apply hp hrV, ite_eq_right hrp.symm]
        by_cases hr_nb : r ∈ newDelNbhd N (m + 1) p
        · have hrq_nb : q ∈ newDelNbhd N (m + 1) r := by
            rw [mem_newDelNbhd_iff, mem_delNbhd_iff]
            have hr_del := mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hr_nb).1
            refine ⟨⟨VNew_subset_VSet N (m + 1) hq, hrq.symm, fun i hi ↦ ?_⟩,
              (mem_VNew_succ_iff.mp hq).2⟩
            exact (hr_del.2.2 i hi).symm.trans (hrel_pq i hi)
          rw [ite_eq_left hr_nb, GMat_of_mem_newDelNbhd hrV hq hrq hrq_nb,
            ite_eq_left (Finset.mem_erase.mpr ⟨hrq, hr_nb⟩)]
          ring
        · rw [ite_eq_right hr_nb, zero_mul,
            ite_eq_right (fun h ↦ hr_nb (Finset.mem_erase.mp h).2)]
      rw [hterm1, hterm2, Finset.sum_congr rfl hterm3, ← Finset.sum_filter]
      have hfilt : (((VNew N (m + 1)).erase p).erase q).filter
          (fun r ↦ r ∈ (newDelNbhd N (m + 1) p).erase q) = (newDelNbhd N (m + 1) p).erase q := by
        ext r
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h ↦ hsub h
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hqp_nb, hcard_p]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      field_simp [hNr]
      ring
    · have hterm1 : XMat N (m + 1) p p * (-GMat N (m + 1) p q) = 0 := by
        rw [GMat_of_notMem_newDelNbhd hp hq hpq hqp_nb]
        ring
      have hterm2 : XMat N (m + 1) p q * (-GMat N (m + 1) q q) = 0 := by
        rw [XMat_apply hp hq, ite_eq_right hpq, ite_eq_right hqp_nb]
        ring
      have hterm3 : ∑ r ∈ ((VNew N (m + 1)).erase p).erase q,
          XMat N (m + 1) p r * (-GMat N (m + 1) r q) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rcases Finset.mem_erase.mp hr with ⟨hrq, hr'⟩
        rcases Finset.mem_erase.mp hr' with ⟨hrp, hrV⟩
        rw [XMat_apply hp hrV, ite_eq_right hrp.symm]
        by_cases hr_nb : r ∈ newDelNbhd N (m + 1) p
        · have hr_del := mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hr_nb).1
          have hq_not_nb : q ∉ newDelNbhd N (m + 1) r := by
            intro hqr
            have hqr_del := mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hqr).1
            apply hqp_nb
            rw [mem_newDelNbhd_iff, mem_delNbhd_iff]
            refine ⟨⟨VNew_subset_VSet N (m + 1) hq, hpq.symm, fun i hi ↦ ?_⟩,
              (mem_VNew_succ_iff.mp hq).2⟩
            exact (hr_del.2.2 i hi).trans (hqr_del.2.2 i hi)
          rw [ite_eq_left hr_nb, GMat_of_notMem_newDelNbhd hrV hq hrq hq_not_nb]
          ring
        · rw [ite_eq_right hr_nb, zero_mul]
      rw [hterm1, hterm2, hterm3]
      ring

/-- Schur complement identity: for `2 ≤ N` and `p, q ∈ VSet N m`,
`T_{m+1}(p, q) = H_m(p, q) - (J_{m+1}^T G_{m+1} J_{m+1})(p, q)`. -/
theorem schur_complement_TMat {N : ℕ} (hN : 2 ≤ N) (m : ℕ) {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ VSet N m) :
    TMat N (m + 1) p q =
      HMat N m p q -
        ∑ r ∈ VNew N (m + 1), ∑ s ∈ VNew N (m + 1),
          JMat N (m + 1) r p * GMat N (m + 1) r s * JMat N (m + 1) s q := by
  classical
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : p ∈ VSet N (m + 1) := VSet_subset_succ N m hp
  have hq1 : q ∈ VSet N (m + 1) := VSet_subset_succ N m hq
  rw [TMat, ite_eq_left ⟨hp, hq⟩]
  have hJ_mem : ∀ r ∈ VNew N (m + 1), ∀ v ∈ VSet N m,
      JMat N (m + 1) r v = if r ∈ delNbhd N (m + 1) v then 1 else 0 := by
    intro r hr v hv
    rw [JMat_apply hr hv]
    have hmP : v = mParent (m + 1) r ↔ r ∈ delNbhd N (m + 1) v := by
      constructor
      · intro hEq
        rw [mem_delNbhd_iff]
        refine ⟨VNew_subset_VSet N (m + 1) hr, ?_, ?_⟩
        · intro hrv
          exact (mem_VNew_succ_iff.mp hr).2 (hrv ▸ hv)
        · intro i hi
          rw [hEq, mParent_apply_of_lt (m + 1) r hi]
      · intro hrv
        rcases mem_delNbhd_iff.mp hrv with ⟨_, _, hrel⟩
        refine eq_of_mem_VSet_of_eq_prefix hv (mParent_mem_VSet (Nat.succ_pos m) r) fun i hi ↦ ?_
        have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        rw [mParent_apply_of_lt (m + 1) r hi', hrel i hi']
    by_cases h1 : v = mParent (m + 1) r
    · rw [ite_eq_left h1, ite_eq_left (hmP.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hmP.mpr h2))]
  have hr_sum :
      (∑ r ∈ VNew N (m + 1), ∑ s ∈ VNew N (m + 1),
        JMat N (m + 1) r p * GMat N (m + 1) r s * JMat N (m + 1) s q) =
      ∑ r ∈ delNbhd N (m + 1) p, ∑ s ∈ delNbhd N (m + 1) q, GMat N (m + 1) r s := by
    have hp_sub : delNbhd N (m + 1) p ⊆ VNew N (m + 1) := delNbhd_succ_subset_VNew hp
    have hq_sub : delNbhd N (m + 1) q ⊆ VNew N (m + 1) := delNbhd_succ_subset_VNew hq
    have h1 : ∀ r ∈ VNew N (m + 1),
        (∑ s ∈ VNew N (m + 1), JMat N (m + 1) r p * GMat N (m + 1) r s * JMat N (m + 1) s q) =
        if r ∈ delNbhd N (m + 1) p then
          ∑ s ∈ delNbhd N (m + 1) q, GMat N (m + 1) r s else 0 := by
      intro r hr
      rw [hJ_mem r hr p hp]
      split_ifs with hrp
      · simp_rw [one_mul]
        have hinner : ∀ s ∈ VNew N (m + 1),
            GMat N (m + 1) r s * JMat N (m + 1) s q =
              if s ∈ delNbhd N (m + 1) q then GMat N (m + 1) r s else 0 := by
          intro s hs
          rw [hJ_mem s hs q hq]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext s
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hs ↦ hq_sub hs
      · simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext r
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hr ↦ hp_sub hr
  rw [hr_sum]
  rcases eq_or_ne p q with rfl | hpq
  · have hT : HMat N (m + 1) p p = HMat N m p p - ((N - 1 : ℕ) : ℝ) := by
      have hbp : birthLevel N p ≤ m := birthLevel_le hp
      rw [HMat_diag hp1, HMat_diag hp]
      rw [show m + 1 - birthLevel N p + 1 = (m - birthLevel N p + 1) + 1 by omega]
      push_cast
      ring
    have hdiag_sum :
        (∑ r ∈ delNbhd N (m + 1) p, ∑ s ∈ delNbhd N (m + 1) p, GMat N (m + 1) r s) =
          ((N - 1 : ℕ) : ℝ) := by
      have hsub : delNbhd N (m + 1) p ⊆ VNew N (m + 1) := delNbhd_succ_subset_VNew hp
      have hrow : ∀ r ∈ delNbhd N (m + 1) p,
          ∑ s ∈ delNbhd N (m + 1) p, GMat N (m + 1) r s = 1 := by
        intro r hr
        have hrV : r ∈ VNew N (m + 1) := hsub hr
        have hdel_eq : delNbhd N (m + 1) p = insert r (newDelNbhd N (m + 1) r) := by
          ext s
          simp only [Finset.mem_insert, mem_newDelNbhd_iff, mem_delNbhd_iff]
          constructor
          · intro hs
            rcases eq_or_ne s r with rfl | hsr
            · exact Or.inl rfl
            · right
              have hr_del := mem_delNbhd_iff.mp hr
              have hsV := hs.1
              have hs_not_m : s ∉ VSet N m := by
                intro hsm
                exact hs.2.1 (eq_of_mem_VSet_of_eq_prefix hsm hp fun i hi ↦
                  (hs.2.2 i (Nat.lt_succ_of_le hi)).symm)
              refine ⟨⟨hsV, hsr, fun i hi ↦ (hr_del.2.2 i hi).symm.trans (hs.2.2 i hi)⟩, hs_not_m⟩
          · rintro (rfl | ⟨⟨hsV, hsr, hrel⟩, hs_not_m⟩)
            · exact mem_delNbhd_iff.mp hr
            · have hr_del := mem_delNbhd_iff.mp hr
              refine ⟨hsV, ?_, fun i hi ↦ (hr_del.2.2 i hi).trans (hrel i hi)⟩
              intro hsp
              exact hs_not_m (hsp ▸ hp)
        have hr_not : r ∉ newDelNbhd N (m + 1) r := by
          intro hmem
          exact (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hmem).1).2.1 rfl
        rw [hdel_eq, Finset.sum_insert hr_not]
        have hdiag_G : GMat N (m + 1) r r = (2 : ℝ) / N := GMat_diag hrV
        have hoff_G : ∑ s ∈ newDelNbhd N (m + 1) r, GMat N (m + 1) r s =
            ∑ _s ∈ newDelNbhd N (m + 1) r, (1 : ℝ) / N := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsV : s ∈ VNew N (m + 1) := newDelNbhd_subset_VNew (Nat.succ_pos m) r hs
          have hne : r ≠ s := (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hs).1).2.1.symm
          exact GMat_of_mem_newDelNbhd hrV hsV hne hs
        have hcard_r : (newDelNbhd N (m + 1) r).card = N - 2 := by
          have hr' := mem_VNew_succ_iff.mp hrV
          simpa [Nat.add_one_sub_one] using card_newDelNbhd (Nat.succ_pos m) hr'
        rw [hdiag_G, hoff_G, Finset.sum_const, nsmul_eq_mul, hcard_r]
        rw [Nat.cast_sub hN]
        field_simp [hNr]
        ring
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one, card_delNbhd hp1]
    rw [hT, hdiag_sum]
  · have hH_eq : HMat N (m + 1) p q = HMat N m p q := by
      rw [HMat_offDiag hp1 hq1 hpq, HMat_offDiag hp hq hpq]
      have hnot : q ∉ delNbhd N (m + 1) p := by
        intro hqp
        exact hpq (eq_of_mem_VSet_of_eq_prefix hp hq fun i hi ↦
          (mem_delNbhd_iff.mp hqp).2.2 i (Nat.lt_succ_of_le hi))
      have hiff : (∃ i ∈ Finset.Icc (birthLevel N p) (m + 1), q ∈ delNbhd N i p) ↔
          (∃ i ∈ Finset.Icc (birthLevel N p) m, q ∈ delNbhd N i p) := by
        constructor
        · rintro ⟨i, hi, hqi⟩
          rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
          rcases eq_or_lt_of_le hhi with rfl | hlt
          · exact absurd hqi hnot
          · exact ⟨i, Finset.mem_Icc.mpr ⟨hlo, Nat.lt_succ_iff.mp hlt⟩, hqi⟩
        · rintro ⟨i, hi, hqi⟩
          exact ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
            Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩, hqi⟩
      by_cases h1 : ∃ i ∈ Finset.Icc (birthLevel N p) (m + 1), q ∈ delNbhd N i p
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hiff.mpr h2))]
    have hzero : ∑ r ∈ delNbhd N (m + 1) p, ∑ s ∈ delNbhd N (m + 1) q, GMat N (m + 1) r s = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
      have hrV := delNbhd_succ_subset_VNew hp hr
      have hsV := delNbhd_succ_subset_VNew hq hs
      have hr_rel := (mem_delNbhd_iff.mp hr).2.2
      have hs_rel := (mem_delNbhd_iff.mp hs).2.2
      have hrs_ne : r ≠ s := by
        intro hEq
        subst hEq
        exact hpq (eq_of_mem_VSet_of_eq_prefix hp hq fun i hi ↦
          (hr_rel i (Nat.lt_succ_of_le hi)).trans (hs_rel i (Nat.lt_succ_of_le hi)).symm)
      have hnot_nb : s ∉ newDelNbhd N (m + 1) r := by
        intro hmem
        have hrs_rel := (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hmem).1).2.2
        exact hpq (eq_of_mem_VSet_of_eq_prefix hp hq fun i hi ↦
          ((hr_rel i (Nat.lt_succ_of_le hi)).trans
            (hrs_rel i (Nat.lt_succ_of_le hi))).trans
            (hs_rel i (Nat.lt_succ_of_le hi)).symm)
      exact GMat_of_notMem_newDelNbhd hrV hsV hrs_ne hnot_nb
    rw [hH_eq, hzero, sub_zero]

/-- The difference operator `diffOp N m` viewed as a linear map `(VSet N m → ℝ) →ₗ[ℝ]
(VSet N m → ℝ)`. -/
noncomputable def diffOpLinear (N m : ℕ) : (VSet N m → ℝ) →ₗ[ℝ] (VSet N m → ℝ) where
  toFun u p := by
    classical exact diffOp N m (fun x ↦ if hx : x ∈ VSet N m then u ⟨x, hx⟩ else 0) p.1
  map_add' u v := by
    classical
    ext ⟨p, hp⟩
    simp only [Pi.add_apply, diffOp_eq_sum_HMat _ hp]
    have hpt : ∀ q ∈ VSet N m,
        HMat N m p q * (if hq : q ∈ VSet N m then u ⟨q, hq⟩ + v ⟨q, hq⟩ else 0) =
          HMat N m p q * (if hq : q ∈ VSet N m then u ⟨q, hq⟩ else 0) +
          HMat N m p q * (if hq : q ∈ VSet N m then v ⟨q, hq⟩ else 0) := by
      intro q hq
      simp only [dite_eq_left hq]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  map_smul' c u := by
    classical
    ext ⟨p, hp⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, diffOp_eq_sum_HMat _ hp]
    have hpt : ∀ q ∈ VSet N m,
        HMat N m p q * (if hq : q ∈ VSet N m then c * u ⟨q, hq⟩ else 0) =
          c * (HMat N m p q * (if hq : q ∈ VSet N m then u ⟨q, hq⟩ else 0)) := by
      intro q hq
      simp only [dite_eq_left hq]
      ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]

/-- Definitional expansion of `diffOpLinear`. -/
theorem diffOpLinear_def (N m : ℕ) (u : VSet N m → ℝ) (p : VSet N m) :
    diffOpLinear N m u p =
      by classical exact diffOp N m (fun x ↦ if hx : x ∈ VSet N m then u ⟨x, hx⟩ else 0) p.1 :=
  rfl

/-- Coordinate evaluation of `diffOpLinear N m u p`. -/
@[simp, grind =]
theorem diffOpLinear_apply (N m : ℕ) (u : VSet N m → ℝ) (p : VSet N m) :
    diffOpLinear N m u p =
      by classical exact diffOp N m (fun x ↦ if hx : x ∈ VSet N m then u ⟨x, hx⟩ else 0) p.1 :=
  rfl

/-- The symmetric difference-operator matrix `HMat N m` restricted to `VSet N m × VSet N m`. -/
noncomputable def HMatOnVSet (N m : ℕ) : Matrix (VSet N m) (VSet N m) ℝ :=
  Matrix.of fun p q ↦ HMat N m p.1 q.1

/-- Definitional expansion of `HMatOnVSet`. -/
theorem HMatOnVSet_def (N m : ℕ) :
    HMatOnVSet N m = Matrix.of fun p q ↦ HMat N m p.1 q.1 :=
  rfl

/-- Entrywise evaluation of `HMatOnVSet`. -/
@[simp, grind =]
theorem HMatOnVSet_apply (N m : ℕ) (p q : VSet N m) :
    HMatOnVSet N m p q = HMat N m p.1 q.1 :=
  rfl

/-- Matrix-vector multiplication by `HMatOnVSet N m` agrees with `diffOpLinear N m`. -/
theorem HMatOnVSet_mulVec_eq_diffOpLinear (N m : ℕ) (v : VSet N m → ℝ) :
    Matrix.mulVec (HMatOnVSet N m) v = diffOpLinear N m v := by
  classical
  ext ⟨p, hp⟩
  rw [Matrix.mulVec, dotProduct, diffOpLinear_apply, diffOp_eq_sum_HMat _ hp,
    ← Finset.sum_attach (VSet N m), ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [HMatOnVSet_apply, dite_eq_left q.2]

/-- Explicit rank of `diffOpLinear N m`: for `1 ≤ N`, the kernel has dimension `1` and the
range has dimension `N ^ (m + 1) - 1`. -/
theorem finrank_range_diffOp {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    Module.finrank ℝ (LinearMap.range (diffOpLinear N m)) = N ^ (m + 1) - 1 := by
  classical
  have hker : LinearMap.ker (diffOpLinear N m) =
      Submodule.span ℝ {fun _ : VSet N m ↦ (1 : ℝ)} := by
    ext u
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    rw [funext_iff, Subtype.forall]
    have hiff := diffOp_eq_zero_iff_const N m
      (fun x ↦ if hx : x ∈ VSet N m then u ⟨x, hx⟩ else 0)
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hiff.mp fun p hp ↦ by
        have hp' := h p hp
        rwa [diffOpLinear_apply] at hp'
      refine ⟨c, ?_⟩
      ext ⟨p, hp⟩
      have hpc := hc p hp
      rw [dite_eq_left hp] at hpc
      simpa using hpc.symm
    · rintro ⟨c, rfl⟩ p hp
      apply hiff.mpr ⟨c, fun q hq ↦ by simp [hq]⟩ p hp
  have hrk := LinearMap.finrank_range_add_finrank_ker (diffOpLinear N m)
  have hker_dim : Module.finrank ℝ (LinearMap.ker (diffOpLinear N m)) = 1 := by
    rw [hker]
    refine finrank_span_singleton ?_
    intro h0
    have hp0 : fixedPt ⟨0, hN⟩ ∈ VSet N m :=
      VSet_mono (Nat.zero_le m) (mem_VSet_zero.mpr ⟨⟨0, hN⟩, rfl⟩)
    have hpt : (fun _ : VSet N m ↦ (1 : ℝ)) ⟨fixedPt ⟨0, hN⟩, hp0⟩ = 0 :=
      congrFun h0 ⟨fixedPt ⟨0, hN⟩, hp0⟩
    norm_num at hpt
  have hdom : Module.finrank ℝ (VSet N m → ℝ) = N ^ (m + 1) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_VSet]
  omega

/-- `HMatOnVSet N m` is a discrete Laplacian in the sense of `Analysis.IsDiscreteLaplacian`. -/
theorem isDiscreteLaplacian_HMatOnVSet (N m : ℕ) :
    Analysis.IsDiscreteLaplacian (HMatOnVSet N m) := by
  classical
  rw [Analysis.isDiscreteLaplacian_iff]
  refine ⟨?_, fun u ↦ ?_, fun p q hpq ↦ ?_⟩
  · ext p q
    simp [Matrix.transpose_apply, HMat_symm]
  · rw [HMatOnVSet_mulVec_eq_diffOpLinear, funext_iff, Subtype.forall]
    have hiff := diffOp_eq_zero_iff_const N m
      (fun x ↦ if hx : x ∈ VSet N m then u ⟨x, hx⟩ else 0)
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hiff.mp fun p hp ↦ by
        have hp' := h p hp
        rwa [diffOpLinear_apply] at hp'
      refine ⟨c, ?_⟩
      ext ⟨p, hp⟩
      have hpc := hc p hp
      rwa [dite_eq_left hp] at hpc
    · rintro ⟨c, rfl⟩ p hp
      rw [diffOpLinear_apply]
      exact hiff.mpr ⟨c, fun q hq ↦ by simp [hq]⟩ p hp
  · rw [HMatOnVSet_apply]
    exact HMat_offDiag_nonneg (Subtype.coe_ne_coe.mpr hpq)

end DifferenceOperator

end Papers.arxiv_1907_09139
