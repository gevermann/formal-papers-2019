module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BallotExt
public import Papers.arxiv_1903_01398.SmoothParam

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetical Structures on $\mathcal{P}_{1,n}$

Formalization of Section 3 ($\mathcal{P}_{1,n}$) of Darren Glass and Joshua Wagner, "Arithmetical
Structures on Paths With a Doubled Edge" (`wagner-glass-2-20-19.tex`,
`arXiv:1903.01398v1`, lines 370–403), together with Theorem 1.5 (part 1).

## Main declarations

- `p1RBarSet`, `p1RBarSet_def`, `mem_p1RBarSet`: normalized $\overline{\mathbf{r}}$-parameter set
  `{b | 0 < b ∧ mcfLen 4 b = n + 1}` for $\mathcal{P}_{1,n}$.
- `mcfLen_four_eq_succ_iff`, `rbar_one_mem`: explicit characterization of the
  $\overline{\mathbf{r}}$-values `b₁ ∈ {4n - 3, 4n - 2, 4n}` (plus `4n - 9` for `n ≥ 3`).
- `smoothArithCount_one`, `smoothArithCount_one_one`, `smoothArithCount_one_two`,
  `smoothArithCount_one_ge_three`: Theorem 3.1.
- `arithCount_one_one`, `arithCount_one_add`, `arithCount_one`: Theorem 3.2 (repaired sharp domain
  `2 ≤ n` plus base value `arithCount 1 1 = 3`).
- `tendsto_arithCount_one_div_catalan`: Theorem 1.5 (part 1) and `line 402` asymptotic limit `7/2`.

## Source correspondence

- Section 3 (`wagner-glass-2-20-19.tex`, `lines 370–403`):
  - $\overline{\mathbf{r}}$-characterization (`line 378`): `mcfLen_four_eq_succ_iff`,
    `rbar_one_mem`.
  - Theorem 3.1 (`lines 382–384`): `smoothArithCount_one_one`,
    `smoothArithCount_one_two`, `smoothArithCount_one_ge_three`.
  - Theorem 3.2 (`lines 388–400`): `arithCount_one_one`, `arithCount_one`.
  - Ratio limit (`line 402` and Theorem 1.5 part 1, `line 198`):
    `tendsto_arithCount_one_div_catalan`.

## Formalization notes

- **Theorem 3.2 (`line 389`)**: the formula `4 * C_n - 2 * C_{n - 1}` yields
  `4 * 1 - 2 * 1 = 2` at `n = 1`, whereas `arithCount 1 1 = 3` (in `lines 396–398`, `C(1, 2) = 0`
  rather than `C_0 = 1`). We record `arithCount_one_one : arithCount 1 1 = 3` separately and state
  `arithCount_one` on the sharp domain `2 ≤ n`.
-/

public section

namespace Papers.arxiv_1903_01398

/-- Normalized $\overline{\mathbf{r}}$-parameter set `{b | 0 < b ∧ mcfLen 4 b = n + 1}` for
$\mathcal{P}_{1,n}$. -/
def p1RBarSet (n : ℕ) : Set ℕ := {b | 0 < b ∧ mcfLen 4 b = n + 1}

theorem p1RBarSet_def (n : ℕ) : p1RBarSet n = {b | 0 < b ∧ mcfLen 4 b = n + 1} := by rfl

@[simp, grind =]
theorem mem_p1RBarSet {n b : ℕ} : b ∈ p1RBarSet n ↔ 0 < b ∧ mcfLen 4 b = n + 1 := by rfl

/-- Explicit classification of the $\overline{\mathbf{r}}$-values `b₁` for smooth arithmetical
structures on $\mathcal{P}_{1,n}$ (`1 ≤ n`). -/
theorem mcfLen_four_eq_succ_iff {n b : ℕ} (hn : 1 ≤ n) :
    (0 < b ∧ mcfLen 4 b = n + 1) ↔
      b = 4 * n - 3 ∨ b = 4 * n - 2 ∨ b = 4 * n ∨ (3 ≤ n ∧ b = 4 * n - 9) := by
  have h4 := four_mul_mcfLen_four b
  rw [mcfEpsFour_eq_ite] at h4
  constructor
  · rintro ⟨_, hlen⟩
    rw [hlen] at h4
    split_ifs at h4 with h0 h1 h2
    · right; right; left; omega
    · left; omega
    · right; left; omega
    · right; right; right; exact ⟨by omega, by omega⟩
  · rintro (rfl | rfl | rfl | ⟨hn3, rfl⟩)
    · refine ⟨by omega, ?_⟩
      have hm : (4 * n - 3) % 4 = 1 := by omega
      simp only [hm, show ¬(1 = 0) by decide, ↓reduceIte] at h4; omega
    · refine ⟨by omega, ?_⟩
      have hm : (4 * n - 2) % 4 = 2 := by omega
      simp only [hm, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at h4; omega
    · refine ⟨by omega, ?_⟩
      have hm : (4 * n) % 4 = 0 := by omega
      simp only [hm, ↓reduceIte] at h4; omega
    · refine ⟨by omega, ?_⟩
      have hm : (4 * n - 9) % 4 = 3 := by omega
      simp only [hm, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide,
        show ¬(3 = 2) by decide, ↓reduceIte] at h4; omega

/-- Every smooth structure on $\mathcal{P}_{1,n}$ (`1 ≤ n`) has $\overline{\mathbf{r}}$-root
`b₁` in `{4n - 3, 4n - 2, 4n}` (plus `4n - 9` when `3 ≤ n`). -/
theorem rbar_one_mem {n : ℕ} (hn : 1 ≤ n) (q : SArithCP 1 n) :
    let b₁ := (sArithCP_equiv_rbar_one n q).1
    b₁ = 4 * n - 3 ∨ b₁ = 4 * n - 2 ∨ b₁ = 4 * n ∨ (3 ≤ n ∧ b₁ = 4 * n - 9) :=
  (mcfLen_four_eq_succ_iff hn).mp (sArithCP_equiv_rbar_one n q).2

/-- Closed formula for `smoothArithCount 1 n` for all `1 ≤ n`. -/
theorem smoothArithCount_one {n : ℕ} (hn : 1 ≤ n) :
    smoothArithCount 1 n = if 3 ≤ n then 4 else 3 := by
  rw [smoothArithCount_def, Nat.card_congr (sArithCP_equiv_rbar_one n)]
  let S : Finset ℕ :=
    if 3 ≤ n then {4 * n - 9, 4 * n - 3, 4 * n - 2, 4 * n} else {4 * n - 3, 4 * n - 2, 4 * n}
  let e : {b : ℕ // 0 < b ∧ mcfLen 4 b = n + 1} ≃ S :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx := (mcfLen_four_eq_succ_iff hn).mp x.2
        dsimp only [S]; split_ifs with hn3 <;> simp only [Finset.mem_insert, Finset.mem_singleton]
        · rcases hx with h | h | h | h
          · right; left; exact h
          · right; right; left; exact h
          · right; right; right; exact h
          · left; exact h.2
        · rcases hx with h | h | h | ⟨hn3', _⟩
          · left; exact h
          · right; left; exact h
          · right; right; exact h
          · exact absurd hn3' hn3⟩
      invFun := fun y ↦ ⟨y.1, (mcfLen_four_eq_succ_iff hn).mpr (by
        have hy := y.2; dsimp only [S] at hy
        split_ifs at hy with hn3 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        · rcases hy with h | h | h | h
          · right; right; right; exact ⟨hn3, h⟩
          · left; exact h
          · right; left; exact h
          · right; right; left; exact h
        · rcases hy with h | h | h
          · left; exact h
          · right; left; exact h
          · right; right; left; exact h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  dsimp only [S]
  split_ifs with hn3
  · rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  · rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

/-- There are `3` smooth arithmetical structures on $\mathcal{P}_{1,1}$. -/
theorem smoothArithCount_one_one : smoothArithCount 1 1 = 3 := by
  simpa using smoothArithCount_one le_rfl

/-- There are `3` smooth arithmetical structures on $\mathcal{P}_{1,2}$. -/
theorem smoothArithCount_one_two : smoothArithCount 1 2 = 3 := by
  simpa using smoothArithCount_one (by decide : 1 ≤ 2)

/-- **Theorem 3.1**: There are `4` smooth arithmetical structures on
$\mathcal{P}_{1,n}$ for all `3 ≤ n`. -/
theorem smoothArithCount_one_ge_three {n : ℕ} (hn : 3 ≤ n) : smoothArithCount 1 n = 4 := by
  rw [smoothArithCount_one (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Base value `arithCount 1 1 = 3` (where Theorem 3.2's formula `4*C_1 - 2*C_0` yields `2`). -/
theorem arithCount_one_one : arithCount 1 1 = 3 := by
  rw [arithCount_eq_sum_smoothArithCount]
  simp [Finset.Icc_self, Nat.ballotTriangle_self, smoothArithCount_one_one]

/-- Addition-form count `arithCount 1 n + 2 * catalan (n - 1) = 4 * catalan n` for `2 ≤ n`. -/
theorem arithCount_one_add {n : ℕ} (hn : 2 ≤ n) :
    arithCount 1 n + 2 * catalan (n - 1) = 4 * catalan n := by
  rw [arithCount_eq_sum_smoothArithCount]
  have h11 : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
  rw [h11, Finset.sum_singleton]
  simp_rw [Nat.ballotTriangle_self le_rfl, one_mul]
  have hsplit1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) :=
    (Finset.insert_Icc_add_one_left_eq_Icc (by omega)).symm
  have hsplit2 : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) :=
    (Finset.insert_Icc_add_one_left_eq_Icc hn).symm
  have hsum4 : ∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k * 4 = 4 * catalan n := by
    rw [← Finset.sum_mul, Nat.sum_Icc_one_ballotTriangle (by omega), mul_comm]
  have hcongr : ∑ k ∈ Finset.Icc 3 n, Nat.ballotTriangle n k * smoothArithCount 1 k =
      ∑ k ∈ Finset.Icc 3 n, Nat.ballotTriangle n k * 4 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [smoothArithCount_one_ge_three (Finset.mem_Icc.mp hk).1]
  rw [← hsum4, hsplit1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    hsplit2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    smoothArithCount_one_one, smoothArithCount_one_two, hcongr,
    Nat.ballotTriangle_one (by omega), Nat.ballotTriangle_two hn]
  ring

/-- **Theorem 3.2 (repaired for `n ≥ 2`)**: For `2 ≤ n`,
`arithCount 1 n = 4 * catalan n - 2 * catalan (n - 1)`. -/
theorem arithCount_one {n : ℕ} (hn : 2 ≤ n) :
    arithCount 1 n = 4 * catalan n - 2 * catalan (n - 1) :=
  eq_tsub_of_add_eq (arithCount_one_add hn)

/-- **Theorem 1.5 (part 1) and Section 3 asymptotic**: `arithCount 1 n / catalan n → 7 / 2` as
`n → ∞`. -/
theorem tendsto_arithCount_one_div_catalan :
    Filter.Tendsto (fun n ↦ (arithCount 1 n : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (7 / 2)) := by
  have hlim := (tendsto_const_nhds (x := (4 : ℝ))).sub
    (Nat.tendsto_catalan_sub_one_div_catalan.const_mul 2)
  rw [show (4 : ℝ) - 2 * (1 / 4) = 7 / 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hadd : (arithCount 1 n : ℝ) = 4 * (catalan n : ℝ) - 2 * (catalan (n - 1) : ℝ) := by
    have hnat : ((arithCount 1 n + 2 * catalan (n - 1) : ℕ) : ℝ) = ((4 * catalan n : ℕ) : ℝ) :=
      congrArg Nat.cast (arithCount_one_add hn)
    push_cast at hnat; linarith
  have hcat : (catalan n : ℝ) ≠ 0 := by
    have hpos := Nat.ballotTriangle_pos (n := n) (k := 1) le_rfl (by omega)
    rw [Nat.ballotTriangle_one (by omega)] at hpos
    have hle := Nat.catalan_le_catalan_succ (n - 1)
    rw [Nat.sub_add_cancel (by omega)] at hle
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hadd, sub_div, mul_div_cancel_right₀ _ hcat, mul_div_assoc]

end Papers.arxiv_1903_01398
