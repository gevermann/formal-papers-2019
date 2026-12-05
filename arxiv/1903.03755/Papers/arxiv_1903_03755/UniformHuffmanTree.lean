module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivkumar K. Manickam, "Probability Mass
   Functions for which Sources have the Maximum Minimum Expected Length", arXiv:1903.03755 (v1),
   https://arxiv.org/abs/1903.03755v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_03755.BalancedCodeTree

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasi-Uniform Huffman Tree $T_U$ and Theorem 2

This module constructs the quasi-uniform $D$-ary code tree $T_U$ and its codeword length sequence
$\mathsf{L}_U$ for arbitrary $n \ge 2$ and $D \ge 2$, and proves Theorem 2 of
`arXiv:1903.03755v1` showing that $T_U$ is a Huffman
tree (and hence an optimal $D$-ary code tree) for the uniform distribution $U_n$.

## Main declarations

- `Papers.arxiv_1903_03755.uniformInternalCount`: number of internal nodes
  $\lceil (n - D^m) / (D - 1) \rceil$ at level $m = \lfloor \log_D n \rfloor$ when
  $D^m < n < D^{m+1}$.
- `Papers.arxiv_1903_03755.uniformShallowLeafCount`: number of leaves at level $m$ in $T_U$.
- `Papers.arxiv_1903_03755.uniformLengthSeq`: nondecreasing length sequence $\mathsf{L}_U$ of
  $T_U$.
- `Papers.arxiv_1903_03755.uniformLeafWord`: explicit prefix-free codeword assignment of $T_U$.
- `Papers.arxiv_1903_03755.uniformCodeTree`,
  `Papers.arxiv_1903_03755.uniformCodeTree_lengthSeq`: the tree $T_U$ and its length sequence
  identity.
- `Papers.arxiv_1903_03755.isHuffmanTree_uniformCodeTree`,
  `isOptimalTree_uniformCodeTree`: Theorem 2 and optimality of $T_U$ for $U_n$.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Theorem 2 (, Fig. `\ref{teeu}`): `uniformCodeTree`,
  `uniformLengthSeq`, `uniformCodeTree_lengthSeq`, `isHuffmanTree_uniformCodeTree`,
  `isOptimalTree_uniformCodeTree`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Construction of $T_U$ and $\mathsf{L}_U$ -/

/-- Number of internal nodes at level $m = \lfloor \log_D n \rfloor$ in $T_U$ when
$D^m < n < D^{m+1}$, equal to $\lceil (n - D^m) / (D - 1) \rceil$. -/
def uniformInternalCount (D n : ℕ) : ℕ :=
  let m := Nat.log D n
  (n - D ^ m + (D - 2)) / (D - 1)

/-- Definitional unfolding of `uniformInternalCount`. -/
lemma uniformInternalCount_def (D n : ℕ) :
    uniformInternalCount D n = (n - D ^ Nat.log D n + (D - 2)) / (D - 1) := rfl

/-- Number of leaves at level $m = \lfloor \log_D n \rfloor$ in $T_U$, equal to $D^m$ when
$n = D^m$ and $D^m - \lceil (n - D^m) / (D - 1) \rceil$ when $D^m < n < D^{m+1}$. -/
def uniformShallowLeafCount (D n : ℕ) : ℕ :=
  let m := Nat.log D n
  if n = D ^ m then n else D ^ m - uniformInternalCount D n

/-- Definitional unfolding of `uniformShallowLeafCount`. -/
lemma uniformShallowLeafCount_def (D n : ℕ) :
    uniformShallowLeafCount D n =
      if n = D ^ Nat.log D n then n else D ^ Nat.log D n - uniformInternalCount D n := rfl

/-- Optimal length sequence $\mathsf{L}_U$ for the uniform distribution $U_n$:
$m$ repeated `uniformShallowLeafCount D n` times followed by $m + 1$ for the remaining leaves. -/
def uniformLengthSeq (D n : ℕ) : Fin n → ℕ :=
  let m := Nat.log D n
  fun i ↦ if i.1 < uniformShallowLeafCount D n then m else m + 1

/-- Definitional unfolding of `uniformLengthSeq`. -/
lemma uniformLengthSeq_def (D n : ℕ) :
    uniformLengthSeq D n =
      fun i : Fin n ↦
        if i.1 < uniformShallowLeafCount D n then Nat.log D n else Nat.log D n + 1 := rfl

/-- Pointwise evaluation of `uniformLengthSeq`. -/
@[simp, grind =]
lemma uniformLengthSeq_apply (D n : ℕ) (i : Fin n) :
    uniformLengthSeq D n i =
      if i.1 < uniformShallowLeafCount D n then Nat.log D n else Nat.log D n + 1 := rfl

private lemma uniform_params_spec {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) :
    D ^ Nat.log D n < n ∧ n < D ^ (Nat.log D n + 1) ∧
      1 ≤ uniformInternalCount D n ∧ uniformInternalCount D n ≤ D ^ Nat.log D n ∧
      2 ≤ n - D ^ Nat.log D n + uniformInternalCount D n -
        (uniformInternalCount D n - 1) * D ∧
      n - D ^ Nat.log D n + uniformInternalCount D n -
        (uniformInternalCount D n - 1) * D ≤ D ∧
      (D ^ Nat.log D n - uniformInternalCount D n) +
        (n - D ^ Nat.log D n + uniformInternalCount D n -
          (uniformInternalCount D n - 1) * D) +
        (uniformInternalCount D n - 1) * D = n := by
  have hle_pow : D ^ Nat.log D n ≤ n := Nat.pow_log_le_self D (by omega)
  have hlt_pow : n < D ^ (Nat.log D n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hgt_pow : D ^ Nat.log D n < n := Nat.lt_of_le_of_ne hle_pow hnot.symm
  have hD1_pos : 0 < D - 1 := by omega
  have hr_def : uniformInternalCount D n = (n - D ^ Nat.log D n + (D - 2)) / (D - 1) := rfl
  have hr_ge1 : 1 ≤ uniformInternalCount D n := by
    rw [hr_def, Nat.le_div_iff_mul_le hD1_pos]; omega
  have hpow_s : D ^ (Nat.log D n + 1) = D ^ Nat.log D n * D := pow_succ D (Nat.log D n)
  have hpow_pos : 0 < D ^ Nat.log D n := pow_pos (by omega) _
  have hr_le : uniformInternalCount D n ≤ D ^ Nat.log D n := by
    rw [hr_def, Nat.div_le_iff_le_mul_add_pred hD1_pos]
    have hmul : (D - 1) * D ^ Nat.log D n + D ^ Nat.log D n = D ^ Nat.log D n * D := by
      rw [Nat.sub_mul, one_mul, Nat.mul_comm D]
      have : D ^ Nat.log D n ≤ D ^ Nat.log D n * D := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hdm : (D - 1) * uniformInternalCount D n +
      (n - D ^ Nat.log D n + (D - 2)) % (D - 1) = n - D ^ Nat.log D n + (D - 2) :=
    hr_def ▸ Nat.div_add_mod (n - D ^ Nat.log D n + (D - 2)) (D - 1)
  have hmod_lt := Nat.mod_lt (n - D ^ Nat.log D n + (D - 2)) hD1_pos
  have hr_mul_comm : (D - 1) * uniformInternalCount D n =
      uniformInternalCount D n * (D - 1) := Nat.mul_comm _ _
  have hr_sub_mul : (uniformInternalCount D n - 1) * (D - 1) + (D - 1) =
      uniformInternalCount D n * (D - 1) := by
    calc
      (uniformInternalCount D n - 1) * (D - 1) + (D - 1) =
          (uniformInternalCount D n - 1 + 1) * (D - 1) := by ring
      _ = uniformInternalCount D n * (D - 1) := by rw [Nat.sub_add_cancel hr_ge1]
  have hdiv_lt : (uniformInternalCount D n - 1) * (D - 1) < n - D ^ Nat.log D n := by omega
  have hdiv_le : n - D ^ Nat.log D n ≤ uniformInternalCount D n * (D - 1) := by omega
  have hr_mul : uniformInternalCount D n * (D - 1) + uniformInternalCount D n =
      uniformInternalCount D n * D := by
    rw [Nat.mul_sub_one]
    have : uniformInternalCount D n ≤ uniformInternalCount D n * D :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hr1_mul : (uniformInternalCount D n - 1) * (D - 1) + uniformInternalCount D n =
      (uniformInternalCount D n - 1) * D + 1 := by
    rw [Nat.mul_sub_one]
    have : uniformInternalCount D n - 1 ≤ (uniformInternalCount D n - 1) * D :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨hgt_pow, hlt_pow, hr_ge1, hr_le, by omega, by omega, by omega⟩

private lemma sub_one_dvd_pow_sub_one (D j : ℕ) : (D - 1) ∣ (D ^ j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases eq_or_ne D 0 with rfl | hD0
    · simp
    · obtain ⟨q, hq⟩ := ih
      have hpow : 1 ≤ D ^ j := Nat.one_le_pow j D (Nat.pos_of_ne_zero hD0)
      have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD0
      refine ⟨q * D + 1, ?_⟩
      calc
        D ^ (j + 1) - 1 = (D ^ j - 1) * D + (D - 1) := by
          rw [pow_succ, Nat.sub_mul, one_mul]
          have : D ≤ D ^ j * D := Nat.le_mul_of_pos_left D hpow
          omega
        _ = ((D - 1) * q) * D + (D - 1) := by rw [hq]
        _ = (D - 1) * (q * D + 1) := by ring

private lemma c₀_eq_huffmanFirstMergeSize {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) :
    n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D =
      huffmanFirstMergeSize D n := by
  obtain ⟨hgt_pow, _, hr1, hrle, hc2, hcD, hsum⟩ := uniform_params_spec hD hn hnot
  set r := uniformInternalCount D n
  set c₀ := n - D ^ Nat.log D n + r - (r - 1) * D
  obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one D (Nat.log D n)
  have hpow1 : 1 ≤ D ^ Nat.log D n := Nat.one_le_pow _ D (by omega)
  have hrD : (r - 1) * D = (r - 1) * (D - 1) + (r - 1) := by
    calc
      (r - 1) * D = (r - 1) * ((D - 1) + 1) := by congr 1; omega
      _ = (r - 1) * (D - 1) + (r - 1) := by ring
  have hnat : n - c₀ = (D - 1) * (q + (r - 1)) := by
    have h1 : n - c₀ = (D ^ Nat.log D n - 1) + (r - 1) * (D - 1) := by omega
    rw [h1, hq, Nat.mul_add, Nat.mul_comm (r - 1) (D - 1)]
  refine eq_huffmanFirstMergeSize hD hn hc2 hcD ⟨((q + (r - 1) : ℕ) : ℤ), ?_⟩
  have hc_le : c₀ ≤ n := by omega
  zify [hc_le, show 1 ≤ D by omega] at hnat
  exact hnat

/-- Prefix-free codeword assignment for the quasi-uniform $D$-ary code tree. -/
def uniformLeafWord (D n : ℕ) (hD : 2 ≤ D) (hn : 2 ≤ n) (i : Fin n) : List (Fin D) :=
  if hpow : n = D ^ Nat.log D n then
    baseDWord D hD (Nat.log D n) (i.cast hpow)
  else
    let r := uniformInternalCount D n
    let c₀ := n - D ^ Nat.log D n + r - (r - 1) * D
    let L_m := D ^ Nat.log D n - r
    if h1 : i.1 < L_m then
      baseDWord D hD (Nat.log D n) ⟨i.1, by dsimp only [L_m] at h1; omega⟩
    else if h2 : i.1 < L_m + c₀ then
      baseDWord D hD (Nat.log D n) ⟨L_m, by
        have hr1 := (uniform_params_spec hD hn hpow).2.2.1
        have := Nat.one_le_pow (Nat.log D n) D (by omega)
        dsimp only [L_m, r]; omega⟩ ++
        [⟨i.1 - L_m, by
          have hcD := (uniform_params_spec hD hn hpow).2.2.2.2.2.1
          dsimp only [L_m, c₀, r] at h2 ⊢; omega⟩]
    else
      let off := i.1 - (L_m + c₀)
      let q := off / D
      let rem := off % D
      baseDWord D hD (Nat.log D n) ⟨L_m + 1 + q, by
        obtain ⟨_, _, _, hrle, _, _, hsum⟩ := uniform_params_spec hD hn hpow
        have hmul_comm : D * (uniformInternalCount D n - 1) =
            (uniformInternalCount D n - 1) * D := Nat.mul_comm _ _
        have hq_lt : q < uniformInternalCount D n - 1 := by
          dsimp only [q, off, L_m, c₀, r] at h1 h2 ⊢
          exact Nat.div_lt_of_lt_mul (by omega)
        dsimp only [L_m, r]; omega⟩ ++ [⟨rem, Nat.mod_lt _ (by omega)⟩]

/-- Every codeword of `uniformLeafWord D n hD hn` has length `uniformLengthSeq D n i`. -/
lemma uniformLeafWord_length (D n : ℕ) (hD : 2 ≤ D) (hn : 2 ≤ n) (i : Fin n) :
    (uniformLeafWord D n hD hn i).length = uniformLengthSeq D n i := by
  unfold uniformLeafWord uniformLengthSeq uniformShallowLeafCount
  dsimp only
  by_cases hpow : n = D ^ Nat.log D n
  · rw [dite_eq_left hpow, ite_eq_left hpow, ite_eq_left i.2, baseDWord_length]
  · rw [dite_eq_right hpow, ite_eq_right hpow]
    by_cases h1 : i.1 < D ^ Nat.log D n - uniformInternalCount D n
    · rw [dite_eq_left h1, ite_eq_left h1, baseDWord_length]
    · rw [dite_eq_right h1, ite_eq_right h1]
      split_ifs <;> simp only [List.length_append, baseDWord_length, List.length_singleton]

private lemma baseDWord_prefix_append_singleton_iff {D m : ℕ} (hD : 2 ≤ D)
    (k₁ k₂ : Fin (D ^ m)) (a : Fin D) :
    baseDWord D hD m k₁ <+: baseDWord D hD m k₂ ++ [a] ↔ k₁.1 = k₂.1 := by
  constructor
  · rintro ⟨t, ht⟩
    have ht_len : t.length = 1 := by
      have := congrArg List.length ht; simp at this; omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp ht_len
    have hdrop := congrArg List.dropLast ht
    simp only [List.dropLast_append_of_ne_nil (by simp : [b] ≠ []),
      List.dropLast_append_of_ne_nil (by simp : [a] ≠ []), List.dropLast_singleton,
      List.append_nil] at hdrop
    exact congrArg Fin.val (baseDWord_injective D hD m hdrop)
  · intro hk
    rw [Fin.ext hk]
    exact ⟨[a], rfl⟩

/-- The codeword assignment `uniformLeafWord D n hD hn` is prefix-free. -/
lemma uniformLeafWord_isPrefixFreeCode (D n : ℕ) (hD : 2 ≤ D) (hn : 2 ≤ n) :
    IsPrefixFreeCode (uniformLeafWord D n hD hn) := by
  refine isPrefixFreeCode_iff_forall_prefix.mpr fun i j hpref ↦ ?_
  by_contra hne
  have hij_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  unfold uniformLeafWord at hpref
  dsimp only at hpref
  by_cases hpow : n = D ^ Nat.log D n
  · simp only [dite_eq_left hpow] at hpref
    have hidx := congrArg Fin.val (baseDWord_injective D hD _ (hpref.eq_of_length (by simp)))
    exact hij_val hidx
  · simp only [dite_eq_right hpow] at hpref
    obtain ⟨_, _, hr1, hrle, hc2, hcD, hsum⟩ := uniform_params_spec hD hn hpow
    by_cases hi1 : i.1 < D ^ Nat.log D n - uniformInternalCount D n <;>
        by_cases hj1 : j.1 < D ^ Nat.log D n - uniformInternalCount D n
    · simp only [dite_eq_left hi1, dite_eq_left hj1] at hpref
      have hidx := congrArg Fin.val (baseDWord_injective D hD _ (hpref.eq_of_length (by simp)))
      dsimp at hidx; omega
    · simp only [dite_eq_left hi1, dite_eq_right hj1] at hpref
      by_cases hj2 : j.1 < (D ^ Nat.log D n - uniformInternalCount D n) +
          (n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D)
      · rw [dite_eq_left hj2] at hpref
        have hidx := (baseDWord_prefix_append_singleton_iff hD _ _ _).mp hpref
        dsimp at hidx; omega
      · rw [dite_eq_right hj2] at hpref
        have hidx := (baseDWord_prefix_append_singleton_iff hD _ _ _).mp hpref
        have hle : D ^ Nat.log D n - uniformInternalCount D n ≤ i.1 :=
          (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)).trans_eq hidx.symm
        omega
    · simp only [dite_eq_right hi1, dite_eq_left hj1] at hpref
      by_cases hi2 : i.1 < (D ^ Nat.log D n - uniformInternalCount D n) +
          (n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D)
      · rw [dite_eq_left hi2] at hpref
        have hlen := hpref.length_le; simp at hlen
      · rw [dite_eq_right hi2] at hpref
        have hlen := hpref.length_le; simp at hlen
    · simp only [dite_eq_right hi1, dite_eq_right hj1] at hpref
      by_cases hi2 : i.1 < (D ^ Nat.log D n - uniformInternalCount D n) +
          (n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D) <;>
          by_cases hj2 : j.1 < (D ^ Nat.log D n - uniformInternalCount D n) +
            (n - D ^ Nat.log D n + uniformInternalCount D n -
              (uniformInternalCount D n - 1) * D)
      · simp only [dite_eq_left hi2, dite_eq_left hj2] at hpref
        have hlast := congrArg List.getLast? (hpref.eq_of_length (by simp))
        simp only [List.getLast?_concat, Option.some.injEq] at hlast
        have hval := congrArg Fin.val hlast
        dsimp at hval; omega
      · simp only [dite_eq_left hi2, dite_eq_right hj2] at hpref
        have hdrop := congrArg List.dropLast (hpref.eq_of_length (by simp))
        simp only [List.dropLast_append_of_ne_nil (by simp : [_] ≠ []),
          List.dropLast_singleton, List.append_nil] at hdrop
        have hidx := congrArg Fin.val (baseDWord_injective D hD _ hdrop)
        have hle : D ^ Nat.log D n - uniformInternalCount D n + 1 ≤
            D ^ Nat.log D n - uniformInternalCount D n :=
          (Nat.le_add_right _ _).trans_eq hidx.symm
        omega
      · simp only [dite_eq_right hi2, dite_eq_left hj2] at hpref
        have hdrop := congrArg List.dropLast (hpref.eq_of_length (by simp))
        simp only [List.dropLast_append_of_ne_nil (by simp : [_] ≠ []),
          List.dropLast_singleton, List.append_nil] at hdrop
        have hidx := congrArg Fin.val (baseDWord_injective D hD _ hdrop)
        have hle : D ^ Nat.log D n - uniformInternalCount D n + 1 ≤
            D ^ Nat.log D n - uniformInternalCount D n :=
          (Nat.le_add_right _ _).trans_eq hidx
        omega
      · simp only [dite_eq_right hi2, dite_eq_right hj2] at hpref
        have heq := hpref.eq_of_length (by simp)
        have hdrop := congrArg List.dropLast heq
        have hlast := congrArg List.getLast? heq
        simp only [List.dropLast_append_of_ne_nil (by simp : [_] ≠ []),
          List.dropLast_singleton, List.append_nil, List.getLast?_concat,
          Option.some.injEq] at hdrop hlast
        have hq_eq :
            (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D))) / D =
            (j.1 - (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D))) / D := by
          have hidx := congrArg Fin.val (baseDWord_injective D hD _ hdrop)
          dsimp at hidx; omega
        have hr_eq :
            (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D))) % D =
            (j.1 - (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D))) % D := congrArg Fin.val hlast
        have hsub_eq :
            i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D)) =
            j.1 - (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D)) := by
          rw [← Nat.div_add_mod (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
            (n - D ^ Nat.log D n + uniformInternalCount D n -
              (uniformInternalCount D n - 1) * D))) D, hq_eq, hr_eq, Nat.div_add_mod]
        omega

/-- The quasi-uniform $D$-ary code tree on `n ≥ 2` leaves for `D ≥ 2`. -/
def uniformCodeTree (D n : ℕ) (hD : 2 ≤ D) (hn : 2 ≤ n) : CodeTree D n :=
  CodeTree.ofPrefixFreeCode (by omega : 1 ≤ n)
    (uniformLeafWord D n hD hn) (uniformLeafWord_isPrefixFreeCode D n hD hn)

@[simp]
lemma uniformCodeTree_leaf (D n : ℕ) (hD : 2 ≤ D) (hn : 2 ≤ n) (i : Fin n) :
    (uniformCodeTree D n hD hn).leaf i = uniformLeafWord D n hD hn i := rfl

/-- The quasi-uniform codeword length sequence `uniformLengthSeq D n` is monotone. -/
lemma monotone_uniformLengthSeq (D n : ℕ) : Monotone (uniformLengthSeq D n) := by
  intro i j hij; dsimp only [uniformLengthSeq]; split_ifs <;> omega

/-- The length sequence of `uniformCodeTree D n hD hn` equals `uniformLengthSeq D n`. -/
lemma uniformCodeTree_lengthSeq (D n : ℕ) (hD : 2 ≤ D) (hn : 2 ≤ n) :
    (uniformCodeTree D n hD hn).lengthSeq = uniformLengthSeq D n := by
  have hlen_pt : ∀ i : Fin n,
      ((uniformCodeTree D n hD hn).leaf i).length = uniformLengthSeq D n i :=
    uniformLeafWord_length D n hD hn
  have huniq := Tuple.unique_monotone (f := uniformLengthSeq D n) (σ := Equiv.refl _)
    (monotone_uniformLengthSeq D n) (Tuple.monotone_sort (uniformLengthSeq D n))
  ext idx
  change ((uniformCodeTree D n hD hn).leaf
    (Tuple.sort (fun i ↦ ((uniformCodeTree D n hD hn).leaf i).length) idx)).length =
    uniformLengthSeq D n idx
  simp_rw [hlen_pt]
  exact (congrFun huniq idx).symm

/-! ### Structural and node-probability helpers for $T_U$ when $n \neq D^m$ -/

private lemma card_fin_tail_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.1)).card = k := by
  have hbij : Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.1) =
      (Finset.range k).attach.image
        (fun a ↦ (⟨n - k + a.1, by have := Finset.mem_range.mp a.2; omega⟩ : Fin n)) := by
    ext i
    have hi := i.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro h; exact ⟨i.1 - (n - k), by omega, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨s, hs, rfl⟩; dsimp; omega
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
    have := congrArg Fin.val h; dsimp at this; omega))]
  simp

private lemma uniform_div_lt {D a b : ℕ} (h : a < b * D) : a / D < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm D b ▸ h)

private def uniformLeafPrefixIdx {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (i : Fin n) : Fin (D ^ Nat.log D n) :=
  if h1 : i.1 < D ^ Nat.log D n - uniformInternalCount D n then ⟨i.1, by omega⟩
  else if h2 : i.1 < D ^ Nat.log D n - uniformInternalCount D n +
      (n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D) then
    ⟨D ^ Nat.log D n - uniformInternalCount D n, by
      have hr1 := (uniform_params_spec hD hn hnot).2.2.1
      have := Nat.one_le_pow (Nat.log D n) D (by omega)
      omega⟩
  else
    ⟨D ^ Nat.log D n - uniformInternalCount D n + 1 +
        (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
          (n - D ^ Nat.log D n + uniformInternalCount D n -
            (uniformInternalCount D n - 1) * D))) / D, by
      obtain ⟨_, _, _, hrle, _, _, hsum⟩ := uniform_params_spec hD hn hnot
      have hq_lt :
          (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
            (n - D ^ Nat.log D n + uniformInternalCount D n -
              (uniformInternalCount D n - 1) * D))) / D < uniformInternalCount D n - 1 :=
        uniform_div_lt (by omega)
      omega⟩

private lemma uniformLeafPrefixIdx_monotone {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) :
    Monotone (uniformLeafPrefixIdx hD hn hnot) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := hij
  unfold uniformLeafPrefixIdx
  split_ifs with hi1 hj1 hj2 hi2 hj1 hj2 hj1 hj2
  · exact Fin.le_def.mpr hij'
  · exact Fin.le_def.mpr (by dsimp; exact Nat.le_of_lt hi1)
  · exact Fin.le_def.mpr (by
      dsimp
      exact Nat.le_trans (Nat.le_of_lt hi1) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
  · omega
  · exact le_rfl
  · exact Fin.le_def.mpr (by dsimp; exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
  · omega
  · omega
  · apply Fin.le_def.mpr; dsimp
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right hij' _)) _

private lemma uniformCodeTree_leaf_lt {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (i : Fin n)
    (hi : i.1 < D ^ Nat.log D n - uniformInternalCount D n) :
    (uniformCodeTree D n hD hn).leaf i =
      baseDWord D hD (Nat.log D n) (uniformLeafPrefixIdx hD hn hnot i) := by
  change uniformLeafWord D n hD hn i = _
  unfold uniformLeafWord uniformLeafPrefixIdx; dsimp only
  rw [dite_eq_right hnot, dite_eq_left hi, dite_eq_left hi]

private lemma uniformCodeTree_leaf_ge {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (i : Fin n)
    (hi : D ^ Nat.log D n - uniformInternalCount D n ≤ i.1) :
    ∃ a : Fin D, (uniformCodeTree D n hD hn).leaf i =
      baseDWord D hD (Nat.log D n) (uniformLeafPrefixIdx hD hn hnot i) ++ [a] := by
  change ∃ a : Fin D, uniformLeafWord D n hD hn i = _
  unfold uniformLeafWord uniformLeafPrefixIdx; dsimp only
  have hnot_lt : ¬ i.1 < D ^ Nat.log D n - uniformInternalCount D n := by omega
  rw [dite_eq_right hnot, dite_eq_right hnot_lt, dite_eq_right hnot_lt]
  split_ifs <;> exact ⟨_, rfl⟩

private lemma baseDWord_prefix_uniformCodeTree_leaf_iff {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (k : Fin (D ^ Nat.log D n)) (i : Fin n) :
    baseDWord D hD (Nat.log D n) k <+: (uniformCodeTree D n hD hn).leaf i ↔
      uniformLeafPrefixIdx hD hn hnot i = k := by
  by_cases hi : i.1 < D ^ Nat.log D n - uniformInternalCount D n
  · rw [uniformCodeTree_leaf_lt hD hn hnot i hi]
    exact ⟨fun hp ↦ (baseDWord_injective D hD _ (hp.eq_of_length (by simp))).symm,
      fun h ↦ h ▸ List.prefix_refl _⟩
  · obtain ⟨a, ha⟩ := uniformCodeTree_leaf_ge hD hn hnot i (by omega)
    rw [ha, baseDWord_prefix_append_singleton_iff hD, Fin.ext_iff, eq_comm]

/-- Every node of $T_U$ has length at most $\lfloor \log_D n \rfloor + 1$. -/
lemma uniformCodeTree_node_length_le {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {w : List (Fin D)} (hw : w ∈ (uniformCodeTree D n hD hn).nodes) :
    w.length ≤ Nat.log D n + 1 := by
  rw [uniformCodeTree, CodeTree.mem_ofPrefixFreeCode_nodes] at hw
  obtain ⟨i, hi⟩ := hw
  have hlen := hi.length_le
  rw [uniformLeafWord_length] at hlen
  dsimp only [uniformLengthSeq] at hlen
  split_ifs at hlen <;> omega

/-- Every word of length at most $m$ is a prefix of some `baseDWord D hD m k`. -/
lemma exists_baseDWord_prefix_of_le {D m : ℕ} (hD : 2 ≤ D) {w : List (Fin D)}
    (hwm : w.length ≤ m) :
    ∃ k : Fin (D ^ m), w <+: baseDWord D hD m k := by
  have hlt1 := baseDVal_lt D hD w
  have hpow_eq : D ^ w.length * D ^ (m - w.length) = D ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hwm]
  have hpos : 0 < D ^ (m - w.length) := pow_pos (by omega) _
  have hmul : (baseDVal D w + 1) * D ^ (m - w.length) ≤ D ^ m := by
    calc
      (baseDVal D w + 1) * D ^ (m - w.length) ≤
          D ^ w.length * D ^ (m - w.length) := Nat.mul_le_mul_right _ hlt1
      _ = D ^ m := hpow_eq
  have hadd : (baseDVal D w + 1) * D ^ (m - w.length) =
      baseDVal D w * D ^ (m - w.length) + D ^ (m - w.length) := by ring
  let k : Fin (D ^ m) := ⟨baseDVal D w * D ^ (m - w.length), by omega⟩
  refine ⟨k, ?_⟩
  rw [(baseDWord_baseDVal D hD w).symm]
  exact (baseDWord_prefix_iff D hD hwm _ k).mpr ⟨le_rfl, by dsimp [k]; omega⟩

/-- Every word of length at most $\lfloor \log_D n \rfloor$ belongs to the node set of $T_U$
when $n \neq D^{\lfloor \log_D n \rfloor}$. -/
lemma mem_uniformCodeTree_nodes_of_le {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) {w : List (Fin D)} (hwm : w.length ≤ Nat.log D n) :
    w ∈ (uniformCodeTree D n hD hn).nodes := by
  obtain ⟨_, _, hr1, hrle, hc2, hcD, hsum⟩ := uniform_params_spec hD hn hnot
  obtain ⟨k₀, hw_pref⟩ := exists_baseDWord_prefix_of_le hD hwm
  have hex_i : ∃ i : Fin n, uniformLeafPrefixIdx hD hn hnot i = k₀ := by
    by_cases hk1 : k₀.1 < D ^ Nat.log D n - uniformInternalCount D n
    · refine ⟨⟨k₀.1, by omega⟩, Fin.ext ?_⟩
      unfold uniformLeafPrefixIdx; rw [dite_eq_left hk1]
    · by_cases hk2 : k₀.1 = D ^ Nat.log D n - uniformInternalCount D n
      · refine ⟨⟨D ^ Nat.log D n - uniformInternalCount D n, by omega⟩, Fin.ext ?_⟩
        unfold uniformLeafPrefixIdx
        rw [dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
        exact hk2.symm
      · let q := k₀.1 - (D ^ Nat.log D n - uniformInternalCount D n + 1)
        have hq_lt : q < uniformInternalCount D n - 1 := by dsimp [q]; omega
        have hqD_lt : q * D < (uniformInternalCount D n - 1) * D :=
          Nat.mul_lt_mul_of_pos_right hq_lt (by omega)
        refine ⟨⟨D ^ Nat.log D n - uniformInternalCount D n +
            (n - D ^ Nat.log D n + uniformInternalCount D n -
              (uniformInternalCount D n - 1) * D) + q * D, by omega⟩, Fin.ext ?_⟩
        unfold uniformLeafPrefixIdx
        rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]; dsimp
        have hsub :
            D ^ Nat.log D n - uniformInternalCount D n +
                (n - D ^ Nat.log D n + uniformInternalCount D n -
                  (uniformInternalCount D n - 1) * D) + q * D -
              (D ^ Nat.log D n - uniformInternalCount D n +
                (n - D ^ Nat.log D n + uniformInternalCount D n -
                  (uniformInternalCount D n - 1) * D)) = q * D := by omega
        rw [hsub, Nat.mul_div_cancel _ (by omega)]; dsimp [q]; omega
  obtain ⟨i, rfl⟩ := hex_i
  rw [uniformCodeTree, CodeTree.mem_ofPrefixFreeCode_nodes]
  exact ⟨i, hw_pref.trans ((baseDWord_prefix_uniformCodeTree_leaf_iff hD hn hnot _ i).mpr rfl)⟩

/-- Any node of $T_U$ of length $\lfloor \log_D n \rfloor + 1$ is a leaf of $T_U$. -/
lemma uniformCodeTree_isLeaf_of_length_eq {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {w : List (Fin D)} (hw : w ∈ (uniformCodeTree D n hD hn).nodes)
    (hlen : w.length = Nat.log D n + 1) :
    (uniformCodeTree D n hD hn).isLeaf w := by
  refine ⟨hw, fun a ha ↦ ?_⟩
  have := uniformCodeTree_node_length_le hD hn ha
  simp only [List.length_append, List.length_singleton] at this; omega

private lemma uniformCodeTree_nodeProb_baseDWord {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (k : Fin (D ^ Nat.log D n)) :
    let m := Nat.log D n
    let r := uniformInternalCount D n
    let c₀ := n - D ^ m + r - (r - 1) * D
    let L_m := D ^ m - r
    (uniformCodeTree D n hD hn).nodeProb (@SortedProbDist.uniform n ⟨by omega⟩)
      (baseDWord D hD m k) =
      (if k.1 < L_m then (1 : ℝ) else if k.1 = L_m then (c₀ : ℝ) else (D : ℝ)) * (n : ℝ)⁻¹ := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, _, hr1, hrle, hc2, hcD, hsum⟩ := uniform_params_spec hD hn hnot
  rw [CodeTree.nodeProb_def]
  simp_rw [baseDWord_prefix_uniformCodeTree_leaf_iff hD hn hnot]
  split_ifs with hk1 hk2
  · have hfilt : Finset.univ.filter (fun i : Fin n ↦ uniformLeafPrefixIdx hD hn hnot i = k) =
        {⟨k.1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      unfold uniformLeafPrefixIdx
      by_cases hi1 : i.1 < D ^ Nat.log D n - uniformInternalCount D n
      · rw [dite_eq_left hi1]
      · by_cases hi2 : i.1 < D ^ Nat.log D n - uniformInternalCount D n +
            (n - D ^ Nat.log D n + uniformInternalCount D n -
              (uniformInternalCount D n - 1) * D)
        · rw [dite_eq_right hi1, dite_eq_left hi2]; dsimp; omega
        · rw [dite_eq_right hi1, dite_eq_right hi2]; dsimp
          exact ⟨fun h ↦ absurd ((Nat.le_trans (Nat.le_succ _)
            (Nat.le_add_right _ _)).trans_eq h) (by omega), fun h ↦ absurd h (by omega)⟩
    rw [hfilt, Finset.sum_singleton, SortedProbDist.uniform_apply, one_mul]
  · have hfilt : Finset.univ.filter (fun i : Fin n ↦ uniformLeafPrefixIdx hD hn hnot i = k) =
        (Finset.range (n - D ^ Nat.log D n + uniformInternalCount D n -
            (uniformInternalCount D n - 1) * D)).attach.image
          (fun a ↦ (⟨D ^ Nat.log D n - uniformInternalCount D n + a.1, by
            have := Finset.mem_range.mp a.2; omega⟩ : Fin n)) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_attach, Subtype.exists, Finset.mem_range,
        Fin.ext_iff]
      unfold uniformLeafPrefixIdx
      by_cases hi1 : i.1 < D ^ Nat.log D n - uniformInternalCount D n
      · rw [dite_eq_left hi1]; dsimp
        exact ⟨fun h ↦ by omega, fun ⟨_, _, _⟩ ↦ by omega⟩
      · by_cases hi2 : i.1 < D ^ Nat.log D n - uniformInternalCount D n +
            (n - D ^ Nat.log D n + uniformInternalCount D n -
              (uniformInternalCount D n - 1) * D)
        · rw [dite_eq_right hi1, dite_eq_left hi2]; dsimp
          exact ⟨fun _ ↦ ⟨i.1 - (D ^ Nat.log D n - uniformInternalCount D n), by omega, by omega⟩,
            fun _ ↦ hk2.symm⟩
        · rw [dite_eq_right hi1, dite_eq_right hi2]; dsimp
          exact ⟨fun h ↦ absurd ((Nat.le_add_right _ _).trans_eq h) (by omega),
            fun ⟨_, _, _⟩ ↦ by omega⟩
    rw [hfilt]
    simp only [SortedProbDist.uniform_apply]
    rw [Finset.sum_const, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_attach, Finset.card_range,
      nsmul_eq_mul]
  · let q := k.1 - (D ^ Nat.log D n - uniformInternalCount D n + 1)
    have hq_lt : q < uniformInternalCount D n - 1 := by dsimp [q]; omega
    have hqD_add : q * D + D ≤ (uniformInternalCount D n - 1) * D := by
      simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right D hq_lt
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ uniformLeafPrefixIdx hD hn hnot i = k) =
        (Finset.range D).attach.image
          (fun a ↦ (⟨D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D) + q * D + a.1, by
            have := Finset.mem_range.mp a.2; omega⟩ : Fin n)) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_attach, Subtype.exists, Finset.mem_range,
        Fin.ext_iff]
      unfold uniformLeafPrefixIdx
      split_ifs with hi1 hi2 <;> dsimp
      · omega
      · omega
      · constructor
        · intro heq
          have hdiv_mod := Nat.div_add_mod
            (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D))) D
          have hrem_lt := Nat.mod_lt
            (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D))) (by omega : 0 < D)
          refine ⟨_, hrem_lt, ?_⟩
          have hq_eq :
              (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
                (n - D ^ Nat.log D n + uniformInternalCount D n -
                  (uniformInternalCount D n - 1) * D))) / D = q := by
            dsimp [q]; omega
          rw [hq_eq, Nat.mul_comm D q] at hdiv_mod; omega
        · rintro ⟨a, ha, hi_eq⟩
          have hsub :
              i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
                (n - D ^ Nat.log D n + uniformInternalCount D n -
                  (uniformInternalCount D n - 1) * D)) = a + D * q := by
            rw [Nat.mul_comm D q]; omega
          have hdiv :
              (i.1 - (D ^ Nat.log D n - uniformInternalCount D n +
                (n - D ^ Nat.log D n + uniformInternalCount D n -
                  (uniformInternalCount D n - 1) * D))) / D = q := by
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
          rw [hdiv]; dsimp [q]; omega
    rw [hfilt]
    simp only [SortedProbDist.uniform_apply]
    rw [Finset.sum_const, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_attach, Finset.card_range,
      nsmul_eq_mul]

private lemma exists_levelProbDist_of_ne_pow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) :
    let m := Nat.log D n
    let T := uniformCodeTree D n hD hn
    let U := @SortedProbDist.uniform n ⟨by omega⟩
    ∃ Q : SortedProbDist (D ^ m),
      (∀ i : Fin (D ^ m), 0 < Q i) ∧
      (∀ i : Fin (D ^ m), (n : ℝ)⁻¹ ≤ Q i) ∧
      Q ⟨0, pow_pos (by omega) m⟩ ≤ (D : ℝ) * (n : ℝ)⁻¹ ∧
      (∀ w : List (Fin D), w.length ≤ m → T.nodeProb U w = (fullCodeTree D m hD).nodeProb Q w) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, _, hr1, hrle, hc2, hcD, hsum⟩ := uniform_params_spec hD hn hnot
  let T := uniformCodeTree D n hD hn
  let U := @SortedProbDist.uniform n ⟨by omega⟩
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hc_ge1 : (1 : ℝ) ≤
      ((n - D ^ Nat.log D n + uniformInternalCount D n -
        (uniformInternalCount D n - 1) * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤
      n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D)
  have hc_leD :
      ((n - D ^ Nat.log D n + uniformInternalCount D n -
        (uniformInternalCount D n - 1) * D : ℕ) : ℝ) ≤ D := by exact_mod_cast hcD
  let qBase : Fin (D ^ Nat.log D n) → ℝ :=
    fun k ↦ (uniformCodeTree D n hD hn).nodeProb (@SortedProbDist.uniform n ⟨by omega⟩)
      (baseDWord D hD (Nat.log D n) k)
  have hqBase_eq : ∀ k : Fin (D ^ Nat.log D n), qBase k =
      (if k.1 < D ^ Nat.log D n - uniformInternalCount D n then (1 : ℝ)
       else if k.1 = D ^ Nat.log D n - uniformInternalCount D n then
         ((n - D ^ Nat.log D n + uniformInternalCount D n -
           (uniformInternalCount D n - 1) * D : ℕ) : ℝ)
       else (D : ℝ)) * (n : ℝ)⁻¹ :=
    fun k ↦ uniformCodeTree_nodeProb_baseDWord hD hn hnot k
  have hqBase_bounds : ∀ k : Fin (D ^ Nat.log D n),
      (n : ℝ)⁻¹ ≤ qBase k ∧ qBase k ≤ (D : ℝ) * (n : ℝ)⁻¹ := by
    intro k; rw [hqBase_eq]; split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩
  have hqBase_mono : Monotone qBase := by
    intro k₁ k₂ hle
    have hle' : k₁.1 ≤ k₂.1 := hle
    rw [hqBase_eq, hqBase_eq]
    split_ifs <;> first | omega | nlinarith
  let prefIdx := uniformLeafPrefixIdx hD hn hnot
  have hsum_qBase : ∑ k : Fin (D ^ Nat.log D n), qBase k = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin (D ^ Nat.log D n))))
      (g := prefIdx) (f := U) (fun _ _ ↦ Finset.mem_univ _)
    rw [U.sum_eq_one] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [qBase]; rw [CodeTree.nodeProb_def]
    simp_rw [baseDWord_prefix_uniformCodeTree_leaf_iff hD hn hnot]
    rfl
  let Q : SortedProbDist (D ^ Nat.log D n) :=
    { toFun := fun i ↦ qBase i.rev
      nonneg := fun i ↦ (hinv_pos.trans_le (hqBase_bounds i.rev).1).le
      sum_eq_one := by
        simpa [Fin.revPerm_apply] using (Equiv.sum_comp Fin.revPerm qBase).trans hsum_qBase
      antitone := fun i j hij ↦ hqBase_mono (Fin.rev_le_rev.mpr hij) }
  refine ⟨Q, fun i ↦ hinv_pos.trans_le (hqBase_bounds i.rev).1,
    fun i ↦ (hqBase_bounds i.rev).1, (hqBase_bounds _).2, fun w hwm ↦ ?_⟩
  rw [(fullCodeTree D (Nat.log D n) hD).nodeProb_def, CodeTree.nodeProb_def]
  have hrev_sum :
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (D ^ Nat.log D n) ↦ w <+: (fullCodeTree D (Nat.log D n) hD).leaf i), Q i =
      ∑ k ∈ Finset.univ.filter
        (fun k : Fin (D ^ Nat.log D n) ↦ w <+: baseDWord D hD (Nat.log D n) k), qBase k := by
    refine Finset.sum_nbij (fun i : Fin (D ^ Nat.log D n) ↦ i.rev) ?_ ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [fullCodeTree_leaf] using (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact Fin.rev_injective h
    · intro k hk
      refine ⟨k.rev, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        Fin.rev_rev k⟩
      simpa [fullCodeTree_leaf, Fin.rev_rev] using (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
    · intro _ _; rfl
  rw [hrev_sum]
  have hw_pref_iff : ∀ j : Fin n,
      w <+: (uniformCodeTree D n hD hn).leaf j ↔
        w <+: baseDWord D hD (Nat.log D n) (prefIdx j) := by
    intro j
    by_cases hj : j.1 < D ^ Nat.log D n - uniformInternalCount D n
    · rw [uniformCodeTree_leaf_lt hD hn hnot j hj]
    · obtain ⟨a, ha⟩ := uniformCodeTree_leaf_ge hD hn hnot j (by omega)
      rw [ha]
      constructor
      · intro hp
        rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append _ [a]) with h1 | h2
        · exact h1
        · have hlen := h2.length_le
          rw [baseDWord_length] at hlen
          have hlen_eq : w.length = Nat.log D n := by omega
          exact (h2.eq_of_length (by rw [baseDWord_length, hlen_eq])).symm ▸ List.prefix_refl _
      · intro hp; exact hp.trans ⟨[a], rfl⟩
  have hfib_w := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun j : Fin n ↦ w <+: (uniformCodeTree D n hD hn).leaf j))
    (t := Finset.univ.filter
      (fun k : Fin (D ^ Nat.log D n) ↦ w <+: baseDWord D hD (Nat.log D n) k))
    (g := prefIdx) (f := U) (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hw_pref_iff j).mp hj)
  rw [← hfib_w]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  dsimp only [qBase]; rw [CodeTree.nodeProb_def]
  simp_rw [baseDWord_prefix_uniformCodeTree_leaf_iff hD hn hnot]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(hw_pref_iff j).mpr (by
    dsimp only [prefIdx]; rw [h]; exact (Finset.mem_filter.mp hk).2), h⟩⟩

/-! ### Theorem 2 and Optimality of $T_U$ -/

private lemma relabelLeaves_nodeProb_eq {D n : ℕ} (T : CodeTree D n) (σ : Fin n ≃ Fin n)
    {P : SortedProbDist n} (hP : ∀ i : Fin n, P (σ i) = P i) (v : List (Fin D)) :
    (T.relabelLeaves σ).nodeProb P v = T.nodeProb P v := by
  rw [CodeTree.nodeProb_def, CodeTree.nodeProb_def]
  refine Finset.sum_nbij σ ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_ (fun i _ ↦ (hP i).symm)
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [CodeTree.relabelLeaves_leaf] using (Finset.mem_filter.mp hi).2
  · intro j hj
    refine ⟨σ.symm j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
      σ.apply_symm_apply j⟩
    simpa [CodeTree.relabelLeaves_leaf] using (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2

private lemma isHuffmanTree_relabelLeaves_of_eq {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {T : CodeTree D n} {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    (hT : IsHuffmanTree T P) (σ : Fin n ≃ Fin n) (hP : ∀ i : Fin n, P (σ i) = P i) :
    IsHuffmanTree (T.relabelLeaves σ) P := by
  obtain ⟨hP1, hP2, hP3⟩ := (isHuffmanTree_iff_properties hD hn hP_pos T).mp hT
  have hprob : ∀ v, (T.relabelLeaves σ).nodeProb P v = T.nodeProb P v :=
    relabelLeaves_nodeProb_eq T σ hP
  refine isHuffmanTree_of_properties hD hn hP_pos ?_ ?_ ?_
  · intro u hu v hv hlt; rw [hprob u, hprob v]; exact hP1 u hu v hv hlt
  · obtain ⟨u, hu_mem, hu_int, hu_len, hu_card, hu_mult, hothers⟩ := hP2
    refine ⟨u, hu_mem, hu_int, hu_len, hu_card, ?_, hothers⟩
    rw [CodeTree.relabelLeaves_children]
    have hmap : (T.children u).val.map ((T.relabelLeaves σ).nodeProb P) =
        (T.children u).val.map (T.nodeProb P) :=
      Multiset.map_congr rfl fun w _ ↦ hprob w
    exact hmap.trans hu_mult
  · intro l; obtain ⟨L, hnd, hmem, hpair, hsib⟩ := hP3 l
    refine ⟨L, hnd, hmem, hpair.imp fun huv ↦ ?_, hsib⟩
    rw [hprob _, hprob _]; exact huv

private lemma isHuffmanTree_uniformCodeTree_of_pow {D m : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ D ^ m) :
    IsHuffmanTree (uniformCodeTree D (D ^ m) hD hn)
      (@SortedProbDist.uniform (D ^ m) ⟨by omega⟩) := by
  have : NeZero (D ^ m) := ⟨by omega⟩
  let U := @SortedProbDist.uniform (D ^ m) ⟨by omega⟩
  have hU_pos : ∀ i : Fin (D ^ m), 0 < U i := fun _ ↦ by
    simp only [U, SortedProbDist.uniform_apply]; positivity
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, pow_zero] at hn; omega
  have hle_pow : D ≤ D ^ m := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm_ge1
  have hbase : IsHuffmanTree (fullCodeTree D m hD) U :=
    fullCodeTree_isHuffmanTree_of_tail_ge hD hm_ge1 hU_pos (by
      simp only [U, SortedProbDist.uniform_apply, Finset.sum_const,
        card_fin_tail_eq hle_pow, nsmul_eq_mul]
      have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
      have hnonneg : (0 : ℝ) ≤ ((D ^ m : ℕ) : ℝ)⁻¹ := by positivity
      nlinarith)
  have hleaf_eq : ∀ i : Fin (D ^ m),
      uniformLeafWord D (D ^ m) hD hn i = baseDWord D hD m i := fun i ↦ by
    have hlog : Nat.log D (D ^ m) = m := Nat.log_pow (by omega) m
    have hpow : D ^ m = D ^ Nat.log D (D ^ m) := by rw [hlog]
    unfold uniformLeafWord; dsimp only; rw [dite_eq_left hpow]
    exact baseDWord_eq_of_length_eq hD hlog _ _ rfl
  have heq_tree : uniformCodeTree D (D ^ m) hD hn =
      (fullCodeTree D m hD).relabelLeaves (Fin.revPerm) := by
    refine CodeTree.ext ?_ ?_
    · ext w
      simp only [uniformCodeTree, CodeTree.mem_ofPrefixFreeCode_nodes,
        CodeTree.relabelLeaves_nodes, mem_fullCodeTree_nodes_iff]
      constructor
      · rintro ⟨i, hi⟩
        have hlen := hi.length_le
        rw [hleaf_eq i, baseDWord_length] at hlen; exact hlen
      · intro hwm
        obtain ⟨idx, hpref⟩ := exists_baseDWord_prefix_of_le hD hwm
        refine ⟨idx, ?_⟩
        rwa [hleaf_eq idx]
    · refine Function.Embedding.ext fun i ↦ ?_
      simp [uniformCodeTree, CodeTree.ofPrefixFreeCode_leaf, hleaf_eq i]
  rw [heq_tree]
  exact isHuffmanTree_relabelLeaves_of_eq hD hn hU_pos hbase Fin.revPerm (fun _ ↦ rfl)

/-- For every $D \ge 2$ and $n \ge 2$, the quasi-uniform tree `uniformCodeTree D n hD hn` is a
Huffman tree for the uniform distribution $U_n$. -/
theorem isHuffmanTree_uniformCodeTree (D n : ℕ) (hD : 2 ≤ D) (hn : 2 ≤ n) :
    IsHuffmanTree (uniformCodeTree D n hD hn) (@SortedProbDist.uniform n ⟨by omega⟩) := by
  by_cases hpow : n = D ^ Nat.log D n
  · generalize Nat.log D n = m at hpow
    subst hpow
    exact isHuffmanTree_uniformCodeTree_of_pow hD hn
  · have : NeZero n := ⟨by omega⟩
    let U := @SortedProbDist.uniform n ⟨by omega⟩
    have hU_pos : ∀ i : Fin n, 0 < U i := fun _ ↦ by
      simp only [U, SortedProbDist.uniform_apply]; positivity
    obtain ⟨_, _, hr1, hrle, hc2, hcD, hsum_n⟩ := uniform_params_spec hD hn hpow
    let T := uniformCodeTree D n hD hn
    let prefIdx := uniformLeafPrefixIdx hD hn hpow
    have hc₀_merge :
        n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D =
          huffmanFirstMergeSize D n := c₀_eq_huffmanFirstMergeSize hD hn hpow
    obtain ⟨Q, hQ_pos, hQ_ge, hQ0_le, hprob_eq⟩ := exists_levelProbDist_of_ne_pow hD hn hpow
    let T₀ := fullCodeTree D (Nat.log D n) hD
    have hT₀_props : HasLevelProperty T₀ Q ∧ HasSiblingProperty T₀ Q := by
      by_cases hm0 : Nat.log D n = 0
      · refine ⟨?_, ?_⟩
        · intro u hu v hv hlt
          have hu0 := (mem_fullCodeTree_nodes_iff D (Nat.log D n) hD u).mp hu
          have hv0 := (mem_fullCodeTree_nodes_iff D (Nat.log D n) hD v).mp hv
          omega
        · intro l
          by_cases hl0 : l = 0
          · subst hl0
            refine ⟨[[]], List.nodup_singleton _, ?_, List.pairwise_singleton _ _, ?_⟩
            · intro w; rw [List.mem_singleton, mem_fullCodeTree_nodes_iff, hm0]; simp
            · intro i j k hij hjk _
              have hi : i.1 < 1 := by simp
              have hj : j.1 < 1 := by simp
              exact (Fin.ext (by omega) : j = i) ▸ rfl
          · refine ⟨[], List.nodup_nil, ?_, List.Pairwise.nil, fun i ↦ Fin.elim0 i⟩
            intro w; rw [mem_fullCodeTree_nodes_iff]; simp only [List.not_mem_nil, false_iff]; omega
      · have hm_ge1 : 1 ≤ Nat.log D n := by omega
        have hDm_ge2 : 2 ≤ D ^ Nat.log D n := by
          calc 2 ≤ D := hD
            _ = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ Nat.log D n := Nat.pow_le_pow_right (by omega) hm_ge1
        have hle_pow : D ≤ D ^ Nat.log D n := by
          calc D = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ Nat.log D n := Nat.pow_le_pow_right (by omega) hm_ge1
        have htail : Q ⟨0, pow_pos (by omega) _⟩ ≤
            ∑ j ∈ Finset.univ.filter
              (fun i : Fin (D ^ Nat.log D n) ↦ D ^ Nat.log D n - D ≤ i.1), Q j := by
          have hsum_ge : (D : ℝ) * (n : ℝ)⁻¹ ≤
              ∑ j ∈ Finset.univ.filter
                (fun i : Fin (D ^ Nat.log D n) ↦ D ^ Nat.log D n - D ≤ i.1), Q j := by
            calc
              (D : ℝ) * (n : ℝ)⁻¹ =
                  ∑ _j ∈ Finset.univ.filter
                    (fun i : Fin (D ^ Nat.log D n) ↦ D ^ Nat.log D n - D ≤ i.1),
                    (n : ℝ)⁻¹ := by
                rw [Finset.sum_const, card_fin_tail_eq hle_pow, nsmul_eq_mul]
              _ ≤ ∑ j ∈ Finset.univ.filter
                  (fun i : Fin (D ^ Nat.log D n) ↦ D ^ Nat.log D n - D ≤ i.1), Q j :=
                Finset.sum_le_sum fun j _ ↦ hQ_ge j
          exact hQ0_le.trans hsum_ge
        have hh := (isHuffmanTree_iff_properties hD hDm_ge2 hQ_pos T₀).mp
          (fullCodeTree_isHuffmanTree_of_tail_ge hD hm_ge1 hQ_pos htail)
        exact ⟨hh.1, hh.2.2⟩
    have hP1 : HasLevelProperty T U := by
      intro u hu v hv hlt
      have hv_le : v.length ≤ Nat.log D n + 1 := uniformCodeTree_node_length_le hD hn hv
      by_cases hvm : v.length ≤ Nat.log D n
      · have hu₀ : u ∈ T₀.nodes :=
          (mem_fullCodeTree_nodes_iff D (Nat.log D n) hD u).mpr (by omega)
        have hv₀ : v ∈ T₀.nodes :=
          (mem_fullCodeTree_nodes_iff D (Nat.log D n) hD v).mpr hvm
        rw [hprob_eq u (by omega), hprob_eq v hvm]
        exact hT₀_props.1 u hu₀ v hv₀ hlt
      · obtain ⟨iv, rfl⟩ :=
          (T.isLeaf_iff_mem_range).mp (uniformCodeTree_isLeaf_of_length_eq hD hn hv (by omega))
        obtain ⟨iu, hpref_u⟩ := T.exists_leaf_prefix hu
        rw [T.nodeProb_leaf]
        calc U iv = (n : ℝ)⁻¹ := rfl
          _ = U iu := rfl
          _ = T.nodeProb U (T.leaf iu) := (T.nodeProb_leaf U iu).symm
          _ ≤ T.nodeProb U u := T.nodeProb_le_of_prefix U hpref_u
    have hmax : T.maxLevel = Nat.log D n + 1 := by
      refine le_antisymm (Finset.sup_le fun w hw ↦ uniformCodeTree_node_length_le hD hn hw) ?_
      obtain ⟨a₀, ha₀⟩ := uniformCodeTree_leaf_ge hD hn hpow
        ⟨D ^ Nat.log D n - uniformInternalCount D n, by omega⟩ le_rfl
      calc
        Nat.log D n + 1 =
            (T.leaf ⟨D ^ Nat.log D n - uniformInternalCount D n, by omega⟩).length := by
          rw [ha₀]; simp
        _ ≤ T.maxLevel := T.length_le_maxLevel (T.leaf_isLeaf _).1
    have hP2 : HasMaxLevelSiblingProperty T U := by
      let u₀ := baseDWord D hD (Nat.log D n)
        ⟨D ^ Nat.log D n - uniformInternalCount D n, by omega⟩
      have hu₀_mem : u₀ ∈ T.nodes := mem_uniformCodeTree_nodes_of_le hD hn hpow (by simp [u₀])
      have hu₀_child_iff : ∀ b : Fin D, u₀ ++ [b] ∈ T.nodes ↔
          b.1 < n - D ^ Nat.log D n + uniformInternalCount D n -
            (uniformInternalCount D n - 1) * D := by
        intro b
        constructor
        · intro hb_mem
          obtain ⟨i, hi⟩ := (T.isLeaf_iff_mem_range).mp
            (uniformCodeTree_isLeaf_of_length_eq hD hn hb_mem (by simp [u₀]))
          by_cases hi1 : i.1 < D ^ Nat.log D n - uniformInternalCount D n
          · exfalso; rw [uniformCodeTree_leaf_lt hD hn hpow i hi1] at hi
            have := congrArg List.length hi; simp [u₀] at this
          · obtain ⟨a, ha⟩ := uniformCodeTree_leaf_ge hD hn hpow i (by omega)
            rw [ha] at hi
            have hdrop := congrArg List.dropLast hi
            simp only [u₀, List.dropLast_append_of_ne_nil (by simp : [_] ≠ []),
              List.dropLast_singleton, List.append_nil] at hdrop
            have hp_eq : (prefIdx i).1 = D ^ Nat.log D n - uniformInternalCount D n :=
              congrArg Fin.val (baseDWord_injective D hD (Nat.log D n) hdrop)
            have hi_mid : i.1 < D ^ Nat.log D n - uniformInternalCount D n +
                (n - D ^ Nat.log D n + uniformInternalCount D n -
                  (uniformInternalCount D n - 1) * D) := by
              by_contra hge
              unfold prefIdx uniformLeafPrefixIdx at hp_eq
              rw [dite_eq_right hi1, dite_eq_right hge] at hp_eq
              have hle : D ^ Nat.log D n - uniformInternalCount D n + 1 ≤
                  D ^ Nat.log D n - uniformInternalCount D n :=
                (Nat.le_add_right _ _).trans_eq hp_eq
              omega
            have ha_val : a.1 = i.1 - (D ^ Nat.log D n - uniformInternalCount D n) := by
              change uniformLeafWord D n hD hn i = _ at ha
              unfold uniformLeafWord at ha; dsimp only at ha
              rw [dite_eq_right hpow, dite_eq_right hi1, dite_eq_left hi_mid] at ha
              have hlast := congrArg List.getLast? ha
              simp only [List.getLast?_concat, Option.some.injEq] at hlast
              exact (congrArg Fin.val hlast).symm
            have hlast := congrArg List.getLast? hi
            simp only [List.getLast?_concat, Option.some.injEq] at hlast
            have hval := congrArg Fin.val hlast
            omega
        · intro hb
          let ia : Fin n := ⟨D ^ Nat.log D n - uniformInternalCount D n + b.1, by omega⟩
          have hleaf_ia : T.leaf ia = u₀ ++ [b] := by
            change uniformLeafWord D n hD hn ia = _
            unfold uniformLeafWord; dsimp only [ia]
            rw [dite_eq_right hpow, dite_eq_right (by omega), dite_eq_left (by omega)]
            simp [u₀]
          rw [← hleaf_ia]; exact (T.leaf_isLeaf ia).1
      have hu₀_int : T.isInternal u₀ :=
        ⟨hu₀_mem, ⟨0, by omega⟩, (hu₀_child_iff ⟨0, by omega⟩).mpr (by dsimp; omega)⟩
      have hu₀_len : u₀.length + 1 = T.maxLevel := by simp [u₀, hmax]
      have hu₀_ch : T.children u₀ =
          (Finset.range (n - D ^ Nat.log D n + uniformInternalCount D n -
            (uniformInternalCount D n - 1) * D)).attach.image
          (fun a ↦ u₀ ++ [⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩]) := by
        ext w
        rw [CodeTree.mem_children_iff, Finset.mem_image]
        simp only [Finset.mem_attach, Subtype.exists, Finset.mem_range, true_and]
        exact ⟨fun ⟨hw, b, hb⟩ ↦ ⟨b.1, (hu₀_child_iff b).mp (hb ▸ hw), hb⟩,
          fun ⟨a, ha, hw⟩ ↦ ⟨hw ▸ (hu₀_child_iff ⟨a, by omega⟩).mpr ha, ⟨a, by omega⟩, hw⟩⟩
      have hu₀_card : (T.children u₀).card = huffmanFirstMergeSize D n := by
        rw [hu₀_ch, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
          simp only [List.append_cancel_left_eq, List.cons.injEq, and_true, Fin.ext_iff] at h
          exact h)), Finset.card_attach, Finset.card_range, hc₀_merge]
      refine ⟨u₀, hu₀_mem, hu₀_int, hu₀_len, hu₀_card, ?_, ?_⟩
      · have hlhs : (T.children u₀).val.map (T.nodeProb U) =
            Multiset.replicate (huffmanFirstMergeSize D n) (n : ℝ)⁻¹ := by
          rw [← hu₀_card, ← Finset.card_val, Multiset.eq_replicate, Multiset.card_map]
          refine ⟨rfl, fun x hx ↦ ?_⟩
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
          obtain ⟨hw_mem, b, rfl⟩ := (T.mem_children_iff).mp hw
          obtain ⟨i, hi_leaf⟩ := (T.isLeaf_iff_mem_range).mp
            (uniformCodeTree_isLeaf_of_length_eq hD hn hw_mem (by simp [u₀]))
          rw [← hi_leaf, T.nodeProb_leaf]; rfl
        have hrhs :
            (Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1)).val.map U =
              Multiset.replicate (huffmanFirstMergeSize D n) (n : ℝ)⁻¹ := by
          have hle_m : huffmanFirstMergeSize D n ≤ n := by
            have := huffmanFirstMergeSize_le hD n; omega
          have hcard : (Finset.univ.filter (fun i : Fin n ↦
              n - huffmanFirstMergeSize D n ≤ i.1)).val.card = huffmanFirstMergeSize D n := by
            rw [Finset.card_val, card_fin_tail_eq hle_m]
          rw [Multiset.eq_replicate, Multiset.card_map, hcard]
          exact ⟨rfl, fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; rfl⟩
        exact hlhs.trans hrhs.symm
      · intro v hv hint hv_ne
        have hv_le : v.length ≤ Nat.log D n := by
          obtain ⟨_, a, ha⟩ := hint
          have := uniformCodeTree_node_length_le hD hn ha
          simp only [List.length_append, List.length_singleton] at this; omega
        have hall_ch : ∀ b : Fin D, v ++ [b] ∈ T.nodes := by
          intro b
          by_cases hv_lt : v.length < Nat.log D n
          · exact mem_uniformCodeTree_nodes_of_le hD hn hpow (by simp; omega)
          · have hv_eq_m : v.length = Nat.log D n := by omega
            let kv : Fin (D ^ Nat.log D n) := ⟨baseDVal D v, hv_eq_m ▸ baseDVal_lt D hD v⟩
            have hv_word : v = baseDWord D hD (Nat.log D n) kv :=
              (baseDWord_baseDVal D hD v).symm.trans
                (baseDWord_eq_of_length_eq hD hv_eq_m _ kv rfl)
            obtain ⟨_, a, ha⟩ := hint
            obtain ⟨ia, hia⟩ := (T.isLeaf_iff_mem_range).mp
              (uniformCodeTree_isLeaf_of_length_eq hD hn ha (by simp [hv_eq_m]))
            have hkv_gt : D ^ Nat.log D n - uniformInternalCount D n < kv.1 := by
              by_cases hia1 : ia.1 < D ^ Nat.log D n - uniformInternalCount D n
              · exfalso; rw [uniformCodeTree_leaf_lt hD hn hpow ia hia1] at hia
                have := congrArg List.length hia; simp [hv_eq_m] at this
              · obtain ⟨a', ha'⟩ := uniformCodeTree_leaf_ge hD hn hpow ia (by omega)
                rw [ha', hv_word] at hia
                have hdrop := congrArg List.dropLast hia
                simp only [List.dropLast_append_of_ne_nil (by simp : [_] ≠ []),
                  List.dropLast_singleton, List.append_nil] at hdrop
                have hp_eq : (prefIdx ia).1 = kv.1 :=
                  congrArg Fin.val (baseDWord_injective D hD (Nat.log D n) hdrop)
                by_cases hia2 : ia.1 < D ^ Nat.log D n - uniformInternalCount D n +
                    (n - D ^ Nat.log D n + uniformInternalCount D n -
                      (uniformInternalCount D n - 1) * D)
                · exfalso
                  have hp_Lm : (prefIdx ia).1 =
                      D ^ Nat.log D n - uniformInternalCount D n := by
                    unfold prefIdx uniformLeafPrefixIdx
                    rw [dite_eq_right hia1, dite_eq_left hia2]
                  have hkv_eq :
                      kv = ⟨D ^ Nat.log D n - uniformInternalCount D n, by omega⟩ :=
                    Fin.ext (hp_eq.symm.trans hp_Lm)
                  exact hv_ne (hv_word.trans (congrArg (baseDWord D hD (Nat.log D n)) hkv_eq))
                · unfold prefIdx uniformLeafPrefixIdx at hp_eq
                  rw [dite_eq_right hia1, dite_eq_right hia2] at hp_eq
                  exact (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                    (Nat.le_add_right _ _)).trans_eq hp_eq
            let q := kv.1 - (D ^ Nat.log D n - uniformInternalCount D n + 1)
            have hq_lt : q < uniformInternalCount D n - 1 := by dsimp [q]; omega
            have hqD_add : q * D + D ≤ (uniformInternalCount D n - 1) * D := by
              simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right D hq_lt
            let ib : Fin n :=
              ⟨D ^ Nat.log D n - uniformInternalCount D n +
                (n - D ^ Nat.log D n + uniformInternalCount D n -
                  (uniformInternalCount D n - 1) * D) + q * D + b.1,
                by have := b.2; omega⟩
            have hleaf_ib : T.leaf ib = v ++ [b] := by
              change uniformLeafWord D n hD hn ib = _
              unfold uniformLeafWord; dsimp only [ib]
              rw [dite_eq_right hpow, dite_eq_right (by omega), dite_eq_right (by omega)]
              conv_rhs => rw [hv_word]
              have hsub :
                  D ^ Nat.log D n - uniformInternalCount D n +
                      (n - D ^ Nat.log D n + uniformInternalCount D n -
                        (uniformInternalCount D n - 1) * D) + q * D + b.1 -
                    (D ^ Nat.log D n - uniformInternalCount D n +
                      (n - D ^ Nat.log D n + uniformInternalCount D n -
                        (uniformInternalCount D n - 1) * D)) = b.1 + D * q := by
                rw [Nat.mul_comm D q]; omega
              have hdiv :
                  (D ^ Nat.log D n - uniformInternalCount D n +
                      (n - D ^ Nat.log D n + uniformInternalCount D n -
                        (uniformInternalCount D n - 1) * D) + q * D + b.1 -
                    (D ^ Nat.log D n - uniformInternalCount D n +
                      (n - D ^ Nat.log D n + uniformInternalCount D n -
                        (uniformInternalCount D n - 1) * D))) / D = q := by
                rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt b.2, zero_add]
              have hrem :
                  (D ^ Nat.log D n - uniformInternalCount D n +
                      (n - D ^ Nat.log D n + uniformInternalCount D n -
                        (uniformInternalCount D n - 1) * D) + q * D + b.1 -
                    (D ^ Nat.log D n - uniformInternalCount D n +
                      (n - D ^ Nat.log D n + uniformInternalCount D n -
                        (uniformInternalCount D n - 1) * D))) % D = b.1 := by
                rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
              congr 1
              · congr 1; ext; dsimp; rw [hdiv]; dsimp [q]; omega
              · simp [hrem]
            rw [← hleaf_ib]; exact (T.leaf_isLeaf ib).1
        have hch_eq : T.children v = Finset.univ.image (fun b : Fin D ↦ v ++ [b]) := by
          ext w
          rw [CodeTree.mem_children_iff, Finset.mem_image]
          exact ⟨fun ⟨_, b, hb⟩ ↦ ⟨b, Finset.mem_univ b, hb⟩,
            by rintro ⟨b, _, rfl⟩; exact ⟨hall_ch b, b, rfl⟩⟩
        rw [hch_eq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_univ, Fintype.card_fin]
    have hP3 : HasSiblingProperty T U := by
      intro l
      by_cases hlm : l ≤ Nat.log D n
      · obtain ⟨L, hL_nodup, hL_mem, hL_pair, hL_sib⟩ := hT₀_props.2 l
        refine ⟨L, hL_nodup, ?_, ?_, hL_sib⟩
        · intro w
          rw [hL_mem, mem_fullCodeTree_nodes_iff]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨mem_uniformCodeTree_nodes_of_le hD hn hpow (by omega), h⟩,
            fun ⟨_, h⟩ ↦ ⟨by omega, h⟩⟩
        · rw [List.pairwise_iff_getElem] at hL_pair ⊢
          intro a b ha hb hab
          have ha_in := (hL_mem L[a]).mp (List.getElem_mem ha)
          have hb_in := (hL_mem L[b]).mp (List.getElem_mem hb)
          rw [hprob_eq L[a] (by omega), hprob_eq L[b] (by omega)]
          exact hL_pair a b ha hb hab
      · by_cases hlm1 : l = Nat.log D n + 1
        · subst hlm1
          let idxs := (List.finRange n).filter
            (fun i : Fin n ↦ decide (D ^ Nat.log D n - uniformInternalCount D n ≤ i.1))
          let L := idxs.map T.leaf
          have hidxs_pair : idxs.Pairwise (· < ·) :=
            List.Pairwise.filter _ ((List.pairwise_iff_getElem).mpr fun a b ha hb hab ↦ by
              simpa using hab)
          refine ⟨L, ((List.nodup_finRange n).filter _).map T.leaf.injective, ?_, ?_, ?_⟩
          · intro w
            simp only [L, idxs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            constructor
            · rintro ⟨i, hi, rfl⟩
              refine ⟨(T.leaf_isLeaf i).1, ?_⟩
              change (uniformLeafWord D n hD hn i).length = Nat.log D n + 1
              rw [uniformLeafWord_length]; unfold uniformLengthSeq uniformShallowLeafCount
              dsimp only; rw [ite_eq_right hpow, ite_eq_right (by omega)]
            · rintro ⟨hw_mem, hw_len⟩
              obtain ⟨i, rfl⟩ := (T.isLeaf_iff_mem_range).mp
                (uniformCodeTree_isLeaf_of_length_eq hD hn hw_mem hw_len)
              refine ⟨i, ?_, rfl⟩
              change (uniformLeafWord D n hD hn i).length = Nat.log D n + 1 at hw_len
              rw [uniformLeafWord_length] at hw_len
              unfold uniformLengthSeq uniformShallowLeafCount at hw_len; dsimp only at hw_len
              rw [ite_eq_right hpow] at hw_len
              split_ifs at hw_len <;> omega
          · rw [List.pairwise_iff_getElem]
            intro a b ha hb _; simp only [L, List.getElem_map, T.nodeProb_leaf]; rfl
          · intro a b c hab hbc hac
            simp only [L, List.get_eq_getElem, List.getElem_map] at hac ⊢
            let ia := idxs[a.1]'(by simpa [L] using a.2)
            let ib := idxs[b.1]'(by simpa [L] using b.2)
            let ic := idxs[c.1]'(by simpa [L] using c.2)
            have hge : ∀ i ∈ idxs, D ^ Nat.log D n - uniformInternalCount D n ≤ i.1 :=
              fun i hi ↦ by
                simp only [idxs, List.mem_filter, List.mem_finRange, true_and,
                  decide_eq_true_eq] at hi
                exact hi
            have hdrop_eq : ∀ i : Fin n, D ^ Nat.log D n - uniformInternalCount D n ≤ i.1 →
                (T.leaf i).dropLast = baseDWord D hD (Nat.log D n) (prefIdx i) := by
              intro i hi
              obtain ⟨d, hd⟩ := uniformCodeTree_leaf_ge hD hn hpow i hi
              rw [hd, List.dropLast_append_of_ne_nil (by simp : [d] ≠ []),
                List.dropLast_singleton, List.append_nil]
            have hab_idx : ia ≤ ib := by
              rcases eq_or_lt_of_le (Fin.le_def.mp hab) with heq | hlt
              · simp [ia, ib, heq]
              · exact le_of_lt (List.Pairwise.rel_get_of_lt hidxs_pair hlt)
            have hbc_idx : ib ≤ ic := by
              rcases eq_or_lt_of_le (Fin.le_def.mp hbc) with heq | hlt
              · simp [ib, ic, heq]
              · exact le_of_lt (List.Pairwise.rel_get_of_lt hidxs_pair hlt)
            rw [hdrop_eq ia (hge ia (List.getElem_mem _)),
              hdrop_eq ic (hge ic (List.getElem_mem _))] at hac
            rw [hdrop_eq ib (hge ib (List.getElem_mem _)),
              hdrop_eq ia (hge ia (List.getElem_mem _))]
            have hp_ac := baseDWord_injective D hD (Nat.log D n) hac
            have hp_ab : prefIdx ib = prefIdx ia := le_antisymm
              (hp_ac ▸ uniformLeafPrefixIdx_monotone hD hn hpow hbc_idx)
              (uniformLeafPrefixIdx_monotone hD hn hpow hab_idx)
            rw [hp_ab]
        · refine ⟨[], List.nodup_nil, ?_, List.Pairwise.nil, fun i ↦ Fin.elim0 i⟩
          intro w; simp only [List.not_mem_nil, false_iff]
          intro ⟨hw_mem, hw_len⟩
          have := uniformCodeTree_node_length_le hD hn hw_mem; omega
    exact isHuffmanTree_of_properties hD hn hU_pos hP1 hP2 hP3

/-- For every $D \ge 2$ and $n \ge 2$, the quasi-uniform tree `uniformCodeTree D n hD hn` is an
optimal $D$-ary code tree for $U_n$. -/
theorem isOptimalTree_uniformCodeTree (D n : ℕ) (hD : 2 ≤ D) (hn : 2 ≤ n) :
    IsOptimalTree D (@SortedProbDist.uniform n ⟨by omega⟩) (uniformCodeTree D n hD hn) := by
  have : NeZero n := ⟨by omega⟩
  have hU_pos : ∀ i : Fin n, 0 < (@SortedProbDist.uniform n ⟨by omega⟩) i := fun _ ↦ by
    simp only [SortedProbDist.uniform_apply]; positivity
  exact (isHuffmanTree_uniformCodeTree D n hD hn).isOptimal hD hn hU_pos

/-! ### Further API for `uniformShallowLeafCount` and the zero-shallow regime -/

/-- When $n \neq D^{\lfloor \log_D n \rfloor}$ ($D \ge 2$, $n \ge 2$), the shallow-leaf count of
$T_U$ is strictly less than $n$. -/
lemma uniformShallowLeafCount_lt_of_ne_pow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) : uniformShallowLeafCount D n < n := by
  obtain ⟨hgt, _, hr1, _, _, _, _⟩ := uniform_params_spec hD hn hnot
  rw [uniformShallowLeafCount_def, ite_eq_right hnot]
  omega

/-- For binary codes ($D = 2$) with $n \ge 2$ not a power of $2$, $T_U$ always has at least one
shallow leaf at level $\lfloor \log_2 n \rfloor$. -/
lemma uniformShallowLeafCount_two_pos {n : ℕ} (hn : 2 ≤ n) (hnot : n ≠ 2 ^ Nat.log 2 n) :
    1 ≤ uniformShallowLeafCount 2 n := by
  obtain ⟨_, hlt, _, _, _, _, _⟩ := uniform_params_spec (le_refl 2) hn hnot
  rw [uniformShallowLeafCount_def, ite_eq_right hnot, uniformInternalCount_def]
  have hpow : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := by ring
  omega

/-- When $n \neq D^m$ ($m = \lfloor \log_D n \rfloor$, $D \ge 2$, $n \ge 2$), the maximum level
of $T_U$ is $m + 1$. -/
lemma uniformCodeTree_maxLevel_of_ne_pow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) :
    (uniformCodeTree D n hD hn).maxLevel = Nat.log D n + 1 := by
  obtain ⟨_, _, hr1, hrle, _, _, hsum⟩ := uniform_params_spec hD hn hnot
  refine le_antisymm (Finset.sup_le fun w hw ↦ uniformCodeTree_node_length_le hD hn hw) ?_
  have hidx_lt : D ^ Nat.log D n - uniformInternalCount D n < n := by omega
  obtain ⟨a₀, ha₀⟩ := uniformCodeTree_leaf_ge hD hn hnot
    ⟨D ^ Nat.log D n - uniformInternalCount D n, hidx_lt⟩ le_rfl
  calc
    Nat.log D n + 1 =
        ((uniformCodeTree D n hD hn).leaf
          ⟨D ^ Nat.log D n - uniformInternalCount D n, hidx_lt⟩).length := by
      rw [ha₀]; simp
    _ ≤ (uniformCodeTree D n hD hn).maxLevel :=
      (uniformCodeTree D n hD hn).length_le_maxLevel
        ((uniformCodeTree D n hD hn).leaf_isLeaf _).1

/-- When $n \neq D^m$ ($m = \lfloor \log_D n \rfloor$) and `uniformShallowLeafCount D n = 0`,
we have `huffmanFirstMergeSize D n + (D ^ m - 1) * D = n`. -/
lemma uniformCodeTree_zero_shallow_sum_eq {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (h0 : uniformShallowLeafCount D n = 0) :
    huffmanFirstMergeSize D n + (D ^ Nat.log D n - 1) * D = n := by
  obtain ⟨_, _, _, hrle, _, _, hsum⟩ := uniform_params_spec hD hn hnot
  rw [uniformShallowLeafCount_def, ite_eq_right hnot] at h0
  have hr_eq : uniformInternalCount D n = D ^ Nat.log D n := by omega
  have hc := c₀_eq_huffmanFirstMergeSize hD hn hnot
  rw [hr_eq] at hc hsum
  rw [← hc]
  omega

/-- Partition of leaves of $T_U$ under the level-$m$ prefixes `baseDWord D hD m k` when
$n \neq D^m$ and `uniformShallowLeafCount D n = 0`. -/
lemma uniformCodeTree_filter_baseDWord_of_zero_shallow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (h0 : uniformShallowLeafCount D n = 0)
    (k : Fin (D ^ Nat.log D n)) :
    Finset.univ.filter (fun j : Fin n ↦
        baseDWord D hD (Nat.log D n) k <+: (uniformCodeTree D n hD hn).leaf j) =
      if k.1 = 0 then
        Finset.univ.filter (fun j : Fin n ↦ j.1 < huffmanFirstMergeSize D n)
      else
        Finset.univ.filter (fun j : Fin n ↦
          huffmanFirstMergeSize D n + (k.1 - 1) * D ≤ j.1 ∧
            j.1 < huffmanFirstMergeSize D n + k.1 * D) := by
  obtain ⟨_, _, hr1, hrle, _, _, _⟩ := uniform_params_spec hD hn hnot
  rw [uniformShallowLeafCount_def, ite_eq_right hnot] at h0
  have hc := c₀_eq_huffmanFirstMergeSize hD hn hnot
  have hbase : D ^ Nat.log D n - uniformInternalCount D n +
      (n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D) =
      huffmanFirstMergeSize D n := by
    rw [h0, zero_add, hc]
  ext j
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, baseDWord_prefix_uniformCodeTree_leaf_iff hD hn hnot]
  split_ifs with hk0
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hk0]
    unfold uniformLeafPrefixIdx
    by_cases hj2 : j.1 < D ^ Nat.log D n - uniformInternalCount D n +
        (n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D)
    · rw [dite_eq_right (by omega), dite_eq_left hj2]; dsimp
      exact ⟨fun _ ↦ by omega, fun _ ↦ h0⟩
    · rw [dite_eq_right (by omega), dite_eq_right hj2]; dsimp
      exact ⟨fun h ↦ by simp at h, fun h ↦ by rw [hbase] at hj2; omega⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    unfold uniformLeafPrefixIdx
    by_cases hj2 : j.1 < D ^ Nat.log D n - uniformInternalCount D n +
        (n - D ^ Nat.log D n + uniformInternalCount D n - (uniformInternalCount D n - 1) * D)
    · rw [dite_eq_right (by omega), dite_eq_left hj2]; dsimp
      exact ⟨fun h ↦ by omega, fun ⟨_, _⟩ ↦ by omega⟩
    · rw [dite_eq_right (by omega), dite_eq_right hj2]; dsimp
      rw [hbase] at hj2 ⊢
      set off := j.1 - huffmanFirstMergeSize D n
      constructor
      · intro h
        have hdm := Nat.div_add_mod off D
        have hlt := Nat.mod_lt off (by omega : 0 < D)
        have hq : off / D = k.1 - 1 := by omega
        rw [hq] at hdm
        have hmul1 : (k.1 - 1) * D = D * (k.1 - 1) := Nat.mul_comm _ _
        have hmul2 : k.1 * D = D * (k.1 - 1) + D := by
          calc k.1 * D = (k.1 - 1 + 1) * D := by congr 1; omega
            _ = D * (k.1 - 1) + D := by ring
        omega
      · rintro ⟨hlo, hlt⟩
        have hle_div : k.1 - 1 ≤ off / D := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          omega
        have hdiv_lt : off / D < k.1 :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        omega

/-- Structural child characterization for $T_U$ when $n \neq D^m$ and
`uniformShallowLeafCount D n = 0`: the node `baseDWord D hD m 0` has as children the leaves with
index $< \mathrm{huffmanFirstMergeSize}\,D\,n$, and every other internal node has $D$ children. -/
lemma uniformCodeTree_children_props_of_zero_shallow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (h0 : uniformShallowLeafCount D n = 0) :
    let m := Nat.log D n
    let T := uniformCodeTree D n hD hn
    let u₀ := baseDWord D hD m ⟨0, pow_pos (by omega) m⟩
    u₀ ∈ T.nodes ∧ T.isInternal u₀ ∧
      T.children u₀ =
        (Finset.univ.filter (fun j : Fin n ↦ j.1 < huffmanFirstMergeSize D n)).image T.leaf ∧
      ∀ v ∈ T.nodes, T.isInternal v → v ≠ u₀ → (T.children v).card = D := by
  dsimp only
  obtain ⟨_, _, hr1, hrle, hc2, hcD, hsum⟩ := uniform_params_spec hD hn hnot
  have hsum_zero := uniformCodeTree_zero_shallow_sum_eq hD hn hnot h0
  rw [uniformShallowLeafCount_def, ite_eq_right hnot] at h0
  have hr_eq : uniformInternalCount D n = D ^ Nat.log D n := by omega
  have hc := c₀_eq_huffmanFirstMergeSize hD hn hnot
  let T := uniformCodeTree D n hD hn
  let u₀ := baseDWord D hD (Nat.log D n) ⟨0, pow_pos (by omega) _⟩
  have hu₀_mem : u₀ ∈ T.nodes := mem_uniformCodeTree_nodes_of_le hD hn hnot (by simp [u₀])
  have hfilt0 :
      Finset.univ.filter (fun j : Fin n ↦ u₀ <+: T.leaf j) =
        Finset.univ.filter (fun j : Fin n ↦ j.1 < huffmanFirstMergeSize D n) := by
    have hfe := uniformCodeTree_filter_baseDWord_of_zero_shallow hD hn hnot
      (by rw [uniformShallowLeafCount_def, ite_eq_right hnot]; exact h0)
      ⟨0, pow_pos (by omega) _⟩
    dsimp only at hfe
    rwa [ite_eq_left rfl] at hfe
  have hch_u₀ : T.children u₀ =
      (Finset.univ.filter (fun j : Fin n ↦ j.1 < huffmanFirstMergeSize D n)).image T.leaf := by
    ext w
    rw [CodeTree.mem_children_iff, Finset.mem_image]
    constructor
    · rintro ⟨hw_mem, b, rfl⟩
      obtain ⟨j, hj⟩ := (T.isLeaf_iff_mem_range).mp
        (uniformCodeTree_isLeaf_of_length_eq hD hn hw_mem (by simp [u₀]))
      have hmem_filt : j ∈ Finset.univ.filter (fun j : Fin n ↦ u₀ <+: T.leaf j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨[b], hj.symm⟩⟩
      rw [hfilt0] at hmem_filt
      exact ⟨j, hmem_filt, hj⟩
    · rintro ⟨j, hj_mem, rfl⟩
      rw [← hfilt0, Finset.mem_filter] at hj_mem
      obtain ⟨t, ht⟩ := hj_mem.2
      have hlen_t : t.length = 1 := by
        have := congrArg List.length ht
        have hlt : (T.leaf j).length = Nat.log D n + 1 := by
          change (uniformLeafWord D n hD hn j).length = _
          rw [uniformLeafWord_length, uniformLengthSeq_apply, uniformShallowLeafCount_def,
            ite_eq_right hnot, h0]
          simp
        simp only [u₀, List.length_append, baseDWord_length] at this
        omega
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen_t
      exact ⟨(T.leaf_isLeaf j).1, b, ht⟩
  have hu₀_int : T.isInternal u₀ := by
    have h0_mem : T.leaf ⟨0, by omega⟩ ∈ T.children u₀ := by
      rw [hch_u₀]
      exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change 0 < huffmanFirstMergeSize D n; have := two_le_huffmanFirstMergeSize D n; omega⟩,
        rfl⟩
    obtain ⟨_, b, hb⟩ := (T.mem_children_iff).mp h0_mem
    exact ⟨hu₀_mem, b, hb ▸ (T.leaf_isLeaf _).1⟩
  refine ⟨hu₀_mem, hu₀_int, hch_u₀, fun v hv hint hv_ne ↦ ?_⟩
  have hv_le : v.length ≤ Nat.log D n := by
    obtain ⟨_, a, ha⟩ := hint
    have := uniformCodeTree_node_length_le hD hn ha
    simp only [List.length_append, List.length_singleton] at this; omega
  have hall_ch : ∀ b : Fin D, v ++ [b] ∈ T.nodes := by
    intro b
    by_cases hv_lt : v.length < Nat.log D n
    · exact mem_uniformCodeTree_nodes_of_le hD hn hnot (by simp; omega)
    · have hv_eq_m : v.length = Nat.log D n := by omega
      let kv : Fin (D ^ Nat.log D n) := ⟨baseDVal D v, hv_eq_m ▸ baseDVal_lt D hD v⟩
      have hv_word : v = baseDWord D hD (Nat.log D n) kv :=
        (baseDWord_baseDVal D hD v).symm.trans (baseDWord_eq_of_length_eq hD hv_eq_m _ kv rfl)
      have hkv_pos : 1 ≤ kv.1 := by
        by_contra hkv0
        have hkv_eq : kv = ⟨0, pow_pos (by omega) _⟩ := Fin.ext (by dsimp; omega)
        exact hv_ne (hv_word.trans (congrArg (baseDWord D hD (Nat.log D n)) hkv_eq))
      let ib : Fin n :=
        ⟨huffmanFirstMergeSize D n + (kv.1 - 1) * D + b.1, by
          have hkv_lt : kv.1 < D ^ Nat.log D n := kv.2
          have hle_mul : (kv.1 - 1) * D + D ≤ (D ^ Nat.log D n - 1) * D := by
            have : (kv.1 - 1) + 1 ≤ D ^ Nat.log D n - 1 := by omega
            calc (kv.1 - 1) * D + D = (kv.1 - 1 + 1) * D := by ring
              _ ≤ (D ^ Nat.log D n - 1) * D := Nat.mul_le_mul_right D this
          have hb_lt := b.2
          omega⟩
      have hleaf_ib : T.leaf ib = v ++ [b] := by
        change uniformLeafWord D n hD hn ib = _
        unfold uniformLeafWord; dsimp only [ib]
        rw [dite_eq_right hnot, dite_eq_right (by omega), dite_eq_right (by omega)]
        conv_rhs => rw [hv_word]
        have hsub : huffmanFirstMergeSize D n + (kv.1 - 1) * D + b.1 -
            (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D)) =
            b.1 + D * (kv.1 - 1) := by
          rw [Nat.mul_comm D (kv.1 - 1)]; omega
        have hdiv : (huffmanFirstMergeSize D n + (kv.1 - 1) * D + b.1 -
            (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D))) / D = kv.1 - 1 := by
          rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt b.2, zero_add]
        have hrem : (huffmanFirstMergeSize D n + (kv.1 - 1) * D + b.1 -
            (D ^ Nat.log D n - uniformInternalCount D n +
              (n - D ^ Nat.log D n + uniformInternalCount D n -
                (uniformInternalCount D n - 1) * D))) % D = b.1 := by
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
        congr 1
        · congr 1; ext; dsimp; rw [hdiv]; omega
        · simp [hrem]
      rw [← hleaf_ib]; exact (T.leaf_isLeaf ib).1
  have hch_eq : T.children v = Finset.univ.image (fun b : Fin D ↦ v ++ [b]) := by
    ext w
    rw [CodeTree.mem_children_iff, Finset.mem_image]
    exact ⟨fun ⟨_, b, hb⟩ ↦ ⟨b, Finset.mem_univ b, hb⟩,
      by rintro ⟨b, _, rfl⟩; exact ⟨hall_ch b, b, rfl⟩⟩
  rw [hch_eq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
    Finset.card_univ, Fintype.card_fin]

/-- Contiguity of sibling parents along leaf order in $T_U$ when $n \neq D^m$ and
`uniformShallowLeafCount D n = 0`. -/
lemma uniformCodeTree_leaf_dropLast_contiguous {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (h0 : uniformShallowLeafCount D n = 0)
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k)
    (hik : ((uniformCodeTree D n hD hn).leaf i).dropLast =
      ((uniformCodeTree D n hD hn).leaf k).dropLast) :
    ((uniformCodeTree D n hD hn).leaf j).dropLast =
      ((uniformCodeTree D n hD hn).leaf i).dropLast := by
  rw [uniformShallowLeafCount_def, ite_eq_right hnot] at h0
  have hdrop : ∀ t : Fin n, ((uniformCodeTree D n hD hn).leaf t).dropLast =
      baseDWord D hD (Nat.log D n) (uniformLeafPrefixIdx hD hn hnot t) := by
    intro t
    obtain ⟨d, hd⟩ := uniformCodeTree_leaf_ge hD hn hnot t (by omega)
    rw [hd, List.dropLast_append_of_ne_nil (by simp : [d] ≠ []),
      List.dropLast_singleton, List.append_nil]
  rw [hdrop i, hdrop k] at hik
  rw [hdrop j, hdrop i]
  have hp_ik := baseDWord_injective D hD (Nat.log D n) hik
  have hp_ij : uniformLeafPrefixIdx hD hn hnot j = uniformLeafPrefixIdx hD hn hnot i :=
    le_antisymm (hp_ik ▸ uniformLeafPrefixIdx_monotone hD hn hnot hjk)
      (uniformLeafPrefixIdx_monotone hD hn hnot hij)
  rw [hp_ij]

end Papers.arxiv_1903_03755

