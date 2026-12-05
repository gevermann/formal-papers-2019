module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Anh Pham, "On restricted colorings of
   $(d,s)$-edge colorable graphs", arXiv:1904.07728v2 (2019-05-25),
   https://arxiv.org/abs/1904.07728. Original paper copyright (c) 2019 Lan Anh Pham, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1904_07728.CycleSwaps
public import Papers.arxiv_1904_07728.Families
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Papers.arxiv_1904_07728.PermutationLemma
import Papers.arxiv_1904_07728.SwapAvoidance

/-!
# Main Theorem and Sparse List-Avoidance Corollaries

Formalization of Theorem 1.1 and Corollaries 1.2–1.5 from Lan Anh Pham, *"On restricted colorings
of $(d,s)$-edge colorable graphs"*, `arXiv:1904.07728v2` (2019-05-25; Sections 1 and 2), together
with joint non-vacuity checks on hypercube graphs $Q_{11}$ and $Q_{2^{530}}$, formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_07728.maintheorem`: Theorem 1.1, showing that any $\beta$-sparse list
  assignment on a $(d, s)$-edge colorable graph of order $n$ with $s \ge 11$ and
  $\beta \le 2^{-11} s d^{-1} (2 n)^{-2^9 d s^{-2}}$ is avoidable.
* `Papers.arxiv_1904_07728.shortenbeta`: Corollary 1.2, shortening the sparsity condition to
  $\beta \le c_1 (2 n)^{-c_2 d^{-1}}$ when $s = \kappa d$.
* `Papers.arxiv_1904_07728.constantbeta`: Corollary 1.3, yielding a constant $\beta > 0$ when
  $s = \kappa d$ ($\kappa \le 1$) and $d \ge c \log n$.
* `Papers.arxiv_1904_07728.constantlist1`: Corollary 1.4, avoidability of $(c / s)$-sparse list
  assignments under $n \le \frac{1}{2} (2^{-11} c^{-1} s^2 d^{-1})^{2^{-9} d^{-1} s^2}$.
* `Papers.arxiv_1904_07728.constantlist2`: Corollary 1.5, avoidability of $s^{c - 1}$-sparse list
  assignments under $n \le \frac{1}{2} (2^{-11} s^{2 - c} d^{-1})^{2^{-9} d^{-1} s^2}$.
* `Papers.arxiv_1904_07728.hypercube11_maintheorem_nonvacuous` and
  `Papers.arxiv_1904_07728.hypercube_constantlist1_nonvacuous`: joint non-vacuity witnesses on
  `hypercubeGraph 11` and `hypercubeGraph (2 ^ 530)`.

## Source correspondence

* Section 1 (`main.tex`, lines 154–217): Theorem 1.1 and Corollaries 1.2–1.5.
* Section 2 (`main.tex`, lines 488–520): proof of Theorem 1.1 combining Lemma 2.1 and Lemma 2.2.

## Formalization notes

Theorem 1.1 and Corollaries 1.2–1.5 are formalized unmodified; the proof of Theorem 1.1 invokes
the sharp repaired forms of Lemma 2.1 and Lemma 2.2 (`PermutationLemma.lean` and
`SwapAvoidance.lean`).
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph

section MainTheoremAndCorollaries

private lemma avoidsList_of_isEmpty {V : Type*} [IsEmpty V] {G : SimpleGraph V}
    {d : ℕ} {h : G.EdgeLabeling (Fin d)} (hprop : G.IsProperEdgeColoring h)
    (L : G.edgeSet → Finset (Fin d)) : IsAvoidable G L :=
  isAvoidable_iff.mpr ⟨h, avoidsList_iff.mpr ⟨hprop, fun e ↦ isEmptyElim e.1.out.1⟩⟩

private lemma avoidsList_of_nonpos_beta {V : Type*} {G : SimpleGraph V}
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hprop : G.IsProperEdgeColoring h)
    {β : ℝ} (hβ : β ≤ 0) {L : G.edgeSet → Finset (Fin d)}
    (hL : IsBetaSparse G d s h β L) : IsAvoidable G L := by
  refine isAvoidable_iff.mpr ⟨h, avoidsList_iff.mpr ⟨hprop, fun e he_mem ↦ ?_⟩⟩
  have hcard := (isBetaSparse_iff.mp hL).1 e
  have hmul : β * (s : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ (Nat.cast_nonneg s)
  have hzero : (L e).card = 0 :=
    Nat.le_zero.mp (Nat.cast_le.mp (show ((L e).card : ℝ) ≤ (0 : ℕ) by
      simpa using hcard.trans hmul))
  rw [Finset.card_eq_zero] at hzero
  rw [hzero] at he_mem
  exact Finset.notMem_empty _ he_mem

private lemma maintheorem_prob_ineq {n d s : ℕ} {β : ℝ}
    (hs : 11 ≤ s) (hsd : s ≤ d) (hdn : d < n) (hβ_pos : 0 < β)
    (hβ : β ≤ (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ *
      ((2 * (n : ℝ)) ^ (-(2 ^ 9 : ℝ) * (d : ℝ) * (s : ℝ) ^ (-2 : ℤ)))) :
    let γ : ℝ := (2 : ℝ) ^ (-9 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹
    let τ : ℝ := (2 : ℝ) ^ (-7 : ℤ)
    β ≤ γ ∧ 2 * β < τ ∧
      (n : ℝ) * (Real.exp 1 * β / γ) ^ (γ * (s : ℝ)) +
        ((n : ℝ) * (d : ℝ) / 2) *
          (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * (s : ℝ)) < 1 := by
  dsimp only
  set γ : ℝ := (2 : ℝ) ^ (-9 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹
  set τ : ℝ := (2 : ℝ) ^ (-7 : ℤ)
  set X : ℝ := (2 * (n : ℝ)) ^ (-(2 ^ 9 : ℝ) * (d : ℝ) * (s : ℝ) ^ (-2 : ℤ))
  have hs_pos : 0 < s := by omega
  have hd_pos : 0 < d := by omega
  have hn_ge : 12 ≤ n := by omega
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hn_r_ge : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n_gt_one : (1 : ℝ) < 2 * (n : ℝ) := by linarith
  have hs_le_d_r : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsd
  have hd_lt_n_r : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
  have hsd_le_one : (s : ℝ) * (d : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hd_r_pos]
    exact hs_le_d_r
  have hγ_pos : 0 < γ := by positivity
  have hX_pos : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hX_lt : X < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2n_gt_one (by
    have hpos_pow : 0 < (2 ^ 9 : ℝ) * (d : ℝ) * (s : ℝ) ^ (-2 : ℤ) := by positivity
    linarith)
  have hβ_le_powX : β ≤ (2 : ℝ) ^ (-11 : ℤ) * X := by
    have h2 : (2 : ℝ) ^ (-11 : ℤ) * ((s : ℝ) * (d : ℝ)⁻¹) ≤ (2 : ℝ) ^ (-11 : ℤ) * 1 :=
      mul_le_mul_of_nonneg_left hsd_le_one (by positivity)
    have h3 : (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ * X ≤ (2 : ℝ) ^ (-11 : ℤ) * 1 * X :=
      mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using h2) hX_pos.le
    rw [mul_one] at h3
    exact hβ.trans h3
  have hβ_le_pow : β ≤ (2 : ℝ) ^ (-11 : ℤ) := by
    have h1 : (2 : ℝ) ^ (-11 : ℤ) * X ≤ (2 : ℝ) ^ (-11 : ℤ) * 1 :=
      mul_le_mul_of_nonneg_left hX_lt.le (by positivity)
    linarith
  have hβγ : β ≤ γ := by
    have h1 : (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ * X ≤
        (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hX_lt.le (by positivity)
    have h2 : (2 : ℝ) ^ (-11 : ℤ) ≤ (2 : ℝ) ^ (-9 : ℤ) := by norm_num
    have h3 : (2 : ℝ) ^ (-11 : ℤ) * ((s : ℝ) * (d : ℝ)⁻¹) ≤
        (2 : ℝ) ^ (-9 : ℤ) * ((s : ℝ) * (d : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    dsimp [γ]
    linarith
  have hτβ : 2 * β < τ := by
    have hpow : 2 * (2 : ℝ) ^ (-11 : ℤ) < τ := by norm_num [τ]
    linarith
  have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
  have hterm1 : (n : ℝ) * (Real.exp 1 * β / γ) ^ (γ * (s : ℝ)) < 1 / 2 := by
    have hbase1_pos : 0 < Real.exp 1 * β / γ := by positivity
    have hbase1_lt : Real.exp 1 * β / γ < X := by
      have h1 : β / γ ≤ ((2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ * X) / γ :=
        div_le_div_of_nonneg_right hβ hγ_pos.le
      have h2 : ((2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ * X) / γ = (1 / 4 : ℝ) * X := by
        dsimp [γ]
        field_simp
        norm_num
      have h3 : Real.exp 1 * (β / γ) ≤ Real.exp 1 * ((1 / 4 : ℝ) * X) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Real.exp_pos 1).le
      have h4 : Real.exp 1 * ((1 / 4 : ℝ) * X) < 4 * ((1 / 4 : ℝ) * X) :=
        mul_lt_mul_of_pos_right hexp_lt (by positivity)
      calc Real.exp 1 * β / γ
          = Real.exp 1 * (β / γ) := by ring
        _ ≤ Real.exp 1 * ((1 / 4 : ℝ) * X) := h3
        _ < 4 * ((1 / 4 : ℝ) * X) := h4
        _ = X := by ring
    have hγs_pos : 0 < γ * (s : ℝ) := by positivity
    have hX_pow1 : X ^ (γ * (s : ℝ)) = (2 * (n : ℝ))⁻¹ := by
      dsimp [X]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * (n : ℝ))]
      have hexp_eq : (-(2 ^ 9 : ℝ) * (d : ℝ) * (s : ℝ) ^ (-2 : ℤ)) * (γ * (s : ℝ)) = -1 := by
        dsimp [γ]
        have hz : (s : ℝ) ^ (-2 : ℤ) = ((s : ℝ) ^ (2 : ℕ))⁻¹ := by simp [zpow_neg]
        rw [hz]
        field_simp
      rw [hexp_eq, Real.rpow_neg_one]
    have hpow := Real.rpow_lt_rpow hbase1_pos.le hbase1_lt hγs_pos
    rw [hX_pow1] at hpow
    have hmul := mul_lt_mul_of_pos_left hpow hn_r_pos
    have hhalf : (n : ℝ) * (2 * (n : ℝ))⁻¹ = 1 / 2 := by field_simp
    linarith
  have hterm2 : ((n : ℝ) * (d : ℝ) / 2) *
      (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * (s : ℝ)) < 1 / 8 := by
    have hτβ_gt : (2 : ℝ) ^ (-8 : ℤ) < τ - 2 * β := by
      have hconst : 2 * (2 : ℝ) ^ (-11 : ℤ) + (2 : ℝ) ^ (-8 : ℤ) < τ := by norm_num [τ]
      linarith
    have hτβ_pos : 0 < τ - 2 * β := lt_trans (by norm_num) hτβ_gt
    have hbase2_pos : 0 < 2 * Real.exp 1 * β / (τ - 2 * β) := by positivity
    have hbase2_lt : 2 * Real.exp 1 * β / (τ - 2 * β) < X := by
      have hnum_le : 2 * Real.exp 1 * β ≤ 2 * Real.exp 1 * ((2 : ℝ) ^ (-11 : ℤ) * X) :=
        mul_le_mul_of_nonneg_left hβ_le_powX (by positivity)
      have hnum_lt : 2 * Real.exp 1 * ((2 : ℝ) ^ (-11 : ℤ) * X) <
          2 * 4 * ((2 : ℝ) ^ (-11 : ℤ) * X) := by
        have hpos_r : 0 < (2 : ℝ) ^ (-11 : ℤ) * X := by positivity
        nlinarith
      have hnum_eq : 2 * (4 : ℝ) * ((2 : ℝ) ^ (-11 : ℤ) * X) = (2 : ℝ) ^ (-8 : ℤ) * X := by
        norm_num
        ring
      have hnum : 2 * Real.exp 1 * β < (2 : ℝ) ^ (-8 : ℤ) * X := by linarith
      rw [div_lt_iff₀ hτβ_pos]
      have hden : (2 : ℝ) ^ (-8 : ℤ) * X < X * (τ - 2 * β) := by
        rw [mul_comm X (τ - 2 * β)]
        exact mul_lt_mul_of_pos_right hτβ_gt hX_pos
      exact hnum.trans hden
    have hexp2_gt : (2 : ℝ) ^ (-8 : ℤ) * (s : ℝ) < (τ - 2 * β) * (s : ℝ) :=
      mul_lt_mul_of_pos_right hτβ_gt hs_r_pos
    have hexp2_pos : 0 < (τ - 2 * β) * (s : ℝ) := by positivity
    have hpow2_le1 : (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * (s : ℝ)) ≤
        X ^ ((τ - 2 * β) * (s : ℝ)) :=
      (Real.rpow_lt_rpow hbase2_pos.le hbase2_lt hexp2_pos).le
    have hpow2_le2 : X ^ ((τ - 2 * β) * (s : ℝ)) ≤ X ^ ((2 : ℝ) ^ (-8 : ℤ) * (s : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hX_pos hX_lt.le hexp2_gt.le
    have hX_pow2 : X ^ ((2 : ℝ) ^ (-8 : ℤ) * (s : ℝ)) =
        (2 * (n : ℝ)) ^ (-(2 : ℝ) * (d : ℝ) * (s : ℝ)⁻¹) := by
      dsimp [X]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * (n : ℝ))]
      congr 1
      have hz : (s : ℝ) ^ (-2 : ℤ) = ((s : ℝ) ^ (2 : ℕ))⁻¹ := by simp [zpow_neg]
      rw [hz]
      field_simp
    have hexp3_le : -(2 : ℝ) * (d : ℝ) * (s : ℝ)⁻¹ ≤ -2 := by
      have hds : 1 ≤ (d : ℝ) * (s : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hs_r_pos]
        exact hs_le_d_r
      linarith
    have hpow2_le3 : (2 * (n : ℝ)) ^ (-(2 : ℝ) * (d : ℝ) * (s : ℝ)⁻¹) ≤
        (2 * (n : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2n_gt_one.le hexp3_le
    have hpow2_eq : (2 * (n : ℝ)) ^ (-2 : ℝ) = (4 * (n : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      ring_nf
    have hcomb : (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * (s : ℝ)) ≤
        (4 * (n : ℝ) ^ 2)⁻¹ :=
      hpow2_le1.trans (hpow2_le2.trans (hX_pow2 ▸ (hpow2_le3.trans_eq hpow2_eq)))
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (n : ℝ) * (d : ℝ) / 2)
    have h1 : (n : ℝ) * (d : ℝ) / 2 < (n : ℝ) * (n : ℝ) / 2 := by nlinarith
    have h2 : ((n : ℝ) * (d : ℝ) / 2) * (4 * (n : ℝ) ^ 2)⁻¹ <
        ((n : ℝ) * (n : ℝ) / 2) * (4 * (n : ℝ) ^ 2)⁻¹ :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : ((n : ℝ) * (n : ℝ) / 2) * (4 * (n : ℝ) ^ 2)⁻¹ = 1 / 8 := by
      field_simp
      norm_num
    linarith
  exact ⟨hβγ, hτβ, by linarith⟩

/-- **Theorem 1.1**: if $G$ is a finite $(d, s)$-edge colorable graph of
order $n$ with $s \ge 11$, and $L$ is a $\beta$-sparse list assignment with
$\beta \le 2^{-11} s d^{-1} (2 n)^{-2^9 d s^{-2}}$, then $L$ is avoidable. -/
theorem maintheorem {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    (hs : 11 ≤ s) {β : ℝ} {L : G.edgeSet → Finset (Fin d)}
    (hL : IsBetaSparse G d s h β L)
    (hβ : β ≤ (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ *
      ((2 * (Fintype.card V : ℝ)) ^ (-(2 ^ 9 : ℝ) * (d : ℝ) * (s : ℝ) ^ (-2 : ℤ)))) :
    IsAvoidable G L := by
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    exact avoidsList_of_isEmpty (isStandardColoring_iff.mp hG).2.2.1 L
  | inr hne =>
    have hs_le : s ≤ d := hG.le_degree
    have hd_lt_n : d < Fintype.card V := hG.degree_lt_card
    have hs_pos : 0 < s := by omega
    have hd_pos : 0 < d := by omega
    have hs_r_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hβ_nonneg : 0 ≤ β := by
      obtain ⟨e_val, he_val⟩ :=
        edgeSet_nonempty_of_isRegularOfDegree (isStandardColoring_iff.mp hG).1 (by omega)
      have hcard := (isBetaSparse_iff.mp hL).1 ⟨e_val, he_val⟩
      exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hcard) hs_r_pos
    rcases eq_or_lt_of_le hβ_nonneg with rfl | hβ_pos
    · exact avoidsList_of_nonpos_beta (isStandardColoring_iff.mp hG).2.2.1 le_rfl hL
    · set γ : ℝ := (2 : ℝ) ^ (-9 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹
      set τ : ℝ := (2 : ℝ) ^ (-7 : ℤ)
      set ε : ℝ := (2 : ℝ) ^ (-3 : ℤ)
      have hs_le_d_r : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs_le
      have hsd_le_one : (s : ℝ) * (d : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hd_r_pos]
        exact hs_le_d_r
      have hγ_pos : 0 < γ := by positivity
      have hγ_lt : γ < 1 := by
        have h1 : γ ≤ (2 : ℝ) ^ (-9 : ℤ) := by
          dsimp [γ]
          rw [mul_assoc]
          exact mul_le_of_le_one_right (by positivity) hsd_le_one
        linarith [show (2 : ℝ) ^ (-9 : ℤ) < 1 by norm_num]
      have hτ_pos : 0 < τ := by norm_num [τ]
      have hτ_lt : τ < 1 := by norm_num [τ]
      have hε_pos : 0 < ε := by norm_num [ε]
      have hε_lt : ε < 1 := by norm_num [ε]
      obtain ⟨hβγ, hτβ, hineq1⟩ := maintheorem_prob_ineq hs hs_le hd_lt_n hβ_pos hβ
      obtain ⟨ρ, hcond⟩ :=
        lemma1 hG hβ_nonneg hγ_pos hγ_lt hτ_pos hτ_lt hβγ hτβ hL hineq1
      have hineq2 : (s : ℝ) - τ * (s : ℝ) - 12 * γ * (s : ℝ) - 4 * ε * (s : ℝ) -
          (20 * γ / ε) * (d : ℝ) > 0 := by
        have hγ_bound : 12 * γ ≤ 3 / 128 := by
          dsimp [γ]
          calc 12 * ((2 : ℝ) ^ (-9 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹)
              = (3 / 128 : ℝ) * ((s : ℝ) * (d : ℝ)⁻¹) := by norm_num; ring
            _ ≤ (3 / 128 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsd_le_one (by norm_num)
            _ = 3 / 128 := mul_one _
        have h12γ : 12 * γ * (s : ℝ) ≤ (3 / 128 : ℝ) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right hγ_bound hs_r_pos.le
        have h20γ : (20 * γ / ε) * (d : ℝ) = (40 / 128 : ℝ) * (s : ℝ) := by
          dsimp [γ, ε]
          field_simp
          norm_num
        have hτs : τ * (s : ℝ) = (1 / 128 : ℝ) * (s : ℝ) := by norm_num [τ]
        have hεs : 4 * ε * (s : ℝ) = (64 / 128 : ℝ) * (s : ℝ) := by norm_num [ε]
        have h532 : (5 / 32 : ℝ) * (s : ℝ) ≤
            (s : ℝ) - τ * (s : ℝ) - 12 * γ * (s : ℝ) - 4 * ε * (s : ℝ) -
              (20 * γ / ε) * (d : ℝ) := by
          linarith
        have hpos : (0 : ℝ) < (5 / 32 : ℝ) * (s : ℝ) := by positivity
        linarith
      obtain ⟨P, -, -, hAvoids⟩ :=
        lemma2 hG hγ_pos hγ_lt hτ_pos hτ_lt hε_pos hε_lt hcond hineq2
      exact isAvoidable_iff.mpr ⟨swapDisjointCycles (h.compRight ρ) P, hAvoids⟩

/-- **Corollary 1.2**: when $s = \kappa d$ for a fixed constant
$\kappa > 0$, there exist constants $c_1, c_2 > 0$ depending only on $\kappa$ such that any
$\beta$-sparse list assignment with $\beta \le c_1 (2 n)^{-c_2 d^{-1}}$ on a finite
$(d, s)$-edge colorable graph ($s \ge 11$) is avoidable. -/
theorem shortenbeta (κ : ℝ) (hκ : 0 < κ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
        {d s : ℕ} {h : G.EdgeLabeling (Fin d)},
        IsStandardColoring G d s h → 11 ≤ s → (s : ℝ) = κ * (d : ℝ) →
        ∀ {β : ℝ} {L : G.edgeSet → Finset (Fin d)},
          IsBetaSparse G d s h β L →
          β ≤ c₁ * ((2 * (Fintype.card V : ℝ)) ^ (-c₂ * (d : ℝ)⁻¹)) →
          IsAvoidable G L := by
  refine ⟨(2 : ℝ) ^ (-11 : ℤ) * κ, (2 ^ 9 : ℝ) * κ ^ (-2 : ℤ), by positivity, by positivity, ?_⟩
  intro V _ G _ d s h hG hs hsd β L hL hβ
  have hs_le : s ≤ d := hG.le_degree
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc₁_eq : (2 : ℝ) ^ (-11 : ℤ) * κ = (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ := by
    rw [hsd]
    field_simp
  have hexp_eq : -((2 ^ 9 : ℝ) * κ ^ (-2 : ℤ)) * (d : ℝ)⁻¹ =
      -(2 ^ 9 : ℝ) * (d : ℝ) * (s : ℝ) ^ (-2 : ℤ) := by
    have hz1 : κ ^ (-2 : ℤ) = (κ ^ (2 : ℕ))⁻¹ := by simp [zpow_neg]
    have hz2 : (s : ℝ) ^ (-2 : ℤ) = ((s : ℝ) ^ (2 : ℕ))⁻¹ := by simp [zpow_neg]
    rw [hz1, hz2, hsd]
    field_simp
  rw [hc₁_eq, hexp_eq] at hβ
  exact maintheorem hG hs hL hβ

/-- **Corollary 1.3**: if $s = \kappa d$ with $0 < \kappa \le 1$ and
$d \ge c \log n$ ($c > 0$), then there exists a constant $\beta > 0$ depending only on $\kappa$
and $c$ such that every $\beta$-sparse list assignment on any finite $(d, s)$-edge colorable
graph ($s \ge 11$) is avoidable. -/
theorem constantbeta (κ c : ℝ) (hκ_pos : 0 < κ) (_hκ_le : κ ≤ 1) (hc : 0 < c) :
    ∃ β : ℝ, 0 < β ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
        {d s : ℕ} {h : G.EdgeLabeling (Fin d)},
        IsStandardColoring G d s h → 11 ≤ s → (s : ℝ) = κ * (d : ℝ) →
        c * Real.log (Fintype.card V : ℝ) ≤ (d : ℝ) →
        ∀ {L : G.edgeSet → Finset (Fin d)},
          IsBetaSparse G d s h β L → IsAvoidable G L := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hshort⟩ := shortenbeta κ hκ_pos
  refine ⟨c₁ * Real.exp (-2 * c₂ / c), by positivity, ?_⟩
  intro V _ G _ d s h hG hs hsd hd_log L hL
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    exact avoidsList_of_isEmpty (isStandardColoring_iff.mp hG).2.2.1 L
  | inr hne =>
    have hs_le : s ≤ d := hG.le_degree
    have hd_lt_n : d < Fintype.card V := hG.degree_lt_card
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge : (12 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (show 12 ≤ Fintype.card V by omega)
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    have hlog_two : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog_mul : Real.log (2 * (Fintype.card V : ℝ)) =
        Real.log 2 + Real.log (Fintype.card V : ℝ) :=
      Real.log_mul (by norm_num) hn_pos.ne'
    have hlog_le : Real.log (2 * (Fintype.card V : ℝ)) ≤ 2 * Real.log (Fintype.card V : ℝ) := by
      linarith
    have hc_log : Real.log (Fintype.card V : ℝ) ≤ (d : ℝ) / c :=
      (le_div_iff₀ hc).mpr (by linarith)
    have hlog_dc : Real.log (2 * (Fintype.card V : ℝ)) ≤ 2 * ((d : ℝ) / c) := by
      linarith
    have hc₂d_nonpos : -c₂ * (d : ℝ)⁻¹ ≤ 0 := by
      have : 0 ≤ c₂ * (d : ℝ)⁻¹ := by positivity
      linarith
    have hexp_arg : -2 * c₂ / c ≤ Real.log (2 * (Fintype.card V : ℝ)) * (-c₂ * (d : ℝ)⁻¹) := by
      have h1 : (2 * ((d : ℝ) / c)) * (-c₂ * (d : ℝ)⁻¹) ≤
          Real.log (2 * (Fintype.card V : ℝ)) * (-c₂ * (d : ℝ)⁻¹) :=
        mul_le_mul_of_nonpos_right hlog_dc hc₂d_nonpos
      have h2 : (2 * ((d : ℝ) / c)) * (-c₂ * (d : ℝ)⁻¹) = -2 * c₂ / c := by
        field_simp
      linarith
    have hexp_le : Real.exp (-2 * c₂ / c) ≤
        (2 * (Fintype.card V : ℝ)) ^ (-c₂ * (d : ℝ)⁻¹) := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < 2 * (Fintype.card V : ℝ))]
      exact Real.exp_le_exp.mpr hexp_arg
    have hβ_le : c₁ * Real.exp (-2 * c₂ / c) ≤
        c₁ * ((2 * (Fintype.card V : ℝ)) ^ (-c₂ * (d : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left hexp_le hc₁_pos.le
    exact hshort hG hs hsd hL hβ_le

/-- **Corollary 1.4**: if $G$ is a finite $(d, s)$-edge colorable graph
of order $n$ with $s \ge 11$ and
$n \le \frac{1}{2} (2^{-11} c^{-1} s^2 d^{-1})^{2^{-9} d^{-1} s^2}$, then every $(c / s)$-sparse
list assignment on $G$ is avoidable. -/
theorem constantlist1 {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    (hs : 11 ≤ s) {c : ℝ}
    (hn : (Fintype.card V : ℝ) ≤ (1 / 2 : ℝ) *
      ((2 : ℝ) ^ (-11 : ℤ) * c⁻¹ * (s : ℝ) ^ 2 * (d : ℝ)⁻¹) ^
        ((2 : ℝ) ^ (-9 : ℤ) * (d : ℝ)⁻¹ * (s : ℝ) ^ 2))
    {L : G.edgeSet → Finset (Fin d)} (hL : IsBetaSparse G d s h (c / (s : ℝ)) L) :
    IsAvoidable G L := by
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    exact avoidsList_of_isEmpty (isStandardColoring_iff.mp hG).2.2.1 L
  | inr hne =>
    have hs_le : s ≤ d := hG.le_degree
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases le_or_gt c 0 with hc0 | hc_pos
    · have hβ_nonpos : c / (s : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc0 hs_pos.le
      exact avoidsList_of_nonpos_beta (isStandardColoring_iff.mp hG).2.2.1 hβ_nonpos hL
    · set A : ℝ := (2 : ℝ) ^ (-11 : ℤ) * c⁻¹ * (s : ℝ) ^ 2 * (d : ℝ)⁻¹
      set p : ℝ := (2 : ℝ) ^ (-9 : ℤ) * (d : ℝ)⁻¹ * (s : ℝ) ^ 2
      have hA_pos : 0 < A := by positivity
      have hp_pos : 0 < p := by positivity
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have h2n_le : 2 * (Fintype.card V : ℝ) ≤ A ^ p := by linarith
      have hpow_le : (2 * (Fintype.card V : ℝ)) ^ p⁻¹ ≤ (A ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (by positivity) h2n_le (by positivity)
      have hAp_eq : (A ^ p) ^ p⁻¹ = A := by
        rw [← Real.rpow_mul hA_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
      rw [hAp_eq] at hpow_le
      have h2n_pow_pos : 0 < (2 * (Fintype.card V : ℝ)) ^ p⁻¹ :=
        Real.rpow_pos_of_pos (by positivity) _
      have hinv_le : A⁻¹ ≤ (2 * (Fintype.card V : ℝ)) ^ (-p⁻¹) := by
        rw [Real.rpow_neg (by positivity)]
        exact (inv_le_inv₀ hA_pos h2n_pow_pos).mpr hpow_le
      have hp_inv_eq : -p⁻¹ = -(2 ^ 9 : ℝ) * (d : ℝ) * (s : ℝ) ^ (-2 : ℤ) := by
        dsimp [p]
        have hz : (s : ℝ) ^ (-2 : ℤ) = ((s : ℝ) ^ (2 : ℕ))⁻¹ := by simp [zpow_neg]
        rw [hz]
        field_simp
      have hβ_eq : c / (s : ℝ) = ((2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹) * A⁻¹ := by
        dsimp [A]
        field_simp
      have hβ : c / (s : ℝ) ≤ (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹ *
          ((2 * (Fintype.card V : ℝ)) ^ (-(2 ^ 9 : ℝ) * (d : ℝ) * (s : ℝ) ^ (-2 : ℤ))) := by
        rw [hβ_eq, ← hp_inv_eq]
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hinv_le
          (by positivity : 0 ≤ (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) * (d : ℝ)⁻¹)
      exact maintheorem hG hs hL hβ

/-- **Corollary 1.5**: if $G$ is a finite $(d, s)$-edge colorable graph
of order $n$ with $s \ge 11$ and
$n \le \frac{1}{2} (2^{-11} s^{2 - c} d^{-1})^{2^{-9} d^{-1} s^2}$, then every $s^{c - 1}$-sparse
list assignment on $G$ is avoidable. -/
theorem constantlist2 {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    (hs : 11 ≤ s) {c : ℝ}
    (hn : (Fintype.card V : ℝ) ≤ (1 / 2 : ℝ) *
      ((2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) ^ (2 - c) * (d : ℝ)⁻¹) ^
        ((2 : ℝ) ^ (-9 : ℤ) * (d : ℝ)⁻¹ * (s : ℝ) ^ 2))
    {L : G.edgeSet → Finset (Fin d)} (hL : IsBetaSparse G d s h ((s : ℝ) ^ (c - 1)) L) :
    IsAvoidable G L := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (2 : ℝ) ^ (-11 : ℤ) * ((s : ℝ) ^ c)⁻¹ * (s : ℝ) ^ 2 * (d : ℝ)⁻¹ =
      (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) ^ (2 - c) * (d : ℝ)⁻¹ := by
    have hr : ((s : ℝ) ^ c)⁻¹ * (s : ℝ) ^ 2 = (s : ℝ) ^ (2 - c) := by
      rw [← Real.rpow_neg hs_pos.le, ← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_add hs_pos]
      ring_nf
    calc (2 : ℝ) ^ (-11 : ℤ) * ((s : ℝ) ^ c)⁻¹ * (s : ℝ) ^ 2 * (d : ℝ)⁻¹
        = (2 : ℝ) ^ (-11 : ℤ) * (((s : ℝ) ^ c)⁻¹ * (s : ℝ) ^ 2) * (d : ℝ)⁻¹ := by ring
      _ = (2 : ℝ) ^ (-11 : ℤ) * (s : ℝ) ^ (2 - c) * (d : ℝ)⁻¹ := by rw [hr]
  have h2 : (s : ℝ) ^ c / (s : ℝ) = (s : ℝ) ^ (c - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (s : ℝ), ← Real.rpow_add hs_pos, sub_eq_add_neg]
  rw [← h1] at hn
  rw [← h2] at hL
  exact constantlist1 hG hs hn hL

end MainTheoremAndCorollaries

section NonVacuity

/-- Joint non-vacuity check for **Theorem 1.1** (`maintheorem`) on $Q_{11}$ (`hypercubeGraph 11`)
with `hypercubeColoring 11`, positive $\beta$, and empty lists, verifying that all hypotheses hold
simultaneously and yield `IsAvoidable`. -/
theorem hypercube11_maintheorem_nonvacuous :
    let G := hypercubeGraph 11
    let h := hypercubeColoring 11
    let β : ℝ := (2 : ℝ) ^ (-11 : ℤ) * (11 : ℝ) * (11 : ℝ)⁻¹ *
      ((2 * (Fintype.card (Fin 11 → Bool) : ℝ)) ^
        (-(2 ^ 9 : ℝ) * (11 : ℝ) * (11 : ℝ) ^ (-2 : ℤ)))
    let L : G.edgeSet → Finset (Fin 11) := fun _ ↦ ∅
    0 < β ∧
    IsStandardColoring G 11 11 h ∧
    11 ≤ (11 : ℕ) ∧
    IsBetaSparse G 11 11 h β L ∧
    β ≤ (2 : ℝ) ^ (-11 : ℤ) * (11 : ℝ) * (11 : ℝ)⁻¹ *
      ((2 * (Fintype.card (Fin 11 → Bool) : ℝ)) ^
        (-(2 ^ 9 : ℝ) * (11 : ℝ) * (11 : ℝ) ^ (-2 : ℤ))) ∧
    IsAvoidable G L := by
  dsimp only
  set G := hypercubeGraph 11
  set h := hypercubeColoring 11
  set β : ℝ := (2 : ℝ) ^ (-11 : ℤ) * (11 : ℝ) * (11 : ℝ)⁻¹ *
    ((2 * (Fintype.card (Fin 11 → Bool) : ℝ)) ^
      (-(2 ^ 9 : ℝ) * (11 : ℝ) * (11 : ℝ) ^ (-2 : ℤ)))
  set L : G.edgeSet → Finset (Fin 11) := fun _ ↦ ∅
  have hβ_pos : 0 < β := by
    have hcard : 0 < (2 * (Fintype.card (Fin 11 → Bool) : ℝ)) := by simp
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hcard _)
  have hG : IsStandardColoring G 11 11 h := hypercubeGraph_isStandardColoring 11
  have hL : IsBetaSparse G 11 11 h β L := isBetaSparse_iff.mpr ⟨
    fun _ ↦ by
      rw [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hβ_pos.le (by norm_num),
    fun v c ↦ by
      have hE : {e : G.edgeSet | v ∈ (e : Sym2 _) ∧ c ∈ L e} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ he ↦ Finset.notMem_empty c he.2
      rw [hE, Set.ncard_empty, Nat.cast_zero]
      exact mul_nonneg hβ_pos.le (by norm_num),
    fun e₁ M _ c ↦ by
      have hE : {e : G.edgeSet |
          (e : Sym2 _) ∈ M ∩ (edgeNeighborhood G 6 e₁).edgeSet ∧ c ∈ L e} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ he ↦ Finset.notMem_empty c he.2
      rw [hE, Set.ncard_empty, Nat.cast_zero]
      exact mul_nonneg hβ_pos.le (by norm_num)⟩
  exact ⟨hβ_pos, hG, le_rfl, hL, le_rfl, maintheorem hG le_rfl hL le_rfl⟩

private lemma two_pow_pos (n : ℕ) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private lemma two_pow_ge_11 {n : ℕ} (hn : 4 ≤ n) : 11 ≤ 2 ^ n :=
  le_trans (by decide : 11 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) hn)

private lemma two_pow_eq_half_succ (n : ℕ) :
    (2 : ℝ) ^ n = (1 / 2 : ℝ) * (2 : ℝ) ^ (n + 1) := by
  rw [pow_succ]
  ring

/-- Joint non-vacuity check for **Corollary 1.4** (`constantlist1`) on $Q_{2^{530}}$
(`hypercubeGraph (2 ^ 530)`) with $d = s = 2^{530}$, $c = 1$, $\beta = 1 / s$, and a nontrivial
singleton list $L(e_0) = \{h(e_0)\}$ at one fixed edge $e_0$ and $\emptyset$ elsewhere. -/
theorem hypercube_constantlist1_nonvacuous :
    let d := 2 ^ 530
    let G := hypercubeGraph d
    let h := hypercubeColoring d
    let c : ℝ := 1
    ∃ (e₀ : G.edgeSet) (L : G.edgeSet → Finset (Fin d)),
      L e₀ = {h e₀} ∧
      L e₀ ≠ ∅ ∧
      (∀ e : G.edgeSet, e ≠ e₀ → L e = ∅) ∧
      IsStandardColoring G d d h ∧
      11 ≤ d ∧
      (Fintype.card (Fin d → Bool) : ℝ) ≤ (1 / 2 : ℝ) *
        ((2 : ℝ) ^ (-11 : ℤ) * c⁻¹ * (d : ℝ) ^ 2 * (d : ℝ)⁻¹) ^
          ((2 : ℝ) ^ (-9 : ℤ) * (d : ℝ)⁻¹ * (d : ℝ) ^ 2) ∧
      IsBetaSparse G d d h (c / (d : ℝ)) L ∧
      IsAvoidable G L := by
  classical
  dsimp only
  let d : ℕ := 2 ^ 530
  let G := hypercubeGraph d
  let h := hypercubeColoring d
  let c : ℝ := 1
  have hd_pos : 0 < d := two_pow_pos 530
  have hd_ge11 : 11 ≤ d := two_pow_ge_11 (by decide : 4 ≤ 530)
  let x₀ : Fin d → Bool := fun _ ↦ false
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have he₀_adj : G.Adj x₀ (Function.update x₀ i₀ (!x₀ i₀)) :=
    adj_hypercubeGraph_update x₀ i₀ (Bool.not_ne_self _)
  let e₀ : G.edgeSet := ⟨s(x₀, Function.update x₀ i₀ (!x₀ i₀)), he₀_adj⟩
  let L : G.edgeSet → Finset (Fin d) := fun e ↦ if e = e₀ then {h e₀} else ∅
  have hL_e₀ : L e₀ = {h e₀} := ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)
  have hL_ne : L e₀ ≠ ∅ := by
    rw [hL_e₀]
    exact Finset.singleton_ne_empty _
  have hL_other : ∀ e : G.edgeSet, e ≠ e₀ → L e = ∅ := fun e he ↦
    ite_eq_right_iff.mpr (fun heq ↦ absurd heq he)
  have hG : IsStandardColoring G d d h := hypercubeGraph_isStandardColoring d
  have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hcard_eq : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hd_val : (d : ℝ) = (2 : ℝ) ^ (530 : ℕ) := by
    dsimp only [d]
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hbase_eq : (2 : ℝ) ^ (-11 : ℤ) * c⁻¹ * (d : ℝ) ^ 2 * (d : ℝ)⁻¹ = (2 : ℝ) ^ (519 : ℕ) := by
    have h11 : (2 : ℝ) ^ (-11 : ℤ) * (2 : ℝ) ^ (11 : ℕ) = 1 := by norm_num
    have hpow : (2 : ℝ) ^ (-11 : ℤ) * (2 : ℝ) ^ (530 : ℕ) = (2 : ℝ) ^ (519 : ℕ) := by
      rw [show (530 : ℕ) = 11 + 519 by decide, pow_add, ← mul_assoc, h11, one_mul]
    rw [show c = 1 by rfl, inv_one, mul_one]
    calc (2 : ℝ) ^ (-11 : ℤ) * (d : ℝ) ^ 2 * (d : ℝ)⁻¹
        = (2 : ℝ) ^ (-11 : ℤ) * (d : ℝ) := by field_simp
      _ = (2 : ℝ) ^ (519 : ℕ) := by rw [hd_val, hpow]
  have hexp_eq : (2 : ℝ) ^ (-9 : ℤ) * (d : ℝ)⁻¹ * (d : ℝ) ^ 2 = ((2 ^ 521 : ℕ) : ℝ) := by
    have h9 : (2 : ℝ) ^ (-9 : ℤ) * (2 : ℝ) ^ (9 : ℕ) = 1 := by norm_num
    have hpow : (2 : ℝ) ^ (-9 : ℤ) * (2 : ℝ) ^ (530 : ℕ) = (2 : ℝ) ^ (521 : ℕ) := by
      rw [show (530 : ℕ) = 9 + 521 by decide, pow_add, ← mul_assoc, h9, one_mul]
    calc (2 : ℝ) ^ (-9 : ℤ) * (d : ℝ)⁻¹ * (d : ℝ) ^ 2
        = (2 : ℝ) ^ (-9 : ℤ) * (d : ℝ) := by field_simp
      _ = (2 : ℝ) ^ (521 : ℕ) := by rw [hd_val, hpow]
      _ = ((2 ^ 521 : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hn_le : (Fintype.card (Fin d → Bool) : ℝ) ≤ (1 / 2 : ℝ) *
      ((2 : ℝ) ^ (-11 : ℤ) * c⁻¹ * (d : ℝ) ^ 2 * (d : ℝ)⁻¹) ^
        ((2 : ℝ) ^ (-9 : ℤ) * (d : ℝ)⁻¹ * (d : ℝ) ^ 2) := by
    rw [hcard_eq, hbase_eq, hexp_eq, Real.rpow_natCast, ← pow_mul]
    have hd_eq : d = 512 * 2 ^ 521 := by
      dsimp only [d]
      have h512 : (2 : ℕ) ^ 9 = 512 := by decide
      rw [show (530 : ℕ) = 9 + 521 by decide, pow_add, h512]
    have h2_pos : 1 ≤ 2 ^ 521 := Nat.succ_le_of_lt (two_pow_pos 521)
    have h530 : d + 1 ≤ 519 * 2 ^ 521 := by omega
    have hpow_le : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (519 * 2 ^ 521) :=
      pow_le_pow_right₀ (by norm_num) h530
    calc (2 : ℝ) ^ d
        = (1 / 2 : ℝ) * (2 : ℝ) ^ (d + 1) := two_pow_eq_half_succ d
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (519 * 2 ^ 521) :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  have hmul_one : (c / (d : ℝ)) * (d : ℝ) = 1 := by
    dsimp only [c]
    field_simp
  have hL_sparse : IsBetaSparse G d d h (c / (d : ℝ)) L := by
    rw [isBetaSparse_iff, hmul_one]
    refine ⟨fun e ↦ ?_, fun v col ↦ ?_, fun e₁ M _ col ↦ ?_⟩
    · by_cases he : e = e₀
      · rw [he, hL_e₀, Finset.card_singleton, Nat.cast_one]
      · rw [hL_other e he, Finset.card_empty, Nat.cast_zero]
        norm_num
    · have hsub : {e : G.edgeSet | v ∈ (e : Sym2 _) ∧ col ∈ L e} ⊆ {e₀} := by
        intro e he
        by_contra hne
        rw [Set.mem_singleton_iff] at hne
        have hmem : col ∈ L e := he.2
        rw [hL_other e hne] at hmem
        exact Finset.notMem_empty col hmem
      have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton e₀)
      rw [Set.ncard_singleton] at hcard
      exact_mod_cast hcard
    · have hsub : {e : G.edgeSet |
          (e : Sym2 _) ∈ M ∩ (edgeNeighborhood G 6 e₁).edgeSet ∧ col ∈ L e} ⊆ {e₀} := by
        intro e he
        by_contra hne
        rw [Set.mem_singleton_iff] at hne
        have hmem : col ∈ L e := he.2
        rw [hL_other e hne] at hmem
        exact Finset.notMem_empty col hmem
      have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton e₀)
      rw [Set.ncard_singleton] at hcard
      exact_mod_cast hcard
  exact ⟨e₀, L, hL_e₀, hL_ne, hL_other, hG, hd_ge11, hn_le, hL_sparse,
    constantlist1 hG hd_ge11 hn_le hL_sparse⟩

end NonVacuity

end Papers.arxiv_1904_07728
