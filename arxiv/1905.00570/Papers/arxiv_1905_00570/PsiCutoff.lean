module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Yao Yu, Hao Zhou, "On
   self-conjugate $(s, s+1,\ldots, s+k)$-core partitions", arXiv:1905.00570,
   https://arxiv.org/abs/1905.00570v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_00570.PsiWalk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertical Cutoff Characterization, Geometric Coloring Rules, and Forward Map $\psi$

This module establishes the inductive greedy-walk invariant for $\psi$, proves the exact vertical
black-point cutoff equivalence `isBlackOdd_iff_le_oddBlackCutoff` and endpoint characterization
`psiSteps_endpoint_spec`, defines the piecewise-linear path ordinate `oddPathEvalY` to prove all
five geometric coloring properties of Lemma 2.16, constructs the forward map
`psiMap : NiceCoordIdeal (2 * m) (2 * k + 1) → QOddSet m k` for $k \le m$, and
relates `psiStepsFrom` to the Case 1 / Case 2 branching of the source text under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1905_00570.isBlackOdd_iff_le_oddBlackCutoff`: exact vertical cutoff equivalence
  for visible points in $[0, 2m + 1]$.
- `Papers.arxiv_1905_00570.psiSteps_endpoint_spec`: endpoint and parity characterization of
  `psiSteps m k I`.
- `Papers.arxiv_1905_00570.oddPathEvalY`, `Papers.arxiv_1905_00570.oddPathEvalY_cutoff_rel`,
  `Papers.arxiv_1905_00570.lempsi2_on_path`, `Papers.arxiv_1905_00570.lempsi2_right_neg`,
  `Papers.arxiv_1905_00570.lempsi2_right_nonneg`, `Papers.arxiv_1905_00570.lempsi2_above`,
  `Papers.arxiv_1905_00570.lempsi2_below`, `Papers.arxiv_1905_00570.lempsi2`:
  piecewise-linear ordinate and five-part geometric coloring characterization.
- `Papers.arxiv_1905_00570.psiSteps_starts_nonUp`, `Papers.arxiv_1905_00570.psiMap`,
  `Papers.arxiv_1905_00570.qOddSteps`, `Papers.arxiv_1905_00570.qOddSteps_psiMap`,
  `Papers.arxiv_1905_00570.psiMap_well_defined`, `Papers.arxiv_1905_00570.lempsi1`:
  forward map $\psi$ and well-definedness for $k \le m$.
- `Papers.arxiv_1905_00570.isBlackOdd_horiz_of_up_of_pos`,
  `Papers.arxiv_1905_00570.psiStepsFrom_eq_paper_cases_of_pos`,
  `Papers.arxiv_1905_00570.psiStepsLiteral`,
  `Papers.arxiv_1905_00570.psiLiteral_k_zero_counterexample`: exact Case 1 / Case 2 agreement
  when $1 \le k$ and counterexample at $m = 1, k = 0$ to the unguarded $1 \le \ell \le 2k$ test.

## Source correspondence

Source file: `main.tex` (Section 2.2, lines 1169–1236):
- Recursive walk Case 1 / Case 2 (lines 1170–1171): `isBlackOdd_horiz_of_up_of_pos`,
  `psiStepsFrom_eq_paper_cases_of_pos`, `psiLiteral_k_zero_counterexample`.
- Lemma 2.15 (, lines 1219–1221): `psiMap_well_defined`, `lempsi1`, `psiMap`.
- Lemma 2.16 (, lines 1225–1235): `lempsi2_on_path`, `lempsi2_right_neg`,
  `lempsi2_right_nonneg`, `lempsi2_above`, `lempsi2_below`, `lempsi2`.

## Formalization Notes

In `arXiv:1905.00570v1` (Section 2.2, lines 1170–1171), Case 1 of $\psi$ gates the upward step test
$(a_{i-1} + k + 1/2, b_{i-1} + 1)$ behind the existence of a horizontal black point
$(a_{i-1} + \ell, b_{i-1})$ with $1 \le \ell \le 2k$. For $1 \le k$, upward blackness implies
horizontal blackness at $\ell = k$ (`isBlackOdd_horiz_of_up_of_pos`), so testing the upward step
first agrees identically (`psiStepsFrom_eq_paper_cases_of_pos`). At $k = 0$ (allowed by Theorem
), the range $1 \le \ell \le 0$ is empty, causing the literal Case 1 guard to miss
upward steps (`psiLiteral_k_zero_counterexample` at $m = 1, k = 0$); testing the upward step
unconditionally before horizontal steps makes $\psi$ valid for all $0 \le k \le m$.
-/

@[expose] public section

namespace Papers.arxiv_1905_00570

/-! ### Inductive Invariant and Vertical Cutoff Characterization of $\psi$ -/

private structure PsiWalkInv (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    (twoA b : ℤ) : Prop where
  h0 : 0 ≤ twoA
  hm : twoA ≤ 2 * (m : ℤ) + 1
  hvis : IsVisibleOdd twoA b
  hzero_b : twoA = 0 → b = 0
  hself : 0 < twoA → isBlackOdd m k I twoA b
  hvert_white : ∀ y : ℤ, b < y → IsVisibleOdd twoA y → ¬ isBlackOdd m k I twoA y
  hvert_black : ∀ y : ℤ, y < b → IsVisibleOdd twoA y → isBlackOdd m k I twoA y
  hhoriz_ceil : ∀ x' : ℤ, twoA < x' → x' < twoA + (2 * (k : ℤ) + 1) →
    IsVisibleOdd x' (b + 1) → ¬ isBlackOdd m k I x' (b + 1)

private theorem psiWalkInv_zero (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    PsiWalkInv m k I 0 0 where
  h0 := le_rfl
  hm := by omega
  hvis := by rw [isVisibleOdd_def]; omega
  hzero_b _ := rfl
  hself h := by omega
  hvert_white y hy _ hb := by rw [isBlackOdd_zero_iff] at hb; omega
  hvert_black y hy hvis := (isBlackOdd_zero_iff I y).mpr ⟨hy, hvis⟩
  hhoriz_ceil x' hx1 hx2 _ hb := by
    rw [isBlackOdd_nonneg (by omega)] at hb
    obtain ⟨_, _, _, ⟨hmem, _⟩⟩ := hb
    have hL := (mem_leftCoordSet_iff_snd_nonneg hmem).mpr (by dsimp; omega)
    rw [mem_leftCoordSet_two_mul_odd_iff] at hL
    omega

private theorem isBlackOdd_step_left {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {x' y : ℤ} (h : isBlackOdd m k I x' y) (hx : 0 ≤ x' - 1) :
    isBlackOdd m k I (x' - 1) (y - 1) :=
  isBlackOdd_mono_down h hx (by have := h.2.1; omega)
    (by have := h.2.2.1; rw [isVisibleOdd_iff_mod_eq] at this ⊢; omega)
    (by rw [show (x' - 1) - x' = -1 by omega, abs_of_neg (by omega)]; omega)

private theorem not_isBlackOdd_step_left {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {x' y : ℤ} (hw : ¬ isBlackOdd m k I (x' - 1) (y - 1)) (hx0 : 0 ≤ x' - 1)
    (hxm : x' - 1 ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd x' y) :
    ¬ isBlackOdd m k I x' y := fun hb ↦
  hw (isBlackOdd_mono_down hb hx0 hxm
    (by rw [isVisibleOdd_iff_mod_eq] at hvis ⊢; omega)
    (by rw [show (x' - 1) - x' = -1 by omega, abs_of_neg (by omega)]; omega))

private theorem white_strip_of_base {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {twoA X y₀ : ℤ} (h0A : 0 ≤ twoA)
    (hvert : ∀ y : ℤ, y₀ ≤ y → IsVisibleOdd twoA y → ¬ isBlackOdd m k I twoA y)
    (hbase : ∀ x' : ℤ, twoA < x' → x' ≤ X → IsVisibleOdd x' y₀ → ¬ isBlackOdd m k I x' y₀) :
    ∀ (x' y : ℤ), twoA < x' → x' ≤ X → y₀ ≤ y → IsVisibleOdd x' y → ¬ isBlackOdd m k I x' y := by
  have hind : ∀ (n : ℕ) (x' : ℤ), twoA < x' → x' ≤ X →
      IsVisibleOdd x' (y₀ + (n : ℤ)) → ¬ isBlackOdd m k I x' (y₀ + (n : ℤ)) := by
    intro n
    induction n with
    | zero => intro x' hx1 hx2 hv; simpa using hbase x' hx1 hx2 (by simpa using hv)
    | succ n ih =>
      intro x' hx1 hx2 hv hb'
      have hy_eq : y₀ + ((n + 1 : ℕ) : ℤ) - 1 = y₀ + (n : ℤ) := by omega
      have hv0 : IsVisibleOdd (x' - 1) (y₀ + (n : ℤ)) := by
        rw [isVisibleOdd_iff_mod_eq] at hv ⊢; omega
      refine not_isBlackOdd_step_left ?_ (by omega) (by have := hb'.2.1; omega) hv hb'
      rw [hy_eq]
      rcases eq_or_lt_of_le (show twoA ≤ x' - 1 by omega) with heq | hlt
      · rw [← heq]; exact hvert _ (by omega) (heq ▸ hv0)
      · exact ih (x' - 1) hlt (by omega) hv0
  intro x' y hx1 hx2 hy hv
  have hy_eq : y = y₀ + ((y - y₀).toNat : ℤ) := by omega
  rw [hy_eq] at hv ⊢
  exact hind (y - y₀).toNat x' hx1 hx2 hv

private theorem black_strip_of_base {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {twoA X y₁ : ℤ} (h0A : 0 ≤ twoA) (hXm : X ≤ 2 * (m : ℤ) + 1)
    (hvert : ∀ y : ℤ, y ≤ y₁ → IsVisibleOdd twoA y → isBlackOdd m k I twoA y)
    (hbase : ∀ x' : ℤ, twoA < x' → x' ≤ X → IsVisibleOdd x' y₁ → isBlackOdd m k I x' y₁) :
    ∀ (x' y : ℤ), twoA < x' → x' ≤ X → y ≤ y₁ → IsVisibleOdd x' y → isBlackOdd m k I x' y := by
  have hind : ∀ (n : ℕ) (x' : ℤ), twoA < x' → x' ≤ X →
      IsVisibleOdd x' (y₁ - (n : ℤ)) → isBlackOdd m k I x' (y₁ - (n : ℤ)) := by
    intro n
    induction n with
    | zero => intro x' hx1 hx2 hv; simpa using hbase x' hx1 hx2 (by simpa using hv)
    | succ n ih =>
      intro x' hx1 hx2 hv
      have hy_eq : y₁ - ((n + 1 : ℕ) : ℤ) = (y₁ - (n : ℤ)) - 1 := by omega
      rw [hy_eq] at hv ⊢
      have hv0 : IsVisibleOdd (x' - 1) (y₁ - (n : ℤ)) := by
        rw [isVisibleOdd_iff_mod_eq] at hv ⊢; omega
      have hprev : isBlackOdd m k I (x' - 1) (y₁ - (n : ℤ)) := by
        rcases eq_or_lt_of_le (show twoA ≤ x' - 1 by omega) with heq | hlt
        · rw [← heq]; exact hvert _ (by omega) (heq ▸ hv0)
        · exact ih (x' - 1) hlt (by omega) hv0
      exact isBlackOdd_mono_down hprev (by omega) (by omega) hv
        (by rw [show x' - (x' - 1) = 1 by omega, abs_of_pos (by omega)]; omega)
  intro x' y hx1 hx2 hy hv
  have hy_eq : y = y₁ - ((y₁ - y).toNat : ℤ) := by omega
  rw [hy_eq] at hv ⊢
  exact hind (y₁ - y).toNat x' hx1 hx2 hv

private theorem psiWalkInv_up {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {twoA b : ℤ} (inv : PsiWalkInv m k I twoA b)
    (hup : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)) :
    PsiWalkInv m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1) ∧
      ∀ x' y : ℤ, twoA < x' → x' < twoA + (2 * (k : ℤ) + 1) → IsVisibleOdd x' y →
        (isBlackOdd m k I x' y ↔ y ≤ b) := by
  have htwoA_pos : 0 < twoA := by
    rcases eq_or_lt_of_le inv.h0 with rfl | hlt
    · obtain rfl := inv.hzero_b rfl
      exact absurd (by simpa using hup) (not_isBlackOdd_start_up m k I)
    · exact hlt
  have hself0 := inv.hself htwoA_pos
  have hinv' : PsiWalkInv m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1) :=
    { h0 := by omega
      hm := hup.2.1
      hvis := isVisibleOdd_step twoA b .up inv.hvis
      hzero_b := fun h ↦ by omega
      hself := fun _ ↦ hup
      hvert_white := fun y hy hvis' ↦ by
        have hvis0 : IsVisibleOdd twoA (y - 1) := by
          rw [isVisibleOdd_iff_mod_eq] at hvis' ⊢; omega
        simpa [sub_add_cancel] using not_isBlackOdd_mono_up (inv.hvert_white (y - 1) (by omega)
          hvis0) inv.h0 inv.hm hvis0 (by rw [abs_of_nonneg (by omega)]; omega)
      hvert_black := fun y hy hvis' ↦ by
        have hne : y ≠ b := by
          intro rfl; have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis'; omega
        have hvis0 : IsVisibleOdd twoA (y + 1) := by
          rw [isVisibleOdd_iff_mod_eq] at hvis' ⊢; omega
        have hblk0 : isBlackOdd m k I twoA (y + 1) := by
          rcases eq_or_lt_of_le (show y + 1 ≤ b by omega) with heq | hlt
          · exact heq ▸ hself0
          · exact inv.hvert_black (y + 1) hlt hvis0
        simpa [add_sub_cancel_right] using isBlackOdd_mono_down hblk0 (by omega) hup.2.1
          (by simpa [add_sub_cancel_right] using hvis')
          (by rw [abs_of_nonneg (by omega)]; omega)
      hhoriz_ceil := fun x' hx1 hx2 hvis' hb ↦ by
        let x₀ := x' - (2 * (k : ℤ) + 1)
        have hvis0 : IsVisibleOdd x₀ (b + 1) := by
          rw [isVisibleOdd_iff_mod_eq] at hvis' ⊢; omega
        exact not_isBlackOdd_mono_up (inv.hhoriz_ceil x₀ (by omega) (by omega) hvis0)
          (by omega) (by have := hb.2.1; omega) hvis0
          (by rw [show x' - x₀ = 2 * (k : ℤ) + 1 by omega, abs_of_nonneg (by omega)])
          (by simpa using hb) }
  refine ⟨hinv', fun x' y hx1 hx2 hvis ↦ ⟨fun hb ↦ ?_, fun hy ↦ ?_⟩⟩
  · by_contra! hy
    exact white_strip_of_base (X := twoA + 2 * (k : ℤ)) (y₀ := b + 1) inv.h0
      (fun y' hy' ↦ inv.hvert_white y' (by omega))
      (fun x'' hx1' hx2' ↦ inv.hhoriz_ceil x'' hx1' (by omega))
      x' y hx1 (by omega) (by omega) hvis hb
  · rcases eq_or_lt_of_le hy with rfl | hlt
    · simpa using isBlackOdd_mono_down hup (by omega) (by have := hup.2.1; omega)
        (by simpa using hvis) (by rw [abs_of_neg (by omega)]; omega)
    · exact black_strip_of_base (X := twoA + 2 * (k : ℤ)) (y₁ := b - 1) inv.h0
        (by have := hup.2.1; omega)
        (fun y' hy' ↦ inv.hvert_black y' (by omega))
        (fun x'' hx1' hx2' hv' ↦ isBlackOdd_mono_down hself0 (by omega) (by have := hup.2.1; omega)
          hv' (by rw [abs_of_pos (by omega)]; omega))
        x' y hx1 (by omega) (by omega) hvis

private theorem psiWalkInv_horiz {m k ℓ : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {twoA b : ℤ} (inv : PsiWalkInv m k I twoA b)
    (hnot_up : ¬ isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1))
    (hℓ1 : 1 ≤ ℓ) (hℓ2k : ℓ ≤ 2 * k)
    (hblk : isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)
    (hmin : ∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ → ¬ isBlackOdd m k I (twoA + 2 * (ℓ' : ℤ)) b) :
    PsiWalkInv m k I (twoA + 2 * (ℓ : ℤ)) b ∧
      ∀ x' y : ℤ, twoA < x' → x' < twoA + 2 * (ℓ : ℤ) → IsVisibleOdd x' y →
        (isBlackOdd m k I x' y ↔ y ≤ b - 1) := by
  have h0A := inv.h0
  have hwhite_strip := white_strip_of_base (I := I) (X := twoA + 2 * (ℓ : ℤ)) (y₀ := b + 1) h0A
    (fun y' hy' ↦ inv.hvert_white y' (by omega)) (fun x' hx1 hx2 hvis' ↦ by
      have hxne : x' ≠ twoA + 2 * (ℓ : ℤ) := by
        intro rfl; have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis'; omega
      rcases lt_trichotomy x' (twoA + (2 * (k : ℤ) + 1)) with hlt | heq | hgt
      · exact inv.hhoriz_ceil x' hx1 hlt hvis'
      · rw [heq]; exact hnot_up
      · intro hb'
        let x₀ := x' - (2 * (k : ℤ) + 1)
        have hvis0 : IsVisibleOdd x₀ b := by rw [isVisibleOdd_iff_mod_eq] at hvis' ⊢; omega
        obtain ⟨ℓ', hℓ'_eq⟩ : 2 ∣ (x₀ - twoA) := by
          rw [Int.dvd_iff_emod_eq_zero]
          have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis0; omega
        have hw0 : ¬ isBlackOdd m k I x₀ b := by
          rw [show x₀ = twoA + 2 * ((ℓ'.toNat : ℕ) : ℤ) by omega]
          exact hmin ℓ'.toNat (by omega) (by omega)
        exact not_isBlackOdd_mono_up hw0 (by omega) (by have := hb'.2.1; omega) hvis0
          (by rw [show x' - x₀ = 2 * (k : ℤ) + 1 by omega, abs_of_nonneg (by omega)]) hb')
  have hblack_strip := black_strip_of_base (I := I) (X := twoA + 2 * (ℓ : ℤ) - 1) (y₁ := b - 1)
    h0A (by have := hblk.2.1; omega)
    (fun y' hy' ↦ inv.hvert_black y' (by omega)) (fun x' hx1 hx2 hvis' ↦ by
      rcases eq_or_lt_of_le h0A with h0 | hpos
      · obtain rfl := inv.hzero_b h0.symm
        have hblk0 : isBlackOdd m k I (0 + 2 * (ℓ : ℤ)) 0 := by simpa [← h0] using hblk
        by_cases hle : x' ≤ 2 * (k : ℤ) + 1
        · exact isBlackOdd_below_right_boundary I (by omega) (by have := hblk.2.1; omega)
            hvis' (by omega) hle
        · exact isBlackOdd_mono_down hblk0 (by omega) (by have := hblk.2.1; omega)
            (by simpa using hvis') (by rw [abs_of_neg (by omega)]; omega)
      · by_cases hle : x' - twoA ≤ 2 * (k : ℤ) + 1
        · exact isBlackOdd_mono_down (inv.hself hpos) (by omega) (by have := hblk.2.1; omega)
            hvis' (by rw [abs_of_pos (by omega)]; exact hle)
        · exact isBlackOdd_mono_down hblk (by omega) (by have := hblk.2.1; omega)
            hvis' (by rw [abs_of_neg (by omega)]; omega))
  have hceil' : ∀ x' : ℤ, twoA + 2 * (ℓ : ℤ) < x' →
      x' < twoA + 2 * (ℓ : ℤ) + (2 * (k : ℤ) + 1) →
      IsVisibleOdd x' (b + 1) → ¬ isBlackOdd m k I x' (b + 1) := by
    intro x' hx1 hx2 hvis' hb'
    rcases lt_trichotomy x' (twoA + (2 * (k : ℤ) + 1)) with hlt | heq | hgt
    · exact inv.hhoriz_ceil x' (by omega) hlt hvis' hb'
    · rw [heq] at hb'; exact hnot_up hb'
    · let x₀ := x' - (2 * (k : ℤ) + 1)
      have hvis0 : IsVisibleOdd x₀ b := by rw [isVisibleOdd_iff_mod_eq] at hvis' ⊢; omega
      obtain ⟨ℓ', hℓ'_eq⟩ : 2 ∣ (x₀ - twoA) := by
        rw [Int.dvd_iff_emod_eq_zero]
        have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis0; omega
      have hw0 : ¬ isBlackOdd m k I x₀ b := by
        rw [show x₀ = twoA + 2 * ((ℓ'.toNat : ℕ) : ℤ) by omega]
        exact hmin ℓ'.toNat (by omega) (by omega)
      exact not_isBlackOdd_mono_up hw0 (by omega) (by have := hb'.2.1; omega) hvis0
        (by rw [show x' - x₀ = 2 * (k : ℤ) + 1 by omega, abs_of_nonneg (by omega)]) hb'
  have hinv' : PsiWalkInv m k I (twoA + 2 * (ℓ : ℤ)) b :=
    { h0 := by omega
      hm := hblk.2.1
      hvis := isVisibleOdd_add_two twoA b ℓ inv.hvis
      hzero_b := fun h ↦ by omega
      hself := fun _ ↦ hblk
      hvert_white := fun y hy hvis' ↦ hwhite_strip _ y (by omega) le_rfl (by omega) hvis'
      hvert_black := fun y hy hvis' ↦ by
        have hne : y ≠ b - 1 := by
          intro rfl
          have h1 := isVisibleOdd_add_two twoA b ℓ inv.hvis
          rw [isVisibleOdd_iff_mod_eq] at h1 hvis'; omega
        have hvis_prev : IsVisibleOdd (twoA + 2 * (ℓ : ℤ) - 1) (y + 1) := by
          rw [isVisibleOdd_iff_mod_eq] at hvis' ⊢; omega
        have hprev := hblack_strip (twoA + 2 * (ℓ : ℤ) - 1) (y + 1)
          (by omega) le_rfl (by omega) hvis_prev
        simpa [add_sub_cancel_right] using isBlackOdd_mono_down hprev (by omega) hblk.2.1
          (by simpa [add_sub_cancel_right] using hvis')
          (by rw [show (twoA + 2 * (ℓ : ℤ)) - (twoA + 2 * (ℓ : ℤ) - 1) = 1 by omega,
            abs_of_pos (by omega)]; omega)
      hhoriz_ceil := hceil' }
  refine ⟨hinv', fun x' y hx1 hx2 hvis ↦ ⟨fun hb ↦ ?_, fun hy ↦ ?_⟩⟩
  · by_contra! hy
    rcases eq_or_lt_of_le (show b ≤ y by omega) with rfl | hy_gt
    · obtain ⟨ℓ', hℓ'_eq⟩ : 2 ∣ (x' - twoA) := by
        rw [Int.dvd_iff_emod_eq_zero]
        have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis; omega
      rw [show x' = twoA + 2 * ((ℓ'.toNat : ℕ) : ℤ) by omega] at hb
      exact hmin ℓ'.toNat (by omega) (by omega) hb
    · exact hwhite_strip x' y hx1 (le_of_lt hx2) (by omega) hvis hb
  · exact hblack_strip x' y hx1 (by omega) hy hvis

private theorem psiWalkInv_down {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {twoA b : ℤ} (inv : PsiWalkInv m k I twoA b)
    (hnot_up : ¬ isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1))
    (hnone : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 2 * k → ¬ isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)
    (hdown : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1)) :
    PsiWalkInv m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1) ∧
      ∀ x' y : ℤ, twoA < x' → x' ≤ twoA + (2 * (k : ℤ) + 1) → IsVisibleOdd x' y →
        (isBlackOdd m k I x' y ↔ y ≤ b - 1) := by
  have h0A := inv.h0
  have hwhite_b : ∀ x' : ℤ, twoA < x' → x' ≤ twoA + (2 * (k : ℤ) + 1) →
      IsVisibleOdd x' b → ¬ isBlackOdd m k I x' b := fun x' hx1 hx2 hvis' ↦ by
    have hxlt : x' < twoA + (2 * (k : ℤ) + 1) := by
      rcases eq_or_lt_of_le hx2 with rfl | hlt
      · exfalso; have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis'; omega
      · exact hlt
    obtain ⟨ℓ', hℓ'_eq⟩ : 2 ∣ (x' - twoA) := by
      rw [Int.dvd_iff_emod_eq_zero]
      have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis'; omega
    rw [show x' = twoA + 2 * ((ℓ'.toNat : ℕ) : ℤ) by omega]
    exact hnone ℓ'.toNat (by omega) (by omega)
  have hwhite_above := white_strip_of_base (I := I) (X := twoA + (2 * (k : ℤ) + 1)) (y₀ := b + 1)
    h0A (fun y' hy' ↦ inv.hvert_white y' (by omega)) (fun x' hx1 hx2 hvis' ↦ by
      rcases eq_or_lt_of_le hx2 with rfl | hlt
      · exact hnot_up
      · exact inv.hhoriz_ceil x' hx1 hlt hvis')
  have hwhite_all : ∀ x' y : ℤ, twoA < x' → x' ≤ twoA + (2 * (k : ℤ) + 1) →
      b ≤ y → IsVisibleOdd x' y → ¬ isBlackOdd m k I x' y := fun x' y hx1 hx2 hy hvis' ↦ by
    rcases eq_or_lt_of_le hy with rfl | hgt
    · exact hwhite_b x' hx1 hx2 hvis'
    · exact hwhite_above x' y hx1 hx2 (by omega) hvis'
  have hblack_all := black_strip_of_base (I := I) (X := twoA + (2 * (k : ℤ) + 1)) (y₁ := b - 1)
    h0A hdown.2.1 (fun y' hy' ↦ inv.hvert_black y' (by omega)) (fun x' hx1 hx2 hvis' ↦ by
      rcases eq_or_lt_of_le hx2 with rfl | hlt
      · exact hdown
      · rcases eq_or_lt_of_le h0A with h0 | hpos
        · obtain rfl := inv.hzero_b h0.symm
          exact isBlackOdd_below_right_boundary I (by omega) (by have := hdown.2.1; omega)
            hvis' (by omega) (by omega)
        · exact isBlackOdd_mono_down (inv.hself hpos) (by omega) (by have := hdown.2.1; omega)
            hvis' (by rw [abs_of_pos (by omega)]; omega))
  have hceil' : ∀ x' : ℤ, twoA + (2 * (k : ℤ) + 1) < x' →
      x' < twoA + (2 * (k : ℤ) + 1) + (2 * (k : ℤ) + 1) →
      IsVisibleOdd x' (b - 1 + 1) → ¬ isBlackOdd m k I x' (b - 1 + 1) := by
    intro x' hx1 hx2 hvis'
    simp only [sub_add_cancel] at hvis' ⊢
    obtain ⟨ℓ', hℓ'_eq⟩ : 2 ∣ (x' - twoA) := by
      rw [Int.dvd_iff_emod_eq_zero]
      have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis'; omega
    rw [show x' = twoA + 2 * ((ℓ'.toNat : ℕ) : ℤ) by omega]
    exact hnone ℓ'.toNat (by omega) (by omega)
  have hinv' : PsiWalkInv m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1) :=
    { h0 := by omega
      hm := hdown.2.1
      hvis := isVisibleOdd_step twoA b .down inv.hvis
      hzero_b := fun h ↦ by omega
      hself := fun _ ↦ hdown
      hvert_white := fun y hy hvis' ↦ hwhite_all _ y (by omega) le_rfl (by omega) hvis'
      hvert_black := fun y hy hvis' ↦ hblack_all _ y (by omega) le_rfl (by omega) hvis'
      hhoriz_ceil := hceil' }
  exact ⟨hinv', fun x' y hx1 hx2 hvis ↦
    ⟨fun hb ↦ by by_contra! hy; exact hwhite_all x' y hx1 hx2 (by omega) hvis hb,
     fun hy ↦ hblack_all x' y hx1 hx2 hy hvis⟩⟩

private theorem psiWalkInv_stop {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {twoA b : ℤ} (inv : PsiWalkInv m k I twoA b)
    (hnot_up : ¬ isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1))
    (hnone : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 2 * k → ¬ isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)
    (hnot_down : ¬ isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1)) :
    ((twoA = 2 * (m : ℤ) + 1 ∧ b = -1) ∨
      (b = 0 ∧ 2 * (m : ℤ) + 1 - twoA ≤ 2 * (k : ℤ) ∧ (k ≤ m → 0 < twoA))) ∧
      ∀ x' y : ℤ, twoA < x' → x' ≤ 2 * (m : ℤ) + 1 → IsVisibleOdd x' y →
        (isBlackOdd m k I x' y ↔ y ≤ -1) := by
  have h0A := inv.h0
  have hmA := inv.hm
  have hb_nonpos : b ≤ 0 := by
    by_contra! hb_pos
    have htwoA_pos : 0 < twoA := by
      rcases eq_or_lt_of_le h0A with h0 | hpos
      · have := inv.hzero_b h0.symm; omega
      · exact hpos
    have hblk := inv.hself htwoA_pos
    rw [isBlackOdd_nonneg (by omega)] at hblk
    obtain ⟨_, _, _, ⟨hmem, _⟩⟩ := hblk
    have hL := (mem_leftCoordSet_iff_snd_nonneg hmem).mpr (by dsimp; omega)
    rw [mem_leftCoordSet_two_mul_odd_iff] at hL
    exact hnot_down (isBlackOdd_mono_down (inv.hself htwoA_pos) (by omega) (by nlinarith)
      (isVisibleOdd_step twoA b .down inv.hvis) (by rw [abs_of_nonneg (by omega)]; omega))
  rcases lt_or_eq_of_le hb_nonpos with hb_neg | rfl
  · have htwoA_pos : 0 < twoA := by
      rcases eq_or_lt_of_le h0A with h0 | hpos
      · have := inv.hzero_b h0.symm; omega
      · exact hpos
    have h2m_near : 2 * (m : ℤ) + 1 - twoA ≤ 2 * (k : ℤ) := by
      by_contra! hfar
      exact hnot_down (isBlackOdd_mono_down (inv.hself htwoA_pos) (by omega) (by omega)
        (isVisibleOdd_step twoA b .down inv.hvis) (by rw [abs_of_nonneg (by omega)]; omega))
    have hb_eq : b = -1 := by
      by_contra hne
      by_cases hvis_top : IsVisibleOdd (2 * (m : ℤ) + 1) b
      · rcases eq_or_lt_of_le hmA with rfl | hlt
        · exact inv.hvert_white (-1) (by omega) (by rw [isVisibleOdd_iff_mod_eq]; omega)
            ((isBlackOdd_top_iff I (-1)).mpr ⟨by omega, by rw [isVisibleOdd_iff_mod_eq]; omega⟩)
        · obtain ⟨ℓ, hℓ_eq⟩ : 2 ∣ ((2 * (m : ℤ) + 1) - twoA) := by
            rw [Int.dvd_iff_emod_eq_zero]
            have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis_top; omega
          have htop := (isBlackOdd_top_iff I b).mpr ⟨hb_neg, hvis_top⟩
          rw [show (2 * (m : ℤ) + 1 : ℤ) = twoA + 2 * ((ℓ.toNat : ℕ) : ℤ) by omega] at htop
          exact hnone ℓ.toNat (by omega) (by omega) htop
      · have hvis_top1 : IsVisibleOdd (2 * (m : ℤ) + 1) (b + 1) := by
          rw [isVisibleOdd_iff_mod_eq] at hvis_top ⊢
          have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1; omega
        have hlt : twoA < 2 * (m : ℤ) + 1 :=
          lt_of_le_of_ne hmA fun heq ↦ hvis_top (heq ▸ inv.hvis)
        exact inv.hhoriz_ceil (2 * (m : ℤ) + 1) hlt (by omega) hvis_top1
          ((isBlackOdd_top_iff I (b + 1)).mpr ⟨by omega, hvis_top1⟩)
    subst hb_eq
    have htwoA_eq : twoA = 2 * (m : ℤ) + 1 := by
      rcases eq_or_lt_of_le hmA with heq | hlt
      · exact heq
      · exfalso
        obtain ⟨ℓ, hℓ_eq⟩ : 2 ∣ ((2 * (m : ℤ) + 1) - twoA) := by
          rw [Int.dvd_iff_emod_eq_zero]
          have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1; omega
        have htop := (isBlackOdd_top_iff I (-1)).mpr
          ⟨by omega, by rw [isVisibleOdd_iff_mod_eq]; omega⟩
        rw [show (2 * (m : ℤ) + 1 : ℤ) = twoA + 2 * ((ℓ.toNat : ℕ) : ℤ) by omega] at htop
        exact hnone ℓ.toNat (by omega) (by omega) htop
    exact ⟨Or.inl ⟨htwoA_eq, rfl⟩, fun _ _ _ _ _ ↦ by omega⟩
  · have h2m_near : 2 * (m : ℤ) + 1 - twoA ≤ 2 * (k : ℤ) := by
      rcases eq_or_lt_of_le h0A with h0 | hpos
      · rw [← h0]; by_contra! hgt
        exact hnot_down (isBlackOdd_neg_one_of_le_top I (by omega) (by omega)
          (by rw [isVisibleOdd_iff_mod_eq]; omega) (Or.inl (by omega)))
      · by_contra! hfar
        exact hnot_down (isBlackOdd_mono_down (inv.hself hpos) (by omega) (by omega)
          (isVisibleOdd_step twoA 0 .down inv.hvis) (by rw [abs_of_nonneg (by omega)]; omega))
    have hkm : k ≤ m → 0 < twoA := fun hkm ↦ by
      rcases eq_or_lt_of_le h0A with h0 | hpos
      · exfalso
        have hblk := isBlackOdd_neg_one_of_le_top I (twoA := 2 * (k : ℤ) + 1)
          (by omega) (by omega) (by rw [isVisibleOdd_iff_mod_eq]; omega) (Or.inl (by omega))
        rw [← h0] at hnot_down
        exact hnot_down (by simpa using hblk)
      · exact hpos
    have hwhite_above := white_strip_of_base (I := I) (X := 2 * (m : ℤ) + 1) (y₀ := 1) h0A
      (fun y' hy' ↦ inv.hvert_white y' (by omega))
      (fun x' hx1 hx2 hvis' ↦ inv.hhoriz_ceil x' hx1 (by omega) (by simpa using hvis'))
    have hblack_below := black_strip_of_base (I := I) (X := 2 * (m : ℤ) + 1) (y₁ := -1) h0A le_rfl
      (fun y' hy' ↦ inv.hvert_black y' (by omega)) (fun x' hx1 hx2 hvis' ↦ by
        rcases eq_or_lt_of_le h0A with h0 | hpos
        · exact isBlackOdd_below_right_boundary I (by omega) hx2 hvis' (by omega) (by omega)
        · exact isBlackOdd_mono_down (inv.hself hpos) (by omega) hx2 (by simpa using hvis')
            (by rw [abs_of_pos (by omega)]; omega))
    refine ⟨Or.inr ⟨rfl, h2m_near, hkm⟩, fun x' y' hx1 hx2 hvis' ↦ ⟨fun hb' ↦ ?_, fun hy' ↦ ?_⟩⟩
    · by_contra! hy_pos
      rcases eq_or_lt_of_le (show 0 ≤ y' by omega) with rfl | hgt
      · obtain ⟨ℓ, hℓ_eq⟩ : 2 ∣ (x' - twoA) := by
          rw [Int.dvd_iff_emod_eq_zero]
          have h1 := inv.hvis; rw [isVisibleOdd_iff_mod_eq] at h1 hvis'; omega
        rw [show x' = twoA + 2 * ((ℓ.toNat : ℕ) : ℤ) by omega] at hb'
        exact hnone ℓ.toNat (by omega) (by omega) hb'
      · exact hwhite_above x' y' hx1 hx2 (by omega) hvis' hb'
    · exact hblack_below x' y' hx1 hx2 hy' hvis'

private theorem psiStepsFrom_spec (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    ∀ (n : ℕ) (twoA b : ℤ), (2 * (m : ℤ) + 1 - twoA).toNat = n → PsiWalkInv m k I twoA b →
      twoA + (twiceLen (psiStepsFrom m k I twoA b) : ℤ) ≤ 2 * (m : ℤ) + 1 ∧
        ((twoA + (twiceLen (psiStepsFrom m k I twoA b) : ℤ) = 2 * (m : ℤ) + 1 ∧
            b + pathHeight (psiStepsFrom m k I twoA b) = -1) ∨
          (b + pathHeight (psiStepsFrom m k I twoA b) = 0 ∧
            2 * (m : ℤ) + 1 - (twoA + (twiceLen (psiStepsFrom m k I twoA b) : ℤ)) ≤ 2 * (k : ℤ) ∧
            (k ≤ m → 0 < twoA + (twiceLen (psiStepsFrom m k I twoA b) : ℤ)))) ∧
        ∀ x' y' : ℤ, twoA < x' → x' ≤ 2 * (m : ℤ) + 1 → IsVisibleOdd x' y' →
          (isBlackOdd m k I x' y' ↔
            y' ≤ oddBlackCutoffFrom twoA b (psiStepsFrom m k I twoA b) x') := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro twoA b hn inv
    rw [psiStepsFrom_unfold I inv.hm]
    by_cases hup : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)
    · simp only [hup, ↓reduceIte]
      obtain ⟨hinv', hstrip⟩ := psiWalkInv_up inv hup
      have hn' : (2 * (m : ℤ) + 1 - (twoA + (2 * (k : ℤ) + 1))).toNat < n := by
        have := hup.2.1; omega
      obtain ⟨hlen', hend', hcut'⟩ := ih _ hn' (twoA + (2 * (k : ℤ) + 1)) (b + 1) rfl hinv'
      refine ⟨?_, ?_, fun x' y' hx1 hx2 hvis ↦ ?_⟩
      · simp only [twiceLen_cons, BallotStep.twiceDx_up, Nat.cast_add]; omega
      · simp only [twiceLen_cons, BallotStep.twiceDx_up, Nat.cast_add, pathHeight_cons,
          BallotStep.dy_up]
        rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · left; exact ⟨by omega, by omega⟩
        · right; exact ⟨by omega, by omega, fun hkm ↦ by specialize h3 hkm; omega⟩
      · rcases lt_trichotomy x' (twoA + (2 * (k : ℤ) + 1)) with hlt | rfl | hgt
        · rw [oddBlackCutoffFrom_cons_lt twoA b .up _ (by
            simp only [BallotStep.twiceDx_up, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one]; exact hlt)]
          exact hstrip x' y' hx1 hlt hvis
        · rw [show twoA + (2 * (k : ℤ) + 1) =
              twoA + ((BallotStep.up (k := 2 * k + 1)).twiceDx : ℤ) by
            simp only [BallotStep.twiceDx_up, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one], oddBlackCutoffFrom_cons_eq twoA b .up _]
          simp only [BallotStep.dy_up]
          constructor
          · intro hb
            by_contra! hy
            exact hinv'.hvert_white y' hy (by simpa only [BallotStep.twiceDx_up, Nat.cast_add,
              Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hvis)
              (by simpa only [BallotStep.twiceDx_up, Nat.cast_add,
              Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hb)
          · intro hy
            rcases eq_or_lt_of_le hy with rfl | hlt
            · simpa only [BallotStep.twiceDx_up, Nat.cast_add,
              Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hup
            · simpa only [BallotStep.twiceDx_up, Nat.cast_add,
              Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
                hinv'.hvert_black y' hlt (by simpa only [BallotStep.twiceDx_up, Nat.cast_add,
              Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hvis)
        · rw [oddBlackCutoffFrom_cons_gt twoA b .up _ (by
            simp only [BallotStep.twiceDx_up, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one]; exact hgt)]
          simpa only [BallotStep.twiceDx_up, BallotStep.dy_up, Nat.cast_add, Nat.cast_mul,
            Nat.cast_ofNat, Nat.cast_one] using hcut' x' y' hgt hx2 hvis
    · simp only [hup, ↓reduceIte]
      cases hfind : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
          (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)) with
      | some ℓ =>
        dsimp only
        obtain ⟨hℓ1, hℓ2k, hblk_dec, hmin_dec⟩ := find?_range_map_succ hfind
        have hblk : isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b := by
          simpa using hblk_dec
        have hmin : ∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ → ¬ isBlackOdd m k I (twoA + 2 * (ℓ' : ℤ)) b := by
          intro ℓ' h1' hlt'
          have hfalse := hmin_dec ℓ' h1' hlt'
          simpa using hfalse
        have hbound : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 := ⟨hℓ1, by omega⟩
        simp only [hbound, and_self, ↓reduceDIte]
        obtain ⟨hinv', hstrip⟩ := psiWalkInv_horiz inv hup hℓ1 hℓ2k hblk hmin
        have hn' : (2 * (m : ℤ) + 1 - (twoA + 2 * (ℓ : ℤ))).toNat < n := by
          have := hblk.2.1; omega
        obtain ⟨hlen', hend', hcut'⟩ := ih _ hn' (twoA + 2 * (ℓ : ℤ)) b rfl hinv'
        refine ⟨?_, ?_, fun x' y' hx1 hx2 hvis ↦ ?_⟩
        · simp only [twiceLen_cons, BallotStep.twiceDx_horiz, Nat.cast_add, Nat.cast_mul,
            Nat.cast_ofNat]; omega
        · simp only [twiceLen_cons, BallotStep.twiceDx_horiz, Nat.cast_add, Nat.cast_mul,
            Nat.cast_ofNat, pathHeight_cons, BallotStep.dy_horiz]
          rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · left; exact ⟨by omega, by omega⟩
          · right; exact ⟨by omega, by omega, fun hkm ↦ by specialize h3 hkm; omega⟩
        · rcases lt_trichotomy x' (twoA + 2 * (ℓ : ℤ)) with hlt | rfl | hgt
          · have hlt' : x' < twoA + ((BallotStep.horiz ℓ hℓ1 (by omega) :
                BallotStep (2 * k + 1)).twiceDx : ℤ) := by
              simp only [BallotStep.twiceDx_horiz]; push_cast; exact hlt
            rw [oddBlackCutoffFrom_cons_lt twoA b (.horiz ℓ hℓ1 (by omega)) _ hlt']
            exact hstrip x' y' hx1 hlt hvis
          · have heq' : twoA + 2 * (ℓ : ℤ) = twoA + ((BallotStep.horiz ℓ hℓ1 (by omega) :
                BallotStep (2 * k + 1)).twiceDx : ℤ) := by
              simp only [BallotStep.twiceDx_horiz]; push_cast; rfl
            rw [heq', oddBlackCutoffFrom_cons_eq twoA b (.horiz ℓ hℓ1 (by omega)) _]
            simp only [BallotStep.dy_horiz, add_zero]
            constructor
            · intro hb
              by_contra! hy
              exact hinv'.hvert_white y' hy (by simpa [← heq'] using hvis)
                (by simpa [← heq'] using hb)
            · intro hy
              rcases eq_or_lt_of_le hy with rfl | hlt
              · exact hblk
              · exact hinv'.hvert_black y' hlt (by simpa [← heq'] using hvis)
          · have hgt' : twoA + ((BallotStep.horiz ℓ hℓ1 (by omega) :
                BallotStep (2 * k + 1)).twiceDx : ℤ) < x' := by
              simp only [BallotStep.twiceDx_horiz]; push_cast; exact hgt
            rw [oddBlackCutoffFrom_cons_gt twoA b (.horiz ℓ hℓ1 (by omega)) _ hgt']
            simpa only [BallotStep.twiceDx_horiz, BallotStep.dy_horiz, Nat.cast_mul, Nat.cast_ofNat,
              add_zero] using
              hcut' x' y' hgt hx2 hvis
      | none =>
        dsimp only
        have hnone : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 2 * k →
            ¬ isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b := by
          intro ℓ hℓ1 hℓ2k
          have hmem : ℓ ∈ (List.range (2 * k)).map (fun x : ℕ ↦ x + 1) := by
            simp only [List.mem_map, List.mem_range]; exact ⟨ℓ - 1, by omega, by omega⟩
          have hf := List.find?_eq_none.mp hfind ℓ hmem
          simpa using hf
        by_cases hdown : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1)
        · simp only [hdown, ↓reduceIte]
          obtain ⟨hinv', hstrip⟩ := psiWalkInv_down inv hup hnone hdown
          have hn' : (2 * (m : ℤ) + 1 - (twoA + (2 * (k : ℤ) + 1))).toNat < n := by
            have := hdown.2.1; omega
          obtain ⟨hlen', hend', hcut'⟩ := ih _ hn' (twoA + (2 * (k : ℤ) + 1)) (b - 1) rfl hinv'
          refine ⟨?_, ?_, fun x' y' hx1 hx2 hvis ↦ ?_⟩
          · simp only [twiceLen_cons, BallotStep.twiceDx_down, Nat.cast_add]; omega
          · simp only [twiceLen_cons, BallotStep.twiceDx_down, Nat.cast_add, pathHeight_cons,
              BallotStep.dy_down]
            rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · left; exact ⟨by omega, by omega⟩
            · right; exact ⟨by omega, by omega, fun hkm ↦ by specialize h3 hkm; omega⟩
          · rcases lt_trichotomy x' (twoA + (2 * (k : ℤ) + 1)) with hlt | rfl | hgt
            · rw [oddBlackCutoffFrom_cons_lt twoA b .down _ (by
                simp only [BallotStep.twiceDx_down, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
                  Nat.cast_one]; exact hlt)]
              exact hstrip x' y' hx1 (le_of_lt hlt) hvis
            · rw [show twoA + (2 * (k : ℤ) + 1) =
                  twoA + ((BallotStep.down (k := 2 * k + 1)).twiceDx : ℤ) by
                simp only [BallotStep.twiceDx_down, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one], oddBlackCutoffFrom_cons_eq twoA b .down _]
              simp only [BallotStep.dy_down]
              have hlt' := hstrip (twoA + (2 * (k : ℤ) + 1)) y' hx1 le_rfl
                (by simpa only [BallotStep.twiceDx_down, Nat.cast_add,
              Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hvis)
              simpa only [BallotStep.twiceDx_down, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one, sub_eq_add_neg] using hlt'
            · rw [oddBlackCutoffFrom_cons_gt twoA b .down _ (by
                simp only [BallotStep.twiceDx_down, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
                  Nat.cast_one]; exact hgt)]
              simpa only [BallotStep.twiceDx_down, BallotStep.dy_down, Nat.cast_add, Nat.cast_mul,
              Nat.cast_ofNat, Nat.cast_one, sub_eq_add_neg] using
                hcut' x' y' hgt hx2 hvis
        · simp only [hdown, ↓reduceIte]
          obtain ⟨hend', hcut'⟩ := psiWalkInv_stop inv hup hnone hdown
          refine ⟨by simpa using inv.hm, ?_, ?_⟩
          · rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · left; simpa using And.intro h1 h2
            · right; simpa using And.intro h1 (And.intro h2 h3)
          · intro x' y' hx1 hx2 hvis
            rw [oddBlackCutoffFrom_of_gt_end twoA b [] (by simp; omega)]
            exact hcut' x' y' hx1 hx2 hvis

/-! ### Specialization of `psiStepsFrom_spec` at `(0, 0)` -/

/-- Exact vertical black-point cutoff equivalence for `psiSteps m k I`: a visible point
`(twoA / 2, b)` with `0 ≤ twoA ≤ 2m + 1` is black if and only if
`b ≤ oddBlackCutoff (psiSteps m k I) twoA`. -/
theorem isBlackOdd_iff_le_oddBlackCutoff {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (h0 : 0 ≤ twoA) (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b) :
    isBlackOdd m k I twoA b ↔ b ≤ oddBlackCutoff (psiSteps m k I) twoA := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · rw [oddBlackCutoff_of_le_zero _ le_rfl, isBlackOdd_zero_iff]
    exact ⟨fun ⟨hb, _⟩ ↦ by omega, fun hb ↦ ⟨by omega, hvis⟩⟩
  · have hspec := (psiStepsFrom_spec m k I (2 * m + 1) 0 0 (by omega)
      (psiWalkInv_zero m k I)).2.2 twoA b hpos hm hvis
    rw [oddBlackCutoff_def, ite_eq_right (by omega), psiSteps_def]
    exact hspec

private theorem twiceLen_odd_step_parity {k : ℕ} (steps : List (BallotStep (2 * k + 1))) :
    (twiceLen steps : ℤ) % 2 = pathHeight steps % 2 := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    rw [twiceLen_cons, pathHeight_cons]
    cases s with
    | up | down => simp; omega
    | horiz _ _ _ => simp; omega

/-- Doubled horizontal span of `psiSteps m k I` is bounded by `2 * m + 1`. -/
theorem twiceLen_psiSteps_le (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    twiceLen (psiSteps m k I) ≤ 2 * m + 1 := by
  have hlen := (psiStepsFrom_spec m k I (2 * m + 1) 0 0 (by omega) (psiWalkInv_zero m k I)).1
  rw [psiSteps_def]
  omega

/-- Endpoint and parity characterization of `psiSteps m k I`: the walk terminates either at
`(m + 1/2, -1)` (`twiceLen = 2 * m + 1`, `pathHeight = -1`) or on the $x$-axis (`pathHeight = 0`)
within distance `k` of `m + 1/2` (and strictly positive length whenever `k ≤ m`), with `twiceLen`
even when `pathHeight = 0` and odd when `pathHeight = -1`. -/
theorem psiSteps_endpoint_spec (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    ((twiceLen (psiSteps m k I) = 2 * m + 1 ∧ pathHeight (psiSteps m k I) = -1) ∨
      (pathHeight (psiSteps m k I) = 0 ∧
        2 * (m : ℤ) + 1 - (twiceLen (psiSteps m k I) : ℤ) ≤ 2 * (k : ℤ) ∧
        (k ≤ m → 0 < twiceLen (psiSteps m k I)))) ∧
    (pathHeight (psiSteps m k I) = 0 → twiceLen (psiSteps m k I) % 2 = 0) ∧
    (pathHeight (psiSteps m k I) = -1 → twiceLen (psiSteps m k I) % 2 = 1) := by
  have hend := (psiStepsFrom_spec m k I (2 * m + 1) 0 0 (by omega) (psiWalkInv_zero m k I)).2.1
  have hpar := twiceLen_odd_step_parity (psiSteps m k I)
  refine ⟨?_, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [psiSteps_def]
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨by omega, by omega⟩
    · right; exact ⟨by omega, by omega, fun hkm ↦ by specialize h3 hkm; omega⟩
  · rw [h0] at hpar; omega
  · rw [h1] at hpar; omega

/-! ### Piecewise-Linear Path Ordinate and Five-Part Coloring Characterization -/

/-- Piecewise-linear ordinate $y(x) \in \mathbb{Q}$ of the polygonal path starting from $(0, 0)$
traced by `steps` for $x \in [0, \mathrm{twiceLen}(\text{steps}) / 2]$. -/
def oddPathEvalY {k : ℕ} : List (BallotStep (2 * k + 1)) → ℚ → ℚ
  | [], _ => 0
  | s :: rest, x =>
    if x ≤ s.dx then (s.dy : ℚ) * (x / s.dx)
    else (s.dy : ℚ) + oddPathEvalY rest (x - s.dx)

/-- Evaluation of `oddPathEvalY` on the empty step list. -/
@[simp, grind =]
theorem oddPathEvalY_nil {k : ℕ} (x : ℚ) :
    oddPathEvalY ([] : List (BallotStep (2 * k + 1))) x = 0 := rfl

/-- Recursive step equation for `oddPathEvalY`. -/
theorem oddPathEvalY_cons {k : ℕ} (s : BallotStep (2 * k + 1))
    (rest : List (BallotStep (2 * k + 1))) (x : ℚ) :
    oddPathEvalY (s :: rest) x =
      if x ≤ s.dx then (s.dy : ℚ) * (x / s.dx)
      else (s.dy : ℚ) + oddPathEvalY rest (x - s.dx) := rfl

/-- Evaluation of `oddPathEvalY` at horizontal coordinate `0`. -/
@[simp, grind =]
theorem oddPathEvalY_zero {k : ℕ} (steps : List (BallotStep (2 * k + 1))) :
    oddPathEvalY steps 0 = 0 := by
  cases steps with
  | nil => rfl
  | cons s rest =>
    have hdx_pos : (0 : ℚ) < s.dx := by
      rw [BallotStep.dx_def]
      have hpos : (0 : ℚ) < (s.twiceDx : ℚ) := by
        exact_mod_cast BallotStep.twiceDx_pos (by omega) s
      linarith
    rw [oddPathEvalY_cons, ite_eq_left (le_of_lt hdx_pos)]
    simp

/-- `oddPathEvalY` agrees with exact lattice vertex heights at every vertex of `pathVertices`. -/
theorem oddPathEvalY_vertex {k : ℕ} (steps : List (BallotStep (2 * k + 1))) {i : ℕ}
    (hi : i ≤ steps.length) :
    oddPathEvalY steps ((twiceLen (steps.take i) : ℚ) / 2) = (pathHeight (steps.take i) : ℚ) := by
  induction steps generalizing i with
  | nil => simp
  | cons s rest ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, twiceLen_cons, pathHeight_cons, Int.cast_add]
      have hdx_pos : 0 < s.twiceDx := BallotStep.twiceDx_pos (by omega) s
      have hs_dx : s.dx = (s.twiceDx : ℚ) / 2 := BallotStep.dx_def s
      cases j with
      | zero =>
        simp only [List.take_zero, twiceLen_nil, add_zero, pathHeight_nil, Int.cast_zero]
        rw [oddPathEvalY_cons, ← hs_dx, ite_eq_left le_rfl]
        have hne : s.dx ≠ 0 := by
          rw [hs_dx]
          have hq : (0 : ℚ) < (s.twiceDx : ℚ) := by exact_mod_cast hdx_pos
          linarith
        rw [div_self hne, mul_one]
      | succ j' =>
        cases rest with
        | nil => simp at hi
        | cons s' rest' =>
          have hdx'_pos : 0 < s'.twiceDx := BallotStep.twiceDx_pos (by omega) s'
          have hrest_pos : 0 < twiceLen ((s' :: rest').take (j' + 1)) := by
            simp only [List.take_succ_cons, twiceLen_cons]; omega
          have hgt : s.dx < ((s.twiceDx + twiceLen ((s' :: rest').take (j' + 1)) : ℕ) : ℚ) / 2 := by
            rw [hs_dx, Nat.cast_add]
            have hq : (0 : ℚ) < (twiceLen ((s' :: rest').take (j' + 1)) : ℚ) := by
              exact_mod_cast hrest_pos
            linarith
          rw [oddPathEvalY_cons, ite_eq_right (not_le_of_gt hgt)]
          have hsub : ((s.twiceDx + twiceLen ((s' :: rest').take (j' + 1)) : ℕ) : ℚ) / 2 - s.dx =
              (twiceLen ((s' :: rest').take (j' + 1)) : ℚ) / 2 := by
            rw [hs_dx, Nat.cast_add]; ring
          rw [hsub, ih (by omega)]

private theorem mem_tail_pathVertices_iff {K : ℕ} (steps : List (BallotStep K)) (pt : ℚ × ℤ) :
    pt ∈ (pathVertices steps).tail ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ steps.length ∧
        pt = ((twiceLen (steps.take i) : ℚ) / 2, pathHeight (steps.take i)) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, hpt⟩
    rw [List.length_tail, length_pathVertices] at hj
    rw [List.getElem_tail, getElem_pathVertices steps (j + 1)
      (by rw [length_pathVertices]; omega)] at hpt
    exact ⟨j + 1, by omega, by omega, hpt.symm⟩
  · rintro ⟨i, hi1, hile, rfl⟩
    rcases i with _ | j
    · omega
    · refine ⟨j, by rw [List.length_tail, length_pathVertices]; omega, ?_⟩
      rw [List.getElem_tail, getElem_pathVertices steps (j + 1)
        (by rw [length_pathVertices]; omega)]

private theorem mem_tail_pathVertices_cons_iff {K : ℕ} (s : BallotStep K)
    (rest : List (BallotStep K)) (twoA b : ℤ) :
    (((twoA : ℚ) / 2, b) ∈ (pathVertices (s :: rest)).tail) ↔
      (twoA = (s.twiceDx : ℤ) ∧ b = s.dy) ∨
        (((twoA - (s.twiceDx : ℤ) : ℤ) : ℚ) / 2, b - s.dy) ∈ (pathVertices rest).tail := by
  rw [mem_tail_pathVertices_iff, mem_tail_pathVertices_iff]
  constructor
  · rintro ⟨i, hi1, hile, hpt⟩
    simp only [List.length_cons] at hile
    rcases eq_or_lt_of_le hi1 with rfl | hgt
    · left
      simp only [List.take_succ_cons, List.take_zero, twiceLen_cons, twiceLen_nil, add_zero,
        pathHeight_cons, pathHeight_nil, Prod.mk.injEq] at hpt
      exact ⟨by exact_mod_cast (show (twoA : ℚ) = s.twiceDx by linarith [hpt.1]), hpt.2⟩
    · right
      refine ⟨i - 1, by omega, by omega, ?_⟩
      have hi_eq : (s :: rest).take i = s :: rest.take (i - 1) := by
        cases i with
        | zero => omega
        | succ j => simp
      rw [hi_eq, twiceLen_cons, pathHeight_cons, Prod.mk.injEq] at hpt
      ext
      · dsimp only
        have hq : (twoA : ℚ) = (s.twiceDx : ℚ) + (twiceLen (rest.take (i - 1)) : ℚ) := by
          have := hpt.1; push_cast at this ⊢; linarith
        push_cast; linarith
      · dsimp only; omega
  · rintro (⟨rfl, rfl⟩ | ⟨j, hj1, hjle, hpt⟩)
    · exact ⟨1, le_rfl, by simp, by simp⟩
    · refine ⟨j + 1, by omega, by simp; omega, ?_⟩
      simp only [List.take_succ_cons, twiceLen_cons, pathHeight_cons]
      rw [Prod.mk.injEq] at hpt ⊢
      exact ⟨by have hq := hpt.1; push_cast at hq ⊢; linarith, by omega⟩

private theorem twoA_pos_of_mem_tail_pathVertices {k : ℕ}
    {steps : List (BallotStep (2 * k + 1))} {twoA b : ℤ}
    (hmem : (((twoA : ℚ) / 2, b) ∈ (pathVertices steps).tail)) : 0 < twoA := by
  obtain ⟨i, hi1, hile, hpt⟩ := (mem_tail_pathVertices_iff steps _).mp hmem
  cases steps with
  | nil => simp at hile; omega
  | cons s rest =>
    rcases i with _ | j
    · omega
    · simp only [List.take_succ_cons, twiceLen_cons, Prod.mk.injEq] at hpt
      have hdx : 0 < s.twiceDx := BallotStep.twiceDx_pos (by omega) s
      have hq : (twoA : ℚ) = (s.twiceDx : ℚ) + (twiceLen (rest.take j) : ℚ) := by
        have := hpt.1; push_cast at this ⊢; linarith
      have hz : twoA = (s.twiceDx : ℤ) + (twiceLen (rest.take j) : ℤ) := by exact_mod_cast hq
      omega

private theorem oddBlackCutoffFrom_shift {K : ℕ} (steps : List (BallotStep K))
    (x₀ y₀ d h a : ℤ) (hlo : x₀ < a) (hhi : a ≤ x₀ + (twiceLen steps : ℤ)) :
    oddBlackCutoffFrom (x₀ + d) (y₀ + h) steps (a + d) =
      h + oddBlackCutoffFrom x₀ y₀ steps a := by
  induction steps generalizing x₀ y₀ with
  | nil => simp at hhi; omega
  | cons s rest ih =>
    simp only [twiceLen_cons, Nat.cast_add] at hhi
    rcases lt_trichotomy a (x₀ + (s.twiceDx : ℤ)) with hlt | rfl | hgt
    · rw [oddBlackCutoffFrom_cons_lt (x₀ + d) (y₀ + h) s rest (by omega),
        oddBlackCutoffFrom_cons_lt x₀ y₀ s rest hlt]
      cases s <;> dsimp only <;> omega
    · rw [show x₀ + (s.twiceDx : ℤ) + d = (x₀ + d) + (s.twiceDx : ℤ) by omega,
        oddBlackCutoffFrom_cons_eq, oddBlackCutoffFrom_cons_eq]
      omega
    · rw [oddBlackCutoffFrom_cons_gt (x₀ + d) (y₀ + h) s rest (by omega),
        oddBlackCutoffFrom_cons_gt x₀ y₀ s rest hgt]
      rw [show x₀ + d + (s.twiceDx : ℤ) = x₀ + (s.twiceDx : ℤ) + d by omega,
        show y₀ + h + s.dy = y₀ + s.dy + h by omega]
      exact ih (x₀ + (s.twiceDx : ℤ)) (y₀ + s.dy) hgt (by omega)

/-- Comparison between an integer height `b`, the piecewise-linear ordinate `oddPathEvalY`, and the
vertical cutoff `oddBlackCutoff` over `[0, twiceLen steps]`. -/
theorem oddPathEvalY_cutoff_rel {k : ℕ} (steps : List (BallotStep (2 * k + 1))) :
    ∀ {twoA b : ℤ}, 0 ≤ twoA → twoA ≤ (twiceLen steps : ℤ) →
      (((b : ℚ) = oddPathEvalY steps ((twoA : ℚ) / 2) →
          (b ≤ oddBlackCutoff steps twoA ↔
            (((twoA : ℚ) / 2, b) ∈ (pathVertices steps).tail))) ∧
        (oddPathEvalY steps ((twoA : ℚ) / 2) < (b : ℚ) → ¬ b ≤ oddBlackCutoff steps twoA) ∧
        ((b : ℚ) < oddPathEvalY steps ((twoA : ℚ) / 2) → b ≤ oddBlackCutoff steps twoA)) := by
  induction steps with
  | nil =>
    intro twoA b h0 hle
    simp only [twiceLen_nil, Nat.cast_zero] at hle
    obtain rfl : twoA = 0 := by omega
    simp only [Int.cast_zero, zero_div, oddPathEvalY_nil, oddBlackCutoff_nil]
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
    · obtain rfl : b = 0 := by exact_mod_cast hb
      refine ⟨by omega, fun hmem ↦ ?_⟩
      have hmem' : (((0 : ℤ) : ℚ) / 2, (0 : ℤ)) ∈
          (pathVertices ([] : List (BallotStep (2 * k + 1)))).tail := by simpa using hmem
      have := twoA_pos_of_mem_tail_pathVertices hmem'; omega
    · have : 0 < b := by exact_mod_cast hb
      omega
    · have : b < 0 := by exact_mod_cast hb
      omega
  | cons s rest ih =>
    intro twoA b h0 hle
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · simp only [Int.cast_zero, zero_div, oddPathEvalY_zero, oddBlackCutoff_of_le_zero _ le_rfl]
      refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
      · obtain rfl : b = 0 := by exact_mod_cast hb
        refine ⟨by omega, fun hmem ↦ ?_⟩
        have hmem' : (((0 : ℤ) : ℚ) / 2, (0 : ℤ)) ∈ (pathVertices (s :: rest)).tail := by
          simpa using hmem
        have := twoA_pos_of_mem_tail_pathVertices hmem'; omega
      · have : 0 < b := by exact_mod_cast hb
        omega
      · have : b < 0 := by exact_mod_cast hb
        omega
    · have hdx_pos : 0 < s.twiceDx := BallotStep.twiceDx_pos (by omega) s
      have hs_dx : s.dx = (s.twiceDx : ℚ) / 2 := BallotStep.dx_def s
      rcases lt_trichotomy twoA (s.twiceDx : ℤ) with hlt | rfl | hgt
      · have hx_lt_dx : (twoA : ℚ) / 2 < s.dx := by
          rw [hs_dx]
          have hq : (twoA : ℚ) < (s.twiceDx : ℚ) := by exact_mod_cast hlt
          linarith
        have hdx_pos_q : (0 : ℚ) < s.dx := by
          rw [hs_dx]
          have hq : (0 : ℚ) < (s.twiceDx : ℚ) := by exact_mod_cast hdx_pos
          linarith
        rw [oddPathEvalY_cons, ite_eq_left (le_of_lt hx_lt_dx), oddBlackCutoff_cons_pos s rest hpos,
          ite_eq_left hlt]
        have hnot_tail : (((twoA : ℚ) / 2, b) ∉ (pathVertices (s :: rest)).tail) := by
          rw [mem_tail_pathVertices_cons_iff]
          rintro (⟨heq, _⟩ | hmem)
          · omega
          · have := twoA_pos_of_mem_tail_pathVertices hmem; omega
        have hratio_pos : (0 : ℚ) < ((twoA : ℚ) / 2) / s.dx :=
          div_pos (div_pos (by exact_mod_cast hpos) zero_lt_two) hdx_pos_q
        have hratio_lt : ((twoA : ℚ) / 2) / s.dx < 1 := by
          have hmul := mul_lt_mul_of_pos_right hx_lt_dx (inv_pos.mpr hdx_pos_q)
          rwa [← div_eq_mul_inv, mul_inv_cancel₀ (ne_of_gt hdx_pos_q)] at hmul
        cases s with
        | up =>
          simp only [BallotStep.dy_up, Int.cast_one, one_mul]
          refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
          · rw [← hb] at hratio_pos hratio_lt
            have h1 : (0 : ℤ) < b := by exact_mod_cast hratio_pos
            have h2 : b < (1 : ℤ) := by exact_mod_cast hratio_lt
            omega
          · have : 0 < b := by exact_mod_cast (lt_trans hratio_pos hb)
            omega
          · have : b < 1 := by exact_mod_cast (lt_trans hb hratio_lt)
            omega
        | down =>
          simp only [BallotStep.dy_down, Int.cast_neg, Int.cast_one, neg_one_mul]
          refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
          · have h1 : (-1 : ℤ) < b := by exact_mod_cast (show (-1 : ℚ) < b by linarith)
            have h2 : b < (0 : ℤ) := by exact_mod_cast (show (b : ℚ) < 0 by linarith)
            omega
          · have : -1 < b := by exact_mod_cast (show (-1 : ℚ) < b by linarith)
            omega
          · have : b < 0 := by exact_mod_cast (show (b : ℚ) < 0 by linarith)
            omega
        | horiz ℓ hp hl =>
          simp only [BallotStep.dy_horiz, Int.cast_zero, zero_mul]
          refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
          · obtain rfl : b = 0 := by exact_mod_cast hb
            exact ⟨by omega, fun hm ↦ False.elim (hnot_tail hm)⟩
          · have : 0 < b := by exact_mod_cast hb
            omega
          · have : b < 0 := by exact_mod_cast hb
            omega
      · have hx_eq : ((s.twiceDx : ℤ) : ℚ) / 2 = s.dx := by rw [hs_dx, Int.cast_natCast]
        have hdx_ne : s.dx ≠ 0 := by
          rw [hs_dx]
          have : (0 : ℚ) < (s.twiceDx : ℚ) := by exact_mod_cast hdx_pos
          linarith
        rw [hx_eq, oddPathEvalY_cons, ite_eq_left le_rfl, div_self hdx_ne, mul_one,
          oddBlackCutoff_cons_pos s rest hpos, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
        refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
        · obtain rfl : b = s.dy := by exact_mod_cast hb
          refine ⟨fun _ ↦ ?_, fun _ ↦ le_rfl⟩
          rw [← hx_eq, mem_tail_pathVertices_cons_iff]
          exact Or.inl ⟨rfl, rfl⟩
        · have : s.dy < b := by exact_mod_cast hb
          omega
        · have : b < s.dy := by exact_mod_cast hb
          omega
      · simp only [twiceLen_cons, Nat.cast_add] at hle
        have hx_gt : ¬ (twoA : ℚ) / 2 ≤ s.dx := by
          rw [hs_dx]
          have : (s.twiceDx : ℚ) < (twoA : ℚ) := by exact_mod_cast hgt
          linarith
        have hsub_x : (twoA : ℚ) / 2 - s.dx = ((twoA - (s.twiceDx : ℤ) : ℤ) : ℚ) / 2 := by
          rw [hs_dx]; push_cast; ring
        rw [oddPathEvalY_cons, ite_eq_right hx_gt, hsub_x,
          oddBlackCutoff_cons_pos s rest hpos, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hshift := oddBlackCutoffFrom_shift rest 0 0 (s.twiceDx : ℤ) s.dy
          (twoA - (s.twiceDx : ℤ)) (by omega) (by omega)
        simp only [zero_add, sub_add_cancel] at hshift
        have hcut_eq : oddBlackCutoffFrom (s.twiceDx : ℤ) s.dy rest twoA =
            s.dy + oddBlackCutoff rest (twoA - (s.twiceDx : ℤ)) := by
          rw [hshift, oddBlackCutoff_def, ite_eq_right (by omega)]
        rw [hcut_eq, mem_tail_pathVertices_cons_iff]
        have hih := ih (twoA := twoA - (s.twiceDx : ℤ)) (b := b - s.dy) (by omega) (by omega)
        refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
        · have hb' : ((b - s.dy : ℤ) : ℚ) =
              oddPathEvalY rest (((twoA - (s.twiceDx : ℤ) : ℤ) : ℚ) / 2) := by
            rw [Int.cast_sub b s.dy]; linarith
          have h1 := hih.1 hb'
          exact ⟨fun hle_cut ↦ Or.inr (h1.mp (by omega)),
            fun hmem ↦ hmem.elim (fun ⟨heq, _⟩ ↦ by omega) (fun hm ↦ by have := h1.mpr hm; omega)⟩
        · have hb' : oddPathEvalY rest (((twoA - (s.twiceDx : ℤ) : ℤ) : ℚ) / 2) <
              ((b - s.dy : ℤ) : ℚ) := by
            rw [Int.cast_sub b s.dy]; linarith
          have := hih.2.1 hb'
          omega
        · have hb' : ((b - s.dy : ℤ) : ℚ) <
              oddPathEvalY rest (((twoA - (s.twiceDx : ℤ) : ℤ) : ℚ) / 2) := by
            rw [Int.cast_sub b s.dy]; linarith
          have := hih.2.2 hb'
          omega

/-- A visible point `((twoA : ℚ) / 2, b)` lying on the polygonal path `psiSteps m k I` is black if
and only if it is an ending point of a step of `psiSteps m k I`. -/
theorem lempsi2_on_path {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (h0 : 0 ≤ twoA) (hle : twoA ≤ (twiceLen (psiSteps m k I) : ℤ))
    (hvis : IsVisibleOdd twoA b)
    (hon : (b : ℚ) = oddPathEvalY (psiSteps m k I) ((twoA : ℚ) / 2)) :
    isBlackOdd m k I twoA b ↔ (((twoA : ℚ) / 2, b) ∈ (pathVertices (psiSteps m k I)).tail) := by
  have hlen := twiceLen_psiSteps_le m k I
  rw [isBlackOdd_iff_le_oddBlackCutoff I h0 (by omega) hvis]
  exact (oddPathEvalY_cutoff_rel (psiSteps m k I) h0 hle).1 hon

/-- For `b < 0`, every visible point `((twoA : ℚ) / 2, b)` strictly to the right of the ending
point of `psiSteps m k I` (with `twoA ≤ 2m + 1`) is black. -/
theorem lempsi2_right_neg {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (hb : b < 0) (hgt : (twiceLen (psiSteps m k I) : ℤ) < twoA)
    (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b) :
    isBlackOdd m k I twoA b := by
  rw [isBlackOdd_iff_le_oddBlackCutoff I (by omega) hm hvis, oddBlackCutoff_def,
    ite_eq_right (by omega), oddBlackCutoffFrom_of_gt_end 0 0 _ (by omega)]
  omega

/-- For `0 ≤ b`, every visible point `((twoA : ℚ) / 2, b)` strictly to the right of the ending
point of `psiSteps m k I` (with `twoA ≤ 2m + 1`) is white. -/
theorem lempsi2_right_nonneg {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (hb : 0 ≤ b) (hgt : (twiceLen (psiSteps m k I) : ℤ) < twoA)
    (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b) :
    ¬ isBlackOdd m k I twoA b := by
  rw [isBlackOdd_iff_le_oddBlackCutoff I (by omega) hm hvis, oddBlackCutoff_def,
    ite_eq_right (by omega), oddBlackCutoffFrom_of_gt_end 0 0 _ (by omega)]
  omega

/-- Every visible point `((twoA : ℚ) / 2, b)` lying strictly above `psiSteps m k I` is white. -/
theorem lempsi2_above {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (h0 : 0 ≤ twoA) (hle : twoA ≤ (twiceLen (psiSteps m k I) : ℤ))
    (hvis : IsVisibleOdd twoA b)
    (habove : oddPathEvalY (psiSteps m k I) ((twoA : ℚ) / 2) < (b : ℚ)) :
    ¬ isBlackOdd m k I twoA b := by
  have hlen := twiceLen_psiSteps_le m k I
  rw [isBlackOdd_iff_le_oddBlackCutoff I h0 (by omega) hvis]
  exact (oddPathEvalY_cutoff_rel (psiSteps m k I) h0 hle).2.1 habove

/-- Every visible point `((twoA : ℚ) / 2, b)` lying strictly below `psiSteps m k I` is black. -/
theorem lempsi2_below {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (h0 : 0 ≤ twoA) (hle : twoA ≤ (twiceLen (psiSteps m k I) : ℤ))
    (hvis : IsVisibleOdd twoA b)
    (hbelow : (b : ℚ) < oddPathEvalY (psiSteps m k I) ((twoA : ℚ) / 2)) :
    isBlackOdd m k I twoA b := by
  have hlen := twiceLen_psiSteps_le m k I
  rw [isBlackOdd_iff_le_oddBlackCutoff I h0 (by omega) hvis]
  exact (oddPathEvalY_cutoff_rel (psiSteps m k I) h0 hle).2.2 hbelow

/-- Complete five-part geometric characterization of black and white visible points
`((twoA : ℚ) / 2, b)` in `[0, m + 1/2]` relative to `psiSteps m k I`. -/
theorem lempsi2 {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (h0 : 0 ≤ twoA) (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b) :
    (twoA ≤ (twiceLen (psiSteps m k I) : ℤ) →
        (b : ℚ) = oddPathEvalY (psiSteps m k I) ((twoA : ℚ) / 2) →
        (isBlackOdd m k I twoA b ↔ (((twoA : ℚ) / 2, b) ∈ (pathVertices (psiSteps m k I)).tail))) ∧
      (b < 0 → (twiceLen (psiSteps m k I) : ℤ) < twoA → isBlackOdd m k I twoA b) ∧
      (0 ≤ b → (twiceLen (psiSteps m k I) : ℤ) < twoA → ¬ isBlackOdd m k I twoA b) ∧
      (twoA ≤ (twiceLen (psiSteps m k I) : ℤ) →
        oddPathEvalY (psiSteps m k I) ((twoA : ℚ) / 2) < (b : ℚ) → ¬ isBlackOdd m k I twoA b) ∧
      (twoA ≤ (twiceLen (psiSteps m k I) : ℤ) →
        (b : ℚ) < oddPathEvalY (psiSteps m k I) ((twoA : ℚ) / 2) → isBlackOdd m k I twoA b) :=
  ⟨fun hle hon ↦ lempsi2_on_path I h0 hle hvis hon,
   fun hb hgt ↦ lempsi2_right_neg I hb hgt hm hvis,
   fun hb hgt ↦ lempsi2_right_nonneg I hb hgt hm hvis,
   fun hle habove ↦ lempsi2_above I h0 hle hvis habove,
   fun hle hbelow ↦ lempsi2_below I h0 hle hvis hbelow⟩

/-! ### Non-Upward Start and Forward Map `psiMap` -/

/-- When `k ≤ m`, `psiSteps m k I` is nonempty and starts with a horizontal or down step
(`≠ BallotStep.up`), since `((2k + 1) / 2, 1) ∉ leftCoordSet (2 * m) (2 * k + 1)` is white while
`((2k + 1) / 2, -1)` lies in `[0, m + 1/2]` outside `rightCoordSet (2 * m) (2 * k + 1)` and is
black. -/
theorem psiSteps_starts_nonUp {m k : ℕ} (hkm : k ≤ m)
    (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    ∃ s ∈ (psiSteps m k I).head?, s ≠ BallotStep.up := by
  classical
  rw [psiSteps_def, psiStepsFrom_unfold I (by omega)]
  have hnot_up : ¬ isBlackOdd m k I (0 + (2 * (k : ℤ) + 1)) (0 + 1) := by
    simpa using not_isBlackOdd_start_up m k I
  simp only [hnot_up, ↓reduceIte]
  cases hfind : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
      (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (0 + 2 * (ℓ : ℤ)) 0)) with
  | some ℓ =>
    dsimp only
    obtain ⟨hℓ1, hℓ2k, _, _⟩ := find?_range_map_succ hfind
    have hbound : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 := ⟨hℓ1, by omega⟩
    simp only [hbound, and_self, ↓reduceDIte, List.head?_cons, Option.mem_def, Option.some.injEq,
      exists_eq_left']
    nofun
  | none =>
    dsimp only
    have hdown : isBlackOdd m k I (0 + (2 * (k : ℤ) + 1)) (0 - 1) := by
      simpa using isBlackOdd_neg_one_of_le_top I (twoA := 2 * (k : ℤ) + 1)
        (by omega) (by omega) (by rw [isVisibleOdd_iff_mod_eq]; omega) (Or.inl (by omega))
    simp only [hdown, ↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq,
      exists_eq_left']
    nofun

/-- Underlying ballot-step sequence of an element of `QOddSet m k`. -/
def qOddSteps {m k : ℕ} : QOddSet m k → List (BallotStep (2 * k + 1))
  | Sum.inl ⟨_, p⟩ => p.1.steps
  | Sum.inr p => p.1.steps

/-- Evaluation of `qOddSteps` on the height-`0` summand of `QOddSet m k`. -/
@[simp, grind =]
theorem qOddSteps_inl {m k : ℕ} (i : Fin k)
    (p : FreeBallotPath' (2 * (m - i.1)) (2 * k + 1) 0) :
    qOddSteps (Sum.inl ⟨i, p⟩ : QOddSet m k) = p.1.steps := rfl

/-- Evaluation of `qOddSteps` on the height-`(-1)` summand of `QOddSet m k`. -/
@[simp, grind =]
theorem qOddSteps_inr {m k : ℕ} (p : FreeBallotPath' (2 * m + 1) (2 * k + 1) (-1)) :
    qOddSteps (Sum.inr p : QOddSet m k) = p.1.steps := rfl

/-- Two paths in `QOddSet m k` are equal whenever their underlying step sequences agree. -/
theorem qOddSteps_injective {m k : ℕ} : Function.Injective (@qOddSteps m k) := by
  rintro (⟨i₁, p₁⟩ | p₁) (⟨i₂, p₂⟩ | p₂) h
  · dsimp only [qOddSteps] at h
    have hp₁_pos : 0 < 2 * (m - i₁.1) := FreeBallotPath'.twoS_pos (by omega) p₁
    have hp₂_pos : 0 < 2 * (m - i₂.1) := FreeBallotPath'.twoS_pos (by omega) p₂
    have hlen : 2 * (m - i₁.1) = 2 * (m - i₂.1) := by
      rw [← p₁.1.twiceLen_eq, ← p₂.1.twiceLen_eq, h]
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi
    exact congrArg (fun p ↦ (Sum.inl ⟨i₁, p⟩ : QOddSet m k)) (Subtype.ext (FreeBallotPath.ext h))
  · dsimp only [qOddSteps] at h
    have hht := p₁.1.height_eq.symm.trans (congrArg pathHeight h |>.trans p₂.1.height_eq)
    omega
  · dsimp only [qOddSteps] at h
    have hht := p₁.1.height_eq.symm.trans (congrArg pathHeight h |>.trans p₂.1.height_eq)
    omega
  · dsimp only [qOddSteps] at h
    exact congrArg Sum.inr (Subtype.ext (FreeBallotPath.ext h))

/-- Forward map $\psi : J(P'(2m, 2k + 1)) \to \mathcal{Q}'(m, k)$ for $k \le m$. -/
noncomputable def psiMap {m k : ℕ} (hkm : k ≤ m)
    (I : NiceCoordIdeal (2 * m) (2 * k + 1)) : QOddSet m k :=
  let hstart := psiSteps_starts_nonUp hkm I
  let hspec := psiSteps_endpoint_spec m k I
  if h0 : pathHeight (psiSteps m k I) = 0 then
    have hlen_le : twiceLen (psiSteps m k I) ≤ 2 * m + 1 := twiceLen_psiSteps_le m k I
    have heven : twiceLen (psiSteps m k I) % 2 = 0 := hspec.2.1 h0
    have hnear : 2 * (m : ℤ) + 1 - (twiceLen (psiSteps m k I) : ℤ) ≤ 2 * (k : ℤ) := by
      rcases hspec.1 with ⟨_, hneg⟩ | ⟨_, hn, _⟩
      · omega
      · exact hn
    let i : Fin k := ⟨m - twiceLen (psiSteps m k I) / 2, by omega⟩
    Sum.inl ⟨i, ⟨⟨psiSteps m k I, by dsimp [i]; omega, h0⟩, hstart⟩⟩
  else
    have hend : twiceLen (psiSteps m k I) = 2 * m + 1 ∧ pathHeight (psiSteps m k I) = -1 := by
      rcases hspec.1 with h | ⟨hy0, _⟩
      · exact h
      · exact absurd hy0 h0
    Sum.inr ⟨⟨psiSteps m k I, hend.1, hend.2⟩, hstart⟩

/-- The underlying step sequence of `psiMap hkm I` is `psiSteps m k I`. -/
@[simp, grind =]
theorem qOddSteps_psiMap {m k : ℕ} (hkm : k ≤ m)
    (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    qOddSteps (psiMap hkm I) = psiSteps m k I := by
  dsimp only [psiMap]
  split_ifs <;> rfl

/-- Explicit structural well-definedness of $\psi$: for `k ≤ m` and
`I : NiceCoordIdeal (2 * m) (2 * k + 1)`, `psiSteps m k I` starts with a non-upward step and
belongs either to $\mathcal{FB}'_0(m - i, 2k + 1)$ for some `i : Fin k` or to
$\mathcal{FB}'_{-1}(m + 1/2, 2k + 1)$. -/
theorem psiMap_well_defined {m k : ℕ} (hkm : k ≤ m)
    (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    (∃ i : Fin k, twiceLen (psiSteps m k I) = 2 * (m - i.1) ∧
        pathHeight (psiSteps m k I) = 0 ∧
        ∃ s ∈ (psiSteps m k I).head?, s ≠ BallotStep.up) ∨
      (twiceLen (psiSteps m k I) = 2 * m + 1 ∧
        pathHeight (psiSteps m k I) = -1 ∧
        ∃ s ∈ (psiSteps m k I).head?, s ≠ BallotStep.up) := by
  rcases hp : psiMap hkm I with ⟨i, p⟩ | p
  · left
    have hs : psiSteps m k I = p.1.steps := by
      simpa [hp] using (qOddSteps_psiMap hkm I).symm
    exact ⟨i, hs ▸ p.1.twiceLen_eq, hs ▸ p.1.height_eq, hs ▸ p.2⟩
  · right
    have hs : psiSteps m k I = p.1.steps := by
      simpa [hp] using (qOddSteps_psiMap hkm I).symm
    exact ⟨hs ▸ p.1.twiceLen_eq, hs ▸ p.1.height_eq, hs ▸ p.2⟩

/-- For `k ≤ m` and `I : NiceCoordIdeal (2 * m) (2 * k + 1)`, there is a unique path
`P : QOddSet m k` whose step list is `psiSteps m k I`. -/
theorem lempsi1 {m k : ℕ} (hkm : k ≤ m) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    ∃! P : QOddSet m k, qOddSteps P = psiSteps m k I :=
  ⟨psiMap hkm I, qOddSteps_psiMap hkm I,
    fun _ hP ↦ qOddSteps_injective (hP.trans (qOddSteps_psiMap hkm I).symm)⟩

/-! ### Positive-$k$ Horizontal-Guard Agreement and $k = 0$ Literal-Order Counterexample -/

/-- When `1 ≤ k`, blackness of the upward target `(twoA + (2k + 1), b + 1)` from a visible point
`(twoA, b)` (`0 ≤ twoA`) implies blackness of the horizontal target `(twoA + 2k, b)`. -/
theorem isBlackOdd_horiz_of_up_of_pos {m k : ℕ} (_hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k + 1)) {twoA b : ℤ}
    (h0 : 0 ≤ twoA) (hvis : IsVisibleOdd twoA b)
    (hup : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)) :
    isBlackOdd m k I (twoA + 2 * (k : ℤ)) b := by
  have hm : twoA + 2 * (k : ℤ) ≤ 2 * (m : ℤ) + 1 := by have := hup.2.1; omega
  have hdist : |(twoA + 2 * (k : ℤ)) - (twoA + (2 * (k : ℤ) + 1))| ≤ 2 * (k : ℤ) + 1 := by
    rw [show (twoA + 2 * (k : ℤ)) - (twoA + (2 * (k : ℤ) + 1)) = -1 by omega,
      abs_of_neg (by omega)]; omega
  simpa [add_sub_cancel_right] using isBlackOdd_mono_down hup (by omega) hm
    (by simpa [add_sub_cancel_right] using isVisibleOdd_add_two twoA b k hvis) hdist

/-- For `1 ≤ k`, `psiStepsFrom m k I twoA b` at any visible point `(twoA, b)` in `[0, 2m + 1]`
satisfies the two-case horizontal-existence branching verbatim (choosing the smallest `1 ≤ ℓ ≤ 2k`
via `Nat.find` when the upward target is white). -/
theorem psiStepsFrom_eq_paper_cases_of_pos {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k + 1)) {twoA b : ℤ}
    (h0 : 0 ≤ twoA) (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b) :
    psiStepsFrom m k I twoA b =
      (by
        classical
        exact
          if hcase1 : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ 2 * k ∧
              isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b then
            if isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1) then
              .up :: psiStepsFrom m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)
          else
            let ℓ := Nat.find hcase1
            have hℓ := Nat.find_spec hcase1
            .horiz ℓ hℓ.1 (Nat.lt_succ_of_le hℓ.2.1) ::
              psiStepsFrom m k I (twoA + 2 * (ℓ : ℤ)) b
        else
          if isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1) then
            .down :: psiStepsFrom m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1)
          else []) := by
  classical
  rw [psiStepsFrom_unfold I hm]
  by_cases hup : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)
  · have hcase1 : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ 2 * k ∧ isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b :=
      ⟨k, hk, by omega, isBlackOdd_horiz_of_up_of_pos hk I h0 hvis hup⟩
    simp only [hup, ↓reduceIte, hcase1, ↓reduceDIte]
  · simp only [hup, ↓reduceIte]
    cases hfind : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
        (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)) with
    | some ℓ₀ =>
      dsimp only
      obtain ⟨h1₀, hle₀, hblk_dec, hmin_dec⟩ := find?_range_map_succ hfind
      have hblk₀ : isBlackOdd m k I (twoA + 2 * (ℓ₀ : ℤ)) b := by simpa using hblk_dec
      have hcase1 : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ 2 * k ∧ isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b :=
        ⟨ℓ₀, h1₀, hle₀, hblk₀⟩
      have hbound : 1 ≤ ℓ₀ ∧ ℓ₀ < 2 * k + 1 := ⟨h1₀, by omega⟩
      simp only [hbound, and_self, ↓reduceDIte]
      split_ifs
      have hbody : ∀ ℓ' < ℓ₀, ¬ (1 ≤ ℓ' ∧ ℓ' ≤ 2 * k ∧
          isBlackOdd m k I (twoA + 2 * (ℓ' : ℤ)) b) := by
        rintro ℓ' hlt' ⟨h1', _, hblk'⟩
        have hf := hmin_dec ℓ' h1' hlt'
        simp [hblk'] at hf
      refine List.cons_eq_cons.mpr ⟨BallotStep.dx_dy_injective ?_ rfl, ?_⟩
      · simp only [BallotStep.dx_horiz, Nat.cast_inj]
        exact ((Nat.find_eq_iff _).mpr ⟨⟨h1₀, hle₀, hblk₀⟩, hbody⟩).symm
      · congr 4
        exact ((Nat.find_eq_iff _).mpr ⟨⟨h1₀, hle₀, hblk₀⟩, hbody⟩).symm
    | none =>
      dsimp only
      have hnot_case1 : ¬ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ 2 * k ∧
          isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b := by
        rintro ⟨ℓ, h1, hle, hblk⟩
        have hmem : ℓ ∈ (List.range (2 * k)).map (fun x : ℕ ↦ x + 1) := by
          simp only [List.mem_map, List.mem_range]; exact ⟨ℓ - 1, by omega, by omega⟩
        have hf := List.find?_eq_none.mp hfind ℓ hmem
        simp [hblk] at hf
      simp only [hnot_case1, ↓reduceDIte]

/-- The empty nice order ideal of `CoordPoset s k`. -/
def emptyNiceCoordIdeal (s k : ℕ) : NiceCoordIdeal s k :=
  ⟨⊥, by simp [isNiceCoordIdeal_iff]⟩

/-- Computable walk testing `1 ≤ ℓ ≤ 2k` before testing the upward step `(a + k + 1/2, b + 1)`. -/
def psiWalkLiteralFrom (k : ℕ) (black : ℤ → ℤ → Bool) :
    ℕ → ℤ → ℤ → List (BallotStep (2 * k + 1))
  | 0, _, _ => []
  | fuel + 1, twoA, b =>
    match ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
        (fun ℓ : ℕ ↦ black (twoA + 2 * (ℓ : ℤ)) b) with
    | some ℓ =>
      if black (twoA + (2 * (k : ℤ) + 1)) (b + 1) then
        if _ : 2 * k + 1 ≤ fuel + 1 then
          .up :: psiWalkLiteralFrom k black (fuel + 1 - (2 * k + 1))
            (twoA + (2 * (k : ℤ) + 1)) (b + 1)
        else []
      else
        if h₁ : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 ∧ 2 * ℓ ≤ fuel + 1 then
          .horiz ℓ h₁.1 h₁.2.1 ::
            psiWalkLiteralFrom k black (fuel + 1 - 2 * ℓ) (twoA + 2 * (ℓ : ℤ)) b
        else []
    | none =>
      if black (twoA + (2 * (k : ℤ) + 1)) (b - 1) then
        if _ : 2 * k + 1 ≤ fuel + 1 then
          .down :: psiWalkLiteralFrom k black (fuel + 1 - (2 * k + 1))
            (twoA + (2 * (k : ℤ) + 1)) (b - 1)
        else []
      else []

/-- Walk starting from `(0, 0)` that tests `1 ≤ ℓ ≤ 2k` before testing the upward target. -/
noncomputable def psiStepsLiteral (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    List (BallotStep (2 * k + 1)) :=
  let _ := Classical.propDecidable
  psiWalkLiteralFrom k (fun x y ↦ decide (isBlackOdd m k I x y)) (2 * m + 1) 0 0

private theorem psiWalkLiteralFrom_congr {k : ℕ} {b₁ b₂ : ℤ → ℤ → Bool}
    (h : ∀ x y, b₁ x y = b₂ x y) (fuel : ℕ) (twoA y : ℤ) :
    psiWalkLiteralFrom k b₁ fuel twoA y = psiWalkLiteralFrom k b₂ fuel twoA y := by
  induction fuel using Nat.strong_induction_on generalizing twoA y with
  | _ fuel ih =>
    cases fuel with
    | zero => simp only [psiWalkLiteralFrom]
    | succ fuel =>
      simp only [psiWalkLiteralFrom]
      have hfind :
          ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
            (fun ℓ : ℕ ↦ b₁ (twoA + 2 * (ℓ : ℤ)) y) =
          ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
            (fun ℓ : ℕ ↦ b₂ (twoA + 2 * (ℓ : ℤ)) y) := by
        congr 1; funext ℓ; exact h _ _
      rw [hfind]
      cases ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
          (fun ℓ : ℕ ↦ b₂ (twoA + 2 * (ℓ : ℤ)) y) with
      | none =>
        dsimp only
        rw [h (twoA + (2 * (k : ℤ) + 1)) (y - 1)]
        split_ifs
        · exact congrArg (.down :: ·) (ih (fuel + 1 - (2 * k + 1)) (by omega) _ _)
        · rfl
        · rfl
      | some ℓ =>
        dsimp only
        rw [h (twoA + (2 * (k : ℤ) + 1)) (y + 1)]
        split_ifs with h1 h2 h3
        · exact congrArg (.up :: ·) (ih (fuel + 1 - (2 * k + 1)) (by omega) _ _)
        · rfl
        · exact congrArg (.horiz ℓ h3.1 h3.2.1 :: ·) (ih (fuel + 1 - 2 * ℓ) (by omega) _ _)
        · rfl

private theorem isBlackOdd_empty_iff {m k : ℕ} (x y : ℤ) :
    isBlackOdd m k (emptyNiceCoordIdeal (2 * m) (2 * k + 1)) x y ↔
      0 ≤ x ∧ x ≤ 2 * (m : ℤ) + 1 ∧ IsVisibleOdd x y ∧ y < 0 := by
  rw [isBlackOdd_def]
  constructor
  · rintro ⟨h0, hm, hvis, hnn, _⟩
    refine ⟨h0, hm, hvis, ?_⟩
    by_contra! hy
    obtain ⟨_, hbot⟩ := hnn hy
    exact hbot
  · rintro ⟨h0, hm, hvis, hy⟩
    exact ⟨h0, hm, hvis, fun hnn ↦ by omega, fun _ ⟨_, hbot⟩ ↦ hbot⟩

/-- Counterexample at `m = 1, k = 0` (`emptyNiceCoordIdeal 2 1`): gating the upward test behind
`1 ≤ ℓ ≤ 2k` (`1 ≤ ℓ ≤ 0`) yields `[.down, .down, .down]` of height `-3` outside `QOddSet 1 0`,
whereas `psiSteps 1 0` yields `[.down, .down, .up]` in `QOddSet 1 0`. -/
theorem psiLiteral_k_zero_counterexample :
    psiStepsLiteral 1 0 (emptyNiceCoordIdeal 2 1) = [.down, .down, .down] ∧
      (∀ P : QOddSet 1 0, qOddSteps P ≠ psiStepsLiteral 1 0 (emptyNiceCoordIdeal 2 1)) ∧
      psiSteps 1 0 (emptyNiceCoordIdeal 2 1) = [.down, .down, .up] ∧
      qOddSteps (psiMap (Nat.zero_le 1) (emptyNiceCoordIdeal 2 1)) = [.down, .down, .up] := by
  have hemp : ∀ x y, isBlackOdd 1 0 (emptyNiceCoordIdeal 2 1) x y ↔
      0 ≤ x ∧ x ≤ 3 ∧ x % 2 = y % 2 ∧ y < 0 := fun x y ↦ by
    simpa using isBlackOdd_empty_iff (m := 1) (k := 0) x y
  let black10 : ℤ → ℤ → Bool := fun x y ↦ decide (0 ≤ x ∧ x ≤ 3 ∧ x % 2 = y % 2 ∧ y < 0)
  have hblk : ∀ x y, black10 x y = true ↔ isBlackOdd 1 0 (emptyNiceCoordIdeal 2 1) x y := by
    intro x y; simp [black10, hemp]
  have hlit : psiStepsLiteral 1 0 (emptyNiceCoordIdeal 2 1) = [.down, .down, .down] := by
    dsimp only [psiStepsLiteral]
    rw [psiWalkLiteralFrom_congr (b₂ := black10)
      (fun x y ↦ Bool.eq_iff_iff.mpr (by simp [hblk])) 3 0 0]
    simp [psiWalkLiteralFrom, black10]
  have hpsi : psiSteps 1 0 (emptyNiceCoordIdeal 2 1) = [.down, .down, .up] := by
    classical
    rw [psiSteps_def,
      psiStepsFrom_unfold (m := 1) (k := 0) (emptyNiceCoordIdeal 2 1) (twoA := 0) (b := 0)
        (by omega)]
    norm_num [hemp]
    rw [psiStepsFrom_unfold (m := 1) (k := 0) (emptyNiceCoordIdeal 2 1) (twoA := 1) (b := -1)
        (by omega)]
    norm_num [hemp]
    rw [psiStepsFrom_unfold (m := 1) (k := 0) (emptyNiceCoordIdeal 2 1) (twoA := 2) (b := -2)
        (by omega)]
    norm_num [hemp]
    rw [psiStepsFrom_unfold (m := 1) (k := 0) (emptyNiceCoordIdeal 2 1) (twoA := 3) (b := -1)
        (by omega)]
    norm_num [hemp]
  refine ⟨hlit, fun P hP ↦ ?_, hpsi, (qOddSteps_psiMap (Nat.zero_le 1) _).trans hpsi⟩
  rcases P with ⟨i, _⟩ | p
  · exact Fin.elim0 i
  · have hht := p.1.height_eq
    rw [qOddSteps_inr, hlit] at hP
    rw [hP] at hht
    simp at hht

end Papers.arxiv_1905_00570

end
