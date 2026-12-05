module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Yao Yu, Hao Zhou, "On
   self-conjugate $(s, s+1,\ldots, s+k)$-core partitions", arXiv:1905.00570v1,
   https://arxiv.org/abs/1905.00570v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_00570.PsiCutoff
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Width Bijections $\psi$, $\psi'$, $k = 0$ Boundary Walks, and Sharpness Counterexamples

This module formalizes greedy step recovery from vertical black-point cutoffs, the inverse map and
bijection $\psi : J(P'(2m, 2k + 1)) \simeq \mathcal{Q}'(m, k)$ ($0 \le k \le m$), the restricted
family $J^*(P'(2m + 2, 2k + 1))$, the odd-span shift $J(P'(2m + 1, 2k + 1)) \simeq
J^*(P'(2m + 2, 2k + 1))$, the restricted bijection $\psi' : J^*(P'(2m + 2, 2k + 1)) \simeq
\mathcal{Q}^*(m + 1, k)$ ($1 \le k \le m + 1$), the $k = 0$ boundary bijection with
$\mathcal{FB}_{-1}(m + 1/2, 1)$, the worked example in $J(P'(20, 3))$, and sharpness
counterexamples at strictly positive $m = 1$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_00570.psiSteps_eq_of_cutoff`, `Papers.arxiv_1905_00570.psiInv`,
  `Papers.arxiv_1905_00570.isBlackOdd_psiInv_iff`, `Papers.arxiv_1905_00570.psiEquiv`.
- `Papers.arxiv_1905_00570.IsInJStar`, `Papers.arxiv_1905_00570.JStarCoordIdeal`,
  `Papers.arxiv_1905_00570.niceCoordIdealOddSuccEquivStar`,
  `Papers.arxiv_1905_00570.psiStarEquiv`, `Papers.arxiv_1905_00570.jStarZeroEquivFreeBallot`,
  `Papers.arxiv_1905_00570.niceCoordIdealOddZeroEquivFreeBallot`.
- `Papers.arxiv_1905_00570.examplePsiIdeal10_1`,
  `Papers.arxiv_1905_00570.psiSteps_examplePsiIdeal10_1`,
  `Papers.arxiv_1905_00570.psi_k_gt_m_counterexample`,
  `Papers.arxiv_1905_00570.psiStar_k_zero_counterexample`,
  `Papers.arxiv_1905_00570.psiStar_k_gt_m_add_one_counterexample`.

## Source correspondence

Source: `main.tex` (Section 2.2, lines 1173–1293: Figure
, Theorem , Equation , and Theorem ). In
`arXiv:1905.00570v1`,  requires $k \le m$ (`psi_k_gt_m_counterexample`) and
 requires $1 \le k \le m + 1$ (`psiStar_k_zero_counterexample`,
`psiStar_k_gt_m_add_one_counterexample`).
-/

public section

namespace Papers.arxiv_1905_00570

/-! ### Greedy Step Recovery from Vertical Cutoffs -/

private theorem find?_range_map_succ_eq_some {n ℓ : ℕ} {p : ℕ → Bool}
    (h1 : 1 ≤ ℓ) (hle : ℓ ≤ n) (htrue : p ℓ = true)
    (hmin : ∀ ℓ', 1 ≤ ℓ' → ℓ' < ℓ → p ℓ' = false) :
    ((List.range n).map (fun x : ℕ ↦ x + 1)).find? p = some ℓ := by
  cases hfind : ((List.range n).map (fun x : ℕ ↦ x + 1)).find? p with
  | none =>
    have hmem : ℓ ∈ (List.range n).map (fun x : ℕ ↦ x + 1) :=
      List.mem_map.mpr ⟨ℓ - 1, List.mem_range.mpr (by omega), by omega⟩
    have hf := List.find?_eq_none.mp hfind ℓ hmem; rw [htrue] at hf; simp at hf
  | some ℓ₀ =>
    obtain ⟨h1₀, _, htrue₀, hmin₀⟩ := find?_range_map_succ hfind
    rcases lt_trichotomy ℓ₀ ℓ with hlt | rfl | hgt
    · rw [hmin ℓ₀ h1₀ hlt] at htrue₀; simp at htrue₀
    · rfl
    · rw [hmin₀ ℓ h1 hgt] at htrue; simp at htrue

private theorem oddBlackCutoffFrom_le_of_lt_add {K : ℕ} (rest : List (BallotStep K)) :
    ∀ {x₁ y a : ℤ}, -1 ≤ y + pathHeight rest → x₁ < a → a < x₁ + (K : ℤ) →
      oddBlackCutoffFrom x₁ y rest a ≤ y := by
  induction rest with
  | nil =>
    intro x₁ y a hht hlo _; simp only [pathHeight_nil, add_zero] at hht
    rw [oddBlackCutoffFrom_of_gt_end x₁ y []
      (by simp only [twiceLen_nil, Nat.cast_zero, add_zero]; exact hlo)]; omega
  | cons s' rest' ih =>
    intro x₁ y a hht hlo hhi; simp only [pathHeight_cons] at hht
    cases s' with
    | up =>
      rw [oddBlackCutoffFrom_cons_lt x₁ y .up rest' (by simp only [BallotStep.twiceDx_up]; omega)]
    | down =>
      rw [oddBlackCutoffFrom_cons_lt x₁ y .down rest'
        (by simp only [BallotStep.twiceDx_down]; exact hhi)]; dsimp only; omega
    | horiz ℓ' hp' hl' =>
      by_cases hle : a ≤ x₁ + ((BallotStep.horiz ℓ' hp' hl' : BallotStep K).twiceDx : ℤ)
      · rcases oddBlackCutoffFrom_cons_le_bounds x₁ y (.horiz ℓ' hp' hl') rest' hle with h | h <;>
          simp only [BallotStep.dy_horiz, add_zero] at h <;> omega
      · push Not at hle; rw [oddBlackCutoffFrom_cons_gt x₁ y (.horiz ℓ' hp' hl') rest' hle]
        simp only [BallotStep.twiceDx_horiz, BallotStep.dy_horiz, add_zero,
          Nat.cast_mul, Nat.cast_ofNat] at hht hle ⊢
        exact ih (by omega) hle (by omega)

private def psiRemEnd (m k : ℕ) (twoX y : ℤ) (rem : List (BallotStep (2 * k + 1))) : Prop :=
  (twoX + (twiceLen rem : ℤ) = 2 * (m : ℤ) + 1 ∧ y + pathHeight rem = -1) ∨
    (y + pathHeight rem = 0 ∧ twoX + (twiceLen rem : ℤ) ≤ 2 * (m : ℤ) ∧
      2 * (m : ℤ) + 1 - (twoX + (twiceLen rem : ℤ)) ≤ 2 * (k : ℤ))

private theorem psiStepsFrom_eq_of_cutoff {m k : ℕ}
    (I : NiceCoordIdeal (2 * m) (2 * k + 1)) (rem : List (BallotStep (2 * k + 1))) :
    ∀ (twoX y : ℤ), 0 ≤ twoX → IsVisibleOdd twoX y → psiRemEnd m k twoX y rem →
      (∀ x' y' : ℤ, twoX < x' → x' ≤ 2 * (m : ℤ) + 1 → IsVisibleOdd x' y' →
        (isBlackOdd m k I x' y' ↔ y' ≤ oddBlackCutoffFrom twoX y rem x')) →
      psiStepsFrom m k I twoX y = rem := by
  classical
  induction rem with
  | nil =>
    intro twoX y _ hvis hend hcut
    simp only [psiRemEnd, twiceLen_nil, Nat.cast_zero, add_zero, pathHeight_nil] at hend
    have hm : twoX ≤ 2 * (m : ℤ) + 1 := by rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    rw [psiStepsFrom_unfold I hm]
    have hnot (y' : ℤ) : ¬ isBlackOdd m k I (twoX + (2 * (k : ℤ) + 1)) y' := fun hb ↦ by
      have := hb.2.1; rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hnone : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
        (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoX + 2 * (ℓ : ℤ)) y)) = none := by
      rw [List.find?_eq_none]; intro ℓ hℓ
      simp only [List.mem_map, List.mem_range] at hℓ; obtain ⟨r, _, rfl⟩ := hℓ
      simp only [decide_eq_true_eq]; intro hb; have hxm := hb.2.1
      rcases hend with ⟨_, _⟩ | ⟨hy0, _, _⟩
      · omega
      · subst hy0
        have h1 := (hcut (twoX + 2 * ((r + 1 : ℕ) : ℤ)) 0 (by omega) hxm
          (by rw [isVisibleOdd_def] at hvis ⊢; omega)).mp hb
        rw [oddBlackCutoffFrom_of_gt_end twoX 0 []
          (by simp only [twiceLen_nil, Nat.cast_zero, add_zero]; omega)] at h1; omega
    simp [hnot (y + 1), hnone, hnot (y - 1)]
  | cons s rest ih =>
    intro twoX y h0X hvis hend hcut
    simp only [psiRemEnd, twiceLen_cons, Nat.cast_add, pathHeight_cons] at hend
    have hdx_pos : 0 < s.twiceDx := BallotStep.twiceDx_pos (by omega) s
    have hstep_le : twoX + (s.twiceDx : ℤ) ≤ 2 * (m : ℤ) + 1 := by
      rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hm : twoX ≤ 2 * (m : ℤ) + 1 := by omega
    have hht_ge : -1 ≤ y + s.dy + pathHeight rest := by
      rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hend' : psiRemEnd m k (twoX + (s.twiceDx : ℤ)) (y + s.dy) rest := by
      rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩
      exacts [Or.inl ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega, by omega⟩]
    have hcut' (x' y' : ℤ) (hx1 : twoX + (s.twiceDx : ℤ) < x') (hx2 : x' ≤ 2 * (m : ℤ) + 1)
        (hvis' : IsVisibleOdd x' y') : isBlackOdd m k I x' y' ↔
          y' ≤ oddBlackCutoffFrom (twoX + (s.twiceDx : ℤ)) (y + s.dy) rest x' := by
      rw [hcut x' y' (by omega) hx2 hvis', oddBlackCutoffFrom_cons_gt twoX y s rest hx1]
    have hvis_up : IsVisibleOdd (twoX + (2 * (k : ℤ) + 1)) (y + 1) := by
      rw [isVisibleOdd_def] at hvis ⊢; omega
    rw [psiStepsFrom_unfold I hm]
    cases s with
    | up =>
      have hdx_eq : ((BallotStep.up : BallotStep (2 * k + 1)).twiceDx : ℤ) = 2 * (k : ℤ) + 1 := by
        simp only [BallotStep.twiceDx_up]; push_cast; ring
      have hup_blk : isBlackOdd m k I (twoX + (2 * (k : ℤ) + 1)) (y + 1) := by
        rw [hcut _ _ (by omega) (by rw [← hdx_eq]; exact hstep_le) hvis_up, ← hdx_eq,
          oddBlackCutoffFrom_cons_eq twoX y .up rest]
        simp only [BallotStep.dy_up, le_rfl]
      simp only [hup_blk, ↓reduceIte]; refine congrArg (BallotStep.up :: ·) ?_; rw [← hdx_eq]
      exact ih _ (y + 1) (by omega) (by rw [hdx_eq]; exact hvis_up)
        (by simpa only [BallotStep.dy_up] using hend')
        (by simpa only [BallotStep.dy_up] using hcut')
    | horiz ℓ hp hl =>
      have hdx_eq : ((BallotStep.horiz ℓ hp hl : BallotStep (2 * k + 1)).twiceDx : ℤ) =
          2 * (ℓ : ℤ) := by simp only [BallotStep.twiceDx_horiz]; push_cast; rfl
      have hnot_up : ¬ isBlackOdd m k I (twoX + (2 * (k : ℤ) + 1)) (y + 1) := fun hb ↦ by
        have hle_cut := (hcut _ _ (by omega) hb.2.1 hvis_up).mp hb
        by_cases hlt : twoX + (2 * (k : ℤ) + 1) < twoX + 2 * (ℓ : ℤ)
        · rw [oddBlackCutoffFrom_cons_lt twoX y (.horiz ℓ hp hl) rest
            (by rw [hdx_eq]; exact hlt)] at hle_cut; dsimp only at hle_cut; omega
        · have hgt : twoX + ((BallotStep.horiz ℓ hp hl :
              BallotStep (2 * k + 1)).twiceDx : ℤ) < twoX + (2 * (k : ℤ) + 1) := by
            rw [hdx_eq]; omega
          rw [oddBlackCutoffFrom_cons_gt twoX y (.horiz ℓ hp hl) rest hgt] at hle_cut
          simp only [BallotStep.dy_horiz, add_zero] at hle_cut hht_ge
          have := oddBlackCutoffFrom_le_of_lt_add rest hht_ge hgt (by rw [hdx_eq]; push_cast; omega)
          omega
      simp only [hnot_up, ↓reduceIte]
      have hfind : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
          (fun ℓ' : ℕ ↦ decide (isBlackOdd m k I (twoX + 2 * (ℓ' : ℤ)) y)) = some ℓ := by
        refine find?_range_map_succ_eq_some hp (by omega) ?_ ?_
        · rw [decide_eq_true_eq, hcut _ _ (by omega) (by rw [← hdx_eq]; exact hstep_le)
            (by rw [isVisibleOdd_def] at hvis ⊢; omega), ← hdx_eq,
            oddBlackCutoffFrom_cons_eq twoX y (.horiz ℓ hp hl) rest]
          simp only [BallotStep.dy_horiz, add_zero, le_rfl]
        · intro ℓ' h1' hlt'; rw [decide_eq_false_iff_not]; intro hb'
          have hle_cut := (hcut _ _ (by omega) hb'.2.1
            (by rw [isVisibleOdd_def] at hvis ⊢; omega)).mp hb'
          rw [oddBlackCutoffFrom_cons_lt twoX y (.horiz ℓ hp hl) rest
            (by rw [hdx_eq]; omega)] at hle_cut; dsimp only at hle_cut; omega
      rw [hfind]; dsimp only; have hbound : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 := ⟨hp, hl⟩
      simp only [hbound, and_self, ↓reduceDIte]
      refine congrArg (BallotStep.horiz ℓ hp hl :: ·) ?_; rw [← hdx_eq]
      exact ih _ y (by omega)
        (by rw [hdx_eq, isVisibleOdd_def]; rw [isVisibleOdd_def] at hvis; omega)
        (by simpa only [BallotStep.dy_horiz, add_zero] using hend')
        (by simpa only [BallotStep.dy_horiz, add_zero] using hcut')
    | down =>
      have hdx_eq : ((BallotStep.down : BallotStep (2 * k + 1)).twiceDx : ℤ) =
          2 * (k : ℤ) + 1 := by simp only [BallotStep.twiceDx_down]; push_cast; ring
      have hvis_dn : IsVisibleOdd (twoX + (2 * (k : ℤ) + 1)) (y - 1) := by
        rw [isVisibleOdd_def] at hvis ⊢; omega
      have hnot_up : ¬ isBlackOdd m k I (twoX + (2 * (k : ℤ) + 1)) (y + 1) := fun hb ↦ by
        have hle_cut := (hcut _ _ (by omega) hb.2.1 hvis_up).mp hb
        rw [← hdx_eq, oddBlackCutoffFrom_cons_eq twoX y .down rest] at hle_cut
        simp only [BallotStep.dy_down] at hle_cut; omega
      have hnone : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
          (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoX + 2 * (ℓ : ℤ)) y)) = none := by
        rw [List.find?_eq_none]; intro ℓ hℓ
        simp only [List.mem_map, List.mem_range] at hℓ; obtain ⟨r, _, rfl⟩ := hℓ
        simp only [decide_eq_true_eq]; intro hb
        have hle_cut := (hcut _ _ (by omega) hb.2.1
          (by rw [isVisibleOdd_def] at hvis ⊢; omega)).mp hb
        by_cases hlt : twoX + 2 * ((r + 1 : ℕ) : ℤ) < twoX + (2 * (k : ℤ) + 1)
        · rw [oddBlackCutoffFrom_cons_lt twoX y .down rest
            (by rw [hdx_eq]; exact hlt)] at hle_cut; dsimp only at hle_cut; omega
        · have hgt : twoX + ((BallotStep.down : BallotStep (2 * k + 1)).twiceDx : ℤ) <
              twoX + 2 * ((r + 1 : ℕ) : ℤ) := by rw [hdx_eq]; omega
          rw [oddBlackCutoffFrom_cons_gt twoX y .down rest hgt] at hle_cut
          simp only [BallotStep.dy_down] at hle_cut hht_ge
          have := oddBlackCutoffFrom_le_of_lt_add rest (y := y + -1) (by omega) hgt
            (by rw [hdx_eq]; push_cast; omega)
          omega
      have hdown_blk : isBlackOdd m k I (twoX + (2 * (k : ℤ) + 1)) (y - 1) := by
        rw [hcut _ _ (by omega) (by rw [← hdx_eq]; exact hstep_le) hvis_dn, ← hdx_eq,
          oddBlackCutoffFrom_cons_eq twoX y .down rest]; simp only [BallotStep.dy_down]; omega
      simp only [hnot_up, ↓reduceIte, hnone, hdown_blk]; refine congrArg (BallotStep.down :: ·) ?_
      have hy_sub : y - 1 = y + -1 := by omega
      rw [← hdx_eq, hy_sub]
      exact ih _ (y + -1) (by omega) (by rw [hdx_eq, ← hy_sub]; exact hvis_dn)
        (by simpa only [BallotStep.dy_down] using hend')
        (by simpa only [BallotStep.dy_down] using hcut')

/-- Greedy step recovery: if every visible point in `[0, 2m + 1]` is colored black in `I` iff its
height is at most `oddBlackCutoff (qOddSteps P) twoA` for `P : QOddSet m k`, then the greedy walk
`psiSteps m k I` recovers `qOddSteps P` identically. -/
theorem psiSteps_eq_of_cutoff {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    (P : QOddSet m k)
    (hcut : ∀ twoA b : ℤ, 0 ≤ twoA → twoA ≤ 2 * (m : ℤ) + 1 → IsVisibleOdd twoA b →
      (isBlackOdd m k I twoA b ↔ b ≤ oddBlackCutoff (qOddSteps P) twoA)) :
    psiSteps m k I = qOddSteps P := by
  rw [psiSteps_def]
  refine psiStepsFrom_eq_of_cutoff I (qOddSteps P) 0 0 le_rfl
    (by rw [isVisibleOdd_def]; omega) ?_ (fun x' y' hx1 hx2 hvis ↦ ?_)
  · rcases P with ⟨i, p⟩ | p
    · right; simp only [qOddSteps_inl, p.1.twiceLen_eq, p.1.height_eq, zero_add]
      have := FreeBallotPath'.twoS_pos (by omega) p; have := i.2
      exact ⟨trivial, by omega, by omega⟩
    · left; simp only [qOddSteps_inr, p.1.twiceLen_eq, p.1.height_eq, zero_add]
      exact ⟨by push_cast; ring, trivial⟩
  · rw [hcut x' y' (by omega) hx2 hvis, oddBlackCutoff_def, ite_eq_right (by omega)]

/-! ### Inverse Map `psiInv` and Bijection `psiEquiv` -/

private theorem coordPoset_eq_mk {twoS K : ℕ} (u : CoordPoset twoS K) {p : ℚ × ℤ}
    (hpt : u.pt = p) : u = ⟨p, hpt ▸ u.mem⟩ := CoordPoset.ext hpt

private theorem eq_of_rat_div_two {x y : ℤ} (h : (x : ℚ) / 2 = (y : ℚ) / 2) : x = y :=
  Int.cast_injective (show (x : ℚ) = (y : ℚ) by linarith)

private theorem half_rat_eq_iff {x y : ℤ} : ((x : ℚ) / 2 = (y : ℚ) / 2) ↔ x = y :=
  ⟨eq_of_rat_div_two, fun h ↦ by rw [h]⟩

private theorem half_rat_abs_le_iff {x y : ℤ} {k : ℕ} :
    |((x : ℚ) / 2 - (y : ℚ) / 2)| ≤ ((2 * k + 1 : ℕ) : ℚ) / 2 ↔ |x - y| ≤ 2 * (k : ℤ) + 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.mp h; push_cast at h1 h2
    exact abs_le.mpr ⟨by exact_mod_cast (show -(2 * (k : ℚ) + 1) ≤ x - y by linarith),
      by exact_mod_cast (show (x - y : ℚ) ≤ 2 * k + 1 by linarith)⟩
  · obtain ⟨h1, h2⟩ := abs_le.mp (show |(x : ℚ) - (y : ℚ)| ≤ 2 * (k : ℚ) + 1 by exact_mod_cast h)
    push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem qOddSteps_starts_nonUp {m k : ℕ} (P : QOddSet m k) :
    ∃ s ∈ (qOddSteps P).head?, s ≠ BallotStep.up := by rcases P with ⟨_, p⟩ | p <;> exact p.2

private theorem qOddSteps_height_cases {m k : ℕ} (P : QOddSet m k) :
    pathHeight (qOddSteps P) = 0 ∨ pathHeight (qOddSteps P) = -1 := by
  rcases P with ⟨_, p⟩ | p; exacts [Or.inl p.1.height_eq, Or.inr p.1.height_eq]

private theorem qOddSteps_lipschitz {m k : ℕ} (P : QOddSet m k) {a₁ a₂ : ℤ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (hdist : |a₁ - a₂| ≤ 2 * (k : ℤ) + 1) :
    |oddBlackCutoff (qOddSteps P) a₁ - oddBlackCutoff (qOddSteps P) a₂| ≤ 1 :=
  oddBlackCutoff_lipschitz_of_nonUp (by omega) (qOddSteps P) (Or.inr (qOddSteps_starts_nonUp P))
    (qOddSteps_height_cases P) h1 h2 (by exact_mod_cast hdist)

private theorem oddBlackCutoff_qOddSteps_one {m k : ℕ} (P : QOddSet m k) :
    oddBlackCutoff (qOddSteps P) 1 = -1 := by
  obtain ⟨s₀, hs₀, hne⟩ := qOddSteps_starts_nonUp P
  cases hsteps : qOddSteps P with
  | nil => simp [hsteps] at hs₀
  | cons s rest =>
    simp only [hsteps, List.head?_cons, Option.mem_def, Option.some.injEq] at hs₀
    subst hs₀; rw [oddBlackCutoff_cons_pos s rest (by omega)]
    cases s with
    | up => exact absurd rfl hne
    | down => simp only [BallotStep.twiceDx_down, BallotStep.dy_down]; split_ifs <;> omega
    | horiz ℓ hp _ =>
      simp only [BallotStep.twiceDx_horiz, show (1 : ℤ) < ((2 * ℓ : ℕ) : ℤ) by omega, ↓reduceIte]

private theorem oddBlackCutoff_qOddSteps_first_step {m k : ℕ} (P : QOddSet m k) {x : ℤ}
    (h0 : 0 ≤ x) (hx : x ≤ 2 * (k : ℤ) + 1) : -1 ≤ oddBlackCutoff (qOddSteps P) x := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · rw [oddBlackCutoff_of_le_zero _ le_rfl]
  · obtain ⟨s₀, hs₀, hne⟩ := qOddSteps_starts_nonUp P
    cases hsteps : qOddSteps P with
    | nil => simp [hsteps] at hs₀
    | cons s rest =>
      simp only [hsteps, List.head?_cons, Option.mem_def, Option.some.injEq] at hs₀; subst hs₀
      cases s with
      | up => exact absurd rfl hne
      | down =>
        rw [oddBlackCutoff_cons_pos .down rest hpos]
        simp only [BallotStep.twiceDx_down, BallotStep.dy_down, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]; split_ifs <;> omega
      | horiz ℓ hp hl =>
        rcases lt_trichotomy x (2 * (ℓ : ℤ)) with hlt | rfl | hgt
        · rw [oddBlackCutoff_cons_pos (.horiz ℓ hp hl) rest hpos]
          simp only [BallotStep.twiceDx_horiz, Nat.cast_mul, Nat.cast_ofNat, hlt, ↓reduceIte]; omega
        · rw [oddBlackCutoff_cons_pos (.horiz ℓ hp hl) rest hpos]
          simp [BallotStep.twiceDx_horiz, BallotStep.dy_horiz]
        · have h0_at_2l : oddBlackCutoff (qOddSteps P) (2 * (ℓ : ℤ)) = 0 := by
            rw [hsteps, oddBlackCutoff_cons_pos (.horiz ℓ hp hl) rest (by omega)]
            simp [BallotStep.twiceDx_horiz, BallotStep.dy_horiz]
          have hlip := qOddSteps_lipschitz P h0 (by omega : 0 ≤ 2 * (ℓ : ℤ))
            (by rw [abs_of_nonneg (by omega)]; omega)
          rw [hsteps] at hlip h0_at_2l; rw [h0_at_2l, sub_zero] at hlip; exact (abs_le.mp hlip).1

private theorem oddBlackCutoff_qOddSteps_ge_top {m k : ℕ} (P : QOddSet m k) {x : ℤ}
    (hx : 2 * (m : ℤ) + 1 ≤ x) : oddBlackCutoff (qOddSteps P) x = -1 := by
  rw [oddBlackCutoff_def, ite_eq_right (by omega : ¬ x ≤ 0)]
  rcases P with ⟨i, p⟩ | p
  · rw [qOddSteps_inl]
    exact oddBlackCutoffFrom_of_gt_end 0 0 p.1.steps (by rw [p.1.twiceLen_eq]; omega)
  · rw [qOddSteps_inr]; rcases eq_or_lt_of_le hx with h_eq | h_gt
    · obtain ⟨s₀, hs₀, _⟩ := p.2
      cases hsteps : p.1.steps with
      | nil => simp [hsteps] at hs₀
      | cons s rest =>
        have hlen := p.1.twiceLen_eq; have hht := p.1.height_eq
        rw [hsteps, twiceLen_cons] at hlen; rw [hsteps, pathHeight_cons] at hht
        rw [show x = 0 + (s.twiceDx : ℤ) + (twiceLen rest : ℤ) by omega,
          oddBlackCutoffFrom_end_val 0 0 s rest (by omega)]; omega
    · exact oddBlackCutoffFrom_of_gt_end 0 0 p.1.steps (by rw [p.1.twiceLen_eq]; omega)

private theorem oddBlackCutoff_abs_high {m k : ℕ} (P : QOddSet m k) :
    ∀ (c : ℕ) {x : ℤ}, 0 ≤ x → 2 * (m : ℤ) + 1 - (2 * (k : ℤ) + 1) * (c : ℤ) ≤ x →
      |oddBlackCutoff (qOddSteps P) x + 1| ≤ (c : ℤ) := by
  intro c; induction c with
  | zero => intro x _ hx; rw [oddBlackCutoff_qOddSteps_ge_top P (by simpa using hx)]; simp
  | succ c ih =>
    intro x h0 hx; push_cast at hx ⊢
    have hprev := abs_le.mp (ih (x := x + (2 * (k : ℤ) + 1)) (by omega) (by linarith))
    have hlip := abs_le.mp (qOddSteps_lipschitz P h0 (by omega : 0 ≤ x + (2 * (k : ℤ) + 1))
      (by rw [show x - (x + (2 * (k : ℤ) + 1)) = -(2 * (k : ℤ) + 1) by ring, abs_neg,
            abs_of_nonneg (by omega)]))
    exact abs_le.mpr ⟨by omega, by omega⟩

private theorem oddBlackCutoff_le_of_left_low {m k : ℕ} (P : QOddSet m k) :
    ∀ (c : ℕ) {x : ℤ}, 0 ≤ x → x ≤ 1 + (2 * (k : ℤ) + 1) * (c : ℤ) →
      oddBlackCutoff (qOddSteps P) x ≤ (c : ℤ) - 1 := by
  intro c; induction c with
  | zero =>
    intro x h0 hx; rcases eq_or_lt_of_le h0 with rfl | hpos
    · rw [oddBlackCutoff_of_le_zero _ le_rfl]; omega
    · obtain rfl : x = 1 := by omega
      rw [oddBlackCutoff_qOddSteps_one P]; omega
  | succ c ih =>
    intro x h0 hx; push_cast at hx ⊢
    by_cases hle : x ≤ 1 + (2 * (k : ℤ) + 1) * (c : ℤ)
    · have := ih h0 hle; omega
    · have hprev := ih (x := 1 + (2 * (k : ℤ) + 1) * (c : ℤ)) (by nlinarith) le_rfl
      have hlip := (abs_le.mp (qOddSteps_lipschitz P h0
        (by nlinarith : 0 ≤ 1 + (2 * (k : ℤ) + 1) * (c : ℤ))
        (by rw [abs_of_nonneg (by linarith)]; linarith))).2; omega

private theorem oddBlackCutoff_ge_of_right_low {m k : ℕ} (P : QOddSet m k) :
    ∀ (c : ℕ) {x : ℤ}, 0 ≤ x → x ≤ (2 * (k : ℤ) + 1) * ((c : ℤ) + 1) →
      -(c : ℤ) - 1 ≤ oddBlackCutoff (qOddSteps P) x := by
  intro c; induction c with
  | zero => intro x h0 hx; simpa using oddBlackCutoff_qOddSteps_first_step P h0 (by simpa using hx)
  | succ c ih =>
    intro x h0 hx; push_cast at hx ⊢
    by_cases hle : x ≤ (2 * (k : ℤ) + 1) * ((c : ℤ) + 1)
    · have := ih h0 hle; omega
    · have hprev := ih (x := (2 * (k : ℤ) + 1) * ((c : ℤ) + 1)) (by nlinarith) le_rfl
      have hlip := (abs_le.mp (qOddSteps_lipschitz P h0
        (by nlinarith : 0 ≤ (2 * (k : ℤ) + 1) * ((c : ℤ) + 1))
        (by rw [abs_of_nonneg (by linarith)]; linarith))).1; omega

/-- Underlying membership predicate for `psiInv`: a coordinate point `u` with doubled horizontal
coordinate `twoA` (`u.pt.1 = twoA / 2`) and height `b = u.pt.2` lies in the inverse ideal iff
`0 ≤ b ≤ oddBlackCutoff (qOddSteps P) twoA` or `oddBlackCutoff (qOddSteps P) twoA < b < 0`. -/
def memPsiInvSet {m k : ℕ} (P : QOddSet m k) (u : CoordPoset (2 * m) (2 * k + 1)) : Prop :=
  ∃ twoA : ℤ, u.pt.1 = (twoA : ℚ) / 2 ∧
    ((0 ≤ u.pt.2 ∧ u.pt.2 ≤ oddBlackCutoff (qOddSteps P) twoA) ∨
      (u.pt.2 < 0 ∧ oddBlackCutoff (qOddSteps P) twoA < u.pt.2))

/-- Definitional formula for `memPsiInvSet`. -/
theorem memPsiInvSet_def {m k : ℕ} (P : QOddSet m k) (u : CoordPoset (2 * m) (2 * k + 1)) :
    memPsiInvSet P u ↔
      ∃ twoA : ℤ, u.pt.1 = (twoA : ℚ) / 2 ∧
        ((0 ≤ u.pt.2 ∧ u.pt.2 ≤ oddBlackCutoff (qOddSteps P) twoA) ∨
          (u.pt.2 < 0 ∧ oddBlackCutoff (qOddSteps P) twoA < u.pt.2)) := Iff.rfl

/-- Evaluation of `memPsiInvSet` on an explicit doubled-coordinate element. -/
@[simp, grind =]
theorem memPsiInvSet_mk {m k : ℕ} (P : QOddSet m k) {twoA b : ℤ}
    (hmem : ((twoA : ℚ) / 2, b) ∈ coordPosetSet (2 * m) (2 * k + 1)) :
    memPsiInvSet P ⟨((twoA : ℚ) / 2, b), hmem⟩ ↔
      (0 ≤ b ∧ b ≤ oddBlackCutoff (qOddSteps P) twoA) ∨
        (b < 0 ∧ oddBlackCutoff (qOddSteps P) twoA < b) := by
  rw [memPsiInvSet_def]; dsimp only
  exact ⟨fun ⟨_, hx, hcond⟩ ↦ half_rat_eq_iff.mp hx.symm ▸ hcond, fun hcond ↦ ⟨twoA, rfl, hcond⟩⟩

private theorem memPsiInvSet_lower_step {m k : ℕ} (P : QOddSet m k)
    {u v : CoordPoset (2 * m) (2 * k + 1)}
    (hstep : CoordStep (2 * m) (2 * k + 1) u v) (hv : memPsiInvSet P v) :
    memPsiInvSet P u := by
  obtain ⟨xu, bu, hptu, _, hxu1, _⟩ := coordPoset_two_mul_odd_repr m k u
  obtain ⟨xv, bv, hptv, _, hxv1, _⟩ := coordPoset_two_mul_odd_repr m k v
  rw [coordPoset_eq_mk v hptv, memPsiInvSet_mk] at hv
  rw [coordPoset_eq_mk u hptu, memPsiInvSet_mk]
  obtain ⟨habs, hsign⟩ := coordStep_iff_snd.mp hstep
  rw [hptu, hptv] at habs hsign; dsimp only at habs hsign
  have hlip := abs_le.mp (qOddSteps_lipschitz P (by omega) (by omega) (half_rat_abs_le_iff.mp habs))
  rcases hsign with ⟨hbu, rfl⟩ | ⟨hbu, rfl⟩
  · left; rcases hv with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨hbu, by omega⟩
  · right; rcases hv with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨hbu, by omega⟩

private def psiInvLowerSet {m k : ℕ} (P : QOddSet m k) :
    LowerSet (CoordPoset (2 * m) (2 * k + 1)) :=
  ⟨{u : CoordPoset (2 * m) (2 * k + 1) | memPsiInvSet P u}, fun _ _ huv hv ↦ by
    rw [coordPoset_le_iff] at huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact hv
    | head hstep _ ih => exact memPsiInvSet_lower_step P hstep ih⟩

private theorem psiInvLowerSet_isNice {m k : ℕ} (P : QOddSet m k) :
    IsNiceCoordIdeal (psiInvLowerSet P) := by
  rw [isNiceCoordIdeal_iff]; intro u hu v hv hu0 hv1 habs
  change memPsiInvSet P u at hu; change memPsiInvSet P v at hv
  obtain ⟨xu, bu, hptu, _, hxu1, _⟩ := coordPoset_two_mul_odd_repr m k u
  obtain ⟨xv, bv, hptv, _, hxv1, _⟩ := coordPoset_two_mul_odd_repr m k v
  obtain rfl : bu = 0 := by rw [hptu] at hu0; exact hu0
  obtain rfl : bv = -1 := by rw [hptv] at hv1; exact hv1
  rw [coordPoset_eq_mk u hptu, memPsiInvSet_mk] at hu
  rw [coordPoset_eq_mk v hptv, memPsiInvSet_mk] at hv
  rw [hptu, hptv] at habs
  have hlip := abs_le.mp (qOddSteps_lipschitz P (by omega) (by omega) (half_rat_abs_le_iff.mp habs))
  rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hv with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Inverse map $\psi^{-1} : \mathcal{Q}'(m, k) \to J(P'(2m, 2k + 1))$ for $k \le m$, sending a
path $P \in \mathcal{Q}'(m, k)$ to the nice order ideal determined by its vertical black-point
cutoff `oddBlackCutoff (qOddSteps P)`. -/
def psiInv {m k : ℕ} (_hkm : k ≤ m) (P : QOddSet m k) :
    NiceCoordIdeal (2 * m) (2 * k + 1) :=
  ⟨psiInvLowerSet P, psiInvLowerSet_isNice P⟩

/-- Membership characterization for `psiInv`. -/
@[simp, grind =]
theorem mem_psiInv_iff {m k : ℕ} (hkm : k ≤ m) (P : QOddSet m k)
    (u : CoordPoset (2 * m) (2 * k + 1)) :
    u ∈ (psiInv hkm P).1 ↔ memPsiInvSet P u := Iff.rfl

/-- Exact black-point coloring recovery for `psiInv`: every visible point in `[0, 2m + 1]` is
colored black in `psiInv hkm P` iff its height is at most `oddBlackCutoff (qOddSteps P) twoA`. -/
theorem isBlackOdd_psiInv_iff {m k : ℕ} (hkm : k ≤ m) (P : QOddSet m k)
    {twoA b : ℤ} (h0 : 0 ≤ twoA) (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b) :
    isBlackOdd m k (psiInv hkm P) twoA b ↔ b ≤ oddBlackCutoff (qOddSteps P) twoA := by
  rcases le_or_gt 0 b with hb0 | hb_neg
  · rw [isBlackOdd_nonneg hb0]
    refine ⟨fun ⟨_, _, _, ⟨hmem, hu⟩⟩ ↦ ?_, fun hle ↦ ⟨h0, hm, hvis, ?_⟩⟩
    · change (⟨((twoA : ℚ) / 2, b), hmem⟩ : CoordPoset (2 * m) (2 * k + 1)) ∈ (psiInv hkm P).1 at hu
      rw [mem_psiInv_iff, memPsiInvSet_mk] at hu; rcases hu with ⟨_, hle⟩ | ⟨_, _⟩ <;> omega
    · have hb_nat : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      have hlo : 2 + (2 * (k : ℤ) + 1) * b ≤ twoA := by
        by_contra! hlt
        have := oddBlackCutoff_le_of_left_low P b.toNat h0 (by rw [hb_nat]; omega); omega
      have hhi : twoA + (2 * (k : ℤ) + 1) * b ≤ 2 * (m : ℤ) := by
        by_contra! hgt
        have := (abs_le.mp (oddBlackCutoff_abs_high P b.toNat h0 (by rw [hb_nat]; omega))).2; omega
      have hmem : (((twoA : ℚ) / 2, b) ∈ coordPosetSet (2 * m) (2 * k + 1)) :=
        mem_coordPosetSet_iff.mpr (Or.inl (mem_leftCoordSet_two_mul_odd_iff.mpr
          ⟨hvis, hb0, hlo, hhi⟩))
      exact ⟨hmem, (memPsiInvSet_mk P hmem).mpr (Or.inl ⟨hb0, hle⟩)⟩
  · rw [isBlackOdd_neg hb_neg]
    refine ⟨fun ⟨_, _, _, hnot⟩ ↦ ?_, fun hle ↦ ⟨h0, hm, hvis, fun ⟨hmem, hu⟩ ↦ ?_⟩⟩
    · by_contra! hlt
      let c : ℕ := (-b - 1).toNat
      have hc_eq : (c : ℤ) = -b - 1 := Int.toNat_of_nonneg (by omega)
      have hlo_pre : (2 * (k : ℤ) + 1) * (-b) < twoA := by
        by_contra! hle
        have := oddBlackCutoff_ge_of_right_low P c h0 (by rw [hc_eq]; linarith); omega
      have hlo : 2 + (2 * (k : ℤ) + 1) * (-b) ≤ twoA := by
        rcases eq_or_lt_of_le (show 1 + (2 * (k : ℤ) + 1) * (-b) ≤ twoA by omega) with heq | _
        · have := (isVisibleOdd_def twoA b).mp hvis
          have : twoA - b = 1 + 2 * (((k : ℤ) + 1) * (-b)) := by rw [← heq]; ring
          omega
        · omega
      have hhi_pre : twoA < 2 * (m : ℤ) + 1 - (2 * (k : ℤ) + 1) * (c : ℤ) := by
        by_contra! hge; have := (abs_le.mp (oddBlackCutoff_abs_high P c h0 hge)).1; omega
      have hhi : twoA ≤ 2 * (m : ℤ) + 2 * (k : ℤ) - (2 * (k : ℤ) + 1) * (-b) := by
        have hle1 : twoA ≤ 2 * (m : ℤ) + 2 * (k : ℤ) + 1 - (2 * (k : ℤ) + 1) * (-b) := by
          rw [hc_eq] at hhi_pre; linarith
        rcases eq_or_lt_of_le hle1 with rfl | _
        · have := (isVisibleOdd_def _ b).mp hvis
          have : 2 * (m : ℤ) + 2 * (k : ℤ) + 1 - (2 * (k : ℤ) + 1) * (-b) - b =
              1 + 2 * ((m : ℤ) + (k : ℤ) + (k : ℤ) * b) := by ring
          omega
        · omega
      have hmem : (((twoA : ℚ) / 2, b) ∈ coordPosetSet (2 * m) (2 * k + 1)) :=
        mem_coordPosetSet_iff.mpr (Or.inr (mem_rightCoordSet_two_mul_odd_iff.mpr
          ⟨hvis, hb_neg, hlo, hhi⟩))
      exact hnot ⟨hmem, (memPsiInvSet_mk P hmem).mpr (Or.inr ⟨hb_neg, hlt⟩)⟩
    · change (⟨((twoA : ℚ) / 2, b), hmem⟩ : CoordPoset (2 * m) (2 * k + 1)) ∈ (psiInv hkm P).1 at hu
      rw [mem_psiInv_iff, memPsiInvSet_mk] at hu; rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- `psiInv` is a left inverse to `psiMap` for $k \le m$. -/
theorem psiInv_psiMap {m k : ℕ} (hkm : k ≤ m) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    psiInv hkm (psiMap hkm I) = I := by
  apply Subtype.ext; apply SetLike.ext; intro u
  obtain ⟨twoA, b, hpt, hvis, h1, h2⟩ := coordPoset_two_mul_odd_repr m k u
  rw [coordPoset_eq_mk u hpt, mem_psiInv_iff, memPsiInvSet_mk, qOddSteps_psiMap]
  have hcut := isBlackOdd_iff_le_oddBlackCutoff I (twoA := twoA) (b := b)
    (by omega) (by omega) hvis
  rcases le_or_gt 0 b with hb0 | hb_neg
  · rw [isBlackOdd_nonneg hb0] at hcut
    refine ⟨?_, fun huI ↦ Or.inl ⟨hb0, hcut.mp ⟨by omega, by omega, hvis, hpt ▸ u.mem, huI⟩⟩⟩
    rintro (⟨_, hle⟩ | ⟨_, _⟩); exacts [(hcut.mpr hle).2.2.2.2, by omega]
  · rw [isBlackOdd_neg hb_neg] at hcut
    refine ⟨?_, fun huI ↦ Or.inr ⟨hb_neg,
      lt_of_not_ge fun hle ↦ (hcut.mpr hle).2.2.2 ⟨hpt ▸ u.mem, huI⟩⟩⟩
    rintro (⟨_, _⟩ | ⟨_, hgt⟩); · omega
    by_contra huI; have := hcut.mp ⟨by omega, by omega, hvis, fun ⟨_, hu'⟩ ↦ huI hu'⟩; omega

/-- `psiMap` is a right inverse to `psiInv` for $k \le m$. -/
theorem psiMap_psiInv {m k : ℕ} (hkm : k ≤ m) (P : QOddSet m k) :
    psiMap hkm (psiInv hkm P) = P :=
  qOddSteps_injective ((qOddSteps_psiMap hkm _).trans
    (psiSteps_eq_of_cutoff (psiInv hkm P) P
      fun _ _ h0 hm hvis ↦ isBlackOdd_psiInv_iff hkm P h0 hm hvis))

/-- Bijection $\psi : J(P'(2m, 2k + 1)) \simeq \mathcal{Q}'(m, k)$ for all $0 \le k \le m$. -/
noncomputable def psiEquiv {m k : ℕ} (hkm : k ≤ m) :
    NiceCoordIdeal (2 * m) (2 * k + 1) ≃ QOddSet m k :=
  ⟨psiMap hkm, psiInv hkm, psiInv_psiMap hkm, psiMap_psiInv hkm⟩

/-- Forward evaluation of `psiEquiv`. -/
@[simp, grind =]
theorem psiEquiv_apply {m k : ℕ} (hkm : k ≤ m) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    psiEquiv hkm I = psiMap hkm I := by rfl

/-- Inverse evaluation of `psiEquiv`. -/
@[simp, grind =]
theorem psiEquiv_symm_apply {m k : ℕ} (hkm : k ≤ m) (P : QOddSet m k) :
    (psiEquiv hkm).symm P = psiInv hkm P := by rfl

/-! ### Restricted Ideals `JStarCoordIdeal`, Shift Identity, and Bijection `psiStarEquiv` -/

/-- The coordinate point `((m + 1 : ℚ), 0)` belongs to `coordPosetSet (2 * m + 2) (2 * k + 1)`. -/
theorem mem_coordPosetSet_m_add_one_zero (m k : ℕ) :
    (((m + 1 : ℕ) : ℚ), (0 : ℤ)) ∈ coordPosetSet (2 * m + 2) (2 * k + 1) :=
  mem_coordPosetSet_iff.mpr (Or.inl (mem_leftCoordSet_iff_le.mpr
    ⟨0, by omega, m + 1, by omega, by omega, by ext <;> simp⟩))

/-- Restriction predicate defining $J^*(P'(2m + 2, 2k + 1))$: the nice order ideal `I` does not
contain the element `(m + 1, 0)`. -/
def IsInJStar {m k : ℕ} (I : NiceCoordIdeal (2 * m + 2) (2 * k + 1)) : Prop :=
  ∀ h : (((m + 1 : ℕ) : ℚ), (0 : ℤ)) ∈ coordPosetSet (2 * m + 2) (2 * k + 1),
    (⟨(((m + 1 : ℕ) : ℚ), 0), h⟩ : CoordPoset (2 * m + 2) (2 * k + 1)) ∉ I.1

/-- Definitional formula for `IsInJStar`. -/
theorem isInJStar_def {m k : ℕ} (I : NiceCoordIdeal (2 * m + 2) (2 * k + 1)) :
    IsInJStar I ↔
      ∀ h : (((m + 1 : ℕ) : ℚ), (0 : ℤ)) ∈ coordPosetSet (2 * m + 2) (2 * k + 1),
        (⟨(((m + 1 : ℕ) : ℚ), 0), h⟩ : CoordPoset (2 * m + 2) (2 * k + 1)) ∉ I.1 := by rfl

/-- Concrete membership characterization for `IsInJStar` at `mem_coordPosetSet_m_add_one_zero`. -/
@[simp, grind =]
theorem isInJStar_iff {m k : ℕ} (I : NiceCoordIdeal (2 * m + 2) (2 * k + 1)) :
    IsInJStar I ↔
      (⟨(((m + 1 : ℕ) : ℚ), 0), mem_coordPosetSet_m_add_one_zero m k⟩ :
        CoordPoset (2 * m + 2) (2 * k + 1)) ∉ I.1 :=
  ⟨fun h ↦ h (mem_coordPosetSet_m_add_one_zero m k), fun h _ ↦ h⟩

/-- Classical decidability of `IsInJStar`. -/
noncomputable instance instDecidablePredIsInJStar (m k : ℕ) : DecidablePred (@IsInJStar m k) :=
  fun _ ↦ Classical.propDecidable _

/-- The restricted ideal family $J^*(P'(2m + 2, 2k + 1))$ of nice coordinate order ideals not
containing $(m + 1, 0)$. -/
abbrev JStarCoordIdeal (m k : ℕ) : Type :=
  {I : NiceCoordIdeal (2 * m + 2) (2 * k + 1) // @IsInJStar m k I}

/-- Finite type instance on `JStarCoordIdeal m k`. -/
noncomputable instance instFintypeJStarCoordIdeal (m k : ℕ) : Fintype (JStarCoordIdeal m k) :=
  Subtype.fintype (@IsInJStar m k)

private theorem leftCoordSet_odd_succ_eq (m k : ℕ) :
    leftCoordSet (2 * m + 1) (2 * k + 1) = leftCoordSet (2 * m) (2 * k + 1) := by
  simp only [leftCoordSet_def, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]

private theorem mem_leftCoordSet_two_m_add_two_iff {m k : ℕ} {twoA b : ℤ} :
    (((twoA : ℚ) / 2, b) ∈ leftCoordSet (2 * m + 2) (2 * k + 1)) ↔
      IsVisibleOdd twoA b ∧ 0 ≤ b ∧
        2 + (2 * (k : ℤ) + 1) * b ≤ twoA ∧ twoA + (2 * (k : ℤ) + 1) * b ≤ 2 * (m : ℤ) + 2 := by
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, mem_leftCoordSet_two_mul_odd_iff]; push_cast; ring_nf

/-- Coordinate inclusion $P'(2m + 1, 2k + 1) \subseteq P'(2m + 2, 2k + 1)$. -/
theorem coordPosetSet_odd_succ_subset (m k : ℕ) :
    coordPosetSet (2 * m + 1) (2 * k + 1) ⊆ coordPosetSet (2 * m + 2) (2 * k + 1) := by
  intro p hp; rw [mem_coordPosetSet_iff] at hp ⊢
  rcases hp with hpL | hpR
  · obtain ⟨j, hj, i, hi1, hi2, rfl⟩ := mem_leftCoordSet_iff_le.mp hpL
    exact Or.inl (mem_leftCoordSet_iff_le.mpr ⟨j, by omega, i, hi1, by omega, rfl⟩)
  · exact Or.inr (by rwa [rightCoordSet_two_mul_add_two_odd])

private theorem coordPoset_odd_succ_mono {m k : ℕ}
    {u v : CoordPoset (2 * m + 1) (2 * k + 1)} (huv : u ≤ v) :
    (⟨u.pt, coordPosetSet_odd_succ_subset m k u.mem⟩ : CoordPoset (2 * m + 2) (2 * k + 1)) ≤
      ⟨v.pt, coordPosetSet_odd_succ_subset m k v.mem⟩ := by
  rw [coordPoset_le_iff] at huv ⊢
  induction huv with
  | refl => exact .refl
  | tail _ hab ih =>
    have hs := coordStep_iff_snd.mp hab
    exact ih.trans (.single (coordStep_iff_snd.mpr hs))

private theorem chain_ge_m_add_one_zero (m k : ℕ) :
    ∀ (j : ℕ) (hmem : (((2 * (m : ℤ) + 2 - (2 * (k : ℤ) + 1) * (j : ℤ) : ℤ) : ℚ) / 2, (j : ℤ)) ∈
        coordPosetSet (2 * m + 2) (2 * k + 1)),
      (⟨(((m + 1 : ℕ) : ℚ), 0), mem_coordPosetSet_m_add_one_zero m k⟩ :
        CoordPoset (2 * m + 2) (2 * k + 1)) ≤
      ⟨(((2 * (m : ℤ) + 2 - (2 * (k : ℤ) + 1) * (j : ℤ) : ℤ) : ℚ) / 2, (j : ℤ)), hmem⟩ := by
  intro j; induction j with
  | zero =>
    intro hmem; suffices h : (⟨(((m + 1 : ℕ) : ℚ), 0), mem_coordPosetSet_m_add_one_zero m k⟩ :
        CoordPoset (2 * m + 2) (2 * k + 1)) = ⟨_, hmem⟩ by rw [h]
    apply CoordPoset.ext; ext <;> simp; ring
  | succ j ih =>
    intro hmem_succ
    have hL_succ := (mem_leftCoordSet_iff_snd_nonneg hmem_succ).mpr (by dsimp; omega)
    rw [mem_leftCoordSet_two_m_add_two_iff] at hL_succ
    have hL_j : (((2 * (m : ℤ) + 2 - (2 * (k : ℤ) + 1) * (j : ℤ) : ℤ) : ℚ) / 2, (j : ℤ)) ∈
        leftCoordSet (2 * m + 2) (2 * k + 1) := by
      rw [mem_leftCoordSet_two_m_add_two_iff]
      obtain ⟨_, _, hlo_s, _⟩ := hL_succ; push_cast at hlo_s
      refine ⟨?_, by omega, by linarith, by linarith⟩
      rw [isVisibleOdd_def, show 2 * (m : ℤ) + 2 - (2 * (k : ℤ) + 1) * (j : ℤ) - (j : ℤ) =
          2 * ((m : ℤ) + 1 - ((k : ℤ) + 1) * (j : ℤ)) by ring]; omega
    refine (ih (mem_coordPosetSet_iff.mpr (Or.inl hL_j))).trans (Relation.ReflTransGen.single ?_)
    rw [coordStep_iff_snd]; dsimp only; refine ⟨?_, Or.inl ⟨by omega, by omega⟩⟩
    rw [half_rat_abs_le_iff]; push_cast
    rw [show (2 * (m : ℤ) + 2 - (2 * (k : ℤ) + 1) * ((j : ℤ) + 1)) -
          (2 * (m : ℤ) + 2 - (2 * (k : ℤ) + 1) * (j : ℤ)) = -(2 * (k : ℤ) + 1) by ring,
        abs_neg, abs_of_nonneg (by omega)]

private theorem ge_m_add_one_zero_of_not_mem_odd_succ {m k : ℕ}
    (u : CoordPoset (2 * m + 2) (2 * k + 1))
    (hnot : u.pt ∉ coordPosetSet (2 * m + 1) (2 * k + 1)) :
    (⟨(((m + 1 : ℕ) : ℚ), 0), mem_coordPosetSet_m_add_one_zero m k⟩ :
      CoordPoset (2 * m + 2) (2 * k + 1)) ≤ u := by
  rcases mem_coordPosetSet_iff.mp u.mem with huL | huR
  · obtain ⟨twoA, b, hpt, _, _, _⟩ := coordPoset_two_mul_add_two_odd_repr m k u
    rw [hpt] at huL hnot
    obtain ⟨hvis, hb0, hlo, hhi⟩ := mem_leftCoordSet_two_m_add_two_iff.mp huL
    have hnotL : (((twoA : ℚ) / 2, b) ∉ leftCoordSet (2 * m) (2 * k + 1)) := fun hmL ↦
      hnot (mem_coordPosetSet_iff.mpr (Or.inl (by rwa [leftCoordSet_odd_succ_eq])))
    rw [mem_leftCoordSet_two_mul_odd_iff] at hnotL
    have hgt : 2 * (m : ℤ) < twoA + (2 * (k : ℤ) + 1) * b := by
      by_contra! hle; exact hnotL ⟨hvis, hb0, hlo, hle⟩
    have hev_sum : (twoA + (2 * (k : ℤ) + 1) * b) % 2 = 0 := by
      have := (isVisibleOdd_def twoA b).mp hvis
      have : twoA + (2 * (k : ℤ) + 1) * b = (twoA - b) + 2 * (((k : ℤ) + 1) * b) := by ring
      omega
    let j : ℕ := b.toNat
    have hj : (j : ℤ) = b := Int.toNat_of_nonneg hb0
    have htwoA : twoA = 2 * (m : ℤ) + 2 - (2 * (k : ℤ) + 1) * (j : ℤ) := by rw [hj]; omega
    have hpt' : u.pt =
        (((2 * (m : ℤ) + 2 - (2 * (k : ℤ) + 1) * (j : ℤ) : ℤ) : ℚ) / 2, (j : ℤ)) := by
      rw [hpt, htwoA, hj]
    rw [coordPoset_eq_mk u hpt']; exact chain_ge_m_add_one_zero m k j _
  · rw [rightCoordSet_two_mul_add_two_odd] at huR
    exact False.elim (hnot (mem_coordPosetSet_iff.mpr (Or.inr huR)))

private theorem mem_odd_succ_of_coordStep {m k : ℕ}
    {u v : CoordPoset (2 * m + 2) (2 * k + 1)}
    (hstep : CoordStep (2 * m + 2) (2 * k + 1) u v)
    (hv : v.pt ∈ coordPosetSet (2 * m + 1) (2 * k + 1)) :
    u.pt ∈ coordPosetSet (2 * m + 1) (2 * k + 1) := by
  obtain ⟨habs, hsign⟩ := coordStep_iff_snd.mp hstep
  rcases hsign with ⟨hu0, hv2⟩ | ⟨huneg, _⟩
  · obtain ⟨xu, bu, hptu, _, _, _⟩ := coordPoset_two_mul_add_two_odd_repr m k u
    obtain ⟨xv, bv, hptv, _, _, _⟩ := coordPoset_two_mul_add_two_odd_repr m k v
    obtain rfl : bv = bu + 1 := by rw [hptu, hptv] at hv2; exact hv2
    have huL := (mem_leftCoordSet_iff_snd_nonneg u.mem).mpr hu0
    rw [hptu, mem_leftCoordSet_two_m_add_two_iff] at huL
    have hvL := (mem_leftCoordSet_iff_snd_nonneg hv).mpr
      (by rw [hptv]; dsimp; rw [hptu] at hu0; omega)
    rw [hptv, leftCoordSet_odd_succ_eq, mem_leftCoordSet_two_mul_odd_iff] at hvL
    rw [hptu, hptv] at habs; have hdist := abs_le.mp (half_rat_abs_le_iff.mp habs)
    rw [hptu, mem_coordPosetSet_iff, leftCoordSet_odd_succ_eq, mem_leftCoordSet_two_mul_odd_iff]
    exact Or.inl ⟨huL.1, huL.2.1, huL.2.2.1, by linarith [hvL.2.2.2, hdist.1]⟩
  · have huR := (mem_rightCoordSet_iff_snd_neg u.mem).mpr huneg
    rw [rightCoordSet_two_mul_add_two_odd] at huR
    exact mem_coordPosetSet_iff.mpr (Or.inr huR)

/-- Canonical shift bijection $J(P'(2m + 1, 2k + 1)) \simeq J^*(P'(2m + 2, 2k + 1))$ valid for
all $m, k \in \mathbb{N}$: an order ideal of $P'(2m + 2, 2k + 1)$ avoids $(m + 1, 0)$ if and only
if it is supported on $P'(2m + 1, 2k + 1)$. -/
def niceCoordIdealOddSuccEquivStar (m k : ℕ) :
    NiceCoordIdeal (2 * m + 1) (2 * k + 1) ≃ JStarCoordIdeal m k where
  toFun I :=
    ⟨⟨⟨{v : CoordPoset (2 * m + 2) (2 * k + 1) |
          ∃ hv : v.pt ∈ coordPosetSet (2 * m + 1) (2 * k + 1), ⟨v.pt, hv⟩ ∈ I.1},
        fun _ _ huv ⟨hv_mem, hvI⟩ ↦ by
          rw [coordPoset_le_iff] at huv
          induction huv using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨hv_mem, hvI⟩
          | @head a b hab _ ih =>
            obtain ⟨hb_mem, hbI⟩ := ih
            have ha_mem := mem_odd_succ_of_coordStep hab hb_mem; have hs := coordStep_iff_snd.mp hab
            have hab' : CoordStep (2 * m + 1) (2 * k + 1) ⟨a.pt, ha_mem⟩ ⟨b.pt, hb_mem⟩ :=
              coordStep_iff_snd.mpr hs
            exact ⟨ha_mem, I.1.lower (coordPoset_le_iff.mpr (.single hab')) hbI⟩⟩,
      isNiceCoordIdeal_iff.mpr fun u ⟨hu_mem, huI⟩ v ⟨hv_mem, hvI⟩ hu0 hv1 ↦
        isNiceCoordIdeal_iff.mp I.2 ⟨u.pt, hu_mem⟩ huI ⟨v.pt, hv_mem⟩ hvI hu0 hv1⟩,
     by
      rw [isInJStar_iff]; rintro ⟨hmem, _⟩
      have hL := leftCoordSet_odd_succ_eq m k ▸
        (mem_leftCoordSet_iff_snd_nonneg hmem).mpr (by dsimp; omega)
      have hL' : (((2 * ((m : ℤ) + 1) : ℤ) : ℚ) / 2, (0 : ℤ)) ∈
          leftCoordSet (2 * m) (2 * k + 1) := by convert hL using 1; ext <;> simp
      rw [mem_leftCoordSet_two_mul_odd_iff] at hL'; omega⟩
  invFun J :=
    ⟨⟨{u : CoordPoset (2 * m + 1) (2 * k + 1) |
          (⟨u.pt, coordPosetSet_odd_succ_subset m k u.mem⟩ :
            CoordPoset (2 * m + 2) (2 * k + 1)) ∈ J.1.1},
        fun _ _ hba haJ ↦ J.1.1.lower (coordPoset_odd_succ_mono hba) haJ⟩,
      isNiceCoordIdeal_iff.mpr fun u huJ v hvJ hu0 hv1 ↦
        isNiceCoordIdeal_iff.mp J.1.2 ⟨u.pt, coordPosetSet_odd_succ_subset m k u.mem⟩ huJ
          ⟨v.pt, coordPosetSet_odd_succ_subset m k v.mem⟩ hvJ hu0 hv1⟩
  left_inv I := Subtype.ext <| by ext u; exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨u.mem, hu⟩⟩
  right_inv J := Subtype.ext <| Subtype.ext <| by
    ext v; refine ⟨fun ⟨_, hv⟩ ↦ hv, fun hvJ ↦ ⟨?_, hvJ⟩⟩; by_contra hnot
    exact (isInJStar_iff J.1).mp J.2
      (J.1.1.lower (ge_m_add_one_zero_of_not_mem_odd_succ v hnot) hvJ)

/-- Forward membership characterization for `niceCoordIdealOddSuccEquivStar`. -/
@[simp, grind =]
theorem mem_niceCoordIdealOddSuccEquivStar_iff (m k : ℕ)
    (I : NiceCoordIdeal (2 * m + 1) (2 * k + 1)) (v : CoordPoset (2 * m + 2) (2 * k + 1)) :
    v ∈ (niceCoordIdealOddSuccEquivStar m k I).1.1 ↔
      ∃ hv : v.pt ∈ coordPosetSet (2 * m + 1) (2 * k + 1), ⟨v.pt, hv⟩ ∈ I.1 := by rfl

/-- Inverse membership characterization for `niceCoordIdealOddSuccEquivStar`. -/
@[simp, grind =]
theorem mem_niceCoordIdealOddSuccEquivStar_symm_iff (m k : ℕ)
    (J : JStarCoordIdeal m k) (u : CoordPoset (2 * m + 1) (2 * k + 1)) :
    u ∈ ((niceCoordIdealOddSuccEquivStar m k).symm J).1 ↔
      (⟨u.pt, coordPosetSet_odd_succ_subset m k u.mem⟩ :
        CoordPoset (2 * m + 2) (2 * k + 1)) ∈ J.1.1 := by rfl

/-- Canonical inclusion of `QOddStarSet M k` into `QOddSet M k`. -/
def qOddStarToQOdd {M k : ℕ} : QOddStarSet M k → QOddSet M k
  | Sum.inl ⟨⟨i, _⟩, p⟩ => Sum.inl ⟨i, p⟩
  | Sum.inr p => Sum.inr p

/-- Evaluation of `qOddStarToQOdd` on height-`0` paths (`1 ≤ i`). -/
@[simp, grind =]
theorem qOddStarToQOdd_inl {M k : ℕ} (i : {i : Fin k // 1 ≤ i.1})
    (p : FreeBallotPath' (2 * (M - i.1.1)) (2 * k + 1) 0) :
    qOddStarToQOdd (Sum.inl ⟨i, p⟩ : QOddStarSet M k) = Sum.inl ⟨i.1, p⟩ := by rfl

/-- Evaluation of `qOddStarToQOdd` on height-`(-1)` paths. -/
@[simp, grind =]
theorem qOddStarToQOdd_inr {M k : ℕ} (p : FreeBallotPath' (2 * M + 1) (2 * k + 1) (-1)) :
    qOddStarToQOdd (Sum.inr p : QOddStarSet M k) = Sum.inr p := by rfl

/-- Injectivity of `qOddStarToQOdd`. -/
theorem qOddStarToQOdd_injective {M k : ℕ} : Function.Injective (@qOddStarToQOdd M k) := by
  rintro (⟨⟨i₁, h₁⟩, p₁⟩ | p₁) (⟨⟨i₂, h₂⟩, p₂⟩ | p₂) h
  · simp only [qOddStarToQOdd, Sum.inl.injEq] at h
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.mp h; obtain rfl := eq_of_heq hp; rfl
  · simp [qOddStarToQOdd] at h
  · simp [qOddStarToQOdd] at h
  · simp only [qOddStarToQOdd, Sum.inr.injEq] at h; exact congrArg Sum.inr h

private theorem isInJStar_iff_cutoff_neg {m k : ℕ}
    (I : NiceCoordIdeal (2 * m + 2) (2 * k + 1)) :
    @IsInJStar m k I ↔ oddBlackCutoff (psiSteps (m + 1) k I) (2 * (m : ℤ) + 2) < 0 := by
  rw [isInJStar_iff]
  have hcut := isBlackOdd_iff_le_oddBlackCutoff (m := m + 1) (k := k) I
    (twoA := 2 * (m : ℤ) + 2) (b := 0) (by omega) (by omega) (by rw [isVisibleOdd_def]; omega)
  rw [isBlackOdd_nonneg le_rfl] at hcut
  have hpt : (((2 * (m : ℤ) + 2 : ℤ) : ℚ) / 2, (0 : ℤ)) = (((m + 1 : ℕ) : ℚ), (0 : ℤ)) := by
    ext <;> simp; ring
  have hmem_iff : memCoordIdealAt (2 * (m + 1)) (2 * k + 1) I.1
      (((2 * (m : ℤ) + 2 : ℤ) : ℚ) / 2, 0) ↔
        (⟨(((m + 1 : ℕ) : ℚ), 0), mem_coordPosetSet_m_add_one_zero m k⟩ :
          CoordPoset (2 * m + 2) (2 * k + 1)) ∈ I.1 := by
    rw [hpt]; exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨mem_coordPosetSet_m_add_one_zero m k, hu⟩⟩
  refine ⟨fun hnot ↦ ?_, fun hlt hin ↦ ?_⟩
  · by_contra! hge; exact hnot (hmem_iff.mp (hcut.mpr hge).2.2.2)
  · have := hcut.mp ⟨by omega, by omega, by rw [isVisibleOdd_def]; omega, hmem_iff.mpr hin⟩; omega

private theorem oddBlackCutoff_two_m_add_two_of_inr_pos {m k : ℕ} (hk : 1 ≤ k)
    (p : FreeBallotPath' (2 * (m + 1) + 1) (2 * k + 1) (-1)) :
    oddBlackCutoff p.1.steps (2 * (m : ℤ) + 2) < 0 := by
  have hne : p.1.steps ≠ [] := FreeBallotPath'.steps_ne_nil p
  obtain ⟨init, s, hsplit⟩ : ∃ init s, p.1.steps = init ++ [s] :=
    ⟨p.1.steps.dropLast, p.1.steps.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hdx : 2 ≤ s.twiceDx := by
    cases s with | up | down => simp; omega | horiz _ hp _ => simp; omega
  have hlen := p.1.twiceLen_eq; have hht := p.1.height_eq
  rw [hsplit, twiceLen_append, twiceLen_cons, twiceLen_nil, add_zero] at hlen
  rw [hsplit, pathHeight_append, pathHeight_cons, pathHeight_nil, add_zero] at hht
  rw [hsplit, oddBlackCutoff_def, ite_eq_right (by omega : ¬ 2 * (m : ℤ) + 2 ≤ 0),
    oddBlackCutoffFrom_append_of_gt 0 0 init [s] (by omega), zero_add, zero_add,
    oddBlackCutoffFrom_cons_lt _ _ s [] (by omega)]
  cases s <;> simp only [BallotStep.dy_up, BallotStep.dy_down, BallotStep.dy_horiz] at hht ⊢ <;>
    omega

private theorem oddBlackCutoff_two_m_add_two_qOdd_nonneg_iff {m k : ℕ} (hk : 1 ≤ k)
    (P : QOddSet (m + 1) k) :
    0 ≤ oddBlackCutoff (qOddSteps P) (2 * (m : ℤ) + 2) ↔
      ∃ p : FreeBallotPath' (2 * (m + 1 - 0)) (2 * k + 1) 0, P = Sum.inl ⟨⟨0, hk⟩, p⟩ := by
  rcases P with ⟨⟨i, hi_lt⟩, p⟩ | p
  · rcases eq_or_ne i 0 with rfl | hi_ne
    · simp only [qOddSteps_inl]; refine ⟨fun _ ↦ ⟨p, rfl⟩, fun _ ↦ ?_⟩
      obtain ⟨s₀, hs₀, _⟩ := p.2
      cases hsteps : p.1.steps with
      | nil => simp [hsteps] at hs₀
      | cons s rest =>
        have hlen := p.1.twiceLen_eq; have hht := p.1.height_eq
        rw [hsteps, twiceLen_cons] at hlen; rw [hsteps, pathHeight_cons] at hht
        rw [oddBlackCutoff_def, ite_eq_right (by omega : ¬ 2 * (m : ℤ) + 2 ≤ 0)]
        have heq : 2 * (m : ℤ) + 2 = 0 + (s.twiceDx : ℤ) + (twiceLen rest : ℤ) := by
          dsimp only at hlen; omega
        rw [heq, oddBlackCutoffFrom_end_val 0 0 s rest (by omega)]; omega
    · simp only [qOddSteps_inl]; have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi_ne
      have hcut : oddBlackCutoff p.1.steps (2 * (m : ℤ) + 2) = -1 := by
        rw [oddBlackCutoff_def, ite_eq_right (by omega : ¬ 2 * (m : ℤ) + 2 ≤ 0)]
        exact oddBlackCutoffFrom_of_gt_end 0 0 p.1.steps
          (by rw [p.1.twiceLen_eq]; dsimp only; omega)
      rw [hcut]; refine ⟨by omega, fun ⟨_, h⟩ ↦ ?_⟩; simp only [Sum.inl.injEq] at h
      exact absurd (congrArg (fun x : Σ j : Fin k, _ ↦ x.1.1) h) hi_ne
  · simp only [qOddSteps_inr]; have := oddBlackCutoff_two_m_add_two_of_inr_pos hk p
    exact ⟨by omega, fun ⟨_, h⟩ ↦ by simp at h⟩

/-- Characterization of `IsInJStar I` via `psiMap`: for `1 ≤ k ≤ m + 1`, `I` avoids `(m + 1, 0)`
if and only if `psiMap hkm I` does not lie in the `i = 0` summand
`FreeBallotPath' (2 * (m + 1)) (2 * k + 1) 0`. -/
theorem isInJStar_iff_psiMap {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m + 2) (2 * k + 1)) :
    IsInJStar I ↔
      ∀ p : FreeBallotPath' (2 * (m + 1 - 0)) (2 * k + 1) 0,
        psiMap hkm I ≠ Sum.inl ⟨⟨0, hk⟩, p⟩ := by
  rw [isInJStar_iff_cutoff_neg, ← qOddSteps_psiMap hkm I]
  have h0_iff := oddBlackCutoff_two_m_add_two_qOdd_nonneg_iff hk (psiMap hkm I)
  exact ⟨fun hlt p hp ↦ (not_le_of_gt hlt) (h0_iff.mpr ⟨p, hp⟩),
    fun hne ↦ lt_of_not_ge fun hge ↦ let ⟨p, hp⟩ := h0_iff.mp hge; hne p hp⟩

/-- Forward restricted map $\psi' : J^*(P'(2m + 2, 2k + 1)) \to \mathcal{Q}^*(m + 1, k)$ for
$1 \le k \le m + 1$. -/
noncomputable def psiStarMap {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (J : JStarCoordIdeal m k) : QOddStarSet (m + 1) k :=
  match hp : psiMap hkm J.1 with
  | Sum.inl ⟨i, p⟩ =>
    Sum.inl ⟨⟨i, by
      rcases eq_or_ne i.1 0 with h0 | hne
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext h0; subst hi0
        exact False.elim ((isInJStar_iff_psiMap hk hkm J.1).mp J.2 p hp)
      · omega⟩, p⟩
  | Sum.inr p => Sum.inr p

/-- Inverse restricted map $(\psi')^{-1} : \mathcal{Q}^*(m + 1, k) \to J^*(P'(2m + 2, 2k + 1))$
for $1 \le k \le m + 1$. -/
def psiStarInv {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (P : QOddStarSet (m + 1) k) : JStarCoordIdeal m k :=
  ⟨psiInv hkm (qOddStarToQOdd P), by
    rw [isInJStar_iff_psiMap hk hkm, psiMap_psiInv]; intro p hp
    rcases P with ⟨⟨i, hi1⟩, q⟩ | q
    · simp only [qOddStarToQOdd_inl, Sum.inl.injEq] at hp
      have hfst := congrArg (fun x : Σ j : Fin k, _ ↦ x.1.1) hp; dsimp only at hfst; omega
    · simp [qOddStarToQOdd_inr] at hp⟩

/-- `psiStarMap` composed with `qOddStarToQOdd` agrees with `psiMap` on `J.1`. -/
@[simp, grind =]
theorem qOddStarToQOdd_psiStarMap {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (J : JStarCoordIdeal m k) :
    qOddStarToQOdd (psiStarMap hk hkm J) = psiMap hkm J.1 := by
  dsimp only [psiStarMap]; split <;> simp_all [qOddStarToQOdd]

/-- Underlying nice coordinate ideal of `psiStarInv`. -/
@[simp, grind =]
theorem psiStarInv_val {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) (P : QOddStarSet (m + 1) k) :
    (psiStarInv hk hkm P).1 = psiInv hkm (qOddStarToQOdd P) := by rfl

/-- Restricted bijection $\psi' : J^*(P'(2m + 2, 2k + 1)) \simeq \mathcal{Q}^*(m + 1, k)$ for
$1 \le k \le m + 1$. -/
noncomputable def psiStarEquiv {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    JStarCoordIdeal m k ≃ QOddStarSet (m + 1) k :=
  ⟨psiStarMap hk hkm, psiStarInv hk hkm,
    fun J ↦ Subtype.ext (by rw [psiStarInv_val, qOddStarToQOdd_psiStarMap, psiInv_psiMap]),
    fun P ↦ qOddStarToQOdd_injective
      (by rw [qOddStarToQOdd_psiStarMap, psiStarInv_val, psiMap_psiInv])⟩

/-- Forward compatibility of `psiStarEquiv` with `psiMap`. -/
@[simp, grind =]
theorem qOddStarToQOdd_psiStarEquiv_apply {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (J : JStarCoordIdeal m k) :
    qOddStarToQOdd (psiStarEquiv hk hkm J) = psiMap hkm J.1 :=
  qOddStarToQOdd_psiStarMap hk hkm J

/-- Inverse compatibility of `psiStarEquiv` with `psiInv`. -/
@[simp, grind =]
theorem psiStarEquiv_symm_apply_val {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (P : QOddStarSet (m + 1) k) :
    ((psiStarEquiv hk hkm).symm P).1 = psiInv hkm (qOddStarToQOdd P) := by rfl

/-! ### Boundary Bijection at $k = 0$ -/

private theorem ballotStep_one_cases (s : BallotStep 1) : s = .up ∨ s = .down := by
  cases s with | up => exact Or.inl rfl | down => exact Or.inr rfl | horiz _ _ hl => omega

private theorem ballotStep_one_twiceDx (s : BallotStep 1) : s.twiceDx = 1 := by
  rcases ballotStep_one_cases s with rfl | rfl <;> rfl

private def qOddZeroEquivFreeBallotPrime (M : ℕ) :
    QOddSet M 0 ≃ FreeBallotPath' (2 * M + 1) 1 (-1) where
  toFun | Sum.inl ⟨i, _⟩ => Fin.elim0 i | Sum.inr p => p
  invFun := Sum.inr
  left_inv := by rintro (⟨i, _⟩ | _); exacts [Fin.elim0 i, rfl]
  right_inv _ := rfl

private theorem decompose_k_zero_prime {m : ℕ} (p : FreeBallotPath' (2 * m + 3) 1 (-1)) :
    ∃ (mid : List (BallotStep 1)) (last : BallotStep 1),
      p.1.steps = .down :: mid ++ [last] ∧
      twiceLen mid = 2 * m + 1 ∧ pathHeight mid + last.dy = 0 := by
  obtain ⟨s₀, hs₀, hne_up⟩ := p.2
  cases hsteps : p.1.steps with
  | nil => simp [hsteps] at hs₀
  | cons s₁ rest =>
    simp only [hsteps, List.head?_cons, Option.mem_def, Option.some.injEq] at hs₀; subst hs₀
    obtain rfl : s₁ = .down := (ballotStep_one_cases s₁).resolve_left hne_up
    have hlen := p.1.twiceLen_eq; have hht := p.1.height_eq
    rw [hsteps, twiceLen_cons, BallotStep.twiceDx_down] at hlen
    rw [hsteps, pathHeight_cons, BallotStep.dy_down] at hht
    have hrest_ne : rest ≠ [] := fun hnil ↦ by simp [hnil] at hlen
    have hsplit := (List.dropLast_append_getLast hrest_ne).symm
    refine ⟨rest.dropLast, rest.getLast hrest_ne, ?_, ?_, ?_⟩
    · rw [List.cons_append, List.dropLast_append_getLast hrest_ne]
    · rw [hsplit, twiceLen_append, twiceLen_cons, twiceLen_nil, add_zero,
        ballotStep_one_twiceDx] at hlen; omega
    · rw [hsplit, pathHeight_append, pathHeight_cons, pathHeight_nil, add_zero] at hht; omega

private theorem oddBlackCutoff_k_zero_penult {m : ℕ}
    (mid : List (BallotStep 1)) (last : BallotStep 1)
    (hlen : twiceLen mid = 2 * m + 1) (hht : pathHeight mid + last.dy = 0) :
    oddBlackCutoff (.down :: mid ++ [last]) (2 * (m : ℤ) + 2) = -1 - last.dy := by
  rw [oddBlackCutoff_def, ite_eq_right (by omega : ¬ 2 * (m : ℤ) + 2 ≤ 0),
    oddBlackCutoffFrom_append_of_in 0 0 (.down :: mid) [last] (by omega)
      (by simp only [twiceLen_cons, BallotStep.twiceDx_down, hlen]; push_cast; omega)]
  have heq : 2 * (m : ℤ) + 2 = 0 + ((BallotStep.down : BallotStep 1).twiceDx : ℤ) +
      (twiceLen mid : ℤ) := by simp only [BallotStep.twiceDx_down, hlen]; push_cast; omega
  rw [heq, oddBlackCutoffFrom_end_val 0 0 .down mid le_rfl]
  simp only [BallotStep.dy_down, zero_add]; omega

private theorem decompose_k_zero_star {m : ℕ}
    (x : {p : FreeBallotPath' (2 * m + 3) 1 (-1) //
      oddBlackCutoff p.1.steps (2 * (m : ℤ) + 2) < 0}) :
    ∃ mid : List (BallotStep 1),
      x.1.1.steps = .down :: mid ++ [.up] ∧
      twiceLen mid = 2 * m + 1 ∧ pathHeight mid = -1 := by
  obtain ⟨mid, last, hsteps, hlen, hht⟩ := decompose_k_zero_prime x.1
  have hcut := x.2; rw [hsteps, oddBlackCutoff_k_zero_penult mid last hlen hht] at hcut
  obtain rfl : last = .up := by
    rcases ballotStep_one_cases last with rfl | rfl; · rfl
    simp only [BallotStep.dy_down] at hcut; omega
  simp only [BallotStep.dy_up] at hht; exact ⟨mid, hsteps, hlen, by omega⟩

private def kZeroStarPathEquiv (m : ℕ) :
    {p : FreeBallotPath' (2 * m + 3) 1 (-1) //
      oddBlackCutoff p.1.steps (2 * (m : ℤ) + 2) < 0} ≃
      FreeBallotPath (2 * m + 1) 1 (-1) where
  toFun x :=
    { steps := x.1.1.steps.tail.dropLast
      twiceLen_eq := by
        obtain ⟨mid, hsteps, hlen, _⟩ := decompose_k_zero_star x
        simpa only [hsteps, List.cons_append, List.tail_cons, List.dropLast_concat] using hlen
      height_eq := by
        obtain ⟨mid, hsteps, _, hht⟩ := decompose_k_zero_star x
        simpa only [hsteps, List.cons_append, List.tail_cons, List.dropLast_concat] using hht }
  invFun q :=
    ⟨⟨{ steps := .down :: q.steps ++ [.up]
        twiceLen_eq := by
          simp only [List.cons_append, twiceLen_cons, twiceLen_append, twiceLen_nil,
            BallotStep.twiceDx_down, BallotStep.twiceDx_up, q.twiceLen_eq]; omega
        height_eq := by
          simp only [List.cons_append, pathHeight_cons, pathHeight_append, pathHeight_nil,
            BallotStep.dy_down, BallotStep.dy_up, q.height_eq]; omega },
      ⟨.down, rfl, by decide⟩⟩,
     by rw [oddBlackCutoff_k_zero_penult q.steps .up q.twiceLen_eq (by simp [q.height_eq])]; simp⟩
  left_inv x := Subtype.ext <| Subtype.ext <| FreeBallotPath.ext <| by
    dsimp only; obtain ⟨mid, hsteps, _, _⟩ := decompose_k_zero_star x
    simp only [hsteps, List.cons_append, List.tail_cons, List.dropLast_concat]
  right_inv q := FreeBallotPath.ext (by simp)

/-- Boundary bijection at $k = 0$: for every $m \in \mathbb{N}$, $J^*(P'(2m + 2, 1))$ is in
bijection with $\mathcal{FB}_{-1}(m + 1/2, 1)$ via stripping the forced initial down step and
forced final up step of $\psi(I)$. -/
noncomputable def jStarZeroEquivFreeBallot (m : ℕ) :
    JStarCoordIdeal m 0 ≃ FreeBallotPath (2 * m + 1) 1 (-1) :=
  let e₀ : NiceCoordIdeal (2 * m + 2) 1 ≃ FreeBallotPath' (2 * m + 3) 1 (-1) :=
    (psiEquiv (Nat.zero_le (m + 1))).trans (qOddZeroEquivFreeBallotPrime (m + 1))
  have hiff : ∀ I : NiceCoordIdeal (2 * m + 2) 1,
      @IsInJStar m 0 I ↔ oddBlackCutoff (e₀ I).1.steps (2 * (m : ℤ) + 2) < 0 := fun I ↦ by
    have hsteps : (e₀ I).1.steps = psiSteps (m + 1) 0 I := by
      dsimp only [e₀, Equiv.trans_apply]; rw [psiEquiv_apply]
      rcases hp : psiMap (Nat.zero_le (m + 1)) I with ⟨i, _⟩ | p
      · exact Fin.elim0 i
      · have hs := qOddSteps_psiMap (Nat.zero_le (m + 1)) I; rw [hp, qOddSteps_inr] at hs; exact hs
    rw [isInJStar_iff_cutoff_neg (m := m) (k := 0), hsteps]
  (Equiv.subtypeEquiv e₀ hiff).trans (kZeroStarPathEquiv m)

/-- Composed $k = 0$ odd-span bijection $J(P'(2m + 1, 1)) \simeq \mathcal{FB}_{-1}(m + 1/2, 1)$
valid for all $m \in \mathbb{N}$. -/
noncomputable def niceCoordIdealOddZeroEquivFreeBallot (m : ℕ) :
    NiceCoordIdeal (2 * m + 1) 1 ≃ FreeBallotPath (2 * m + 1) 1 (-1) :=
  (niceCoordIdealOddSuccEquivStar m 0).trans (jStarZeroEquivFreeBallot m)

/-! ### Worked Path Example in $J(P'(20, 3))$ -/

/-- The six coordinate points $\{(1, 0), (6, -2), (15/2, -1), (13/2, -1), (11/2, -1), (9/2, -1)\}$
of the worked order ideal in $J(P'(20, 3))$ ($m = 10, k = 1$). -/
def examplePsiPts10_1 : Finset (ℚ × ℤ) :=
  {(1, 0), (6, -2), (15 / 2, -1), (13 / 2, -1), (11 / 2, -1), (9 / 2, -1)}

private theorem mem_examplePsiPts10_1_iff (p : ℚ × ℤ) :
    p ∈ examplePsiPts10_1 ↔
      p = (1, 0) ∨ p = (6, -2) ∨ p = (15 / 2, -1) ∨ p = (13 / 2, -1) ∨
        p = (11 / 2, -1) ∨ p = (9 / 2, -1) := by
  simp only [examplePsiPts10_1, Finset.mem_insert, Finset.mem_singleton]

private theorem examplePsiPts10_1_subset_coordPosetSet :
    examplePsiPts10_1 ⊆ coordPosetSet 20 3 := by
  have hmem : ∀ twoA b : ℤ,
      ((0 ≤ b ∧ IsVisibleOdd twoA b ∧ 2 + 3 * b ≤ twoA ∧ twoA + 3 * b ≤ 20) ∨
        (b < 0 ∧ IsVisibleOdd twoA b ∧ 2 + 3 * (-b) ≤ twoA ∧ twoA ≤ 22 - 3 * (-b))) →
      (((twoA : ℚ) / 2, b) ∈ coordPosetSet 20 3) := fun twoA b h ↦ by
    rw [show (20 : ℕ) = 2 * 10 by rfl, show (3 : ℕ) = 2 * 1 + 1 by rfl, mem_coordPosetSet_iff]
    rcases h with ⟨hb0, hv, _, _⟩ | ⟨hbneg, hv, _, _⟩
    · exact Or.inl (mem_leftCoordSet_two_mul_odd_iff.mpr ⟨hv, hb0, by omega, by omega⟩)
    · exact Or.inr (mem_rightCoordSet_two_mul_odd_iff.mpr ⟨hv, hbneg, by omega, by omega⟩)
  intro p hp
  rcases (mem_examplePsiPts10_1_iff p).mp hp with rfl | rfl | rfl | rfl | rfl | rfl
  · convert hmem 2 0 (by decide) using 1; ext <;> norm_num
  · convert hmem 12 (-2) (by decide) using 1; ext <;> norm_num
  · exact hmem 15 (-1) (by decide)
  · exact hmem 13 (-1) (by decide)
  · exact hmem 11 (-1) (by decide)
  · exact hmem 9 (-1) (by decide)

/-- The worked nice coordinate order ideal
$I = \{(1, 0), (6, -2), (15/2, -1), (13/2, -1), (11/2, -1), (9/2, -1)\} \in J(P'(20, 3))$. -/
def examplePsiIdeal10_1 : NiceCoordIdeal 20 3 :=
  ⟨⟨{u : CoordPoset 20 3 | u.pt ∈ examplePsiPts10_1}, fun _ _ huv hv ↦ by
      rw [coordPoset_le_iff] at huv
      induction huv using Relation.ReflTransGen.head_induction_on with
      | refl => exact hv
      | @head a b hab _ ih =>
        obtain ⟨habs, hsign⟩ := coordStep_iff_snd.mp hab
        obtain ⟨xa, ba, hpta, hvisa, _, _⟩ := coordPoset_two_mul_odd_repr 10 1 a
        rcases (mem_examplePsiPts10_1_iff b.pt).mp ih with hb | hb | hb | hb | hb | hb
        · rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rw [hb] at habs hsign; dsimp only at habs hsign
          rcases hsign with ⟨_, _⟩ | ⟨_, hba⟩
          · omega
          · rw [hpta] at habs hba; dsimp only at habs hba; obtain rfl : ba = -1 := by omega
            obtain ⟨h1, h2⟩ := abs_le.mp habs
            have : (9 : ℤ) ≤ xa := by exact_mod_cast (show (9 : ℚ) ≤ xa by linarith)
            have : xa ≤ (15 : ℤ) := by exact_mod_cast (show (xa : ℚ) ≤ 15 by linarith)
            have := (isVisibleOdd_def xa (-1)).mp hvisa
            have hcases : xa = 9 ∨ xa = 11 ∨ xa = 13 ∨ xa = 15 := by omega
            change a.pt ∈ examplePsiPts10_1; rw [hpta, mem_examplePsiPts10_1_iff]
            rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
        all_goals
          rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩,
   isNiceCoordIdeal_iff.mpr fun u hu v hv hu0 hv1 habs ↦ by
    have hu_eq : u.pt = (1, 0) := by
      rcases (mem_examplePsiPts10_1_iff u.pt).mp hu with h1 | h1 | h1 | h1 | h1 | h1
      · exact h1
      all_goals rw [h1] at hu0; cases hu0
    have hv_ge : (9 / 2 : ℚ) ≤ v.pt.1 := by
      rcases (mem_examplePsiPts10_1_iff v.pt).mp hv with h2 | h2 | h2 | h2 | h2 | h2
      · rw [h2] at hv1; cases hv1
      · rw [h2] at hv1; cases hv1
      · rw [h2]; norm_num
      · rw [h2]; norm_num
      · rw [h2]; norm_num
      · rw [h2]
    have hlo := (abs_le.mp habs).1
    have hthree : ((3 : ℕ) : ℚ) / 2 = 3 / 2 := by norm_num
    rw [hu_eq, hthree] at hlo; dsimp only at hlo; linarith⟩

private theorem rat_div_two_eq_num {x : ℤ} (q : ℚ) (y : ℤ) (hq : q = (y : ℚ) / 2) :
    ((x : ℚ) / 2 = q) ↔ x = y := by rw [hq]; exact half_rat_eq_iff

private theorem isBlackOdd_examplePsiIdeal10_1_iff (twoA b : ℤ) :
    isBlackOdd 10 1 examplePsiIdeal10_1 twoA b ↔
      0 ≤ twoA ∧ twoA ≤ 21 ∧ (twoA - b) % 2 = 0 ∧
        ((0 ≤ b ∧ twoA = 2 ∧ b = 0) ∨
          (b < 0 ∧ ¬ (b = -2 ∧ twoA = 12) ∧
            ¬ (b = -1 ∧ (twoA = 9 ∨ twoA = 11 ∨ twoA = 13 ∨ twoA = 15)))) := by
  rw [isBlackOdd_def, isVisibleOdd_def]
  have hmem_iff : (((twoA : ℚ) / 2, b) ∈ examplePsiPts10_1) ↔
      (twoA = 2 ∧ b = 0) ∨ (b = -2 ∧ twoA = 12) ∨
        (b = -1 ∧ (twoA = 9 ∨ twoA = 11 ∨ twoA = 13 ∨ twoA = 15)) := by
    rw [mem_examplePsiPts10_1_iff]
    simp only [Prod.mk.injEq, rat_div_two_eq_num 1 2 (by norm_num),
      rat_div_two_eq_num 6 12 (by norm_num), rat_div_two_eq_num (15 / 2) 15 (by norm_num),
      rat_div_two_eq_num (13 / 2) 13 (by norm_num), rat_div_two_eq_num (11 / 2) 11 (by norm_num),
      rat_div_two_eq_num (9 / 2) 9 (by norm_num)]; tauto
  have hcoord_iff : memCoordIdealAt 20 3 examplePsiIdeal10_1.1 ((twoA : ℚ) / 2, b) ↔
      ((twoA : ℚ) / 2, b) ∈ examplePsiPts10_1 :=
    ⟨fun ⟨_, hu⟩ ↦ hu, fun hp ↦ ⟨examplePsiPts10_1_subset_coordPosetSet hp, hp⟩⟩
  rw [hcoord_iff, hmem_iff]
  refine ⟨fun ⟨h0, hm, hv, hnn, hneg⟩ ↦ ⟨h0, hm, hv, ?_⟩,
    fun ⟨h0, hm, hv, hbody⟩ ↦ ⟨h0, hm, hv, fun hb0 ↦ ?_, fun hbneg hmem ↦ ?_⟩⟩
  · rcases le_or_gt 0 b with hb0 | hbneg
    · left; rcases hnn hb0 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · exact Or.inr ⟨hbneg, fun h2 ↦ hneg hbneg (Or.inr (Or.inl h2)),
        fun h1 ↦ hneg hbneg (Or.inr (Or.inr h1))⟩
  · rcases hbody with ⟨_, rfl, rfl⟩ | ⟨_, _⟩; exacts [Or.inl ⟨rfl, rfl⟩, by omega]
  · rcases hbody with ⟨_, _⟩ | ⟨_, hn2, hn1⟩
    · omega
    · rcases hmem with ⟨_, rfl⟩ | h2 | h1; exacts [by omega, hn2 h2, hn1 h1]

private theorem exBlkT {x y : ℤ}
    (h : 0 ≤ x ∧ x ≤ 21 ∧ (x - y) % 2 = 0 ∧ ((0 ≤ y ∧ x = 2 ∧ y = 0) ∨
      (y < 0 ∧ ¬ (y = -2 ∧ x = 12) ∧ ¬ (y = -1 ∧ (x = 9 ∨ x = 11 ∨ x = 13 ∨ x = 15))))) :
    isBlackOdd 10 1 examplePsiIdeal10_1 x y :=
  (isBlackOdd_examplePsiIdeal10_1_iff x y).mpr h

private theorem exBlkF {x y : ℤ}
    (h : ¬ (0 ≤ x ∧ x ≤ 21 ∧ (x - y) % 2 = 0 ∧ ((0 ≤ y ∧ x = 2 ∧ y = 0) ∨
      (y < 0 ∧ ¬ (y = -2 ∧ x = 12) ∧ ¬ (y = -1 ∧ (x = 9 ∨ x = 11 ∨ x = 13 ∨ x = 15)))))) :
    ¬ isBlackOdd 10 1 examplePsiIdeal10_1 x y :=
  fun hb ↦ h ((isBlackOdd_examplePsiIdeal10_1_iff x y).mp hb)

private theorem find?_one_two (p : ℕ → Bool) :
    ((List.range (2 * 1)).map (fun k : ℕ ↦ k + 1)).find? p =
      if p 1 then some 1 else if p 2 then some 2 else none := by
  rw [show (List.range (2 * 1)).map (fun k : ℕ ↦ k + 1) = [1, 2] by rfl]
  simp only [List.find?_cons, List.find?_nil]
  cases p 1 <;> cases p 2 <;> rfl

private theorem psiStepsFrom_one_up (I : NiceCoordIdeal 20 3) {twoA b : ℤ}
    (hm : twoA ≤ 21) (hup : isBlackOdd 10 1 I (twoA + 3) (b + 1)) :
    psiStepsFrom 10 1 I twoA b = .up :: psiStepsFrom 10 1 I (twoA + 3) (b + 1) := by
  classical
  rw [psiStepsFrom_unfold (m := 10) (k := 1) I (by omega)]
  simp only [show twoA + (2 * ((1 : ℕ) : ℤ) + 1) = twoA + 3 by norm_num, hup, ↓reduceIte]

private theorem psiStepsFrom_one_h1 (I : NiceCoordIdeal 20 3) {twoA b : ℤ} (hm : twoA ≤ 21)
    (hup : ¬ isBlackOdd 10 1 I (twoA + 3) (b + 1)) (h1 : isBlackOdd 10 1 I (twoA + 2) b) :
    psiStepsFrom 10 1 I twoA b =
      .horiz 1 (by decide) (by decide) :: psiStepsFrom 10 1 I (twoA + 2) b := by
  classical
  have h2z : twoA + 2 * ((1 : ℕ) : ℤ) = twoA + 2 := by ring
  have hbd : 1 ≤ 1 ∧ 1 < 2 * 1 + 1 := by omega
  rw [psiStepsFrom_unfold (m := 10) (k := 1) I (by omega)]; dsimp only
  rw [show twoA + (2 * ((1 : ℕ) : ℤ) + 1) = twoA + 3 by norm_num, find?_one_two]
  simp only [hup, ↓reduceIte, h2z, decide_eq_true_eq.mpr h1, hbd, and_self, ↓reduceDIte]

private theorem psiStepsFrom_one_h2 (I : NiceCoordIdeal 20 3) {twoA b : ℤ} (hm : twoA ≤ 21)
    (hup : ¬ isBlackOdd 10 1 I (twoA + 3) (b + 1))
    (h1 : ¬ isBlackOdd 10 1 I (twoA + 2) b) (h2 : isBlackOdd 10 1 I (twoA + 4) b) :
    psiStepsFrom 10 1 I twoA b =
      .horiz 2 (by decide) (by decide) :: psiStepsFrom 10 1 I (twoA + 4) b := by
  classical
  have h2z : twoA + 2 * ((1 : ℕ) : ℤ) = twoA + 2 := by ring
  have h4z : twoA + 2 * ((2 : ℕ) : ℤ) = twoA + 4 := by ring
  have hbd : 1 ≤ 2 ∧ 2 < 2 * 1 + 1 := by omega
  rw [psiStepsFrom_unfold (m := 10) (k := 1) I (by omega)]; dsimp only
  rw [show twoA + (2 * ((1 : ℕ) : ℤ) + 1) = twoA + 3 by norm_num, find?_one_two]
  simp only [hup, ↓reduceIte, h2z, decide_eq_false_iff_not.mpr h1, h4z,
    decide_eq_true_eq.mpr h2, Bool.false_eq_true, hbd, and_self, ↓reduceDIte]

private theorem psiStepsFrom_one_down (I : NiceCoordIdeal 20 3) {twoA b : ℤ} (hm : twoA ≤ 21)
    (hup : ¬ isBlackOdd 10 1 I (twoA + 3) (b + 1))
    (h1 : ¬ isBlackOdd 10 1 I (twoA + 2) b) (h2 : ¬ isBlackOdd 10 1 I (twoA + 4) b)
    (hdn : isBlackOdd 10 1 I (twoA + 3) (b - 1)) :
    psiStepsFrom 10 1 I twoA b = .down :: psiStepsFrom 10 1 I (twoA + 3) (b - 1) := by
  classical
  have h2z : twoA + 2 * ((1 : ℕ) : ℤ) = twoA + 2 := by ring
  have h4z : twoA + 2 * ((2 : ℕ) : ℤ) = twoA + 4 := by ring
  rw [psiStepsFrom_unfold (m := 10) (k := 1) I (by omega)]; dsimp only
  rw [show twoA + (2 * ((1 : ℕ) : ℤ) + 1) = twoA + 3 by norm_num, find?_one_two]
  simp only [hup, ↓reduceIte, h2z, decide_eq_false_iff_not.mpr h1, h4z,
    decide_eq_false_iff_not.mpr h2, Bool.false_eq_true, hdn]

private theorem psiStepsFrom_one_end (I : NiceCoordIdeal 20 3) (b : ℤ) :
    psiStepsFrom 10 1 I 21 b = [] := by
  classical
  have hnot (x y : ℤ) (hx : 21 < x) : ¬ isBlackOdd 10 1 I x y := fun h ↦ by have := h.2.1; omega
  have h1 : ¬ isBlackOdd 10 1 I (21 + 2 * 1) b := hnot _ _ (by omega)
  have h2 : ¬ isBlackOdd 10 1 I (21 + 2 * 2) b := hnot _ _ (by omega)
  rw [psiStepsFrom_unfold (m := 10) (k := 1) I (by omega)]; dsimp only; rw [find?_one_two]
  simp only [Nat.cast_one, Nat.cast_ofNat, hnot (21 + (2 * 1 + 1)) (b + 1) (by omega),
    hnot (21 + (2 * 1 + 1)) (b - 1) (by omega), decide_eq_false h1, decide_eq_false h2,
    Bool.false_eq_true, ↓reduceIte]

/-- Applying the greedy walk $\psi$ to `examplePsiIdeal10_1` yields the eight-step ballot path
$H_1 D_{3/2} H_1 D_{3/2} H_2 U_{3/2} H_1 H_1$ in $\mathcal{FB}'_{-1}(21/2, 3)$. -/
theorem psiSteps_examplePsiIdeal10_1 :
    psiSteps 10 1 examplePsiIdeal10_1 =
      [.horiz 1 (by decide) (by decide), .down, .horiz 1 (by decide) (by decide), .down,
       .horiz 2 (by decide) (by decide), .up, .horiz 1 (by decide) (by decide),
       .horiz 1 (by decide) (by decide)] := by
  rw [psiSteps_def,
    psiStepsFrom_one_h1 examplePsiIdeal10_1 (by omega) (exBlkF (by omega)) (exBlkT (by omega)),
    psiStepsFrom_one_down examplePsiIdeal10_1 (by omega) (exBlkF (by omega)) (exBlkF (by omega))
      (exBlkF (by omega)) (exBlkT (by omega)),
    psiStepsFrom_one_h1 examplePsiIdeal10_1 (by omega) (exBlkF (by omega)) (exBlkT (by omega)),
    psiStepsFrom_one_down examplePsiIdeal10_1 (by omega) (exBlkF (by omega)) (exBlkF (by omega))
      (exBlkF (by omega)) (exBlkT (by omega)),
    psiStepsFrom_one_h2 examplePsiIdeal10_1 (by omega) (exBlkF (by omega)) (exBlkF (by omega))
      (exBlkT (by omega)),
    psiStepsFrom_one_up examplePsiIdeal10_1 (by omega) (exBlkT (by omega)),
    psiStepsFrom_one_h1 examplePsiIdeal10_1 (by omega) (exBlkF (by omega)) (exBlkT (by omega)),
    psiStepsFrom_one_h1 examplePsiIdeal10_1 (by omega) (exBlkF (by omega)) (exBlkT (by omega)),
    show (0 + 2 + 3 + 2 + 3 + 4 + 3 + 2 + 2 : ℤ) = 21 by norm_num,
    psiStepsFrom_one_end]

/-- Forward `psiMap` evaluation on `examplePsiIdeal10_1`. -/
theorem qOddSteps_psiMap_examplePsiIdeal10_1 :
    qOddSteps (psiMap (by decide : 1 ≤ 10) examplePsiIdeal10_1) =
      [.horiz 1 (by decide) (by decide), .down, .horiz 1 (by decide) (by decide), .down,
       .horiz 2 (by decide) (by decide), .up, .horiz 1 (by decide) (by decide),
       .horiz 1 (by decide) (by decide)] := by
  rw [qOddSteps_psiMap, psiSteps_examplePsiIdeal10_1]

/-! ### Sharpness Counterexamples at Positive $m = 1$ -/

private theorem twiceLen_odd_impossible_of_lt_K {K twoS : ℕ} (hodd : twoS % 2 = 1)
    (hlt : twoS < K) : IsEmpty (FreeBallotPath' twoS K (-1)) :=
  ⟨fun p ↦ by
    have htw := p.1.twiceLen_eq
    have hev : ∀ l : List (BallotStep K), twiceLen l < K → twiceLen l % 2 = 0 := fun l ↦ by
      induction l with
      | nil => simp
      | cons s rest ih =>
        rw [twiceLen_cons]; intro hlt'
        cases s with
        | up | down => simp at hlt'
        | horiz _ _ _ =>
          simp only [BallotStep.twiceDx_horiz] at hlt' ⊢; have := ih (by omega); omega
    have := hev p.1.steps (by omega); omega⟩

private theorem unique_freeBallotPath'_two_of_gt {K : ℕ} [NeZero K] (hK : 2 < K) :
    Fintype.card (FreeBallotPath' 2 K 0) = 1 := by
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨⟨[.horiz 1 (by omega) (by omega)], by simp, by simp⟩,
      ⟨.horiz 1 (by omega) (by omega), rfl, by simp⟩⟩,
     fun ⟨⟨steps, htw, _⟩, _⟩ ↦ Subtype.ext <| FreeBallotPath.ext <| ?_⟩
  rcases steps with _ | ⟨s, rest⟩
  · simp at htw
  · cases s with
    | up | down => rw [twiceLen_cons] at htw; simp at htw; omega
    | horiz ℓ _ _ =>
      rw [twiceLen_cons, BallotStep.twiceDx_horiz] at htw
      rcases rest with _ | ⟨s', _⟩
      · simp only [twiceLen_nil, add_zero] at htw; obtain rfl : ℓ = 1 := by omega
        rfl
      · rw [twiceLen_cons] at htw; have := BallotStep.twiceDx_pos (by omega) s'; omega

private theorem card_niceCoreIdeal_eq_two_of_singleton {s k : ℕ} (hs : 2 ≤ s)
    (hset : corePosetSet s k = {1}) : Fintype.card (NiceCoreIdeal s k) = 2 := by
  classical
  let u₀ : CorePoset s k := ⟨1, by rw [hset]; exact Finset.mem_singleton_self 1⟩
  have hsub : ∀ u : CorePoset s k, u = u₀ := fun u ↦
    CorePoset.ext (Finset.mem_singleton.mp (hset ▸ u.mem))
  let e : NiceCoreIdeal s k ≃ Bool :=
    { toFun := fun I ↦ decide (u₀ ∈ I.1)
      invFun := fun b ↦ if b then
        ⟨⊤, isNiceCoreIdeal_iff.mpr fun h₁ _ h₂ _ ⟨_, _, heq⟩ ↦ by
          have h1 : h₁.val = 1 := congrArg CorePoset.val (hsub h₁)
          have h2 : h₂.val = 1 := congrArg CorePoset.val (hsub h₂)
          omega⟩
        else ⟨⊥, by simp⟩
      left_inv := fun I ↦ by
        by_cases hu : u₀ ∈ I.1
        · simp only [hu, decide_true, ↓reduceIte]
          apply Subtype.ext; apply SetLike.ext; intro u; simp [hsub u, hu]
        · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply Subtype.ext; apply SetLike.ext; intro u; simp [hsub u, hu]
      right_inv := fun b ↦ by cases b <;> simp }
  exact (Fintype.card_congr e).trans Fintype.card_bool

/-- Sharpness counterexample for $\psi$ at $m = 1, k = 2$ ($k > m$, with strictly positive
$m = 1$): $|J(P'(2, 5))| = 2$, $|\mathcal{Q}'(1, 2)| = 1$, and no bijection exists between
$J(P'(2, 5))$ and $\mathcal{Q}'(1, 2)$. -/
theorem psi_k_gt_m_counterexample :
    Fintype.card (NiceCoordIdeal 2 5) = 2 ∧
      Fintype.card (QOddSet 1 2) = 1 ∧
      ¬ Nonempty (NiceCoordIdeal 2 5 ≃ QOddSet 1 2) := by
  have hset : corePosetSet 2 5 = {1} := by
    ext x
    simp only [mem_corePosetSet_iff, mem_leftCoreSet_iff_le, mem_rightCoreSet_iff_le,
      Finset.mem_singleton]
    constructor
    · rintro (⟨j, hj, i, hi1, hi2, rfl⟩ | ⟨j, hj, i, hi1, hi2, rfl⟩) <;>
        (rcases show j = 0 ∨ j = 1 by omega with rfl | rfl) <;> omega
    · rintro rfl; exact Or.inl ⟨0, by omega, 1, by omega, by omega, rfl⟩
  have hI : Fintype.card (NiceCoordIdeal 2 5) = 2 := by
    rw [← Fintype.card_congr (niceCoreIdealEquivNiceCoordIdeal 2 5 (by omega) (by omega))]
    exact card_niceCoreIdeal_eq_two_of_singleton (by omega) hset
  have hQ : Fintype.card (QOddSet 1 2) = 1 := by
    have h0 : IsEmpty (FreeBallotPath' 0 5 0) := isEmpty_freeBallotPath'_zero (by omega) 0
    have h3 : IsEmpty (FreeBallotPath' 3 5 (-1)) :=
      twiceLen_odd_impossible_of_lt_K (by omega) (by omega)
    obtain ⟨only, hu⟩ := Fintype.card_eq_one_iff.mp (unique_freeBallotPath'_two_of_gt (K := 5)
      (by omega))
    refine Fintype.card_eq_one_iff.mpr ⟨Sum.inl ⟨⟨0, by omega⟩, only⟩, ?_⟩
    rintro (⟨⟨_ | _ | _, hi⟩, p⟩ | p)
    · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (hu p)))
    · exact h0.elim p
    · omega
    · exact h3.elim p
  refine ⟨hI, hQ, fun ⟨e⟩ ↦ ?_⟩; have := Fintype.card_congr e; omega

private theorem twiceLen_one_eq_length (l : List (BallotStep 1)) : twiceLen l = l.length := by
  induction l with
  | nil => rfl
  | cons s rest ih => rw [twiceLen_cons, List.length_cons, ballotStep_one_twiceDx, ih, add_comm]

private theorem card_qOddStarSet_two_zero : Fintype.card (QOddStarSet 2 0) = 6 := by
  have heqv : QOddStarSet 2 0 ≃ FreeBallotPath' 5 1 (-1) :=
    ⟨fun | Sum.inl ⟨⟨i, _⟩, _⟩ => Fin.elim0 i | Sum.inr p => p, Sum.inr,
      by rintro (⟨⟨i, _⟩, _⟩ | _); exacts [Fin.elim0 i, rfl], fun _ ↦ rfl⟩
  rw [Fintype.card_congr heqv]
  let mkP (l : List (BallotStep 1)) (h1 : twiceLen l = 5 := by rfl)
      (h2 : pathHeight l = -1 := by rfl)
      (h3 : ∃ s ∈ l.head?, s ≠ .up := by exact ⟨.down, rfl, by nofun⟩) :
      FreeBallotPath' 5 1 (-1) := ⟨⟨l, h1, h2⟩, h3⟩
  let toFin : FreeBallotPath' 5 1 (-1) → Fin 6 := fun p ↦
    match p.1.steps with
    | [.down, .up, .up, .down, .down] => 0
    | [.down, .up, .down, .up, .down] => 1
    | [.down, .up, .down, .down, .up] => 2
    | [.down, .down, .up, .up, .down] => 3
    | [.down, .down, .up, .down, .up] => 4
    | _ => 5
  let fromFin : Fin 6 → FreeBallotPath' 5 1 (-1)
    | 0 => mkP [.down, .up, .up, .down, .down]
    | 1 => mkP [.down, .up, .down, .up, .down]
    | 2 => mkP [.down, .up, .down, .down, .up]
    | 3 => mkP [.down, .down, .up, .up, .down]
    | 4 => mkP [.down, .down, .up, .down, .up]
    | 5 => mkP [.down, .down, .down, .up, .up]
  refine (Fintype.card_congr ⟨toFin, fromFin, fun p ↦ ?_, fun i ↦ ?_⟩).trans (Fintype.card_fin 6)
  · obtain ⟨mid, last, hsteps, hlen, hht⟩ := decompose_k_zero_prime (m := 1) p
    rw [twiceLen_one_eq_length] at hlen
    rcases mid with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | _⟩⟩⟩ <;> simp at hlen
    rcases ballotStep_one_cases s₁ with rfl | rfl <;>
      rcases ballotStep_one_cases s₂ with rfl | rfl <;>
      rcases ballotStep_one_cases s₃ with rfl | rfl <;>
      rcases ballotStep_one_cases last with rfl | rfl <;>
      simp only [pathHeight_cons, pathHeight_nil, BallotStep.dy_up, BallotStep.dy_down] at hht <;>
      try omega
    all_goals exact Subtype.ext (FreeBallotPath.ext (by simp [toFin, fromFin, mkP, hsteps]))
  · fin_cases i <;> rfl

private theorem isNonnegPath_of_nonnegPrefixes {k : ℕ} {l : List (BallotStep k)}
    (h : nonnegPrefixesFrom 0 l = true) : IsNonnegPath l :=
  (isNonnegPath_iff_forall_take l).mpr fun i hi ↦ by
    simpa using (nonnegPrefixesFrom_eq_true_iff 0 l).mp h i hi

private theorem card_symmDyckPath_three_one : Fintype.card (SymmDyckPath 3 1) = 3 := by
  let mkSD (l : List (BallotStep 1)) (h1 : twiceLen l = 6 := by rfl)
      (h2 : pathHeight l = 0 := by rfl)
      (h3 : IsNonnegPath l := by exact isNonnegPath_of_nonnegPrefixes rfl)
      (h4 : pathRevComplement l = l := by rfl) : SymmDyckPath 3 1 := ⟨⟨⟨l, h1, h2⟩, h3⟩, h4⟩
  let toFin : SymmDyckPath 3 1 → Fin 3 := fun p ↦
    match p.1.toFreeBallotPath.steps with
    | [.up, .up, .up, .down, .down, .down] => 0
    | [.up, .up, .down, .up, .down, .down] => 1
    | _ => 2
  let fromFin : Fin 3 → SymmDyckPath 3 1
    | 0 => mkSD [.up, .up, .up, .down, .down, .down]
    | 1 => mkSD [.up, .up, .down, .up, .down, .down]
    | 2 => mkSD [.up, .down, .up, .down, .up, .down]
  refine (Fintype.card_congr ⟨toFin, fromFin, fun p ↦ ?_, fun i ↦ ?_⟩).trans (Fintype.card_fin 3)
  · have htw := p.1.toFreeBallotPath.twiceLen_eq; have hnn := p.1.nonneg; have hrc := p.2
    change twiceLen p.1.toFreeBallotPath.steps = 6 at htw; rw [twiceLen_one_eq_length] at htw
    rcases hs : p.1.toFreeBallotPath.steps with
      _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | ⟨s₄, _ | ⟨s₅, _ | ⟨s₆, _ | _⟩⟩⟩⟩⟩⟩ <;>
      (rw [hs] at htw; simp at htw)
    rw [hs, pathRevComplement_def] at hrc
    simp only [List.map, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.cons.injEq, and_true] at hrc
    obtain ⟨h₆, h₅, h₄, _, _, _⟩ := hrc
    obtain ⟨rfl, rfl, rfl⟩ : s₆ = s₁.complement ∧ s₅ = s₂.complement ∧ s₄ = s₃.complement :=
      ⟨by rw [← h₆, BallotStep.complement_complement],
       by rw [← h₅, BallotStep.complement_complement],
       by rw [← h₄, BallotStep.complement_complement]⟩
    rcases ballotStep_one_cases s₁ with rfl | rfl
    · rcases ballotStep_one_cases s₂ with rfl | rfl <;>
        rcases ballotStep_one_cases s₃ with rfl | rfl
      · exact Subtype.ext (BallotPath.ext_steps (by simp [toFin, fromFin, mkSD, hs]))
      · exact Subtype.ext (BallotPath.ext_steps (by simp [toFin, fromFin, mkSD, hs]))
      · exact Subtype.ext (BallotPath.ext_steps (by simp [toFin, fromFin, mkSD, hs]))
      · have h3 := hnn.take_height_nonneg 3; rw [hs] at h3; simp at h3
    · have h1 := hnn.take_height_nonneg 1; rw [hs] at h1; simp at h1
  · fin_cases i <;> rfl

/-- Sharpness counterexample for $\psi'$ and $\eta$ at $m = 1, k = 0$ ($k = 0$, with strictly
positive $m = 1$): $|J^*(P'(4, 1))| = 3$, $|\mathcal{Q}^*(2, 0)| = 6$, and neither
$J^*(P'(4, 1)) \simeq \mathcal{Q}^*(2, 0)$ nor $\mathcal{Q}^*(2, 0) \simeq \mathcal{SD}(3, 1)$
holds. -/
theorem psiStar_k_zero_counterexample :
    Fintype.card (JStarCoordIdeal 1 0) = 3 ∧
      Fintype.card (QOddStarSet 2 0) = 6 ∧
      ¬ Nonempty (JStarCoordIdeal 1 0 ≃ QOddStarSet 2 0) ∧
      ¬ Nonempty (QOddStarSet 2 0 ≃ SymmDyckPath 3 1) := by
  have hJ : Fintype.card (JStarCoordIdeal 1 0) = 3 := by
    rw [← Fintype.card_congr (niceCoordIdealOddSuccEquivStar 1 0),
      ← Fintype.card_congr (niceCoreIdealEquivNiceCoordIdeal 3 1 (by omega) (by omega)),
      card_niceCoreIdeal_three_one]
  refine ⟨hJ, card_qOddStarSet_two_zero, fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have h := Fintype.card_congr e; rw [hJ, card_qOddStarSet_two_zero] at h; omega
  · have h := Fintype.card_congr e
    rw [card_qOddStarSet_two_zero, card_symmDyckPath_three_one] at h; omega

/-- Sharpness counterexample for $\psi'$ and $\eta$ at $m = 1, k = 3$ ($k > m + 1$, with strictly
positive $m = 1$): $|J^*(P'(4, 7))| = 2$, $|\mathcal{Q}^*(2, 3)| = 1$, and neither
$J^*(P'(4, 7)) \simeq \mathcal{Q}^*(2, 3)$ nor $\mathcal{Q}^*(2, 3) \simeq \mathcal{SD}(3, 7)$
holds. -/
theorem psiStar_k_gt_m_add_one_counterexample :
    Fintype.card (JStarCoordIdeal 1 3) = 2 ∧
      Fintype.card (QOddStarSet 2 3) = 1 ∧
      ¬ Nonempty (JStarCoordIdeal 1 3 ≃ QOddStarSet 2 3) ∧
      ¬ Nonempty (QOddStarSet 2 3 ≃ SymmDyckPath 3 7) := by
  have hset : corePosetSet 3 7 = {1} := by
    ext x
    simp only [mem_corePosetSet_iff, mem_leftCoreSet_iff_le, mem_rightCoreSet_iff_le,
      Finset.mem_singleton]
    constructor
    · rintro (⟨j, hj, i, hi1, hi2, rfl⟩ | ⟨j, hj, i, hi1, hi2, rfl⟩) <;>
        (rcases show j = 0 ∨ j = 1 by omega with rfl | rfl) <;> omega
    · rintro rfl; exact Or.inl ⟨0, by omega, 1, by omega, by omega, rfl⟩
  have hJ : Fintype.card (JStarCoordIdeal 1 3) = 2 := by
    rw [← Fintype.card_congr (niceCoordIdealOddSuccEquivStar 1 3),
      ← Fintype.card_congr (niceCoreIdealEquivNiceCoordIdeal 3 7 (by omega) (by omega))]
    exact card_niceCoreIdeal_eq_two_of_singleton (by omega) hset
  have hQ : Fintype.card (QOddStarSet 2 3) = 1 := by
    have h0 : IsEmpty (FreeBallotPath' 0 7 0) := isEmpty_freeBallotPath'_zero (by omega) 0
    have h5 : IsEmpty (FreeBallotPath' 5 7 (-1)) :=
      twiceLen_odd_impossible_of_lt_K (by omega) (by omega)
    obtain ⟨only, hu⟩ := Fintype.card_eq_one_iff.mp (unique_freeBallotPath'_two_of_gt (K := 7)
      (by omega))
    refine Fintype.card_eq_one_iff.mpr ⟨Sum.inl ⟨⟨⟨1, by omega⟩, le_rfl⟩, only⟩, ?_⟩
    rintro (⟨⟨⟨_ | _ | _ | _, hi⟩, hi1⟩, p⟩ | p)
    · dsimp only at hi1; omega
    · exact congrArg Sum.inl (Sigma.ext (Subtype.ext rfl) (heq_of_eq (hu p)))
    · exact h0.elim p
    · omega
    · exact h5.elim p
  have hSD : 1 < Fintype.card (SymmDyckPath 3 7) := by
    let p₁ : SymmDyckPath 3 7 :=
      ⟨⟨⟨[.horiz 3 (by omega) (by omega)], rfl, rfl⟩, isNonnegPath_of_nonnegPrefixes rfl⟩, rfl⟩
    let p₂ : SymmDyckPath 3 7 :=
      ⟨⟨⟨[.horiz 1 (by omega) (by omega), .horiz 1 (by omega) (by omega),
          .horiz 1 (by omega) (by omega)], rfl, rfl⟩,
        isNonnegPath_of_nonnegPrefixes rfl⟩, rfl⟩
    exact Fintype.one_lt_card_iff.mpr ⟨p₁, p₂, fun h ↦ by
      have := congrArg (fun x : SymmDyckPath 3 7 ↦ x.1.toFreeBallotPath.steps.length) h
      simp [p₁, p₂] at this⟩
  refine ⟨hJ, hQ, fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩ <;> (have := Fintype.card_congr e; omega)

end Papers.arxiv_1905_00570

end
