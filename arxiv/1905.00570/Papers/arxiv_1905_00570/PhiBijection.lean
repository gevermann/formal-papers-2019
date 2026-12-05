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

public import Papers.arxiv_1905_00570.PhiCutoff
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-Width Bijection $\varphi$, Small-Span Powerset Equivalence, and Sharpness Counterexample

This module formalizes greedy step recovery from vertical black-point cutoffs for the even-width
walk $\varphi$, constructs the inverse map $\varphi^{-1}$ and the bijection
$\varphi : J(P'(2m, 2k)) \simeq \mathcal{Q}(m, k)$ for $1 \le k \le m + 1$, proves the general
small-span powerset equivalence $J(P'(s, K)) \simeq \mathcal{P}(\{1, \ldots, \lfloor s/2 \rfloor\})$
for $s < K$, verifies the worked example in $J(P'(20, 4))$, and establishes the sharpness
counterexample at $(m, k) = (1, 3)$ in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_00570.phiSteps_eq_of_cutoff`: greedy step recovery from `evenBlackCutoff`.
- `Papers.arxiv_1905_00570.memPhiInvSet`, `Papers.arxiv_1905_00570.phiInv`,
  `Papers.arxiv_1905_00570.isBlackEven_phiInv_iff`, `Papers.arxiv_1905_00570.phiInv_phiMap`,
  `Papers.arxiv_1905_00570.phiMap_phiInv`, `Papers.arxiv_1905_00570.phiEquiv`: inverse map and
  bijection $J(P'(2m, 2k)) \simeq \mathcal{Q}(m, k)$ for $1 \le k \le m + 1$.
- `Papers.arxiv_1905_00570.niceCoordIdealSmallEquivPowerset`: general small-span bijection
  `NiceCoordIdeal s K ≃ Finset (Fin (s / 2))` for all $s < K$.
- `Papers.arxiv_1905_00570.examplePhiIdeal10_2`, `Papers.arxiv_1905_00570.examplePhi_phiMap_eq`:
  worked example in $J(P'(20, 4))$ ($m = 10, k = 2$).
- `Papers.arxiv_1905_00570.phi_k_gt_m_add_one_counterexample`: sharpness counterexample at
  $(m, k) = (1, 3)$ ($1 \le m$, $1 \le k$, $m + 2 \le k$).

## Source correspondence

Source: `main.tex` (`arXiv:1905.00570v1`, Section 2.1, line 725
Figure 7  and lines 1047–1059 Theorem 2.9 ). Theorem 2.9 requires the
range $1 \le k \le m + 1$; at $(m, k) = (1, 3)$ (`m + 2 ≤ k`), $|J(P'(2, 6))| = 2 \ne 1 =
|\mathcal{Q}(1, 3)|$ (`phi_k_gt_m_add_one_counterexample`; see `Papers/arxiv_1905_00570/README.md`,
Formalization Notes).
-/

public section

namespace Papers.arxiv_1905_00570

/-! ### Greedy Step Recovery from Vertical Cutoffs -/

private theorem evenBlackCutoffFrom_le_of_lt_add {k : ℕ} (rest : List (BallotStep (2 * k))) :
    ∀ {x₁ y a : ℤ}, -1 ≤ y + pathHeight rest → x₁ < a → a < x₁ + (k : ℤ) →
      evenBlackCutoffFrom x₁ y rest a ≤ y := by
  induction rest with
  | nil => intro x₁ y a hht _ _; simp only [pathHeight_nil, add_zero] at hht; simp; omega
  | cons s' rest' ih =>
    intro x₁ y a hht hlo hhi; simp only [pathHeight_cons] at hht
    rw [evenBlackCutoffFrom_cons]; dsimp only
    cases s' with
    | up =>
      rw [show ((BallotStep.up : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k by simp,
        ite_eq_left_iff.mpr (fun h ↦ absurd hhi h)]
    | down =>
      rw [show ((BallotStep.down : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k by simp,
        ite_eq_left_iff.mpr (fun h ↦ absurd hhi h)]; dsimp only; omega
    | horiz ℓ' hp' hl' =>
      rw [BallotStep.dy_horiz, zero_add] at hht
      rw [show ((BallotStep.horiz ℓ' hp' hl' : BallotStep (2 * k)).twiceDx / 2 : ℕ) = ℓ' by simp,
        BallotStep.dy_horiz, add_zero]; dsimp only
      by_cases hlt : a < x₁ + (ℓ' : ℤ); · simp [hlt]
      by_cases heq : a = x₁ + (ℓ' : ℤ); · simp [heq]
      simp only [hlt, heq, ↓reduceIte]; exact ih hht (by omega) (by omega)

private def phiRemEnd (m k : ℕ) (x y : ℤ) (rem : List (BallotStep (2 * k))) : Prop :=
  (x + (twiceLen rem / 2 : ℕ) = (m : ℤ) + 1 ∧ y + pathHeight rem = -1) ∨
    (y + pathHeight rem = 0 ∧ x + (twiceLen rem / 2 : ℕ) ≤ (m : ℤ) ∧
      (m : ℤ) + 2 ≤ x + (twiceLen rem / 2 : ℕ) + (k : ℤ))

private theorem phiStepsAuxGen_eq_of_cutoffFrom {m k : ℕ} (hk : 1 ≤ k)
    (black : ℤ → ℤ → Bool) (hbound : ∀ x' y', black x' y' = true → 0 ≤ x' ∧ x' ≤ m + 1)
    (rem : List (BallotStep (2 * k))) :
    ∀ (x y : ℤ) (fuel : ℕ), 0 ≤ x → (m + 1 - x).toNat < fuel → phiRemEnd m k x y rem →
      (∀ a b : ℤ, x < a → a ≤ m + 1 →
        (black a b = true ↔ b ≤ evenBlackCutoffFrom x y rem a)) →
      phiStepsAuxGen k black x y fuel = rem := by
  induction rem with
  | nil =>
    intro x y fuel _ hfuel hend hcut
    rcases fuel with _ | fuel'; · omega
    simp only [phiRemEnd, twiceLen_nil, Nat.zero_div, CharP.cast_eq_zero, add_zero,
      pathHeight_nil] at hend
    rw [phiStepsAuxGen_succ]
    have hnone :
        (List.range' 1 (2 * k - 1)).find? (fun (ℓ : ℕ) ↦ black (x + (ℓ : ℤ)) y) = none := by
      rw [find?_range'_one_eq_none_iff]; intro ℓ hℓ1 _
      cases hb : black (x + (ℓ : ℤ)) y with
      | false => rfl
      | true =>
        have hxm := (hbound _ _ hb).2
        rcases hend with ⟨_, _⟩ | ⟨hy0, _, _⟩; · omega
        subst hy0; have h1 := (hcut (x + (ℓ : ℤ)) 0 (by omega) hxm).mp hb; simp at h1
    have hdown : black (x + (k : ℤ)) (y - 1) = false := by
      cases hb : black (x + (k : ℤ)) (y - 1) with
      | false => rfl
      | true => have := (hbound _ _ hb).2; rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    simp [hnone, hdown]
  | cons s rest ih =>
    intro x y fuel hx0 hfuel hend hcut
    rcases fuel with _ | fuel'; · omega
    simp only [phiRemEnd, twiceLen_cons_div_two, Nat.cast_add, pathHeight_cons] at hend
    have hdx_pos : 0 < s.twiceDx / 2 := step_half_dx_pos hk s
    have hstep_le : x + (s.twiceDx / 2 : ℕ) ≤ (m : ℤ) + 1 := by
      rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hht_ge : -1 ≤ y + s.dy + pathHeight rest := by
      rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hend' : phiRemEnd m k (x + (s.twiceDx / 2 : ℕ)) (y + s.dy) rest := by
      rcases hend with ⟨_, _⟩ | ⟨_, _, _⟩
      exacts [Or.inl ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega, by omega⟩]
    have hcut' (a b : ℤ) (ha1 : x + (s.twiceDx / 2 : ℕ) < a) (ha2 : a ≤ m + 1) :
        black a b = true ↔
          b ≤ evenBlackCutoffFrom (x + (s.twiceDx / 2 : ℕ)) (y + s.dy) rest a := by
      rw [hcut a b (by omega) ha2, evenBlackCutoffFrom_cons]; dsimp only
      simp only [show ¬ a < x + (s.twiceDx / 2 : ℕ) by omega,
        show a ≠ x + (s.twiceDx / 2 : ℕ) by omega, ↓reduceIte]
    rw [phiStepsAuxGen_succ]
    cases s with
    | up =>
      have hk_div : ((BallotStep.up : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k := by simp
      rw [hk_div] at hstep_le hend' hcut'
      have hcut_k : evenBlackCutoffFrom x y (.up :: rest) (x + (k : ℤ)) = y + 1 := by
        rw [evenBlackCutoffFrom_cons]; dsimp only; rw [hk_div]; simp
      have hup_blk : black (x + (k : ℤ)) (y + 1) = true :=
        (hcut (x + (k : ℤ)) (y + 1) (by omega) hstep_le).mpr (by rw [hcut_k])
      have hy_blk : black (x + (k : ℤ)) y = true :=
        (hcut (x + (k : ℤ)) y (by omega) hstep_le).mpr (by rw [hcut_k]; omega)
      cases hfind : (List.range' 1 (2 * k - 1)).find? (fun (ℓ : ℕ) ↦ black (x + (ℓ : ℤ)) y) with
      | none =>
        have hf := (find?_range'_one_eq_none_iff _ _).mp hfind k hk (by omega)
        rw [hf] at hy_blk; cases hy_blk
      | some ℓ₀ =>
        dsimp only; simp only [hup_blk, ↓reduceIte]
        exact congrArg (BallotStep.up :: ·)
          (ih (x + (k : ℤ)) (y + 1) fuel' (by omega) (by omega)
            (by simpa only [BallotStep.dy_up] using hend')
            (by simpa only [BallotStep.dy_up] using hcut'))
    | horiz ℓ hp hl =>
      have hℓ_div : ((BallotStep.horiz ℓ hp hl : BallotStep (2 * k)).twiceDx / 2 : ℕ) = ℓ := by simp
      rw [hℓ_div] at hstep_le hend' hcut'
      have hnot_up : black (x + (k : ℤ)) (y + 1) = false := by
        cases hb : black (x + (k : ℤ)) (y + 1) with
        | false => rfl
        | true =>
          have hle_cut := (hcut (x + (k : ℤ)) (y + 1) (by omega) (hbound _ _ hb).2).mp hb
          rw [evenBlackCutoffFrom_cons] at hle_cut; dsimp only at hle_cut
          simp only [hℓ_div, BallotStep.dy_horiz, add_zero] at hle_cut hht_ge
          rcases lt_trichotomy (x + (k : ℤ)) (x + (ℓ : ℤ)) with hlt | heq | hgt
          · simp only [hlt, ↓reduceIte] at hle_cut; omega
          · simp only [heq, lt_irrefl, ↓reduceIte] at hle_cut; omega
          · simp only [show ¬ x + (k : ℤ) < x + (ℓ : ℤ) by omega,
              show x + (k : ℤ) ≠ x + (ℓ : ℤ) by omega, ↓reduceIte] at hle_cut
            have := evenBlackCutoffFrom_le_of_lt_add rest hht_ge hgt (by omega)
            omega
      have hfind :
          (List.range' 1 (2 * k - 1)).find? (fun (j : ℕ) ↦ black (x + (j : ℤ)) y) = some ℓ := by
        rw [find?_range'_one_eq_some_iff]
        refine ⟨hp, by omega, ?_, fun j hj1 hjlt ↦ ?_⟩
        · rw [hcut (x + (ℓ : ℤ)) y (by omega) hstep_le, evenBlackCutoffFrom_cons]; dsimp only
          rw [hℓ_div, BallotStep.dy_horiz]; simp
        · cases hb : black (x + (j : ℤ)) y with
          | false => rfl
          | true =>
            have hle_cut := (hcut (x + (j : ℤ)) y (by omega) (hbound _ _ hb).2).mp hb
            rw [evenBlackCutoffFrom_cons] at hle_cut; dsimp only at hle_cut
            rw [hℓ_div, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)] at hle_cut; omega
      rw [hfind]; dsimp only; have hbound_ℓ : 1 ≤ ℓ ∧ ℓ < 2 * k := ⟨hp, hl⟩
      simp only [hnot_up, Bool.false_eq_true, ↓reduceIte, hbound_ℓ, and_self, ↓reduceDIte]
      exact congrArg (BallotStep.horiz ℓ hp hl :: ·)
        (ih (x + (ℓ : ℤ)) y fuel' (by omega) (by omega)
          (by simpa only [BallotStep.dy_horiz, add_zero] using hend')
          (by simpa only [BallotStep.dy_horiz, add_zero] using hcut'))
    | down =>
      have hk_div : ((BallotStep.down : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k := by simp
      rw [hk_div] at hstep_le hend' hcut'
      have hnone :
          (List.range' 1 (2 * k - 1)).find? (fun (j : ℕ) ↦ black (x + (j : ℤ)) y) = none := by
        rw [find?_range'_one_eq_none_iff]; intro j hj1 hjhi
        cases hb : black (x + (j : ℤ)) y with
        | false => rfl
        | true =>
          have hle_cut := (hcut (x + (j : ℤ)) y (by omega) (hbound _ _ hb).2).mp hb
          rw [evenBlackCutoffFrom_cons] at hle_cut; dsimp only at hle_cut
          simp only [hk_div, BallotStep.dy_down] at hle_cut hht_ge
          rcases lt_trichotomy j k with hlt | rfl | hgt
          · simp only [show x + (j : ℤ) < x + (k : ℤ) by omega, ↓reduceIte] at hle_cut; omega
          · simp only [lt_irrefl, ↓reduceIte] at hle_cut; omega
          · simp only [show ¬ x + (j : ℤ) < x + (k : ℤ) by omega,
              show x + (j : ℤ) ≠ x + (k : ℤ) by omega, ↓reduceIte] at hle_cut
            have := evenBlackCutoffFrom_le_of_lt_add rest
              (x₁ := x + (k : ℤ)) (y := y + -1) (a := x + (j : ℤ)) hht_ge (by omega) (by omega)
            omega
      have hdown : black (x + (k : ℤ)) (y - 1) = true := by
        rw [hcut (x + (k : ℤ)) (y - 1) (by omega) hstep_le, evenBlackCutoffFrom_cons]; dsimp only
        rw [hk_div, BallotStep.dy_down]; simp
      rw [hnone]; dsimp only; simp only [hdown, ↓reduceIte]
      have hy_sub : y - 1 = y + -1 := by omega
      rw [hy_sub]
      exact congrArg (BallotStep.down :: ·)
        (ih (x + (k : ℤ)) (y + -1) fuel' (by omega) (by omega)
          (by simpa only [BallotStep.dy_down] using hend')
          (by simpa only [BallotStep.dy_down] using hcut'))

/-- Greedy step recovery: if every integer grid point in `[0, m + 1]` is colored black in `I` iff
its height is at most `evenBlackCutoff (qEvenSteps P) a` for `P : QEvenSet m k` (`1 ≤ k`), then
`phiSteps m k I` recovers `qEvenSteps P` identically. -/
theorem phiSteps_eq_of_cutoff {m k : ℕ} (hk : 1 ≤ k) (I : NiceCoordIdeal (2 * m) (2 * k))
    (P : QEvenSet m k)
    (hcut : ∀ a b : ℤ, 0 ≤ a → a ≤ m + 1 →
      (isBlackEven I a b ↔ b ≤ evenBlackCutoff (qEvenSteps P) a)) :
    phiSteps m k I = qEvenSteps P := by
  have hphi_eq : phiSteps m k I =
      phiStepsAuxGen k (fun x y ↦ decide (isBlackEven I x y)) 0 0 ((m + 1 - 0 : ℤ).toNat + 1) :=
    phiStepsAux_eq_unfolded hk I 0 0 (by omega)
  rw [hphi_eq]
  refine phiStepsAuxGen_eq_of_cutoffFrom hk (fun x y ↦ decide (isBlackEven I x y))
    (fun x' y' hb ↦ by rw [decide_eq_true_eq] at hb; exact ⟨hb.1, hb.2.1⟩)
    (qEvenSteps P) 0 0 ((m + 1 - 0 : ℤ).toNat + 1) le_rfl (by omega) ?_ (fun a b ha1 ha2 ↦ ?_)
  · rcases P with ⟨i, p⟩ | p
    · right; simp only [qEvenSteps_inl, p.1.height_eq, zero_add]
      have hpos := FreeBallotPath'.twoS_pos (by omega) p; have hi := i.2
      have hdiv : twiceLen p.1.steps / 2 = m - i.1 := by rw [p.1.twiceLen_eq]; omega
      rw [hdiv]; exact ⟨trivial, by omega, by omega⟩
    · left; simp only [qEvenSteps_inr, p.1.height_eq, zero_add]
      have hdiv : twiceLen p.1.steps / 2 = m + 1 := by rw [p.1.twiceLen_eq]; omega
      rw [hdiv]; exact ⟨by push_cast; ring, trivial⟩
  · rw [decide_eq_true_eq, hcut a b (by omega) ha2, evenBlackCutoff_def]
    simp only [show ¬ a ≤ 0 by omega, ↓reduceIte]

/-! ### Inverse Map `phiInv` and Bijection `phiEquiv` -/

private theorem coordPoset_eq_mk {s K : ℕ} (u : CoordPoset s K) {p : ℚ × ℤ}
    (hpt : u.pt = p) : u = ⟨p, hpt ▸ u.mem⟩ := CoordPoset.ext hpt

private theorem coordFstInt_mk {m k : ℕ} {a b : ℤ}
    (hmem : ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k)) :
    coordFstInt (⟨((a : ℚ), b), hmem⟩ : CoordPoset (2 * m) (2 * k)) = a :=
  Int.cast_injective (coordFstInt_spec ⟨((a : ℚ), b), hmem⟩).1.symm

private theorem qEvenSteps_starts_nonUp {m k : ℕ} (P : QEvenSet m k) :
    ∃ s ∈ (qEvenSteps P).head?, s ≠ BallotStep.up := by rcases P with ⟨_, p⟩ | p <;> exact p.2

private theorem evenBlackCutoff_qEvenSteps_first_step {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k)
    {x : ℤ} (h0 : 0 ≤ x) (hx : x ≤ (k : ℤ)) : -1 ≤ evenBlackCutoff (qEvenSteps P) x := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · rw [evenBlackCutoff_nonpos _ le_rfl]
  · obtain ⟨s₀, hs₀, hne⟩ := qEvenSteps_starts_nonUp P
    cases hsteps : qEvenSteps P with
    | nil => simp [hsteps] at hs₀
    | cons s rest =>
      simp only [hsteps, List.head?_cons, Option.mem_def, Option.some.injEq] at hs₀; subst hs₀
      cases s with
      | up => exact absurd rfl hne
      | down =>
        simp only [evenBlackCutoff_def, show ¬ x ≤ 0 by omega, ↓reduceIte, evenBlackCutoffFrom_cons,
          zero_add, show ((BallotStep.down : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k by simp,
          BallotStep.dy_down]; split_ifs <;> omega
      | horiz ℓ hp hl =>
        have hℓ_div : ((BallotStep.horiz ℓ hp hl : BallotStep (2 * k)).twiceDx / 2 : ℕ) = ℓ := by
          simp
        rcases lt_trichotomy x (ℓ : ℤ) with hlt | rfl | hgt
        · simp only [evenBlackCutoff_def, show ¬ x ≤ 0 by omega, ↓reduceIte,
            evenBlackCutoffFrom_cons, zero_add, hℓ_div, hlt]
          omega
        · simp only [evenBlackCutoff_def, show ¬ (ℓ : ℤ) ≤ 0 by omega, ↓reduceIte,
            evenBlackCutoffFrom_cons, zero_add, hℓ_div, lt_irrefl, BallotStep.dy_horiz]
          omega
        · have h0_at_l : evenBlackCutoff (qEvenSteps P) (ℓ : ℤ) = 0 := by
            simp only [hsteps, evenBlackCutoff_def, show ¬ (ℓ : ℤ) ≤ 0 by omega, ↓reduceIte,
              evenBlackCutoffFrom_cons, zero_add, hℓ_div, lt_irrefl, BallotStep.dy_horiz]
          have hlip := evenBlackCutoff_lipschitz hk P (a := (ℓ : ℤ)) (a' := x) (by omega) h0
            (by rw [abs_of_nonneg (by omega)]; omega)
          rw [h0_at_l, hsteps, sub_zero] at hlip; exact (abs_le.mp hlip).1

private theorem evenBlackCutoff_qEvenSteps_ge_top {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k)
    {x : ℤ} (hx : (m : ℤ) + 1 ≤ x) : evenBlackCutoff (qEvenSteps P) x = -1 := by
  rcases P with ⟨i, p⟩ | p
  · rw [qEvenSteps_inl]
    have hdiv : twiceLen p.1.steps / 2 = m - i.1 := by rw [p.1.twiceLen_eq]; omega
    exact evenBlackCutoff_gt_end hk p.1.steps (by rw [hdiv]; omega)
  · rw [qEvenSteps_inr]
    have hdiv : twiceLen p.1.steps / 2 = m + 1 := by rw [p.1.twiceLen_eq]; omega
    rcases eq_or_lt_of_le hx with heq | hgt
    · obtain ⟨_, hs, _⟩ := p.2
      have hne : p.1.steps ≠ [] := fun hnil ↦ by simp [hnil] at hs
      have hm_eq : (m : ℤ) + 1 = (twiceLen p.1.steps / 2 : ℕ) := by rw [hdiv]; push_cast; rfl
      rw [← heq, hm_eq, evenBlackCutoff_end_eq hk p.1.steps hne, p.1.height_eq]
    · exact evenBlackCutoff_gt_end hk p.1.steps (by rw [hdiv]; omega)

private theorem evenBlackCutoff_abs_high {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k) :
    ∀ (c : ℕ) {a : ℤ}, 0 ≤ a → (m : ℤ) + 1 - (k : ℤ) * (c : ℤ) ≤ a →
      |evenBlackCutoff (qEvenSteps P) a + 1| ≤ (c : ℤ) := by
  intro c; induction c with
  | zero => intro a _ ha; rw [evenBlackCutoff_qEvenSteps_ge_top hk P (by simpa using ha)]; simp
  | succ c ih =>
    intro a h0 ha; push_cast at ha ⊢
    have hprev := abs_le.mp (ih (a := a + (k : ℤ)) (by omega) (by linarith))
    have hlip := abs_le.mp (evenBlackCutoff_lipschitz hk P h0 (by omega : 0 ≤ a + (k : ℤ))
      (by rw [show a + (k : ℤ) - a = (k : ℤ) by ring, abs_of_nonneg (by omega)]))
    exact abs_le.mpr ⟨by omega, by omega⟩

private theorem evenBlackCutoff_le_of_left_low {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k) :
    ∀ (c : ℕ) {a : ℤ}, 0 ≤ a → a ≤ (k : ℤ) * (c : ℤ) →
      evenBlackCutoff (qEvenSteps P) a ≤ (c : ℤ) - 1 := by
  intro c; induction c with
  | zero =>
    intro a h0 ha; obtain rfl : a = 0 := by omega
    rw [evenBlackCutoff_nonpos _ le_rfl]; omega
  | succ c ih =>
    intro a h0 ha; push_cast at ha ⊢
    by_cases hle : a ≤ (k : ℤ) * (c : ℤ)
    · have := ih h0 hle; omega
    · have hprev := ih (a := (k : ℤ) * (c : ℤ)) (by nlinarith) le_rfl
      have hlip := (abs_le.mp (evenBlackCutoff_lipschitz hk P (a := (k : ℤ) * (c : ℤ)) (a' := a)
        (by nlinarith) h0 (by rw [abs_of_nonneg (by linarith)]; linarith))).2
      omega

private theorem evenBlackCutoff_ge_of_right_low {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k) :
    ∀ (c : ℕ) {a : ℤ}, 0 ≤ a → a ≤ (k : ℤ) * ((c : ℤ) + 1) →
      -(c : ℤ) - 1 ≤ evenBlackCutoff (qEvenSteps P) a := by
  intro c; induction c with
  | zero =>
    intro a h0 ha; simpa using evenBlackCutoff_qEvenSteps_first_step hk P h0 (by simpa using ha)
  | succ c ih =>
    intro a h0 ha; push_cast at ha ⊢
    by_cases hle : a ≤ (k : ℤ) * ((c : ℤ) + 1)
    · have := ih h0 hle; omega
    · have hprev := ih (a := (k : ℤ) * ((c : ℤ) + 1)) (by nlinarith) le_rfl
      have hlip := (abs_le.mp (evenBlackCutoff_lipschitz hk P (a := (k : ℤ) * ((c : ℤ) + 1))
        (a' := a) (by nlinarith) h0 (by rw [abs_of_nonneg (by linarith)]; linarith))).1
      omega

/-- Underlying membership predicate for `phiInv`: a coordinate point `u` with integer horizontal
coordinate `a = coordFstInt u` and height `b = u.pt.2` lies in the inverse ideal iff
`0 ≤ b ≤ evenBlackCutoff (qEvenSteps P) a` or `evenBlackCutoff (qEvenSteps P) a < b < 0`. -/
def memPhiInvSet {m k : ℕ} (P : QEvenSet m k) (u : CoordPoset (2 * m) (2 * k)) : Prop :=
  (0 ≤ u.pt.2 ∧ u.pt.2 ≤ evenBlackCutoff (qEvenSteps P) (coordFstInt u)) ∨
    (u.pt.2 < 0 ∧ evenBlackCutoff (qEvenSteps P) (coordFstInt u) < u.pt.2)

/-- Definitional formula for `memPhiInvSet`. -/
theorem memPhiInvSet_def {m k : ℕ} (P : QEvenSet m k) (u : CoordPoset (2 * m) (2 * k)) :
    memPhiInvSet P u ↔
      (0 ≤ u.pt.2 ∧ u.pt.2 ≤ evenBlackCutoff (qEvenSteps P) (coordFstInt u)) ∨
        (u.pt.2 < 0 ∧ evenBlackCutoff (qEvenSteps P) (coordFstInt u) < u.pt.2) := Iff.rfl

/-- Evaluation of `memPhiInvSet` on an explicit integer-coordinate element. -/
@[simp, grind =] theorem memPhiInvSet_mk {m k : ℕ} (P : QEvenSet m k) {a b : ℤ}
    (hmem : ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k)) :
    memPhiInvSet P ⟨((a : ℚ), b), hmem⟩ ↔
      (0 ≤ b ∧ b ≤ evenBlackCutoff (qEvenSteps P) a) ∨
        (b < 0 ∧ evenBlackCutoff (qEvenSteps P) a < b) := by
  rw [memPhiInvSet_def, coordFstInt_mk]

private theorem int_abs_le_of_rat_even {x y : ℤ} {k : ℕ}
    (h : |(x : ℚ) - (y : ℚ)| ≤ ((2 * k : ℕ) : ℚ) / 2) : |x - y| ≤ (k : ℤ) := by
  have hk_div : ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) := by push_cast; ring
  rw [hk_div] at h; exact_mod_cast h

private theorem memPhiInvSet_lower_step {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k)
    {u v : CoordPoset (2 * m) (2 * k)} (hstep : CoordStep (2 * m) (2 * k) u v)
    (hv : memPhiInvSet P v) : memPhiInvSet P u := by
  obtain ⟨hau, hu1, _⟩ := coordFstInt_spec u; obtain ⟨hav, hcv1, _⟩ := coordFstInt_spec v
  obtain ⟨habs, hsign⟩ := coordStep_iff_snd.mp hstep
  rw [hau, hav] at habs
  have hlip := abs_le.mp (evenBlackCutoff_lipschitz hk P (a := coordFstInt u)
    (a' := coordFstInt v) (by omega) (by omega) (int_abs_le_of_rat_even habs))
  rw [memPhiInvSet_def] at hv ⊢
  rcases hsign with ⟨hbu, hbv⟩ | ⟨hbu, hbv⟩
  · left; rcases hv with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨hbu, by omega⟩
  · right; rcases hv with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨hbu, by omega⟩

private def phiInvLowerSet {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k) :
    LowerSet (CoordPoset (2 * m) (2 * k)) :=
  ⟨{u : CoordPoset (2 * m) (2 * k) | memPhiInvSet P u}, fun _ _ huv hv ↦ by
    rw [coordPoset_le_iff] at huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact hv
    | head hstep _ ih => exact memPhiInvSet_lower_step hk P hstep ih⟩

private theorem phiInvLowerSet_isNice {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k) :
    IsNiceCoordIdeal (phiInvLowerSet hk P) := by
  rw [isNiceCoordIdeal_iff]; intro u hu v hv hu0 hv1 habs
  change memPhiInvSet P u at hu; change memPhiInvSet P v at hv
  obtain ⟨hau, hu1, _⟩ := coordFstInt_spec u; obtain ⟨hav, hcv1, _⟩ := coordFstInt_spec v
  rw [hau, hav] at habs
  have hlip := abs_le.mp (evenBlackCutoff_lipschitz hk P (a := coordFstInt v)
    (a' := coordFstInt u) (by omega) (by omega) (int_abs_le_of_rat_even habs))
  rw [memPhiInvSet_def, hu0] at hu; rw [memPhiInvSet_def, hv1] at hv
  rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hv with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Inverse map $\varphi^{-1} : \mathcal{Q}(m, k) \to J(P'(2m, 2k))$ for $1 \le k \le m + 1$,
sending a path $P \in \mathcal{Q}(m, k)$ to the nice order ideal determined by its vertical
black-point cutoff `evenBlackCutoff (qEvenSteps P)`. -/
def phiInv {m k : ℕ} (hk : 1 ≤ k) (_hkm : k ≤ m + 1) (P : QEvenSet m k) :
    NiceCoordIdeal (2 * m) (2 * k) :=
  ⟨phiInvLowerSet hk P, phiInvLowerSet_isNice hk P⟩

/-- Membership characterization for `phiInv`. -/
@[simp, grind =] theorem mem_phiInv_iff {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (P : QEvenSet m k) (u : CoordPoset (2 * m) (2 * k)) :
    u ∈ (phiInv hk hkm P).1 ↔ memPhiInvSet P u := Iff.rfl

/-- Exact black-point coloring recovery for `phiInv`: every integer grid point in `[0, m + 1]` is
colored black in `phiInv hk hkm P` iff its height is at most `evenBlackCutoff (qEvenSteps P) a`. -/
theorem isBlackEven_phiInv_iff {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) (P : QEvenSet m k)
    {a b : ℤ} (ha0 : 0 ≤ a) (ham : a ≤ m + 1) :
    isBlackEven (phiInv hk hkm P) a b ↔ b ≤ evenBlackCutoff (qEvenSteps P) a := by
  rcases le_or_gt 0 b with hb0 | hb_neg
  · rw [isBlackEven_iff_nonneg _ hb0]
    refine ⟨fun ⟨_, _, hmem, hu⟩ ↦ ?_, fun hle ↦ ⟨ha0, ham, ?_⟩⟩
    · rw [mem_phiInv_iff, memPhiInvSet_mk] at hu; rcases hu with ⟨_, hle⟩ | ⟨_, _⟩ <;> omega
    · have hb_nat : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      have hlo : 1 + (k : ℤ) * b ≤ a := by
        by_contra! hlt
        have := evenBlackCutoff_le_of_left_low hk P b.toNat ha0 (by rw [hb_nat]; omega); omega
      have hhi : a + (k : ℤ) * b ≤ (m : ℤ) := by
        by_contra! hgt
        have := (abs_le.mp (evenBlackCutoff_abs_high hk P b.toNat ha0 (by rw [hb_nat]; omega))).2
        omega
      have hmem : (((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k)) :=
        (mem_coordPosetSet_two_mul_iff hk).mpr (Or.inl ⟨hb0, hlo, hhi⟩)
      exact ⟨hmem, (memPhiInvSet_mk P hmem).mpr (Or.inl ⟨hb0, hle⟩)⟩
  · rw [isBlackEven_iff_neg _ hb_neg]
    refine ⟨fun ⟨_, _, hnot⟩ ↦ ?_, fun hle ↦ ⟨ha0, ham, fun ⟨hmem, hu⟩ ↦ ?_⟩⟩
    · by_contra! hlt
      let c : ℕ := (-b - 1).toNat
      have hc_eq : (c : ℤ) = -b - 1 := Int.toNat_of_nonneg (by omega)
      have hlo : 1 + (k : ℤ) * (-b) ≤ a := by
        by_contra! hlt_a
        have := evenBlackCutoff_ge_of_right_low hk P c ha0 (by rw [hc_eq]; linarith); omega
      have hhi : a + (k : ℤ) * (-b - 1) ≤ (m : ℤ) := by
        by_contra! hgt_a
        have := (abs_le.mp (evenBlackCutoff_abs_high hk P c ha0 (by rw [hc_eq]; omega))).1; omega
      have hmem : (((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k)) :=
        (mem_coordPosetSet_two_mul_iff hk).mpr (Or.inr ⟨hb_neg, hlo, hhi⟩)
      exact hnot ⟨hmem, (memPhiInvSet_mk P hmem).mpr (Or.inr ⟨hb_neg, hlt⟩)⟩
    · rw [mem_phiInv_iff, memPhiInvSet_mk] at hu; rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- `phiInv` is a left inverse to `phiMap` for $1 \le k \le m + 1$. -/
theorem phiInv_phiMap {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) : phiInv hk hkm (phiMap hk hkm I) = I := by
  apply Subtype.ext; apply SetLike.ext; intro u
  obtain ⟨hau, hu1, hum⟩ := coordFstInt_spec u
  have hpt : u.pt = ((coordFstInt u : ℚ), u.pt.2) := Prod.ext hau rfl
  rw [coordPoset_eq_mk u hpt, mem_phiInv_iff, memPhiInvSet_mk]
  have hcut := isBlackEven_iff_phiMap_cutoff hk hkm I (coordFstInt u) u.pt.2
  rcases le_or_gt 0 u.pt.2 with hb0 | hb_neg
  · rw [isBlackEven_iff_nonneg I hb0] at hcut
    refine ⟨?_, fun huI ↦ Or.inl ⟨hb0, (hcut.mp ⟨by omega, by omega, hpt ▸ u.mem, huI⟩).2.2⟩⟩
    rintro (⟨_, hle⟩ | ⟨_, _⟩); exacts [(hcut.mpr ⟨by omega, by omega, hle⟩).2.2.2, by omega]
  · rw [isBlackEven_iff_neg I hb_neg] at hcut
    refine ⟨?_, fun huI ↦ Or.inr ⟨hb_neg,
      lt_of_not_ge fun hle ↦ (hcut.mpr ⟨by omega, by omega, hle⟩).2.2 ⟨hpt ▸ u.mem, huI⟩⟩⟩
    rintro (⟨_, _⟩ | ⟨_, hgt⟩); · omega
    by_contra huI
    have := (hcut.mp ⟨by omega, by omega, fun ⟨_, hu'⟩ ↦ huI hu'⟩).2.2; omega

/-- `phiMap` is a right inverse to `phiInv` for $1 \le k \le m + 1$. -/
theorem phiMap_phiInv {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) (P : QEvenSet m k) :
    phiMap hk hkm (phiInv hk hkm P) = P :=
  qEvenSteps_injective ((qEvenSteps_phiMap hk hkm _).trans
    (phiSteps_eq_of_cutoff hk (phiInv hk hkm P) P
      fun _ _ ha0 ham ↦ isBlackEven_phiInv_iff hk hkm P ha0 ham))

/-- Bijection $\varphi : J(P'(2m, 2k)) \simeq \mathcal{Q}(m, k)$ for all $1 \le k \le m + 1$. -/
noncomputable def phiEquiv {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    NiceCoordIdeal (2 * m) (2 * k) ≃ QEvenSet m k :=
  ⟨phiMap hk hkm, phiInv hk hkm, phiInv_phiMap hk hkm, phiMap_phiInv hk hkm⟩

/-- Forward evaluation of `phiEquiv`. -/
@[simp, grind =] theorem phiEquiv_apply {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) : phiEquiv hk hkm I = phiMap hk hkm I := by rfl

/-- Inverse evaluation of `phiEquiv`. -/
@[simp, grind =] theorem phiEquiv_symm_apply {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (P : QEvenSet m k) : (phiEquiv hk hkm).symm P = phiInv hk hkm P := by rfl

/-! ### General Small-Span Powerset Equivalence ($s < K$) -/

private theorem rightCoordSet_eq_empty_of_lt {s K : ℕ} (hsK : s < K) : rightCoordSet s K = ∅ := by
  ext p; simp only [Finset.notMem_empty, iff_false, mem_rightCoordSet_iff_le]
  rintro ⟨j, _, i, hi1, hi2, _⟩; omega

private theorem mem_coordPosetSet_small_iff {s K : ℕ} (hsK : s < K) (p : ℚ × ℤ) :
    p ∈ coordPosetSet s K ↔ ∃ i : Fin (s / 2), p = (((i.1 + 1 : ℕ) : ℚ), (0 : ℤ)) := by
  simp only [mem_coordPosetSet_iff, rightCoordSet_eq_empty_of_lt hsK, Finset.notMem_empty,
    or_false, mem_leftCoordSet_iff_le]
  refine ⟨fun ⟨j, _, i, hi1, hi2, hpt⟩ ↦ ?_, fun ⟨⟨i, hi⟩, hpt⟩ ↦ ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · refine ⟨⟨i - 1, by omega⟩, hpt.trans ?_⟩
      ext <;> simp [show i - 1 + 1 = i by omega]
    · have : 1 * K ≤ j * K := Nat.mul_le_mul_right K (by omega)
      omega
  · refine ⟨0, by omega, i + 1, by omega, by omega, hpt.trans ?_⟩
    ext <;> simp

private theorem snd_eq_zero_of_lt {s K : ℕ} (hsK : s < K) (u : CoordPoset s K) : u.pt.2 = 0 := by
  obtain ⟨_, h⟩ := (mem_coordPosetSet_small_iff hsK u.pt).mp u.mem; rw [h]

private theorem coordPoset_le_iff_eq_of_lt {s K : ℕ} (hsK : s < K) (u v : CoordPoset s K) :
    u ≤ v ↔ u = v := by
  rw [coordPoset_le_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b hab _ _ =>
    obtain ⟨_, hsign⟩ := coordStep_iff_snd.mp hab
    rw [snd_eq_zero_of_lt hsK a, snd_eq_zero_of_lt hsK b] at hsign; omega

private def smallCoordElem {s K : ℕ} (hsK : s < K) (i : Fin (s / 2)) : CoordPoset s K :=
  ⟨(((i.1 + 1 : ℕ) : ℚ), 0), (mem_coordPosetSet_small_iff hsK _).mpr ⟨i, rfl⟩⟩

private theorem smallCoordElem_injective {s K : ℕ} (hsK : s < K) :
    Function.Injective (smallCoordElem hsK) := fun i j h ↦ by
  have hpt : (((i.1 + 1 : ℕ) : ℚ)) = ((j.1 + 1 : ℕ) : ℚ) := congrArg (fun u ↦ u.pt.1) h
  have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective hpt
  exact Fin.ext (by omega)

private theorem smallCoordElem_surjective {s K : ℕ} (hsK : s < K) (u : CoordPoset s K) :
    ∃ i : Fin (s / 2), u = smallCoordElem hsK i := by
  obtain ⟨i, hpt⟩ := (mem_coordPosetSet_small_iff hsK u.pt).mp u.mem
  exact ⟨i, CoordPoset.ext hpt⟩

/-- For all $s, K \in \mathbb{N}$ with $s < K$, `CoordPoset s K` consists solely of the antichain
$\{(i, 0) : 1 \le i \le \lfloor s / 2 \rfloor\}$ with vacuous niceness condition, yielding an
explicit bijection `NiceCoordIdeal s K ≃ Finset (Fin (s / 2))`. -/
noncomputable def niceCoordIdealSmallEquivPowerset {s K : ℕ} (hsK : s < K) :
    NiceCoordIdeal s K ≃ Finset (Fin (s / 2)) where
  toFun I := @Finset.filter (Fin (s / 2)) (fun i ↦ smallCoordElem hsK i ∈ I.1)
    (Classical.decPred _) Finset.univ
  invFun S :=
    ⟨⟨{u : CoordPoset s K | ∃ i ∈ S, u = smallCoordElem hsK i},
        fun _ _ huv hv ↦ (coordPoset_le_iff_eq_of_lt hsK _ _).mp huv ▸ hv⟩,
      isNiceCoordIdeal_iff.mpr fun _ _ v _ _ hv1 _ ↦ by rw [snd_eq_zero_of_lt hsK v] at hv1; omega⟩
  left_inv I := by
    apply Subtype.ext; apply SetLike.ext; intro u
    obtain ⟨i, rfl⟩ := smallCoordElem_surjective hsK u
    dsimp only
    refine ⟨fun ⟨j, hj, hij⟩ ↦ ?_, fun hi ↦ ⟨i, ?_, rfl⟩⟩
    · obtain rfl := smallCoordElem_injective hsK hij
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj |>.2
    · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hi⟩
  right_inv S := by
    ext i; dsimp only
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨fun ⟨_, j, hj, hij⟩ ↦ smallCoordElem_injective hsK hij ▸ hj,
      fun hi ↦ ⟨Finset.mem_univ _, i, hi, rfl⟩⟩

/-! ### Worked Example ($m = 10, k = 2$) and Sharpness Counterexample ($m = 1, k = 3$) -/

private def isBlackIntList (m : ℕ) (S : List (ℤ × ℤ)) (a b : ℤ) : Bool :=
  decide (0 ≤ a ∧ a ≤ m + 1) &&
    if 0 ≤ b then decide ((a, b) ∈ S) else !decide ((a, b) ∈ S)

private theorem phiSteps_eq_intList {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k))
    (S : List (ℤ × ℤ))
    (hS : ∀ a b : ℤ, (a, b) ∈ S ↔ ∃ hmem, ⟨((a : ℚ), b), hmem⟩ ∈ I.1) :
    phiSteps m k I = phiStepsAuxGen k (isBlackIntList m S) 0 0 (m + 1) := by
  have hfun : (fun x y ↦ decide (isBlackEven I x y)) = isBlackIntList m S := by
    ext a b; rw [Bool.eq_iff_iff, decide_eq_true_eq, isBlackEven_def]
    dsimp only [isBlackIntList]; by_cases hb : 0 ≤ b
    · simp [hb, hS, and_assoc]
    · simp [hb, hS, and_assoc]
  change phiStepsAuxGen k (fun x y ↦ decide (isBlackEven I x y)) 0 0 (m + 1) = _
  rw [hfun]

/-- Underlying coordinate set of the worked example in $J(P'(20, 4))$ ($m = 10, k = 2$). -/
def examplePhiPts10_2 : Finset (ℚ × ℤ) :=
  {(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (3, 1), (8, -1), (10, -1)}

private def examplePhiIntList10_2 : List (ℤ × ℤ) :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (3, 1), (8, -1), (10, -1)]

private theorem mem_examplePhiPts10_2_iff (p : ℚ × ℤ) :
    p ∈ examplePhiPts10_2 ↔
      p = (1, 0) ∨ p = (2, 0) ∨ p = (3, 0) ∨ p = (4, 0) ∨ p = (5, 0) ∨
        p = (3, 1) ∨ p = (8, -1) ∨ p = (10, -1) := by
  simp only [examplePhiPts10_2, Finset.mem_insert, Finset.mem_singleton]

private theorem examplePhiPts10_2_subset_coordPosetSet :
    examplePhiPts10_2 ⊆ coordPosetSet 20 4 := by
  have hmem : ∀ a b : ℤ,
      ((0 ≤ b ∧ 1 + 2 * b ≤ a ∧ a + 2 * b ≤ 10) ∨
        (b < 0 ∧ 1 + 2 * (-b) ≤ a ∧ a + 2 * (-b - 1) ≤ 10)) →
      (((a : ℚ), b) ∈ coordPosetSet 20 4) := fun a b h ↦ by
    rw [show (20 : ℕ) = 2 * 10 by rfl, show (4 : ℕ) = 2 * 2 by rfl,
      mem_coordPosetSet_two_mul_iff (by decide)]
    simpa using h
  intro p hp
  rcases (mem_examplePhiPts10_2_iff p).mp hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmem 1 0 (by decide)
  · exact hmem 2 0 (by decide)
  · exact hmem 3 0 (by decide)
  · exact hmem 4 0 (by decide)
  · exact hmem 5 0 (by decide)
  · exact hmem 3 1 (by decide)
  · exact hmem 8 (-1) (by decide)
  · exact hmem 10 (-1) (by decide)

/-- Worked example ideal
$I = \{(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (3, 1), (8, -1), (10, -1)\} \in J(P'(20, 4))$. -/
def examplePhiIdeal10_2 : NiceCoordIdeal 20 4 :=
  ⟨⟨{u : CoordPoset 20 4 | u.pt ∈ examplePhiPts10_2}, fun _ _ huv hv ↦ by
      rw [coordPoset_le_iff] at huv
      induction huv using Relation.ReflTransGen.head_induction_on with
      | refl => exact hv
      | @head a b hab _ ih =>
        obtain ⟨habs, hsign⟩ := coordStep_iff_snd.mp hab
        obtain ⟨haa, ha1, _⟩ := coordFstInt_spec (m := 10) (k := 2) a
        rcases (mem_examplePhiPts10_2_iff b.pt).mp ih with
          hb | hb | hb | hb | hb | hb | hb | hb
        · rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rw [hb] at habs hsign; dsimp only at habs hsign
          rcases hsign with ⟨_, hba⟩ | ⟨_, _⟩; swap; · omega
          have hba0 : a.pt.2 = 0 := by omega
          rw [haa] at habs
          have hdist : |3 - coordFstInt (m := 10) (k := 2) a| ≤ 2 :=
            int_abs_le_of_rat_even (k := 2) (by simpa using habs)
          rw [abs_le] at hdist
          have hcases : coordFstInt (m := 10) (k := 2) a = 1 ∨
              coordFstInt (m := 10) (k := 2) a = 2 ∨ coordFstInt (m := 10) (k := 2) a = 3 ∨
              coordFstInt (m := 10) (k := 2) a = 4 ∨
              coordFstInt (m := 10) (k := 2) a = 5 := by omega
          have hap : a.pt = ((coordFstInt (m := 10) (k := 2) a : ℚ), 0) := Prod.ext haa hba0
          change a.pt ∈ examplePhiPts10_2
          rw [hap, mem_examplePhiPts10_2_iff]
          rcases hcases with hc | hc | hc | hc | hc <;> rw [hc] <;> norm_num
        · rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rw [hb] at hsign; dsimp only at hsign; rcases hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩,
   isNiceCoordIdeal_iff.mpr fun u hu v hv hu0 hv1 habs ↦ by
    have hu_le : u.pt.1 ≤ 5 := by
      rcases (mem_examplePhiPts10_2_iff u.pt).mp hu with
        h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1]; norm_num
      · rw [h1]; norm_num
      · rw [h1]; norm_num
      · rw [h1]; norm_num
      · rw [h1]
      · rw [h1] at hu0; cases hu0
      · rw [h1] at hu0; cases hu0
      · rw [h1] at hu0; cases hu0
    have hv_ge : (8 : ℚ) ≤ v.pt.1 := by
      rcases (mem_examplePhiPts10_2_iff v.pt).mp hv with
        h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
      · rw [h2] at hv1; cases hv1
      · rw [h2] at hv1; cases hv1
      · rw [h2] at hv1; cases hv1
      · rw [h2] at hv1; cases hv1
      · rw [h2] at hv1; cases hv1
      · rw [h2] at hv1; cases hv1
      · rw [h2]
      · rw [h2]; norm_num
    have hlo := (abs_le.mp habs).1
    have htwo : ((4 : ℕ) : ℚ) / 2 = 2 := by norm_num
    rw [htwo] at hlo; linarith⟩

/-- Underlying coordinate characterization of `examplePhiIdeal10_2`. -/
@[simp, grind =] theorem mem_examplePhiIdeal10_2_iff (u : CoordPoset 20 4) :
    u ∈ examplePhiIdeal10_2.1 ↔ u.pt ∈ examplePhiPts10_2 := by rfl

private theorem int_cast_eq_num {a : ℤ} (q : ℚ) (n : ℤ) (hq : q = (n : ℚ)) :
    ((a : ℚ) = q) ↔ a = n := by rw [hq]; exact Int.cast_inj

/-- Applying $\varphi$ to `examplePhiIdeal10_2` ($m = 10, k = 2$) produces the six-step path
$H_1 U_2 D_2 D_2 H_2 H_2 \in \mathcal{FB}'_{-1}(11, 4)$. -/
theorem examplePhi_phiMap_eq :
    qEvenSteps (phiMap (by decide : 1 ≤ 2) (by decide : 2 ≤ 10 + 1) examplePhiIdeal10_2) =
      [.horiz 1 (by decide) (by decide), .up, .down, .down,
       .horiz 2 (by decide) (by decide), .horiz 2 (by decide) (by decide)] := by
  rw [qEvenSteps_phiMap,
    phiSteps_eq_intList (m := 10) (k := 2) examplePhiIdeal10_2 examplePhiIntList10_2]
  · decide
  · intro a b
    have h1 : (a, b) ∈ examplePhiIntList10_2 ↔ ((a : ℚ), b) ∈ examplePhiPts10_2 := by
      rw [mem_examplePhiPts10_2_iff]
      simp only [examplePhiIntList10_2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        int_cast_eq_num 1 1 (by norm_num), int_cast_eq_num 2 2 (by norm_num),
        int_cast_eq_num 3 3 (by norm_num), int_cast_eq_num 4 4 (by norm_num),
        int_cast_eq_num 5 5 (by norm_num), int_cast_eq_num 8 8 (by norm_num),
        int_cast_eq_num 10 10 (by norm_num)]
    rw [h1]
    exact ⟨fun hp ↦ ⟨examplePhiPts10_2_subset_coordPosetSet hp, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩

private theorem isEmpty_freeBallotPath'_lt_K_neg_one {K twoS : ℕ} (hlt : twoS < K) :
    IsEmpty (FreeBallotPath' twoS K (-1)) :=
  ⟨fun p ↦ by
    have htw := p.1.twiceLen_eq; have hht := p.1.height_eq
    have hzero : ∀ l : List (BallotStep K), twiceLen l < K → pathHeight l = 0 := fun l ↦ by
      induction l with
      | nil => simp
      | cons s rest ih =>
        rw [twiceLen_cons, pathHeight_cons]; intro hlt'
        cases s with
        | up | down => simp at hlt'
        | horiz _ _ _ => simp only [BallotStep.dy_horiz, zero_add]; exact ih (by omega)
    have := hzero p.1.steps (by omega); omega⟩

private theorem card_freeBallotPath'_two_six_zero :
    Fintype.card (FreeBallotPath' 2 6 0) = 1 := by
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

/-- Sharpness counterexample for $\varphi$ at $(m, k) = (1, 3)$ ($1 \le m$, $1 \le k$,
$m + 2 \le k$): the greedy walk from $\bot \in J(P'(2, 6))$ terminates immediately as `[]`,
$|J(P'(2, 6))| = 2$, $|\mathcal{Q}(1, 3)| = 1$, and no bijection exists between $J(P'(2, 6))$ and
$\mathcal{Q}(1, 3)$. -/
theorem phi_k_gt_m_add_one_counterexample :
    phiSteps 1 3 ⟨⊥, by simp [isNiceCoordIdeal_iff]⟩ = [] ∧
      Fintype.card (NiceCoordIdeal 2 6) = 2 ∧
      Fintype.card (QEvenSet 1 3) = 1 ∧
      ¬ Nonempty (NiceCoordIdeal 2 6 ≃ QEvenSet 1 3) := by
  have hwalk : phiSteps 1 3 ⟨⊥, by simp [isNiceCoordIdeal_iff]⟩ = [] := by
    rw [phiSteps_eq_intList (m := 1) (k := 3) ⟨⊥, by simp [isNiceCoordIdeal_iff]⟩ [] (by simp)]
    decide
  have hI : Fintype.card (NiceCoordIdeal 2 6) = 2 := by
    rw [Fintype.card_congr (niceCoordIdealSmallEquivPowerset (by decide : 2 < 6)),
      Fintype.card_finset, Fintype.card_fin]
    rfl
  have hQ : Fintype.card (QEvenSet 1 3) = 1 := by
    obtain ⟨only, hu⟩ := Fintype.card_eq_one_iff.mp card_freeBallotPath'_two_six_zero
    refine Fintype.card_eq_one_iff.mpr ⟨Sum.inl ⟨⟨0, by decide⟩, only⟩, ?_⟩
    rintro (⟨⟨_ | _ | _, hi⟩, p⟩ | p)
    · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (hu p)))
    · exact (isEmpty_freeBallotPath'_zero (k := 6) (by omega) 0).elim p
    · omega
    · exact (isEmpty_freeBallotPath'_lt_K_neg_one (K := 6) (twoS := 4) (by omega)).elim p
  refine ⟨hwalk, hI, hQ, fun ⟨e⟩ ↦ ?_⟩; have := Fintype.card_congr e; omega

end Papers.arxiv_1905_00570

end
