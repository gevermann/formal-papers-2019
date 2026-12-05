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

public import Papers.arxiv_1905_00570.PhiWalk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-Width Vertical Cutoff, Piecewise-Linear Ordinate, and Forward Map $\varphi$

This module formalizes the vertical black/white cutoff `evenBlackCutoff` and piecewise-linear
polygonal ordinate `evenPathEvalY` of the even-width greedy walk $\varphi(I)$, proves the geometric
coloring properties above, below, on, and right of $\varphi(I)$, establishes well-definedness of
$\varphi : J(P'(2m, 2k)) \to \mathcal{Q}(m, k)$, and proves the unit Lipschitz variation bound on
`evenBlackCutoff` over horizontal distance at most $k$ in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_00570.evenBlackCutoffFrom`, `Papers.arxiv_1905_00570.evenBlackCutoff`,
  `Papers.arxiv_1905_00570.isBlackEven_iff_le_cutoff`: cutoff and walk invariant on
  $[0, x_{\mathrm{end}}]$.
- `Papers.arxiv_1905_00570.evenPathEvalY`, `Papers.arxiv_1905_00570.evenPathEvalY_vertex`,
  `Papers.arxiv_1905_00570.evenPathEvalY_cutoff_rel`, `Papers.arxiv_1905_00570.lemphi3`:
  polygonal ordinate and coloring strictly above and below $\varphi(I)$.
- `Papers.arxiv_1905_00570.phiSteps_starts_nonUp`,
  `Papers.arxiv_1905_00570.phiSteps_endpoint_dichotomy`, `Papers.arxiv_1905_00570.phiMap`,
  `Papers.arxiv_1905_00570.phiMap_well_defined`, `Papers.arxiv_1905_00570.lemphi1`,
  `Papers.arxiv_1905_00570.lemphi2`, `Papers.arxiv_1905_00570.isBlackEven_iff_phiMap_cutoff`,
  `Papers.arxiv_1905_00570.evenBlackCutoff_lipschitz`: forward map $\varphi$, boundary coloring,
  and unit Lipschitz bound.

## Source correspondence

Source: `main.tex` (`arXiv:1905.00570v1`, Section 2.1,
lines 986–1037: Lemma 2.6 , Lemma 2.7 , Lemma 2.8
). Lemma 2.7 requires $k \le m + 1$; for $m + 2 \le k$ (e.g. $(m, k) = (1, 3)$),
`phiSteps 1 3 ⊥ = []` (see `Papers/arxiv_1905_00570/README.md`, Formalization Notes). Lemma 2.8
holds unconditionally for all $m \in \mathbb{N}$ and $1 \le k$.
-/

@[expose] public section

namespace Papers.arxiv_1905_00570

/-! ### Even Vertical Black Cutoff and Inductive Walk Invariant -/

/-- Vertical black-coloring cutoff along a ballot-step sequence starting from `(x₀, y₀)`. -/
def evenBlackCutoffFrom {k : ℕ} (x₀ y₀ : ℤ) : List (BallotStep (2 * k)) → ℤ → ℤ
  | [], _ => -1
  | s :: rest, a =>
    let x₁ : ℤ := x₀ + (s.twiceDx / 2 : ℕ)
    if a < x₁ then match s with | .up => y₀ | .horiz _ _ _ => y₀ - 1 | .down => y₀ - 1
    else if a = x₁ then y₀ + s.dy else evenBlackCutoffFrom x₁ (y₀ + s.dy) rest a

/-- Vertical black-coloring cutoff `evenBlackCutoff steps a` for a path starting at `(0, 0)`. -/
def evenBlackCutoff {k : ℕ} (steps : List (BallotStep (2 * k))) (a : ℤ) : ℤ :=
  if a ≤ 0 then -1 else evenBlackCutoffFrom 0 0 steps a

/-- Definitional formula for `evenBlackCutoff`. -/
theorem evenBlackCutoff_def {k : ℕ} (steps : List (BallotStep (2 * k))) (a : ℤ) :
    evenBlackCutoff steps a = if a ≤ 0 then -1 else evenBlackCutoffFrom 0 0 steps a := rfl

/-- Evaluation of `evenBlackCutoff` for `a ≤ 0`. -/
@[simp, grind =] theorem evenBlackCutoff_nonpos {k : ℕ} (steps : List (BallotStep (2 * k)))
    {a : ℤ} (ha : a ≤ 0) : evenBlackCutoff steps a = -1 := by simp [evenBlackCutoff, ha]

/-- Evaluation of `evenBlackCutoff` on the empty step list. -/
@[simp, grind =] theorem evenBlackCutoff_nil {k : ℕ} (a : ℤ) :
    evenBlackCutoff ([] : List (BallotStep (2 * k))) a = -1 := by
  simp [evenBlackCutoff, evenBlackCutoffFrom]

/-- Evaluation of `evenBlackCutoffFrom` on the empty step list. -/
@[simp, grind =] theorem evenBlackCutoffFrom_nil {k : ℕ} (x₀ y₀ a : ℤ) :
    evenBlackCutoffFrom x₀ y₀ ([] : List (BallotStep (2 * k))) a = -1 := rfl

/-- Recursive unfolding of `evenBlackCutoffFrom` on `s :: rest`. -/
theorem evenBlackCutoffFrom_cons {k : ℕ} (x₀ y₀ : ℤ) (s : BallotStep (2 * k))
    (rest : List (BallotStep (2 * k))) (a : ℤ) :
    evenBlackCutoffFrom x₀ y₀ (s :: rest) a =
      let x₁ : ℤ := x₀ + (s.twiceDx / 2 : ℕ)
      if a < x₁ then match s with | .up => y₀ | .horiz _ _ _ => y₀ - 1 | .down => y₀ - 1
      else if a = x₁ then y₀ + s.dy else evenBlackCutoffFrom x₁ (y₀ + s.dy) rest a := rfl

/-- Zero-fuel evaluation of `phiStepsAuxGen`. -/
@[simp, grind =] theorem phiStepsAuxGen_zero (k : ℕ) (black : ℤ → ℤ → Bool) (a b : ℤ) :
    phiStepsAuxGen k black a b 0 = [] := rfl

/-- One-step recursive unfolding of `phiStepsAuxGen` on `fuel + 1`. -/
theorem phiStepsAuxGen_succ (k : ℕ) (black : ℤ → ℤ → Bool) (a b : ℤ) (fuel : ℕ) :
    phiStepsAuxGen k black a b (fuel + 1) =
      match ((List.range' 1 (2 * k - 1)).find? fun (ℓ : ℕ) ↦ black (a + (ℓ : ℤ)) b) with
      | some ℓ =>
        if black (a + (k : ℤ)) (b + 1) then .up :: phiStepsAuxGen k black (a + (k : ℤ)) (b + 1) fuel
        else if h : 1 ≤ ℓ ∧ ℓ < 2 * k then
          .horiz ℓ h.1 h.2 :: phiStepsAuxGen k black (a + (ℓ : ℤ)) b fuel
        else []
      | none =>
        if black (a + (k : ℤ)) (b - 1) then
          .down :: phiStepsAuxGen k black (a + (k : ℤ)) (b - 1) fuel
        else [] := rfl

/-- Every step of width parameter `2 * k` has even doubled horizontal displacement `twiceDx`. -/
theorem step_twiceDx_mod_two_even {k : ℕ} (s : BallotStep (2 * k)) : s.twiceDx % 2 = 0 := by
  cases s <;> simp

/-- Every step sequence of width parameter `2 * k` has even total `twiceLen`. -/
theorem twiceLen_mod_two_even {k : ℕ} :
    ∀ (steps : List (BallotStep (2 * k))), twiceLen steps % 2 = 0
  | [] => by simp
  | s :: r => by
    rw [twiceLen_cons]; have := step_twiceDx_mod_two_even s; have := twiceLen_mod_two_even r; omega

/-- Additivity of `twiceLen / 2` on `s :: r` for even step parameter `2 * k`. -/
theorem twiceLen_cons_div_two {k : ℕ} (s : BallotStep (2 * k)) (r : List (BallotStep (2 * k))) :
    twiceLen (s :: r) / 2 = s.twiceDx / 2 + twiceLen r / 2 := by
  rw [twiceLen_cons]; have := step_twiceDx_mod_two_even s; have := twiceLen_mod_two_even r; omega

/-- Additivity of `twiceLen / 2` across list concatenation for even step parameter `2 * k`. -/
theorem twiceLen_append_div_two {k : ℕ} (p q : List (BallotStep (2 * k))) :
    twiceLen (p ++ q) / 2 = twiceLen p / 2 + twiceLen q / 2 := by
  rw [twiceLen_append]; have := twiceLen_mod_two_even p; have := twiceLen_mod_two_even q; omega

/-- Positive integer horizontal displacement of any step when `1 ≤ k`. -/
theorem step_half_dx_pos {k : ℕ} (hk : 1 ≤ k) (s : BallotStep (2 * k)) : 0 < s.twiceDx / 2 := by
  cases s <;> simp <;> omega

private theorem evenBlackCutoffFrom_append {k : ℕ} (hk : 1 ≤ k) :
    ∀ (p q : List (BallotStep (2 * k))) (x₀ y₀ a : ℤ), x₀ < a →
      evenBlackCutoffFrom x₀ y₀ (p ++ q) a =
        if a ≤ x₀ + (twiceLen p / 2 : ℕ) then evenBlackCutoffFrom x₀ y₀ p a
        else evenBlackCutoffFrom (x₀ + (twiceLen p / 2 : ℕ)) (y₀ + pathHeight p) q a
  | [], _, x₀, y₀, a, ha => by
    simp only [List.nil_append, twiceLen_nil, Nat.zero_div, CharP.cast_eq_zero, add_zero,
      pathHeight_nil]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
  | s :: r, q, x₀, y₀, a, _ => by
    rw [List.cons_append, show x₀ + (twiceLen (s :: r) / 2 : ℕ) =
        x₀ + (s.twiceDx / 2 : ℕ) + (twiceLen r / 2 : ℕ) by
          rw [twiceLen_cons_div_two]; push_cast; omega,
      show y₀ + pathHeight (s :: r) = y₀ + s.dy + pathHeight r by rw [pathHeight_cons]; omega,
      evenBlackCutoffFrom_cons x₀ y₀ s (r ++ q) a, evenBlackCutoffFrom_cons x₀ y₀ s r a]; dsimp only
    by_cases hlt : a < x₀ + (s.twiceDx / 2 : ℕ)
    · simp only [hlt, ↓reduceIte,
        show a ≤ x₀ + (s.twiceDx / 2 : ℕ) + (twiceLen r / 2 : ℕ) by omega]
    · by_cases heq : a = x₀ + (s.twiceDx / 2 : ℕ)
      · simp only [heq, lt_irrefl, ↓reduceIte, show x₀ + (s.twiceDx / 2 : ℕ) ≤
          x₀ + (s.twiceDx / 2 : ℕ) + (twiceLen r / 2 : ℕ) by omega]
      · simp only [hlt, heq, ↓reduceIte]
        exact evenBlackCutoffFrom_append hk r q (x₀ + (s.twiceDx / 2 : ℕ)) (y₀ + s.dy) a (by omega)

/-- Evaluation of `evenBlackCutoff (p ++ q) a` to the right of `p`. -/
theorem evenBlackCutoff_append_right {k : ℕ} (hk : 1 ≤ k)
    (p q : List (BallotStep (2 * k))) {a : ℤ} (ha0 : 0 < a) (hap : (twiceLen p / 2 : ℕ) < a) :
    evenBlackCutoff (p ++ q) a = evenBlackCutoffFrom (twiceLen p / 2 : ℕ) (pathHeight p) q a := by
  simp only [evenBlackCutoff, show ¬ a ≤ 0 by omega, ↓reduceIte,
    evenBlackCutoffFrom_append hk p q 0 0 a ha0, zero_add, show ¬ a ≤ (twiceLen p / 2 : ℕ) by omega]

/-- Evaluation of `evenBlackCutoff (p ++ q) a` on the horizontal span of `p`. -/
theorem evenBlackCutoff_append_left {k : ℕ} (hk : 1 ≤ k)
    (p q : List (BallotStep (2 * k))) {a : ℤ} (hap : a ≤ (twiceLen p / 2 : ℕ)) :
    evenBlackCutoff (p ++ q) a = evenBlackCutoff p a := by
  by_cases ha0 : a ≤ 0; · simp [ha0]
  simp only [evenBlackCutoff, ha0, ↓reduceIte,
    evenBlackCutoffFrom_append hk p q 0 0 a (by omega), zero_add, hap]

/-- Beyond the final endpoint of `p`, `evenBlackCutoff p a = -1`. -/
theorem evenBlackCutoff_gt_end {k : ℕ} (hk : 1 ≤ k)
    (p : List (BallotStep (2 * k))) {a : ℤ} (hap : (twiceLen p / 2 : ℕ) < a) :
    evenBlackCutoff p a = -1 := by
  by_cases ha0 : a ≤ 0; · simp [ha0]
  simpa [evenBlackCutoffFrom] using evenBlackCutoff_append_right hk p [] (by omega) hap

private def stepInteriorOffset {k : ℕ} : BallotStep k → ℤ
  | .up => 0 | .horiz _ _ _ => -1 | .down => -1
private theorem evenBlackCutoffFrom_step_cases {k : ℕ} (x₀ y₀ : ℤ) (s : BallotStep (2 * k))
    (rest : List (BallotStep (2 * k))) (a : ℤ) (_hlo : x₀ < a)
    (hhi : a ≤ x₀ + (s.twiceDx / 2 : ℕ)) :
    evenBlackCutoffFrom x₀ y₀ (s :: rest) a =
      if a = x₀ + (s.twiceDx / 2 : ℕ) then y₀ + s.dy else y₀ + stepInteriorOffset s := by
  rw [evenBlackCutoffFrom_cons]; dsimp only; by_cases heq : a = x₀ + (s.twiceDx / 2 : ℕ)
  · simp only [heq, lt_irrefl, ↓reduceIte]
  · simp only [show a < x₀ + (s.twiceDx / 2 : ℕ) by omega, heq, ↓reduceIte]
    cases s <;> dsimp only [stepInteriorOffset] <;> omega
private theorem evenBlackCutoffFrom_end_eq {k : ℕ} (hk : 1 ≤ k) :
    ∀ (steps : List (BallotStep (2 * k))) (x₀ y₀ : ℤ), steps ≠ [] →
      evenBlackCutoffFrom x₀ y₀ steps (x₀ + (twiceLen steps / 2 : ℕ)) = y₀ + pathHeight steps
  | [], _, _, hne => False.elim (hne rfl)
  | [_], _, _, _ => by
    simp only [twiceLen_singleton, pathHeight_singleton, evenBlackCutoffFrom_cons, lt_irrefl,
      ↓reduceIte]
  | s :: s' :: r, x₀, y₀, _ => by
    have hr_pos : 0 < twiceLen (s' :: r) / 2 := by
      rw [twiceLen_cons_div_two]; have := step_half_dx_pos hk s'; omega
    rw [show x₀ + (twiceLen (s :: s' :: r) / 2 : ℕ) =
        x₀ + (s.twiceDx / 2 : ℕ) + (twiceLen (s' :: r) / 2 : ℕ) by
          rw [twiceLen_cons_div_two]; push_cast; omega,
      show y₀ + pathHeight (s :: s' :: r) = y₀ + s.dy + pathHeight (s' :: r) by
        rw [pathHeight_cons]; omega, evenBlackCutoffFrom_cons]; dsimp only
    simp only [show ¬ x₀ + (s.twiceDx / 2 : ℕ) + (twiceLen (s' :: r) / 2 : ℕ) <
        x₀ + (s.twiceDx / 2 : ℕ) by omega,
      show x₀ + (s.twiceDx / 2 : ℕ) + (twiceLen (s' :: r) / 2 : ℕ) ≠
        x₀ + (s.twiceDx / 2 : ℕ) by omega, ↓reduceIte]
    exact evenBlackCutoffFrom_end_eq hk (s' :: r) (x₀ + (s.twiceDx / 2 : ℕ)) (y₀ + s.dy) (by simp)

/-- At the endpoint of a nonempty path `p`, `evenBlackCutoff` equals `pathHeight p`. -/
theorem evenBlackCutoff_end_eq {k : ℕ} (hk : 1 ≤ k)
    (p : List (BallotStep (2 * k))) (hp : p ≠ []) :
    evenBlackCutoff p (twiceLen p / 2 : ℕ) = pathHeight p := by
  have hpos : 0 < twiceLen p / 2 := by
    cases p with
    | nil => exact False.elim (hp rfl)
    | cons s _ => rw [twiceLen_cons_div_two]; have := step_half_dx_pos hk s; omega
  simp only [evenBlackCutoff, show ¬ ((twiceLen p / 2 : ℕ) : ℤ) ≤ 0 by omega, ↓reduceIte]
  simpa using evenBlackCutoffFrom_end_eq hk p 0 0 hp

private theorem evenBlackCutoff_append_step {k : ℕ} (hk : 1 ≤ k)
    (p : List (BallotStep (2 * k))) (s : BallotStep (2 * k)) {x : ℤ}
    (hlo : (twiceLen p / 2 : ℕ) < x) (hhi : x ≤ (twiceLen (p ++ [s]) / 2 : ℕ)) :
    evenBlackCutoff (p ++ [s]) x =
      if x = (twiceLen (p ++ [s]) / 2 : ℕ) then pathHeight p + s.dy
      else pathHeight p + stepInteriorOffset s := by
  rw [twiceLen_append_div_two, twiceLen_singleton, Nat.cast_add] at hhi ⊢
  rw [evenBlackCutoff_append_right hk p [s] (by omega) hlo]
  exact evenBlackCutoffFrom_step_cases (twiceLen p / 2 : ℕ) (pathHeight p) s [] x hlo hhi
private theorem isBlackEven_of_coord_neg_right_tail {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) {x b : ℤ} (hx0 : 0 ≤ x) (hxm : x ≤ m + 1)
    (hb : b < 0) (hgt : (m : ℤ) < x + (k : ℤ) * (-b - 1)) : isBlackEven I x b := by
  rw [isBlackEven_iff_neg I hb]; refine ⟨hx0, hxm, fun ⟨hmem, _⟩ ↦ ?_⟩
  rcases (mem_coordPosetSet_two_mul_iff hk).mp hmem with ⟨hb0, _⟩ | ⟨_, _, h2⟩ <;> omega
private theorem isBlackEven_of_pref_step {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) {a₀ b₀ : ℤ}
    (hinv_a0 : ∀ y : ℤ, isBlackEven I a₀ y ↔ y ≤ if a₀ = 0 then -1 else b₀)
    {x : ℤ} (hx0 : 0 ≤ x) (hxm : x ≤ m + 1) (_hx_gt : a₀ < x) (hdist : x ≤ a₀ + k)
    (hb : a₀ = 0 → b₀ = 0) : isBlackEven I x (b₀ - 1) := by
  by_cases ha₀z : a₀ = 0
  · subst ha₀z; rw [hb rfl]; exact isBlackEven_of_coord_nonneg_le_zero hk I hx0 hxm (by omega)
  · have h := hinv_a0 b₀; simp only [ha₀z, ↓reduceIte] at h
    exact isBlackEven_step_down hk I hx0 hxm (a' := a₀) (by rw [abs_le]; omega)
      (by simpa [sub_add_cancel] using h.mpr le_rfl)
private def IsGreedyPrefix {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k))
    (pref : List (BallotStep (2 * k))) : Prop :=
  ∀ p s r, pref = p ++ s :: r →
    (∀ len hp hl, s = .horiz len hp hl →
      ¬ isBlackEven I ((twiceLen p / 2 : ℕ) + (k : ℤ)) (pathHeight p + 1)) ∧
    (s = .down → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < 2 * k →
      ¬ isBlackEven I ((twiceLen p / 2 : ℕ) + (ℓ : ℤ)) (pathHeight p))
private theorem isGreedyPrefix_nil {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k)) :
    IsGreedyPrefix I ([] : List (BallotStep (2 * k))) := by intro p _ _ h; cases p <;> simp at h
private theorem isGreedyPrefix_append_singleton {m k : ℕ}
    (I : NiceCoordIdeal (2 * m) (2 * k)) {pref : List (BallotStep (2 * k))}
    (hpref : IsGreedyPrefix I pref) (s : BallotStep (2 * k))
    (hh : ∀ len hp hl, s = .horiz len hp hl →
      ¬ isBlackEven I ((twiceLen pref / 2 : ℕ) + (k : ℤ)) (pathHeight pref + 1))
    (hd : s = .down → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < 2 * k →
      ¬ isBlackEven I ((twiceLen pref / 2 : ℕ) + (ℓ : ℤ)) (pathHeight pref)) :
    IsGreedyPrefix I (pref ++ [s]) := by
  intro p s' r h; cases r using List.reverseRecOn with
  | nil =>
    obtain rfl : p = pref := (List.append_inj_left' h rfl).symm
    obtain rfl : s' = s := (List.cons.inj (List.append_inj_right' h rfl)).1.symm; exact ⟨hh, hd⟩
  | append_singleton r' last =>
    have h' : pref ++ [s] = (p ++ s' :: r') ++ [last] := by simpa [List.append_assoc] using h
    exact hpref p s' r' (List.append_inj_left' h' rfl)

/-- If `.down` occurs in `steps`, then `twiceLen steps / 2 ≥ k`. -/
theorem k_le_twiceLen_of_down {k : ℕ} (hk : 1 ≤ k) :
    ∀ (steps : List (BallotStep (2 * k))), .down ∈ steps → k ≤ twiceLen steps / 2
  | [], h => by simp at h
  | s :: r, h => by
    rw [twiceLen_cons_div_two]; rcases List.mem_cons.mp h with rfl | hr
    · simp only [BallotStep.twiceDx_down]; omega
    · have := k_le_twiceLen_of_down hk r hr; omega

/-- If `.down` does not occur in `steps`, then `0 ≤ pathHeight steps`. -/
theorem pathHeight_nonneg_of_not_down {k : ℕ} :
    ∀ (steps : List (BallotStep (2 * k))), .down ∉ steps → 0 ≤ pathHeight steps
  | [], _ => by simp
  | s :: r, h => by
    simp only [List.mem_cons, not_or] at h; rw [pathHeight_cons]
    have hs : 0 ≤ s.dy := by cases s with | down => exact False.elim (h.1 rfl) | _ => simp
    have := pathHeight_nonneg_of_not_down r h.2; omega

private theorem split_prefix_at_coord {k : ℕ} (hk : 1 ≤ k) :
    ∀ (pref : List (BallotStep (2 * k))) (x' : ℤ), 0 ≤ x' → x' < (twiceLen pref / 2 : ℕ) →
      ∃ p s r, pref = p ++ s :: r ∧
        (twiceLen p / 2 : ℕ) ≤ x' ∧ x' < (twiceLen (p ++ [s]) / 2 : ℕ)
  | [], _, _, hxlt => by simp at hxlt; omega
  | s :: rest, x', _, hxlt => by
    by_cases hlt_s : x' < (s.twiceDx / 2 : ℕ)
    · exact ⟨[], s, rest, rfl, by simp; omega, by simpa [twiceLen_singleton] using hlt_s⟩
    · rw [twiceLen_cons_div_two, Nat.cast_add] at hxlt
      obtain ⟨p', s', r', hdecomp, hlo, hhi⟩ :=
        split_prefix_at_coord hk rest (x' - (s.twiceDx / 2 : ℕ)) (by omega) (by omega)
      refine ⟨s :: p', s', r', by rw [hdecomp]; rfl,
        by rw [twiceLen_cons_div_two, Nat.cast_add]; omega, ?_⟩
      change x' < (twiceLen (s :: (p' ++ [s'])) / 2 : ℕ)
      rw [twiceLen_cons_div_two, Nat.cast_add]; omega
private theorem greedyPrefix_above_step_white {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) {pref : List (BallotStep (2 * k))}
    (hgreedy : IsGreedyPrefix I pref)
    (hinv : ∀ x y : ℤ, 0 ≤ x → x ≤ (twiceLen pref / 2 : ℕ) →
      (isBlackEven I x y ↔ y ≤ evenBlackCutoff pref x))
    {x : ℤ} (hxlo : (twiceLen pref / 2 : ℕ) < x)
    (hxhi : x < (twiceLen pref / 2 : ℕ) + (k : ℤ)) :
    ¬ isBlackEven I x (pathHeight pref + 1) := by
  intro hblk; set b₀ : ℤ := pathHeight pref
  by_cases hx_le_k : x ≤ k
  · by_cases hb0_neg : b₀ < 0
    · by_cases hd : .down ∈ pref
      · have := k_le_twiceLen_of_down hk pref hd; omega
      · have := pathHeight_nonneg_of_not_down pref hd; omega
    · rcases (isBlackEven_iff_nonneg I (a := x) (b := b₀ + 1) (by omega)).mp hblk with
        ⟨_, _, hmem, _⟩
      rcases (mem_coordPosetSet_two_mul_iff hk).mp hmem with ⟨_, h1, _⟩ | ⟨hbneg, _⟩
      · have : (k : ℤ) * 1 ≤ (k : ℤ) * (b₀ + 1) := by nlinarith
        omega
      · omega
  · have hcutoff := (hinv (x - k) b₀ (by omega) (by omega)).mp
      (isBlackEven_step_down hk I (by omega) (by have := hblk.2.1; omega)
        (a' := x) (by rw [abs_le]; omega) hblk)
    obtain ⟨p, s, r, hdecomp, hlo, hhi⟩ :=
      split_prefix_at_coord hk pref (x - k) (by omega) (by omega)
    have hdiv_ps : twiceLen (p ++ [s]) / 2 = twiceLen p / 2 + s.twiceDx / 2 := by
      rw [twiceLen_append_div_two, twiceLen_singleton]
    have hdiv_all : twiceLen pref / 2 = twiceLen (p ++ [s]) / 2 + twiceLen r / 2 := by
      rw [hdecomp, show p ++ s :: r = (p ++ [s]) ++ r by simp, twiceLen_append_div_two]
    have hr_ht : 0 ≤ pathHeight r := pathHeight_nonneg_of_not_down r fun hd ↦ by
      have := k_le_twiceLen_of_down hk r hd; omega
    have hht_all : b₀ = pathHeight p + s.dy + pathHeight r := by
      have := congrArg pathHeight hdecomp
      rwa [show p ++ s :: r = (p ++ [s]) ++ r by simp, pathHeight_append,
        pathHeight_append, pathHeight_singleton] at this
    rw [show evenBlackCutoff pref (x - k) = evenBlackCutoff (p ++ [s]) (x - k) by
      have := evenBlackCutoff_append_left hk (p ++ [s]) r (a := x - k) (by omega)
      rwa [show (p ++ [s]) ++ r = p ++ s :: r by simp, ← hdecomp] at this] at hcutoff
    have hgre := hgreedy p s r hdecomp
    cases s with
    | up =>
      simp only [BallotStep.twiceDx_up, Nat.mul_div_right _ zero_lt_two] at hdiv_ps
      rw [evenBlackCutoff_append_step hk p .up (by omega) (by omega)] at hcutoff
      simp only [show x - k ≠ (twiceLen (p ++ [.up]) / 2 : ℕ) by omega, ↓reduceIte,
        stepInteriorOffset, add_zero] at hcutoff
      simp only [BallotStep.dy_up] at hht_all; omega
    | down =>
      simp only [BallotStep.twiceDx_down, Nat.mul_div_right _ zero_lt_two] at hdiv_ps
      rw [evenBlackCutoff_append_step hk p .down (by omega) (by omega)] at hcutoff
      simp only [show x - k ≠ (twiceLen (p ++ [.down]) / 2 : ℕ) by omega, ↓reduceIte,
        stepInteriorOffset] at hcutoff
      simp only [BallotStep.dy_down] at hht_all
      have := hgre.2 rfl (x - (twiceLen p / 2 : ℕ)).toNat (by omega) (by omega)
      rw [show (twiceLen p / 2 : ℕ) + ((x - (twiceLen p / 2 : ℕ)).toNat : ℤ) = x by omega,
        show pathHeight p = b₀ + 1 by omega] at this
      exact this hblk
    | horiz len hp hl =>
      by_cases hx_eq_p : x - k = (twiceLen p / 2 : ℕ)
      · have hp_ne : p ≠ [] := by intro hnil; subst hnil; simp at hx_eq_p; omega
        rw [evenBlackCutoff_append_left hk p [.horiz len hp hl] (a := x - k) (by omega),
          hx_eq_p, evenBlackCutoff_end_eq hk p hp_ne] at hcutoff
        simp only [BallotStep.dy_horiz] at hht_all
        have := hgre.1 len hp hl rfl
        rw [show (twiceLen p / 2 : ℕ) + (k : ℤ) = x by omega,
          show pathHeight p = b₀ by omega] at this
        exact this hblk
      · rw [evenBlackCutoff_append_step hk p (.horiz len hp hl) (by omega) (by omega)] at hcutoff
        simp only [show x - k ≠ (twiceLen (p ++ [.horiz len hp hl]) / 2 : ℕ) by omega,
          ↓reduceIte, stepInteriorOffset] at hcutoff
        simp only [BallotStep.dy_horiz] at hht_all; omega
private theorem phiStepsAuxGen_inv {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) (black : ℤ → ℤ → Bool)
    (hblack_iff : ∀ x y, black x y = true ↔ isBlackEven I x y) :
    ∀ (n : ℕ) (pref : List (BallotStep (2 * k))) (a₀ b₀ : ℤ),
      (m + 1 - a₀).toNat = n → 0 ≤ a₀ → a₀ ≤ m + 1 →
      (twiceLen pref / 2 : ℕ) = a₀.toNat → pathHeight pref = b₀ → IsGreedyPrefix I pref →
      (b₀ ≤ -2 → a₀ + (k : ℤ) * (-b₀ - 1) ≤ m + 1) →
      (∀ x y : ℤ, 0 ≤ x → x ≤ a₀ → (isBlackEven I x y ↔ y ≤ evenBlackCutoff pref x)) →
      let q := phiStepsAuxGen k black a₀ b₀ (n + 1)
      (a₀ + (twiceLen q / 2 : ℕ) ≤ m + 1) ∧
      (b₀ + pathHeight q ≤ -2 →
        a₀ + (twiceLen q / 2 : ℕ) + (k : ℤ) * (-(b₀ + pathHeight q) - 1) ≤ m + 1) ∧
      (∀ x y : ℤ, 0 ≤ x → x ≤ a₀ + (twiceLen q / 2 : ℕ) →
        (isBlackEven I x y ↔ y ≤ evenBlackCutoff (pref ++ q) x)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < 2 * k →
        ¬ isBlackEven I (a₀ + (twiceLen q / 2 : ℕ) + (ℓ : ℤ)) (b₀ + pathHeight q)) ∧
      ¬ isBlackEven I (a₀ + (twiceLen q / 2 : ℕ) + (k : ℤ)) (b₀ + pathHeight q - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pref a₀ b₀ hn ha₀0 ha₀m hlen_pref hht_pref hgreedy hrt hinv
    dsimp only; rw [phiStepsAuxGen_succ]
    have hblk_range : ∀ x y, black x y = true → 0 ≤ x ∧ x ≤ m + 1 :=
      fun x y h ↦ ⟨((hblack_iff x y).mp h).1, ((hblack_iff x y).mp h).2.1⟩
    have ha₀_b0 : ∀ y, isBlackEven I a₀ y ↔ y ≤ if a₀ = 0 then -1 else b₀ := fun y ↦ by
      have h := hinv a₀ y ha₀0 le_rfl
      by_cases ha₀z : a₀ = 0
      · subst ha₀z; simpa [evenBlackCutoff_nonpos pref le_rfl] using h
      · have hne : pref ≠ [] := by intro hnil; subst hnil; simp at hlen_pref; omega
        simpa [ha₀z, show evenBlackCutoff pref a₀ = b₀ by
          rw [← show ((twiceLen pref / 2 : ℕ) : ℤ) = a₀ by omega,
            evenBlackCutoff_end_eq hk pref hne, hht_pref]] using h
    have ha₀_z_b0 : a₀ = 0 → b₀ = 0 := fun ha₀z ↦ by
      have hnil : pref = [] := eq_nil_of_twiceLen_eq_zero (by omega)
        (by have := twiceLen_mod_two_even pref; omega)
      subst hnil; simpa using hht_pref.symm
    have hstep_rec : ∀ (s : BallotStep (2 * k)),
        a₀ + (s.twiceDx / 2 : ℕ) ≤ m + 1 →
        (b₀ + s.dy ≤ -2 → a₀ + (s.twiceDx / 2 : ℕ) + (k : ℤ) * (-(b₀ + s.dy) - 1) ≤ m + 1) →
        (∀ len hp hl, s = .horiz len hp hl → ¬ isBlackEven I (a₀ + (k : ℤ)) (b₀ + 1)) →
        (s = .down → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < 2 * k → ¬ isBlackEven I (a₀ + (ℓ : ℤ)) b₀) →
        (∀ x : ℤ, a₀ < x → x < a₀ + (s.twiceDx / 2 : ℕ) → ∀ y : ℤ,
          isBlackEven I x y ↔ y ≤ b₀ + stepInteriorOffset s) →
        (∀ y : ℤ, isBlackEven I (a₀ + (s.twiceDx / 2 : ℕ)) y ↔ y ≤ b₀ + s.dy) →
        let a₁ : ℤ := a₀ + (s.twiceDx / 2 : ℕ)
        let q' := phiStepsAuxGen k black a₁ (b₀ + s.dy) ((m + 1 - a₁).toNat + 1)
        (a₀ + (twiceLen (s :: q') / 2 : ℕ) ≤ m + 1) ∧
        (b₀ + pathHeight (s :: q') ≤ -2 →
          a₀ + (twiceLen (s :: q') / 2 : ℕ) + (k : ℤ) * (-(b₀ + pathHeight (s :: q')) - 1) ≤
            m + 1) ∧
        (∀ x y : ℤ, 0 ≤ x → x ≤ a₀ + (twiceLen (s :: q') / 2 : ℕ) →
          (isBlackEven I x y ↔ y ≤ evenBlackCutoff (pref ++ (s :: q')) x)) ∧
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < 2 * k →
          ¬ isBlackEven I (a₀ + (twiceLen (s :: q') / 2 : ℕ) + (ℓ : ℤ))
            (b₀ + pathHeight (s :: q'))) ∧
        ¬ isBlackEven I (a₀ + (twiceLen (s :: q') / 2 : ℕ) + (k : ℤ))
          (b₀ + pathHeight (s :: q') - 1) := by
      intro s ha₁m hrt₁ hh hd hcol_mid hcol_end; dsimp only
      set a₁ : ℤ := a₀ + (s.twiceDx / 2 : ℕ); set b₁ : ℤ := b₀ + s.dy
      have hs_pos := step_half_dx_pos hk s
      have hlen_pref' : (twiceLen (pref ++ [s]) / 2 : ℕ) = a₁.toNat := by
        rw [twiceLen_append_div_two, twiceLen_singleton]; omega
      have ha₀_len : ((twiceLen pref / 2 : ℕ) : ℤ) = a₀ := by omega
      have hgreedy' : IsGreedyPrefix I (pref ++ [s]) :=
        isGreedyPrefix_append_singleton I hgreedy s
          (fun len hp hl hs_eq ↦ by rw [ha₀_len, hht_pref]; exact hh len hp hl hs_eq)
          (fun hs_eq ℓ hℓ1 hℓ2 ↦ by rw [ha₀_len, hht_pref]; exact hd hs_eq ℓ hℓ1 hℓ2)
      have hinv' : ∀ x y : ℤ, 0 ≤ x → x ≤ a₁ →
          (isBlackEven I x y ↔ y ≤ evenBlackCutoff (pref ++ [s]) x) := fun x y hx0 hxa₁ ↦ by
        by_cases hxa₀ : x ≤ a₀
        · rw [evenBlackCutoff_append_left hk pref [s] (a := x) (by omega)]; exact hinv x y hx0 hxa₀
        · rw [evenBlackCutoff_append_step hk pref s (by omega) (by omega),
            show ((twiceLen (pref ++ [s]) / 2 : ℕ) : ℤ) = a₁ by omega, hht_pref]
          by_cases hxe : x = a₁ <;> simp only [hxe, ↓reduceIte]
          · exact hcol_end y
          · exact hcol_mid x (by omega) (by omega) y
      rcases ih (m + 1 - a₁).toNat (by omega) (pref ++ [s]) a₁ b₁ rfl (by omega) ha₁m hlen_pref'
        (by rw [pathHeight_append, pathHeight_singleton, hht_pref]) hgreedy' hrt₁ hinv' with
        ⟨h1, hrt_rec, h2, h3, h4⟩
      refine ⟨by rw [twiceLen_cons_div_two]; push_cast; omega, fun hlt ↦ ?_,
        fun x y hx0 hx ↦ ?_, fun ℓ hℓ1 hℓ2 ↦ ?_, ?_⟩
      · rw [pathHeight_cons] at hlt; rw [twiceLen_cons_div_two, pathHeight_cons]
        rw [Nat.cast_add, ← add_assoc a₀, ← add_assoc b₀]; exact hrt_rec (by omega)
      · rw [twiceLen_cons_div_two, Nat.cast_add] at hx
        rw [show pref ++ s :: phiStepsAuxGen k black a₁ b₁ ((m + 1 - a₁).toNat + 1) =
          (pref ++ [s]) ++ phiStepsAuxGen k black a₁ b₁ ((m + 1 - a₁).toNat + 1) by simp]
        exact h2 x y hx0 (by omega)
      · rw [twiceLen_cons_div_two, pathHeight_cons, Nat.cast_add]
        simpa only [a₁, b₁, add_assoc] using h3 ℓ hℓ1 hℓ2
      · rw [twiceLen_cons_div_two, pathHeight_cons, Nat.cast_add]
        simpa only [a₁, b₁, add_assoc, sub_eq_add_neg] using h4
    cases hfind : (List.range' 1 (2 * k - 1)).find? (fun (ℓ : ℕ) ↦ black (a₀ + (ℓ : ℤ)) b₀) with
    | none =>
      dsimp only; rw [find?_range'_one_eq_none_iff] at hfind
      have hnone : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < 2 * k → ¬ isBlackEven I (a₀ + (ℓ : ℤ)) b₀ :=
        fun ℓ hℓ1 hℓ2 hblk ↦ by
          have hf := hfind ℓ hℓ1 (by omega); have ht := (hblack_iff _ _).mpr hblk
          rw [hf] at ht; cases ht
      by_cases hdown : black (a₀ + (k : ℤ)) (b₀ - 1) = true
      · simp only [hdown, ↓reduceIte]
        have hdown' : isBlackEven I (a₀ + (k : ℤ)) (b₀ - 1) := (hblack_iff _ _).mp hdown
        have ha₁m : a₀ + (k : ℤ) ≤ m + 1 := hdown'.2.1
        have hrt_down : b₀ + (BallotStep.down : BallotStep (2 * k)).dy ≤ -2 →
            a₀ + ((BallotStep.down : BallotStep (2 * k)).twiceDx / 2 : ℕ) +
              (k : ℤ) * (-(b₀ + (BallotStep.down : BallotStep (2 * k)).dy) - 1) ≤ m + 1 :=
          fun hlt ↦ by
            simp only [BallotStep.twiceDx_down, BallotStep.dy_down,
              Nat.mul_div_right _ zero_lt_two] at hlt ⊢
            rcases lt_or_eq_of_le (show b₀ ≤ -1 by omega) with hb_le2 | rfl
            · have hrt₀ := hrt (by omega); set xstar : ℤ := m + 1 - (k : ℤ) * (-b₀ - 1)
              have hk_neg : 1 ≤ (k : ℤ) * (-b₀ - 1) := by nlinarith
              have ha₀_lt : a₀ < xstar := (lt_or_eq_of_le hrt₀).elim (by omega) fun _ ↦
                False.elim (hnone 1 (by omega) (by omega) (isBlackEven_of_coord_neg_right_tail hk I
                  (by omega) (by omega) (by omega) (by omega)))
              have hxstar_blk := isBlackEven_of_coord_neg_right_tail hk I (x := xstar) (b := b₀)
                (by omega) (by omega) (by omega) (by omega)
              have hgap : a₀ + 2 * (k : ℤ) ≤ xstar := by
                by_contra hlt_gap
                exact hnone (xstar - a₀).toNat (by omega) (by omega)
                  (by rw [show a₀ + ((xstar - a₀).toNat : ℤ) = xstar by omega]; exact hxstar_blk)
              nlinarith
            · have hgap : a₀ + 2 * (k : ℤ) ≤ (m : ℤ) + 1 := by
                by_contra hlt_gap
                exact hnone (m + 1 - a₀).toNat (by omega) (by omega)
                  (by rw [show a₀ + ((m + 1 - a₀).toNat : ℤ) = (m : ℤ) + 1 by omega]
                      exact (isBlackEven_m_add_one_iff I (-1)).mpr (by omega))
              linarith
        have hcol_mid : ∀ x : ℤ, a₀ < x → x < a₀ + (k : ℤ) → ∀ y : ℤ,
            isBlackEven I x y ↔ y ≤ b₀ - 1 := fun x hxlo hxhi y ↦
          ⟨fun hblk ↦ by
            by_contra hgt
            exact hnone (x - a₀).toNat (by omega) (by omega) (by
              rw [show a₀ + ((x - a₀).toNat : ℤ) = x by omega]
              exact isBlackEven_of_le hk I (by omega) hblk),
           fun hy_le ↦ isBlackEven_of_le hk I hy_le
            (isBlackEven_of_pref_step hk I ha₀_b0 (by omega) (by omega) hxlo (by omega) ha₀_z_b0)⟩
        have hcol_end : ∀ y : ℤ, isBlackEven I (a₀ + (k : ℤ)) y ↔ y ≤ b₀ - 1 := fun y ↦
          ⟨fun hblk ↦ by
            by_contra hgt; exact hnone k hk (by omega) (isBlackEven_of_le hk I (by omega) hblk),
           fun hy_le ↦ isBlackEven_of_le hk I hy_le hdown'⟩
        have hres := hstep_rec .down (by simp; omega) hrt_down
          (fun _ _ _ h ↦ by cases h) (fun _ ↦ hnone)
          (fun x hx1 hx2 y ↦ by
            simpa [stepInteriorOffset, sub_eq_add_neg] using
              hcol_mid x hx1 (by simp at hx2; omega) y)
          (fun y ↦ by simpa [sub_eq_add_neg] using hcol_end y)
        have hq_fuel := phiStepsAuxGen_fuel_irrel m k black hblk_range hk n
          ((m + 1 - (a₀ + k)).toNat + 1) (a₀ + k) (b₀ - 1) (by omega) (by omega)
        dsimp only at hres
        simp only [BallotStep.twiceDx_down, BallotStep.dy_down,
          Nat.mul_div_right _ zero_lt_two, ← sub_eq_add_neg] at hres
        rwa [← hq_fuel] at hres
      · simp only [Bool.eq_false_iff.mpr hdown, Bool.false_eq_true, ↓reduceIte]
        have hdown' : ¬ isBlackEven I (a₀ + (k : ℤ)) (b₀ - 1) :=
          fun h ↦ hdown ((hblack_iff _ _).mpr h)
        refine ⟨by simp; omega, by simpa using hrt, fun x y hx0 hx ↦ ?_,
          by simpa using hnone, by simpa using hdown'⟩
        rw [List.append_nil]; exact hinv x y hx0 (by simp at hx; omega)
    | some ℓ =>
      dsimp only; have hfind_spec := (find?_range'_one_eq_some_iff _ _ _).mp hfind
      have hℓ1 : 1 ≤ ℓ := hfind_spec.1; have hℓ_lt : ℓ < 2 * k := by omega
      have hℓ_blk : isBlackEven I (a₀ + (ℓ : ℤ)) b₀ := (hblack_iff _ _).mp hfind_spec.2.2.1
      have hmin : ∀ j : ℕ, 1 ≤ j → j < ℓ → ¬ isBlackEven I (a₀ + (j : ℤ)) b₀ :=
        fun j hj1 hjℓ hblk ↦ by
          have hf := hfind_spec.2.2.2 j hj1 hjℓ; have ht := (hblack_iff _ _).mpr hblk
          rw [hf] at ht; cases ht
      have hnot_up_mid : ∀ x : ℤ, a₀ < x → x < a₀ + (k : ℤ) → ¬ isBlackEven I x (b₀ + 1) :=
        fun x hxlo hxhi ↦ by
          rw [← hht_pref]; exact greedyPrefix_above_step_white hk I hgreedy
            (fun x' y' hx0' hx' ↦ hinv x' y' hx0' (by omega)) (by omega) (by omega)
      by_cases hup : black (a₀ + (k : ℤ)) (b₀ + 1) = true
      · simp only [hup, ↓reduceIte]
        have hup' : isBlackEven I (a₀ + (k : ℤ)) (b₀ + 1) := (hblack_iff _ _).mp hup
        have hrt_up : b₀ + (BallotStep.up : BallotStep (2 * k)).dy ≤ -2 →
            a₀ + ((BallotStep.up : BallotStep (2 * k)).twiceDx / 2 : ℕ) +
              (k : ℤ) * (-(b₀ + (BallotStep.up : BallotStep (2 * k)).dy) - 1) ≤ m + 1 :=
          fun hlt ↦ by
            simp only [BallotStep.twiceDx_up, BallotStep.dy_up,
              Nat.mul_div_right _ zero_lt_two] at hlt ⊢; linarith [hrt (by omega)]
        have hcol_mid : ∀ x : ℤ, a₀ < x → x < a₀ + (k : ℤ) → ∀ y : ℤ,
            isBlackEven I x y ↔ y ≤ b₀ := fun x hxlo hxhi y ↦
          ⟨fun hblk ↦ by
            by_contra hgt; exact hnot_up_mid x hxlo hxhi (isBlackEven_of_le hk I (by omega) hblk),
           fun hy_le ↦ isBlackEven_of_le hk I hy_le
            (isBlackEven_step_down hk I (by omega) (by have := hup'.2.1; omega)
              (a' := a₀ + (k : ℤ)) (by rw [abs_le]; omega) hup')⟩
        have hcol_end : ∀ y : ℤ, isBlackEven I (a₀ + (k : ℤ)) y ↔ y ≤ b₀ + 1 := fun y ↦
          ⟨fun hblk ↦ by
            by_contra hgt
            have hblk_a0 := isBlackEven_step_down hk I ha₀0 ha₀m (a' := a₀ + (k : ℤ)) (b := b₀ + 1)
              (by rw [abs_le]; omega) (isBlackEven_of_le hk I (by omega : (b₀ + 1) + 1 ≤ y) hblk)
            rw [ha₀_b0 (b₀ + 1)] at hblk_a0
            split_ifs at hblk_a0 with ha₀z
            · have := ha₀_z_b0 ha₀z; omega
            · omega,
           fun hy_le ↦ isBlackEven_of_le hk I hy_le hup'⟩
        have hres := hstep_rec .up (by have := hup'.2.1; simp; omega) hrt_up
          (fun _ _ _ h ↦ by cases h) (fun h ↦ by cases h)
          (fun x hx1 hx2 y ↦ by
            simpa [stepInteriorOffset] using hcol_mid x hx1 (by simp at hx2; omega) y)
          (fun y ↦ by simpa using hcol_end y)
        have hq_fuel := phiStepsAuxGen_fuel_irrel m k black hblk_range hk n
          ((m + 1 - (a₀ + k)).toNat + 1) (a₀ + k) (b₀ + 1) (by have := hup'.2.1; omega) (by omega)
        dsimp only at hres
        simp only [BallotStep.twiceDx_up, BallotStep.dy_up,
          Nat.mul_div_right _ zero_lt_two] at hres
        rwa [← hq_fuel] at hres
      · have hbound_ℓ : 1 ≤ ℓ ∧ ℓ < 2 * k := ⟨hℓ1, hℓ_lt⟩
        simp only [Bool.eq_false_iff.mpr hup, Bool.false_eq_true, ↓reduceIte, hbound_ℓ, and_self,
          ↓reduceDIte]
        have hnot_up : ¬ isBlackEven I (a₀ + (k : ℤ)) (b₀ + 1) :=
          fun h ↦ hup ((hblack_iff _ _).mpr h)
        have hrt_horiz : b₀ + (BallotStep.horiz ℓ hℓ1 hℓ_lt).dy ≤ -2 →
            a₀ + ((BallotStep.horiz ℓ hℓ1 hℓ_lt : BallotStep (2 * k)).twiceDx / 2 : ℕ) +
              (k : ℤ) * (-(b₀ + (BallotStep.horiz ℓ hℓ1 hℓ_lt).dy) - 1) ≤ m + 1 := fun hlt ↦ by
          simp only [BallotStep.twiceDx_horiz, BallotStep.dy_horiz, add_zero,
            Nat.mul_div_right _ zero_lt_two] at hlt ⊢
          have hrt₀ := hrt hlt; set xstar : ℤ := m + 1 - (k : ℤ) * (-b₀ - 1)
          have hk_neg : 1 ≤ (k : ℤ) * (-b₀ - 1) := by nlinarith
          have ha₀_lt : a₀ < xstar := (lt_or_eq_of_le hrt₀).elim (by omega) fun _ ↦
            False.elim (hnot_up (isBlackEven_of_coord_neg_right_tail hk I (x := a₀ + (k : ℤ))
              (b := b₀ + 1) (by omega) (by nlinarith) (by omega) (by nlinarith)))
          have hxstar_blk := isBlackEven_of_coord_neg_right_tail hk I (x := xstar) (b := b₀)
            (by omega) (by omega) (by omega) (by omega)
          by_cases hx_near : xstar < a₀ + 2 * (k : ℤ)
          · have hj_le : ℓ ≤ (xstar - a₀).toNat := by
              by_contra hgt_j
              exact hmin (xstar - a₀).toNat (by omega) (by omega)
                (by rwa [show a₀ + ((xstar - a₀).toNat : ℤ) = xstar by omega])
            omega
          · omega
        have hcol_mid : ∀ x : ℤ, a₀ < x → x < a₀ + (ℓ : ℤ) → ∀ y : ℤ,
            isBlackEven I x y ↔ y ≤ b₀ - 1 := fun x hxlo hxhi y ↦
          ⟨fun hblk ↦ by
            by_contra hgt
            exact hmin (x - a₀).toNat (by omega) (by omega) (by
              rw [show a₀ + ((x - a₀).toNat : ℤ) = x by omega]
              exact isBlackEven_of_le hk I (by omega) hblk),
           fun hy_le ↦ isBlackEven_of_le hk I hy_le (by
            by_cases hx_le_k : x ≤ a₀ + k
            · exact isBlackEven_of_pref_step hk I ha₀_b0 (by omega) (by have := hℓ_blk.2.1; omega)
                hxlo hx_le_k ha₀_z_b0
            · exact isBlackEven_step_down hk I (by omega) (by have := hℓ_blk.2.1; omega)
                (a' := a₀ + (ℓ : ℤ)) (by rw [abs_le]; omega)
                (by simpa [sub_add_cancel] using hℓ_blk))⟩
        have hcol_end : ∀ y : ℤ, isBlackEven I (a₀ + (ℓ : ℤ)) y ↔ y ≤ b₀ := fun y ↦
          ⟨fun hblk ↦ by
            by_contra hgt
            have hblk1 := isBlackEven_of_le hk I (by omega : b₀ + 1 ≤ y) hblk
            rcases lt_trichotomy ℓ k with hlt_k | rfl | hgt_k
            · exact hnot_up_mid (a₀ + (ℓ : ℤ)) (by omega) (by omega) hblk1
            · exact hnot_up hblk1
            · exact hmin k hk hgt_k (isBlackEven_step_down hk I (by omega)
                (by have := hℓ_blk.2.1; omega) (a' := a₀ + (ℓ : ℤ)) (by rw [abs_le]; omega) hblk1),
           fun hy_le ↦ isBlackEven_of_le hk I hy_le hℓ_blk⟩
        have hres := hstep_rec (.horiz ℓ hℓ1 hℓ_lt) (by have := hℓ_blk.2.1; simp; omega)
          hrt_horiz (fun _ _ _ _ ↦ hnot_up) (fun h ↦ by cases h)
          (fun x hx1 hx2 y ↦ by
            simpa [stepInteriorOffset, sub_eq_add_neg] using
              hcol_mid x hx1 (by simp at hx2; omega) y)
          (fun y ↦ by simpa using hcol_end y)
        have hq_fuel := phiStepsAuxGen_fuel_irrel m k black hblk_range hk n
          ((m + 1 - (a₀ + ℓ)).toNat + 1) (a₀ + ℓ) b₀ (by have := hℓ_blk.2.1; omega) (by omega)
        simpa [BallotStep.twiceDx_horiz, BallotStep.dy_horiz, hq_fuel] using hres

/-- Unified black-coloring characterization for `phiSteps` on `[0, x_end]` with right-tail bound
and greedy termination conditions. -/
theorem isBlackEven_iff_le_cutoff {m k : ℕ} (hk : 1 ≤ k) (I : NiceCoordIdeal (2 * m) (2 * k)) :
    (twiceLen (phiSteps m k I) / 2 ≤ m + 1) ∧
    (pathHeight (phiSteps m k I) ≤ -2 →
      (twiceLen (phiSteps m k I) / 2 : ℕ) + (k : ℤ) * (-pathHeight (phiSteps m k I) - 1) ≤
        m + 1) ∧
    (∀ a b : ℤ, 0 ≤ a → a ≤ (twiceLen (phiSteps m k I) / 2 : ℕ) →
      (isBlackEven I a b ↔ b ≤ evenBlackCutoff (phiSteps m k I) a)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < 2 * k →
      ¬ isBlackEven I ((twiceLen (phiSteps m k I) / 2 : ℕ) + (ℓ : ℤ))
        (pathHeight (phiSteps m k I))) ∧
    ¬ isBlackEven I ((twiceLen (phiSteps m k I) / 2 : ℕ) + (k : ℤ))
      (pathHeight (phiSteps m k I) - 1) := by
  have hinv0 : ∀ x y : ℤ, 0 ≤ x → x ≤ 0 →
      (isBlackEven I x y ↔ y ≤ evenBlackCutoff ([] : List (BallotStep (2 * k))) x) := by
    intro x y hx0 hxle; obtain rfl : x = 0 := by omega
    rw [evenBlackCutoff_nonpos [] le_rfl, isBlackEven_zero_iff]; omega
  have hphi_eq : phiSteps m k I =
      phiStepsAuxGen k (fun x y ↦ decide (isBlackEven I x y)) 0 0 ((m + 1 - 0 : ℤ).toNat + 1) := by
    change phiStepsAux m k I 0 0 (m + 1) = _; exact phiStepsAux_eq_unfolded hk I 0 0 (by omega)
  have hmain := phiStepsAuxGen_inv hk I (fun x y ↦ decide (isBlackEven I x y))
    (fun _ _ ↦ decide_eq_true_iff) (m + 1) [] 0 0 (by omega) le_rfl (by omega)
    (by simp) (by simp) (isGreedyPrefix_nil I) (fun h ↦ by omega) hinv0
  dsimp only at hmain
  rw [← show ((m + 1 - 0 : ℤ).toNat + 1) = m + 1 + 1 by omega, ← hphi_eq] at hmain
  rcases hmain with ⟨h1, hrt, h2, h3, h4⟩
  exact ⟨by omega, by simpa using hrt, fun a b ha0 ha ↦ by simpa using h2 a b ha0 (by omega),
    by simpa using h3, by simpa using h4⟩

/-! ### Piecewise-Linear Polygonal Ordinate and Coloring Above/Below $\varphi(I)$ -/

/-- Piecewise-linear ordinate $y(x) \in \mathbb{Q}$ of the polygonal path starting from $(0, 0)$. -/
def evenPathEvalY {k : ℕ} : List (BallotStep (2 * k)) → ℚ → ℚ
  | [], _ => 0
  | s :: rest, x =>
    if x ≤ s.dx then (s.dy : ℚ) * (x / s.dx) else (s.dy : ℚ) + evenPathEvalY rest (x - s.dx)

/-- Evaluation of `evenPathEvalY` on the empty step list. -/
@[simp, grind =] theorem evenPathEvalY_nil {k : ℕ} (x : ℚ) :
    evenPathEvalY ([] : List (BallotStep (2 * k))) x = 0 := rfl

/-- Recursive step equation for `evenPathEvalY`. -/
theorem evenPathEvalY_cons {k : ℕ} (s : BallotStep (2 * k))
    (rest : List (BallotStep (2 * k))) (x : ℚ) :
    evenPathEvalY (s :: rest) x =
      if x ≤ s.dx then (s.dy : ℚ) * (x / s.dx)
      else (s.dy : ℚ) + evenPathEvalY rest (x - s.dx) := rfl

/-- Evaluation of `evenPathEvalY` at horizontal coordinate `0`. -/
@[simp, grind =] theorem evenPathEvalY_zero {k : ℕ} (steps : List (BallotStep (2 * k))) :
    evenPathEvalY steps 0 = 0 := by
  cases steps with
  | nil => rfl
  | cons s _ =>
    have hdx_nonneg : (0 : ℚ) ≤ s.dx := by
      rw [BallotStep.dx_def]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    simp [evenPathEvalY_cons, hdx_nonneg]

/-- `evenPathEvalY` agrees with exact lattice vertex heights at every vertex of `pathVertices`. -/
theorem evenPathEvalY_vertex {k : ℕ} (hk : 1 ≤ k) (steps : List (BallotStep (2 * k))) {i : ℕ}
    (hi : i ≤ steps.length) :
    evenPathEvalY steps ((twiceLen (steps.take i) : ℚ) / 2) = (pathHeight (steps.take i) : ℚ) := by
  induction steps generalizing i with
  | nil => simp
  | cons s rest ih =>
    rcases i with _ | j; · simp
    simp only [List.length_cons] at hi
    simp only [List.take_succ_cons, twiceLen_cons, pathHeight_cons, Int.cast_add]
    have hdx_pos : 0 < s.twiceDx := BallotStep.twiceDx_pos (by omega) s
    have hs_dx : s.dx = (s.twiceDx : ℚ) / 2 := BallotStep.dx_def s
    rcases j with _ | j'
    · simp only [List.take_zero, twiceLen_nil, add_zero, pathHeight_nil, Int.cast_zero]
      rw [evenPathEvalY_cons, ← hs_dx, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        div_self (by rw [hs_dx]; linarith [Nat.cast_pos (α := ℚ) |>.mpr hdx_pos]), mul_one]
    · rcases rest with _ | ⟨s', rest'⟩; · simp at hi
      have hdx'_pos : 0 < s'.twiceDx := BallotStep.twiceDx_pos (by omega) s'
      have hrest_pos : (0 : ℚ) < (twiceLen ((s' :: rest').take (j' + 1)) : ℚ) :=
        Nat.cast_pos.mpr (by simp only [List.take_succ_cons, twiceLen_cons]; omega)
      have hgt : s.dx < ((s.twiceDx + twiceLen ((s' :: rest').take (j' + 1)) : ℕ) : ℚ) / 2 := by
        rw [hs_dx, Nat.cast_add]; linarith
      rw [evenPathEvalY_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt)),
        show ((s.twiceDx + twiceLen ((s' :: rest').take (j' + 1)) : ℕ) : ℚ) / 2 - s.dx =
          (twiceLen ((s' :: rest').take (j' + 1)) : ℚ) / 2 by rw [hs_dx, Nat.cast_add]; ring,
        ih (by omega)]

private theorem mem_tail_pathVertices_iff {K : ℕ} (steps : List (BallotStep K)) (pt : ℚ × ℤ) :
    pt ∈ (pathVertices steps).tail ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ steps.length ∧
        pt = ((twiceLen (steps.take i) : ℚ) / 2, pathHeight (steps.take i)) := by
  rw [List.mem_iff_getElem]; refine ⟨fun ⟨j, hj, hpt⟩ ↦ ?_, fun ⟨i, hi1, hile, hpt⟩ ↦ ?_⟩
  · rw [List.length_tail, length_pathVertices] at hj
    rw [List.getElem_tail, getElem_pathVertices steps (j + 1)
      (by rw [length_pathVertices]; omega)] at hpt
    exact ⟨j + 1, by omega, by omega, hpt.symm⟩
  · rcases i with _ | j; · omega
    subst hpt; refine ⟨j, by rw [List.length_tail, length_pathVertices]; omega, ?_⟩
    rw [List.getElem_tail, getElem_pathVertices steps (j + 1) (by rw [length_pathVertices]; omega)]
private theorem step_dx_eq_half_cast {k : ℕ} (s : BallotStep (2 * k)) :
    s.dx = ((s.twiceDx / 2 : ℕ) : ℚ) := by
  rw [BallotStep.dx_def]
  have heq : s.twiceDx = 2 * (s.twiceDx / 2) := by have := step_twiceDx_mod_two_even s; omega
  conv_lhs => rw [heq]
  push_cast; ring
private theorem mem_tail_pathVertices_cons_even_iff {k : ℕ} (s : BallotStep (2 * k))
    (rest : List (BallotStep (2 * k))) (a b : ℤ) :
    (((a : ℚ), b) ∈ (pathVertices (s :: rest)).tail) ↔
      (a = (s.twiceDx / 2 : ℕ) ∧ b = s.dy) ∨
        (((a - (s.twiceDx / 2 : ℕ) : ℤ) : ℚ), b - s.dy) ∈ (pathVertices rest).tail := by
  rw [mem_tail_pathVertices_iff, mem_tail_pathVertices_iff]
  have hdx_q : (s.twiceDx : ℚ) / 2 = ((s.twiceDx / 2 : ℕ) : ℚ) := by
    rw [← BallotStep.dx_def, step_dx_eq_half_cast]
  refine ⟨fun ⟨i, hi1, hile, hpt⟩ ↦ ?_, ?_⟩
  · simp only [List.length_cons] at hile; rcases eq_or_lt_of_le hi1 with rfl | hgt
    · simp only [List.take_succ_cons, List.take_zero, twiceLen_cons, twiceLen_nil, add_zero,
        pathHeight_cons, pathHeight_nil, Prod.mk.injEq] at hpt
      exact Or.inl ⟨Int.cast_injective ((hpt.1.trans hdx_q).trans
        (Int.cast_natCast (R := ℚ) (s.twiceDx / 2)).symm), hpt.2⟩
    · refine Or.inr ⟨i - 1, by omega, by omega, ?_⟩
      have hi_eq : (s :: rest).take i = s :: rest.take (i - 1) := by
        cases i with | zero => omega | succ _ => simp
      rw [hi_eq, twiceLen_cons, pathHeight_cons, Prod.mk.injEq] at hpt; ext
      · dsimp only; have hq := hpt.1; rw [Nat.cast_add, add_div, hdx_q] at hq
        simp only [Int.cast_sub, Int.cast_natCast]; linarith
      · dsimp only; omega
  · rintro (⟨rfl, rfl⟩ | ⟨j, hj1, hjle, hpt⟩)
    · exact ⟨1, le_rfl, by simp, by
        simp only [List.take_succ_cons, List.take_zero, twiceLen_cons, twiceLen_nil, add_zero,
          pathHeight_cons, pathHeight_nil, Int.cast_natCast, hdx_q]⟩
    · refine ⟨j + 1, by omega, by simp; omega, ?_⟩
      simp only [List.take_succ_cons, twiceLen_cons, pathHeight_cons]; rw [Prod.mk.injEq] at hpt ⊢
      have hq := hpt.1; simp only [Int.cast_sub, Int.cast_natCast] at hq
      exact ⟨by rw [Nat.cast_add, add_div, hdx_q]; linarith, by omega⟩
private theorem pos_of_mem_tail_pathVertices_even {k : ℕ} (hk : 1 ≤ k)
    {steps : List (BallotStep (2 * k))} {a b : ℤ}
    (hmem : (((a : ℚ), b) ∈ (pathVertices steps).tail)) : 0 < a := by
  obtain ⟨i, hi1, hile, hpt⟩ := (mem_tail_pathVertices_iff steps _).mp hmem
  rcases steps with _ | ⟨s, rest⟩; · simp at hile; omega
  rcases i with _ | j; · omega
  simp only [List.take_succ_cons, twiceLen_cons, Prod.mk.injEq] at hpt
  have hdx : 0 < s.twiceDx := BallotStep.twiceDx_pos (by omega) s
  have hpos : (0 : ℚ) < (s.twiceDx + twiceLen (rest.take j) : ℕ) := Nat.cast_pos.mpr (by omega)
  exact Int.cast_pos.mp (by rw [hpt.1]; linarith)
private theorem evenBlackCutoffFrom_shift {k : ℕ} (steps : List (BallotStep (2 * k)))
    (x₀ y₀ d h a : ℤ) (hlo : x₀ < a) (hhi : a ≤ x₀ + (twiceLen steps / 2 : ℕ)) :
    evenBlackCutoffFrom (x₀ + d) (y₀ + h) steps (a + d) =
      h + evenBlackCutoffFrom x₀ y₀ steps a := by
  induction steps generalizing x₀ y₀ with
  | nil => simp at hhi; omega
  | cons s rest ih =>
    rw [twiceLen_cons_div_two, Nat.cast_add] at hhi
    rw [evenBlackCutoffFrom_cons, evenBlackCutoffFrom_cons]; dsimp only
    rcases lt_trichotomy a (x₀ + (s.twiceDx / 2 : ℕ)) with hlt | rfl | hgt
    · simp only [show a + d < x₀ + d + (s.twiceDx / 2 : ℕ) by omega, hlt, ↓reduceIte]
      cases s <;> dsimp only <;> omega
    · simp only [show x₀ + (s.twiceDx / 2 : ℕ) + d = x₀ + d + (s.twiceDx / 2 : ℕ) by omega,
        lt_irrefl, ↓reduceIte]; omega
    · simp only [show ¬ a + d < x₀ + d + (s.twiceDx / 2 : ℕ) by omega,
        show a + d ≠ x₀ + d + (s.twiceDx / 2 : ℕ) by omega,
        show ¬ a < x₀ + (s.twiceDx / 2 : ℕ) by omega,
        show a ≠ x₀ + (s.twiceDx / 2 : ℕ) by omega, ↓reduceIte]
      rw [show x₀ + d + (s.twiceDx / 2 : ℕ) = x₀ + (s.twiceDx / 2 : ℕ) + d by omega,
        show y₀ + h + s.dy = y₀ + s.dy + h by omega]
      exact ih (x₀ + (s.twiceDx / 2 : ℕ)) (y₀ + s.dy) hgt (by omega)

/-- Comparison between an integer height `b`, `evenPathEvalY`, and `evenBlackCutoff`. -/
theorem evenPathEvalY_cutoff_rel {k : ℕ} (hk : 1 ≤ k) (steps : List (BallotStep (2 * k))) :
    ∀ {a b : ℤ}, 0 ≤ a → a ≤ (twiceLen steps / 2 : ℕ) →
      (((b : ℚ) = evenPathEvalY steps (a : ℚ) →
          (b ≤ evenBlackCutoff steps a ↔ (((a : ℚ), b) ∈ (pathVertices steps).tail))) ∧
        (evenPathEvalY steps (a : ℚ) < (b : ℚ) → ¬ b ≤ evenBlackCutoff steps a) ∧
        ((b : ℚ) < evenPathEvalY steps (a : ℚ) → b ≤ evenBlackCutoff steps a)) := by
  have hzero : ∀ (st : List (BallotStep (2 * k))) (b : ℤ),
      (((b : ℚ) = evenPathEvalY st ((0 : ℤ) : ℚ) →
          (b ≤ evenBlackCutoff st 0 ↔ ((((0 : ℤ) : ℚ), b) ∈ (pathVertices st).tail))) ∧
        (evenPathEvalY st ((0 : ℤ) : ℚ) < (b : ℚ) → ¬ b ≤ evenBlackCutoff st 0) ∧
        ((b : ℚ) < evenPathEvalY st ((0 : ℤ) : ℚ) → b ≤ evenBlackCutoff st 0)) := fun st b ↦ by
    simp only [Int.cast_zero, evenPathEvalY_zero, evenBlackCutoff_nonpos _ le_rfl]
    exact ⟨fun hb ↦ by
      obtain rfl : b = 0 := Int.cast_eq_zero.mp hb
      exact ⟨by omega, fun hmem ↦ by
        have := pos_of_mem_tail_pathVertices_even hk (a := 0) (b := 0) (by simpa using hmem)
        omega⟩,
      fun hb ↦ by have := Int.cast_pos.mp hb; omega,
      fun hb ↦ by have := Int.cast_lt_zero.mp hb; omega⟩
  induction steps with
  | nil =>
    intro a b h0 hle; simp only [twiceLen_nil, Nat.zero_div, CharP.cast_eq_zero] at hle
    obtain rfl : a = 0 := by omega
    exact hzero [] b
  | cons s rest ih =>
    intro a b h0 hle; rcases eq_or_lt_of_le h0 with rfl | hpos; · exact hzero (s :: rest) b
    have hd_pos : 0 < s.twiceDx / 2 := step_half_dx_pos hk s
    have hs_dx : s.dx = ((s.twiceDx / 2 : ℕ) : ℚ) := step_dx_eq_half_cast s
    rcases lt_trichotomy a (s.twiceDx / 2 : ℕ) with hlt | rfl | hgt
    · have hx_lt_dx : (a : ℚ) < s.dx := by
        rw [hs_dx, ← Int.cast_natCast]; exact Int.cast_lt.mpr hlt
      have hdx_pos_q : (0 : ℚ) < s.dx := by rw [hs_dx]; exact Nat.cast_pos.mpr hd_pos
      rw [evenPathEvalY_cons, ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hx_lt_dx) h),
        show evenBlackCutoff (s :: rest) a = stepInteriorOffset s by
          simp only [evenBlackCutoff, show ¬ a ≤ 0 by omega, ↓reduceIte, evenBlackCutoffFrom_cons,
            zero_add, hlt]; cases s <;> rfl]
      have hnot_tail : (((a : ℚ), b) ∉ (pathVertices (s :: rest)).tail) := by
        rw [mem_tail_pathVertices_cons_even_iff]; rintro (⟨_, _⟩ | hmem)
        · omega
        · have := pos_of_mem_tail_pathVertices_even hk hmem; omega
      have hratio_pos : (0 : ℚ) < (a : ℚ) / s.dx := div_pos (Int.cast_pos.mpr hpos) hdx_pos_q
      have hratio_lt : (a : ℚ) / s.dx < 1 := by
        have hmul := mul_lt_mul_of_pos_right hx_lt_dx (inv_pos.mpr hdx_pos_q)
        rwa [← div_eq_mul_inv, mul_inv_cancel₀ (ne_of_gt hdx_pos_q)] at hmul
      have hunit : ∀ (d : ℤ) (y : ℚ), (d : ℚ) < y → y < ((d + 1 : ℤ) : ℚ) →
          ((b : ℚ) = y → (b ≤ d ↔ ((a : ℚ), b) ∈ (pathVertices (s :: rest)).tail)) ∧
          (y < (b : ℚ) → ¬ b ≤ d) ∧ ((b : ℚ) < y → b ≤ d) := fun d y hlo hhi ↦
        ⟨fun hb ↦ by
          have := Int.cast_lt.mp (hb ▸ hlo); have := Int.cast_lt.mp (hb.symm ▸ hhi); omega,
         fun hb ↦ by have := Int.cast_lt.mp (lt_trans hlo hb); omega,
         fun hb ↦ by have := Int.cast_lt.mp (lt_trans hb hhi); omega⟩
      cases s with
      | up =>
        simp only [BallotStep.dy_up, Int.cast_one, one_mul, stepInteriorOffset]
        exact hunit 0 _ (by simpa using hratio_pos) (by simpa using hratio_lt)
      | down =>
        simp only [BallotStep.dy_down, Int.cast_neg, Int.cast_one, neg_one_mul,
          stepInteriorOffset]
        exact hunit (-1) _ (by push_cast; linarith) (by push_cast; linarith)
      | horiz ℓ hp hl =>
        simp only [BallotStep.dy_horiz, Int.cast_zero, zero_mul, stepInteriorOffset]
        exact ⟨fun hb ↦ by
          obtain rfl : b = 0 := Int.cast_eq_zero.mp hb
          exact ⟨by omega, fun hm ↦ False.elim (hnot_tail hm)⟩,
          fun hb ↦ by have := Int.cast_pos.mp hb; omega,
          fun hb ↦ by have := Int.cast_lt_zero.mp hb; omega⟩
    · have hx_eq : (((s.twiceDx / 2 : ℕ) : ℤ) : ℚ) = s.dx := by rw [hs_dx, Int.cast_natCast]
      rw [hx_eq, evenPathEvalY_cons, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        div_self (by rw [hs_dx]; exact ne_of_gt (Nat.cast_pos.mpr hd_pos)), mul_one,
        show evenBlackCutoff (s :: rest) (s.twiceDx / 2 : ℕ) = s.dy by
          simp only [evenBlackCutoff, show ¬ ((s.twiceDx / 2 : ℕ) : ℤ) ≤ 0 by omega,
            ↓reduceIte, evenBlackCutoffFrom_cons, zero_add, lt_irrefl]]
      exact ⟨fun hb ↦ by
        obtain rfl : b = s.dy := Int.cast_injective hb
        refine ⟨fun _ ↦ ?_, fun _ ↦ le_rfl⟩
        rw [← hx_eq, mem_tail_pathVertices_cons_even_iff]; exact Or.inl ⟨rfl, rfl⟩,
        fun hb ↦ by have := Int.cast_lt.mp hb; omega,
        fun hb ↦ by have := Int.cast_lt.mp hb; omega⟩
    · rw [twiceLen_cons_div_two, Nat.cast_add] at hle
      have hx_gt : ¬ (a : ℚ) ≤ s.dx := by
        rw [hs_dx, ← Int.cast_natCast]; linarith [Int.cast_lt (R := ℚ) |>.mpr hgt]
      rw [evenPathEvalY_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_gt),
        show (a : ℚ) - s.dx = ((a - (s.twiceDx / 2 : ℕ) : ℤ) : ℚ) by
          rw [hs_dx, Int.cast_sub, Int.cast_natCast],
        show evenBlackCutoff (s :: rest) a =
            s.dy + evenBlackCutoff rest (a - (s.twiceDx / 2 : ℕ)) by
          simp only [evenBlackCutoff, show ¬ a ≤ 0 by omega,
            show ¬ a - (s.twiceDx / 2 : ℕ) ≤ 0 by omega, ↓reduceIte, evenBlackCutoffFrom_cons,
            zero_add, show ¬ a < (s.twiceDx / 2 : ℕ) by omega,
            show a ≠ (s.twiceDx / 2 : ℕ) by omega]
          simpa [sub_add_cancel] using evenBlackCutoffFrom_shift rest 0 0 (s.twiceDx / 2 : ℕ) s.dy
            (a - (s.twiceDx / 2 : ℕ)) (by omega) (by omega),
        mem_tail_pathVertices_cons_even_iff]
      have hih := ih (a := a - (s.twiceDx / 2 : ℕ)) (b := b - s.dy) (by omega) (by omega)
      exact ⟨fun hb ↦ by
        have h1 := hih.1 (by rw [Int.cast_sub b s.dy]; linarith)
        exact ⟨fun _ ↦ Or.inr (h1.mp (by omega)),
          fun hmem ↦ hmem.elim (fun ⟨_, _⟩ ↦ by omega) (fun hm ↦ by have := h1.mpr hm; omega)⟩,
        fun hb ↦ by have := hih.2.1 (by rw [Int.cast_sub b s.dy]; linarith); omega,
        fun hb ↦ by have := hih.2.2 (by rw [Int.cast_sub b s.dy]; linarith); omega⟩

/-- Every integer grid point `(a, b)` strictly above `phiSteps m k I` on `[0, x_end]` is white. -/
theorem lemphi3_white_above {m k : ℕ} (hk : 1 ≤ k) (I : NiceCoordIdeal (2 * m) (2 * k))
    {a b : ℤ} (ha0 : 0 ≤ a) (ha_le : a ≤ (twiceLen (phiSteps m k I) / 2 : ℕ))
    (habove : evenPathEvalY (phiSteps m k I) (a : ℚ) < (b : ℚ)) : ¬ isBlackEven I a b := by
  rw [(isBlackEven_iff_le_cutoff hk I).2.2.1 a b ha0 ha_le]
  exact (evenPathEvalY_cutoff_rel hk (phiSteps m k I) ha0 ha_le).2.1 habove

/-- Every integer grid point `(a, b)` strictly below `phiSteps m k I` on `[0, x_end]` is black. -/
theorem lemphi3_black_below {m k : ℕ} (hk : 1 ≤ k) (I : NiceCoordIdeal (2 * m) (2 * k))
    {a b : ℤ} (ha0 : 0 ≤ a) (ha_le : a ≤ (twiceLen (phiSteps m k I) / 2 : ℕ))
    (hbelow : (b : ℚ) < evenPathEvalY (phiSteps m k I) (a : ℚ)) : isBlackEven I a b := by
  rw [(isBlackEven_iff_le_cutoff hk I).2.2.1 a b ha0 ha_le]
  exact (evenPathEvalY_cutoff_rel hk (phiSteps m k I) ha0 ha_le).2.2 hbelow

/-- Geometric coloring dichotomy above and below `phiSteps m k I` on `[0, x_end]`. -/
theorem lemphi3 {m k : ℕ} (hk : 1 ≤ k) (I : NiceCoordIdeal (2 * m) (2 * k))
    {a b : ℤ} (ha0 : 0 ≤ a) (ha_le : a ≤ (twiceLen (phiSteps m k I) / 2 : ℕ)) :
    (evenPathEvalY (phiSteps m k I) (a : ℚ) < (b : ℚ) → ¬ isBlackEven I a b) ∧
      ((b : ℚ) < evenPathEvalY (phiSteps m k I) (a : ℚ) → isBlackEven I a b) :=
  ⟨lemphi3_white_above hk I ha0 ha_le, lemphi3_black_below hk I ha0 ha_le⟩

/-! ### Endpoint Dichotomy, Forward Map `phiMap`, and Coloring on and Right of $\varphi(I)$ -/

/-- When $1 \le k \le m + 1$, `phiSteps m k I` starts with a horizontal or downward step. -/
theorem phiSteps_starts_nonUp {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) :
    ∃ s ∈ (phiSteps m k I).head?, s ≠ BallotStep.up := by
  have hnot_up : ¬ isBlackEven I (k : ℤ) 1 := fun hblk ↦ by
    rcases (isBlackEven_iff_nonneg I (a := (k : ℤ)) (b := 1) (by omega)).mp hblk with
      ⟨_, _, hmem, _⟩
    rcases (mem_coordPosetSet_two_mul_iff hk).mp hmem with ⟨_, h1, _⟩ | ⟨hbneg, _⟩ <;> omega
  change ∃ s ∈ (phiStepsAuxGen k (fun x y ↦ decide (isBlackEven I x y)) 0 0 (m + 1)).head?,
    s ≠ BallotStep.up
  rw [phiStepsAuxGen_succ]
  cases hfind : (List.range' 1 (2 * k - 1)).find?
      (fun (ℓ : ℕ) ↦ decide (isBlackEven I (0 + (ℓ : ℤ)) 0)) with
  | some ℓ =>
    dsimp only; have hmem := (find?_range'_one_eq_some_iff _ _ _).mp hfind
    have hℓ_bound : 1 ≤ ℓ ∧ ℓ < 2 * k := ⟨hmem.1, by omega⟩
    have hup : decide (isBlackEven I (0 + (k : ℤ)) (0 + 1)) = false := by
      rw [Bool.eq_false_iff, ne_eq, decide_eq_true_eq]; simpa using hnot_up
    simp only [hup, Bool.false_eq_true, ↓reduceIte, hℓ_bound, and_self, ↓reduceDIte,
      List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left']; nofun
  | none =>
    dsimp only; have hdown : decide (isBlackEven I (0 + (k : ℤ)) (0 - 1)) = true :=
      decide_eq_true_eq.mpr (isBlackEven_of_coord_nonneg_le_zero hk I (by omega) (by omega)
        (by omega))
    simp only [hdown, ↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq,
      exists_eq_left']; nofun
private theorem phiSteps_ne_nil_and_pos {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) :
    phiSteps m k I ≠ [] ∧ 1 ≤ twiceLen (phiSteps m k I) / 2 := by
  obtain ⟨s, hs, _⟩ := phiSteps_starts_nonUp hk hkm I
  rcases h : phiSteps m k I with _ | ⟨s', _⟩; · simp [h] at hs
  exact ⟨by simp, by rw [twiceLen_cons_div_two]; have := step_half_dx_pos hk s'; omega⟩

private theorem phiSteps_endpoint_dichotomy_of_ne_nil {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) (hsteps_ne : phiSteps m k I ≠ []) :
    (pathHeight (phiSteps m k I) = 0 ∧
      ∃ i : Fin (k - 1), twiceLen (phiSteps m k I) = 2 * (m - i.1)) ∨
    (pathHeight (phiSteps m k I) = -1 ∧ twiceLen (phiSteps m k I) = 2 * (m + 1)) := by
  have hinv := isBlackEven_iff_le_cutoff hk I
  set steps := phiSteps m k I; set xend : ℕ := twiceLen steps / 2; set yend : ℤ := pathHeight steps
  have hxend_le : xend ≤ m + 1 := hinv.1
  have hrt_end := hinv.2.1; have hno_horiz := hinv.2.2.2.1; have hno_down := hinv.2.2.2.2
  have hlen_even : twiceLen steps % 2 = 0 := twiceLen_mod_two_even steps
  have hend_blk : isBlackEven I (xend : ℤ) yend :=
    (hinv.2.2.1 (xend : ℤ) yend (by omega) le_rfl).mpr
      (by rw [evenBlackCutoff_end_eq hk steps hsteps_ne])
  have hyend_le_zero : yend ≤ 0 := by
    by_contra hpos
    rcases (isBlackEven_iff_nonneg I (a := (xend : ℤ)) (b := yend) (by omega)).mp hend_blk with
      ⟨_, _, hmem, hI⟩
    rcases (mem_coordPosetSet_two_mul_iff hk).mp hmem with ⟨_, h1, h2⟩ | ⟨hbneg, _⟩; swap; · omega
    have : (1 : ℤ) * (k : ℤ) ≤ (k : ℤ) * yend := by nlinarith
    have hmul : (k : ℤ) * (yend - 1) = (k : ℤ) * yend - k := by ring
    have hmem_new : (((((xend : ℤ) + k : ℤ) : ℚ), yend - 1)) ∈ coordPosetSet (2 * m) (2 * k) :=
      (mem_coordPosetSet_two_mul_iff hk).mpr (Or.inl ⟨by omega, by omega, by omega⟩)
    have hstep := coordStep_even_of_abs_le hmem_new hmem (by rw [abs_le]; omega)
      (Or.inl ⟨by omega, by omega⟩)
    exact hno_down ((isBlackEven_iff_nonneg I (b := yend - 1) (by omega)).mpr
      ⟨by omega, by omega, hmem_new, I.1.lower (.single hstep) hI⟩)
  have hyend_ge_neg_one : -1 ≤ yend := by
    by_contra hlt; have hrt_x := hrt_end (by omega)
    have hx_plus_k : (xend : ℤ) + (k : ℤ) ≤ m + 1 := by
      have : (k : ℤ) * 1 ≤ (k : ℤ) * (-yend - 1) := by nlinarith
      omega
    have hnot_blk : ¬ isBlackEven I ((xend : ℤ) + k) (yend - 1) := hno_down
    rw [isBlackEven_iff_neg I (b := yend - 1) (by omega)] at hnot_blk; push Not at hnot_blk
    obtain ⟨hmem', huI'⟩ := hnot_blk (by omega) hx_plus_k
    rcases (mem_coordPosetSet_two_mul_iff hk).mp hmem' with ⟨hb0, _⟩ | ⟨_, h1', h2'⟩; · omega
    have hmul1 : (k : ℤ) * (-(yend - 1)) = (k : ℤ) * (-yend) + k := by ring
    have hmul2 : (k : ℤ) * (-(yend - 1) - 1) = (k : ℤ) * (-yend) := by ring
    have : (k : ℤ) * (-yend - 1) ≤ (k : ℤ) * (-yend) := by nlinarith
    have hmem_x : (((xend : ℤ) : ℚ), yend) ∈ coordPosetSet (2 * m) (2 * k) :=
      (mem_coordPosetSet_two_mul_iff hk).mpr (Or.inr ⟨by omega, by omega, by omega⟩)
    have hstep := coordStep_even_of_abs_le hmem_x hmem' (by rw [abs_le]; omega)
      (Or.inr ⟨by omega, by omega⟩)
    exact ((isBlackEven_iff_neg I (b := yend) (by omega)).mp hend_blk).2.2
      ⟨hmem_x, I.1.lower (.single hstep) huI'⟩
  rcases (show yend = 0 ∨ yend = -1 by omega) with hy0 | hy1
  · left; refine ⟨hy0, ?_⟩
    have hx_le_m : xend ≤ m := by
      by_contra hgt; have hxm : (xend : ℤ) = (m : ℤ) + 1 := by omega
      rw [hxm, hy0, isBlackEven_m_add_one_iff] at hend_blk; omega
    have hx_lo : m + 2 ≤ xend + k := by
      by_contra hlt
      have hnot_blk : ¬ isBlackEven I ((xend : ℤ) + k) (-1) := by simpa [hy0] using hno_down
      rw [isBlackEven_iff_neg I (b := -1) (by omega)] at hnot_blk; push Not at hnot_blk
      obtain ⟨hmem_v, hvI⟩ := hnot_blk (by omega) (by omega)
      obtain ⟨_, _, hmem_u, huI⟩ := (isBlackEven_iff_nonneg I (a := (xend : ℤ)) (b := 0) le_rfl).mp
        (by simpa [hy0] using hend_blk)
      apply isNiceCoordIdeal_iff.mp I.2 ⟨(((xend : ℤ) : ℚ), 0), hmem_u⟩ huI
        ⟨((((xend : ℤ) + k : ℤ) : ℚ), -1), hmem_v⟩ hvI rfl rfl
      dsimp only; rw [show ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) by push_cast; ring]; push_cast
      rw [show (xend : ℚ) - ((xend : ℚ) + (k : ℚ)) = -(k : ℚ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg k)]
    exact ⟨⟨m - xend, by omega⟩, by dsimp only; omega⟩
  · right; refine ⟨hy1, ?_⟩
    by_contra hne; by_cases hnear : m + 1 - xend < 2 * k
    · have hm_blk := (isBlackEven_m_add_one_iff I (-1)).mpr (by omega)
      have := hno_horiz (m + 1 - xend) (by omega) hnear
      rw [hy1, show (xend : ℤ) + ((m + 1 - xend : ℕ) : ℤ) = (m : ℤ) + 1 by omega] at this
      exact this hm_blk
    · have hnot_blk : ¬ isBlackEven I ((xend : ℤ) + k) (-2) := by simpa [hy1] using hno_down
      rw [isBlackEven_iff_neg I (b := -2) (by omega)] at hnot_blk; push Not at hnot_blk
      obtain ⟨hmem_v, hvI⟩ := hnot_blk (by omega) (by omega)
      rcases (mem_coordPosetSet_two_mul_iff hk).mp hmem_v with ⟨hb0, _⟩ | ⟨_, h1', h2'⟩; · omega
      have hmem_u : (((xend : ℤ) : ℚ), -1) ∈ coordPosetSet (2 * m) (2 * k) :=
        (mem_coordPosetSet_two_mul_iff hk).mpr (Or.inr ⟨by omega, by omega, by omega⟩)
      have hstep := coordStep_even_of_abs_le hmem_u hmem_v (by rw [abs_le]; omega)
        (Or.inr ⟨by omega, rfl⟩)
      have hneg :=
        (isBlackEven_iff_neg I (b := -1) (by omega)).mp (by simpa [hy1] using hend_blk)
      exact hneg.2.2 ⟨hmem_u, I.1.lower (.single hstep) hvI⟩

/-- When $1 \le k \le m + 1$, `phiSteps m k I` terminates either at height $0$ with endpoint
$m - i$ for some `i : Fin (k - 1)`, or at height $-1$ with endpoint $m + 1$. -/
theorem phiSteps_endpoint_dichotomy {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) :
    (pathHeight (phiSteps m k I) = 0 ∧
      ∃ i : Fin (k - 1), twiceLen (phiSteps m k I) = 2 * (m - i.1)) ∨
    (pathHeight (phiSteps m k I) = -1 ∧ twiceLen (phiSteps m k I) = 2 * (m + 1)) :=
  phiSteps_endpoint_dichotomy_of_ne_nil hk I (phiSteps_ne_nil_and_pos hk hkm I).1

/-- Forward map $\varphi : J(P'(2m, 2k)) \to \mathcal{Q}(m, k)$ for $1 \le k \le m + 1$. -/
noncomputable def phiMap {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) : QEvenSet m k :=
  if h0 : pathHeight (phiSteps m k I) = 0 then
    have h1 : m - twiceLen (phiSteps m k I) / 2 < k - 1 ∧
        twiceLen (phiSteps m k I) = 2 * (m - (m - twiceLen (phiSteps m k I) / 2)) := by
      rcases phiSteps_endpoint_dichotomy hk hkm I with ⟨_, j, hj⟩ | ⟨_, _⟩
      · have := j.2; omega
      · omega
    Sum.inl ⟨⟨m - twiceLen (phiSteps m k I) / 2, h1.1⟩,
      ⟨⟨phiSteps m k I, h1.2, h0⟩, phiSteps_starts_nonUp hk hkm I⟩⟩
  else
    have hend : pathHeight (phiSteps m k I) = -1 ∧ twiceLen (phiSteps m k I) = 2 * (m + 1) :=
      (phiSteps_endpoint_dichotomy hk hkm I).resolve_left fun ⟨hy0, _⟩ ↦ h0 hy0
    Sum.inr ⟨⟨phiSteps m k I, hend.2, hend.1⟩, phiSteps_starts_nonUp hk hkm I⟩

/-- The underlying step sequence of `phiMap hk hkm I` is `phiSteps m k I`. -/
@[simp, grind =] theorem qEvenSteps_phiMap {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) :
    qEvenSteps (phiMap hk hkm I) = phiSteps m k I := by dsimp only [phiMap]; split_ifs <;> rfl

/-- Two paths in `QEvenSet m k` are equal whenever their underlying step sequences agree. -/
theorem qEvenSteps_injective {m k : ℕ} : Function.Injective (@qEvenSteps m k) := by
  rintro (⟨i₁, p₁⟩ | p₁) (⟨i₂, p₂⟩ | p₂) h
  · rcases eq_or_ne k 0 with rfl | hk0; · exact i₁.elim0
    simp only [qEvenSteps_inl] at h
    have := FreeBallotPath'.twoS_pos (by omega) p₁; have := FreeBallotPath'.twoS_pos (by omega) p₂
    have : 2 * (m - i₁.1) = 2 * (m - i₂.1) := by rw [← p₁.1.twiceLen_eq, ← p₂.1.twiceLen_eq, h]
    obtain rfl : i₁ = i₂ := Fin.ext (by omega)
    exact congrArg (fun p ↦ (Sum.inl ⟨i₁, p⟩ : QEvenSet m k)) (Subtype.ext (FreeBallotPath.ext h))
  · simp only [qEvenSteps_inl, qEvenSteps_inr] at h
    have := p₁.1.height_eq.symm.trans (congrArg pathHeight h |>.trans p₂.1.height_eq); omega
  · simp only [qEvenSteps_inl, qEvenSteps_inr] at h
    have := p₁.1.height_eq.symm.trans (congrArg pathHeight h |>.trans p₂.1.height_eq); omega
  · simp only [qEvenSteps_inr] at h; exact congrArg Sum.inr (Subtype.ext (FreeBallotPath.ext h))

/-- Explicit structural well-definedness of $\varphi$ for $1 \le k \le m + 1$. -/
theorem phiMap_well_defined {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) :
    (∃ i : Fin (k - 1), twiceLen (phiSteps m k I) = 2 * (m - i.1) ∧
        pathHeight (phiSteps m k I) = 0 ∧ ∃ s ∈ (phiSteps m k I).head?, s ≠ BallotStep.up) ∨
      (twiceLen (phiSteps m k I) = 2 * (m + 1) ∧ pathHeight (phiSteps m k I) = -1 ∧
        ∃ s ∈ (phiSteps m k I).head?, s ≠ BallotStep.up) := by
  rcases hp : phiMap hk hkm I with ⟨i, p⟩ | p
  · have hs : phiSteps m k I = p.1.steps := by simpa [hp] using (qEvenSteps_phiMap hk hkm I).symm
    exact Or.inl ⟨i, hs ▸ p.1.twiceLen_eq, hs ▸ p.1.height_eq, hs ▸ p.2⟩
  · have hs : phiSteps m k I = p.1.steps := by simpa [hp] using (qEvenSteps_phiMap hk hkm I).symm
    exact Or.inr ⟨hs ▸ p.1.twiceLen_eq, hs ▸ p.1.height_eq, hs ▸ p.2⟩

/-- For $1 \le k \le m + 1$ and `I : NiceCoordIdeal (2 * m) (2 * k)`, there is a unique path
`P : QEvenSet m k` whose underlying step sequence is `phiSteps m k I`. -/
theorem lemphi1 {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1) (I : NiceCoordIdeal (2 * m) (2 * k)) :
    ∃! P : QEvenSet m k, qEvenSteps P = phiSteps m k I :=
  ⟨phiMap hk hkm I, qEvenSteps_phiMap hk hkm I,
    fun _ hP ↦ qEvenSteps_injective (hP.trans (qEvenSteps_phiMap hk hkm I).symm)⟩

/-- An integer grid point `(a, b)` lying on `phiSteps m k I` is black iff it is a step endpoint. -/
theorem lemphi2_on_path {m k : ℕ} (hk : 1 ≤ k) (I : NiceCoordIdeal (2 * m) (2 * k))
    {a b : ℤ} (ha0 : 0 ≤ a) (ha_le : a ≤ (twiceLen (phiSteps m k I) / 2 : ℕ))
    (hon : (b : ℚ) = evenPathEvalY (phiSteps m k I) (a : ℚ)) :
    isBlackEven I a b ↔ (((a : ℚ), b) ∈ (pathVertices (phiSteps m k I)).tail) := by
  rw [(isBlackEven_iff_le_cutoff hk I).2.2.1 a b ha0 ha_le]
  exact (evenPathEvalY_cutoff_rel hk (phiSteps m k I) ha0 ha_le).1 hon

/-- For $b < 0$, every integer grid point strictly right of `phiSteps m k I` with $a \le m + 1$ is
black (valid unconditionally for all `m : ℕ` and `1 ≤ k`). -/
theorem lemphi2_right_neg {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) {a b : ℤ} (hb : b < 0)
    (hgt : ((twiceLen (phiSteps m k I) / 2 : ℕ) : ℤ) < a) (ham : a ≤ (m : ℤ) + 1) :
    isBlackEven I a b := by
  have hinv := isBlackEven_iff_le_cutoff hk I
  by_cases hsteps_nil : phiSteps m k I = []
  · have hno_down := hinv.2.2.2.2
    simp only [hsteps_nil, twiceLen_nil, pathHeight_nil, Nat.zero_div, CharP.cast_eq_zero,
      zero_add, zero_sub] at hno_down
    have hm_lt_k : (m : ℤ) + 1 < (k : ℤ) := by
      by_contra hle
      exact hno_down (isBlackEven_of_coord_nonneg_le_zero hk I (by omega) (by omega) le_rfl)
    simp only [hsteps_nil, twiceLen_nil, Nat.zero_div, CharP.cast_eq_zero] at hgt
    exact isBlackEven_of_le hk I (b₂ := -1) (by omega)
      (isBlackEven_of_coord_nonneg_le_zero hk I (by omega) ham (by omega))
  · rcases phiSteps_endpoint_dichotomy_of_ne_nil hk I hsteps_nil with
        ⟨hy0, i, hi_len⟩ | ⟨_, hlen⟩
    · have hend_blk : isBlackEven I (twiceLen (phiSteps m k I) / 2 : ℕ) 0 :=
        (hinv.2.2.1 _ 0 (by omega) le_rfl).mpr
          (by rw [evenBlackCutoff_end_eq hk _ hsteps_nil, hy0])
      have hdiv : twiceLen (phiSteps m k I) / 2 = m - i.1 := by omega
      exact isBlackEven_of_le hk I (b₂ := -1) (by omega)
        (isBlackEven_step_down hk I (a := a) (a' := (twiceLen (phiSteps m k I) / 2 : ℕ))
          (b := -1) (by omega) ham (by have := i.2; rw [abs_le]; omega)
          (by simpa using hend_blk))
    · have hdiv : twiceLen (phiSteps m k I) / 2 = m + 1 := by omega
      omega

/-- For $0 \le b$, every integer grid point strictly right of `phiSteps m k I` with $a \le m + 1$ is
white (valid unconditionally for all `m : ℕ` and `1 ≤ k`). -/
theorem lemphi2_right_nonneg {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) {a b : ℤ} (hb : 0 ≤ b)
    (hgt : ((twiceLen (phiSteps m k I) / 2 : ℕ) : ℤ) < a) (ham : a ≤ (m : ℤ) + 1) :
    ¬ isBlackEven I a b := by
  intro hblk
  have hblk0 : isBlackEven I a 0 := isBlackEven_of_le hk I hb hblk
  have hinv := isBlackEven_iff_le_cutoff hk I
  by_cases hsteps_nil : phiSteps m k I = []
  · have hno_down := hinv.2.2.2.2
    simp only [hsteps_nil, twiceLen_nil, pathHeight_nil, Nat.zero_div, CharP.cast_eq_zero,
      zero_add, zero_sub] at hno_down
    have hm_lt_k : (m : ℤ) + 1 < (k : ℤ) := by
      by_contra hle
      exact hno_down (isBlackEven_of_coord_nonneg_le_zero hk I (by omega) (by omega) le_rfl)
    simp only [hsteps_nil, twiceLen_nil, Nat.zero_div, CharP.cast_eq_zero] at hgt
    have hno := hinv.2.2.2.1 a.toNat (by omega) (by omega)
    simp only [hsteps_nil, twiceLen_nil, pathHeight_nil, Nat.zero_div, CharP.cast_eq_zero,
      zero_add, Int.toNat_of_nonneg (by omega : 0 ≤ a)] at hno
    exact hno hblk0
  · rcases phiSteps_endpoint_dichotomy_of_ne_nil hk I hsteps_nil with
        ⟨hy0, i, hi_len⟩ | ⟨_, hlen⟩
    · have hi := i.2
      have hdiv : twiceLen (phiSteps m k I) / 2 = m - i.1 := by omega
      have hno := hinv.2.2.2.1 (a - (twiceLen (phiSteps m k I) / 2 : ℕ)).toNat (by omega) (by omega)
      rw [show (twiceLen (phiSteps m k I) / 2 : ℕ) +
        ((a - (twiceLen (phiSteps m k I) / 2 : ℕ)).toNat : ℤ) = a by omega, hy0] at hno
      exact hno hblk0
    · have hdiv : twiceLen (phiSteps m k I) / 2 = m + 1 := by omega
      omega

/-- Three-part coloring characterization on `phiSteps m k I` and strictly right of its endpoint
(valid unconditionally for all `m : ℕ` and `1 ≤ k`). -/
theorem lemphi2 {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) {a b : ℤ} (ha0 : 0 ≤ a) (ham : a ≤ (m : ℤ) + 1) :
    (a ≤ (twiceLen (phiSteps m k I) / 2 : ℕ) → (b : ℚ) = evenPathEvalY (phiSteps m k I) (a : ℚ) →
        (isBlackEven I a b ↔ (((a : ℚ), b) ∈ (pathVertices (phiSteps m k I)).tail))) ∧
      (b < 0 → ((twiceLen (phiSteps m k I) / 2 : ℕ) : ℤ) < a → isBlackEven I a b) ∧
      (0 ≤ b → ((twiceLen (phiSteps m k I) / 2 : ℕ) : ℤ) < a → ¬ isBlackEven I a b) :=
  ⟨fun hle hon ↦ lemphi2_on_path hk I ha0 hle hon,
   fun hb hgt ↦ lemphi2_right_neg hk I hb hgt ham,
   fun hb hgt ↦ lemphi2_right_nonneg hk I hb hgt ham⟩

/-- Unified characterization of `isBlackEven I a b` via `evenBlackCutoff` on `phiMap`. -/
theorem isBlackEven_iff_phiMap_cutoff {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (I : NiceCoordIdeal (2 * m) (2 * k)) (a b : ℤ) :
    isBlackEven I a b ↔
      0 ≤ a ∧ a ≤ m + 1 ∧ b ≤ evenBlackCutoff (qEvenSteps (phiMap hk hkm I)) a := by
  rw [qEvenSteps_phiMap]; by_cases ha_in : 0 ≤ a ∧ a ≤ m + 1
  · obtain ⟨ha0, ham⟩ := ha_in
    by_cases ha_end : a ≤ (twiceLen (phiSteps m k I) / 2 : ℕ)
    · rw [(isBlackEven_iff_le_cutoff hk I).2.2.1 a b ha0 ha_end]
      exact ⟨fun hb ↦ ⟨ha0, ham, hb⟩, fun ⟨_, _, hb⟩ ↦ hb⟩
    · have ha_gt : ((twiceLen (phiSteps m k I) / 2 : ℕ) : ℤ) < a := by omega
      rw [evenBlackCutoff_gt_end hk (phiSteps m k I) ha_gt]
      exact ⟨fun hblk ↦ by
        by_cases hb : b < 0
        · exact ⟨ha0, ham, by omega⟩
        · exact False.elim (lemphi2_right_nonneg hk I (by omega) ha_gt ham hblk),
        fun ⟨_, _, hb⟩ ↦ lemphi2_right_neg hk I (by omega) ha_gt ham⟩
  · exact ⟨fun hblk ↦ False.elim (ha_in ⟨hblk.1, hblk.2.1⟩),
      fun ⟨ha0, ham, _⟩ ↦ False.elim (ha_in ⟨ha0, ham⟩)⟩

/-! ### Unit Lipschitz Variation Bound for `evenBlackCutoff` -/

private theorem evenBlackCutoffFrom_le_bounds {k : ℕ} (x y : ℤ) (s : BallotStep (2 * k))
    (rest : List (BallotStep (2 * k))) {a : ℤ} (hle : a ≤ x + (s.twiceDx / 2 : ℕ)) :
    evenBlackCutoffFrom x y (s :: rest) a = y + s.dy ∨
      evenBlackCutoffFrom x y (s :: rest) a = y + s.dy - 1 := by
  rw [evenBlackCutoffFrom_cons]; dsimp only; rcases lt_or_eq_of_le hle with hlt | rfl
  · simp only [hlt, ↓reduceIte]
    cases s <;> simp only [BallotStep.dy_up, BallotStep.dy_down, BallotStep.dy_horiz] <;> omega
  · left; simp

/-- Possible values of `evenBlackCutoffFrom x₁ y₁ rest a₂` on `(x₁, x₁ + k]` when `a₁ ≤ x₁ < a₂`
and `a₂ - a₁ ≤ k`. -/
theorem evenBlackCutoffFrom_right_step_vals {k : ℕ} :
    ∀ (rest : List (BallotStep (2 * k))) (x₁ y₁ a₁ a₂ : ℤ),
      a₁ ≤ x₁ → x₁ < a₂ → a₂ ≤ x₁ + (twiceLen rest / 2 : ℕ) → a₂ - a₁ ≤ (k : ℤ) →
      (evenBlackCutoffFrom x₁ y₁ rest a₂ = y₁ ∨
        evenBlackCutoffFrom x₁ y₁ rest a₂ = y₁ - 1) ∨
      (a₁ = x₁ ∧ a₂ = x₁ + (k : ℤ) ∧ evenBlackCutoffFrom x₁ y₁ rest a₂ = y₁ + 1)
  | [], _, _, _, _, _, _, hhi, _ => by simp at hhi; omega
  | s' :: rest', x₁, y₁, a₁, a₂, _, _, hhi, _ => by
    rw [twiceLen_cons_div_two, Nat.cast_add] at hhi; cases s' with
    | up =>
      have hk_div : ((BallotStep.up : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k := by simp
      rw [evenBlackCutoffFrom_cons]; dsimp only; rw [hk_div]
      rcases lt_or_eq_of_le (show a₂ ≤ x₁ + (k : ℤ) by omega) with hlt | heq
      · left; left; simp [hlt]
      · right; exact ⟨by omega, heq, by simp [heq]⟩
    | down =>
      have hk_div : ((BallotStep.down : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k := by simp
      left; right; rw [evenBlackCutoffFrom_cons]; dsimp only; rw [hk_div, BallotStep.dy_down]
      rcases lt_or_eq_of_le (show a₂ ≤ x₁ + (k : ℤ) by omega) with h | h <;> simp [h]; omega
    | horiz ℓ hp hl =>
      have hℓ_div : ((BallotStep.horiz ℓ hp hl : BallotStep (2 * k)).twiceDx / 2 : ℕ) = ℓ := by simp
      by_cases hle' : a₂ ≤ x₁ + (ℓ : ℤ)
      · left; simpa using evenBlackCutoffFrom_le_bounds x₁ y₁ (.horiz ℓ hp hl) rest' (a := a₂)
          (by rw [hℓ_div]; exact hle')
      · rw [evenBlackCutoffFrom_cons]; dsimp only; rw [hℓ_div, BallotStep.dy_horiz, add_zero]
        simp only [show ¬ a₂ < x₁ + (ℓ : ℤ) by omega, show a₂ ≠ x₁ + (ℓ : ℤ) by omega, ↓reduceIte]
        rw [hℓ_div] at hhi
        exact Or.inl <| (evenBlackCutoffFrom_right_step_vals rest' (x₁ + (ℓ : ℤ)) y₁
          (x₁ + (ℓ : ℤ)) a₂ le_rfl (by omega) (by omega) (by omega)).resolve_right
          fun ⟨_, _, _⟩ ↦ by omega
private theorem evenBlackCutoffFrom_lipschitz_aux {k : ℕ} :
    ∀ (steps : List (BallotStep (2 * k))) (x y a₁ a₂ : ℤ),
      x < a₁ → a₁ ≤ a₂ → a₂ ≤ x + (twiceLen steps / 2 : ℕ) → a₂ - a₁ ≤ (k : ℤ) →
      |evenBlackCutoffFrom x y steps a₁ - evenBlackCutoffFrom x y steps a₂| ≤ 1
  | [], _, _, _, _, _, _, h2, _ => by simp at h2; omega
  | s :: rest, x, y, a₁, a₂, _, h12, h2, hdist => by
    rw [twiceLen_cons_div_two, Nat.cast_add] at h2
    by_cases h₂_in : a₂ ≤ x + (s.twiceDx / 2 : ℕ)
    · rcases evenBlackCutoffFrom_le_bounds x y s rest (a := a₁) (le_trans h12 h₂_in) with hv1 | hv1
        <;> rcases evenBlackCutoffFrom_le_bounds x y s rest (a := a₂) h₂_in with hv2 | hv2 <;>
        rw [hv1, hv2] <;> norm_num
    · by_cases h₁_in : x + (s.twiceDx / 2 : ℕ) < a₁
      · rw [evenBlackCutoffFrom_cons x y s rest a₁, evenBlackCutoffFrom_cons x y s rest a₂]
        dsimp only; simp only [show ¬ a₁ < x + (s.twiceDx / 2 : ℕ) by omega,
          show a₁ ≠ x + (s.twiceDx / 2 : ℕ) by omega,
          show ¬ a₂ < x + (s.twiceDx / 2 : ℕ) by omega,
          show a₂ ≠ x + (s.twiceDx / 2 : ℕ) by omega, ↓reduceIte]
        exact evenBlackCutoffFrom_lipschitz_aux rest (x + (s.twiceDx / 2 : ℕ)) (y + s.dy)
          a₁ a₂ h₁_in h12 (by omega) hdist
      · have hv1 := evenBlackCutoffFrom_le_bounds x y s rest (a := a₁) (by omega)
        rw [show evenBlackCutoffFrom x y (s :: rest) a₂ =
            evenBlackCutoffFrom (x + (s.twiceDx / 2 : ℕ)) (y + s.dy) rest a₂ by
          rw [evenBlackCutoffFrom_cons]; dsimp only
          simp only [show ¬ a₂ < x + (s.twiceDx / 2 : ℕ) by omega,
            show a₂ ≠ x + (s.twiceDx / 2 : ℕ) by omega, ↓reduceIte]]
        rcases evenBlackCutoffFrom_right_step_vals rest (x + (s.twiceDx / 2 : ℕ)) (y + s.dy)
          a₁ a₂ (by omega) (by omega) (by omega) hdist with (h2a | h2b) | ⟨rfl, _, h2c⟩
        · rcases hv1 with h1a | h1a <;> rw [h1a, h2a] <;> norm_num
        · rcases hv1 with h1a | h1a <;> rw [h1a, h2b] <;> norm_num
        · rw [show evenBlackCutoffFrom x y (s :: rest) (x + (s.twiceDx / 2 : ℕ)) = y + s.dy by
            rw [evenBlackCutoffFrom_cons]; simp, h2c]; norm_num
private theorem evenBlackCutoff_lipschitz_inside {k : ℕ} (steps : List (BallotStep (2 * k)))
    {a₁ a₂ : ℤ} (h1 : 0 < a₁) (h1e : a₁ ≤ (twiceLen steps / 2 : ℕ))
    (h2 : 0 < a₂) (h2e : a₂ ≤ (twiceLen steps / 2 : ℕ)) (hdist : |a₁ - a₂| ≤ (k : ℤ)) :
    |evenBlackCutoff steps a₁ - evenBlackCutoff steps a₂| ≤ 1 := by
  simp only [evenBlackCutoff, show ¬ a₁ ≤ 0 by omega, show ¬ a₂ ≤ 0 by omega, ↓reduceIte]
  rcases le_total a₁ a₂ with hle | hle
  · exact evenBlackCutoffFrom_lipschitz_aux steps 0 0 a₁ a₂ h1 hle (by simpa using h2e)
      (by rw [abs_sub_comm, abs_of_nonneg (by omega)] at hdist; exact hdist)
  · rw [abs_sub_comm]; exact evenBlackCutoffFrom_lipschitz_aux steps 0 0 a₂ a₁ h2 hle
      (by simpa using h1e) (by rw [abs_of_nonneg (by omega)] at hdist; exact hdist)

/-- Full unit Lipschitz bound on `evenBlackCutoff` over intervals of width at most `k` for any
step sequence of width parameter `2 * k` (`1 ≤ k`) not starting with `.up` and ending at height `0`
or `-1`. -/
theorem evenBlackCutoff_lipschitz_of_nonUp {k : ℕ} (hk : 1 ≤ k)
    (steps : List (BallotStep (2 * k)))
    (hnonUp : steps = [] ∨ ∃ s ∈ steps.head?, s ≠ BallotStep.up)
    (hend : pathHeight steps = 0 ∨ pathHeight steps = -1)
    {a₁ a₂ : ℤ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (hdist : |a₁ - a₂| ≤ (k : ℤ)) :
    |evenBlackCutoff steps a₁ - evenBlackCutoff steps a₂| ≤ 1 := by
  wlog hle : a₁ ≤ a₂ generalizing a₁ a₂
  · rw [abs_sub_comm]; exact this h2 h1 (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  rcases hnonUp with rfl | ⟨s₀, hs₀, hs₀_ne⟩; · simp
  rcases steps with _ | ⟨s, rest⟩; · simp at hs₀
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs₀; subst hs₀
  have hdist_pos : a₂ - a₁ ≤ (k : ℤ) := by
    rw [abs_sub_comm, abs_of_nonneg (by omega)] at hdist; exact hdist
  by_cases ha2_gt : ((twiceLen (s :: rest) / 2 : ℕ) : ℤ) < a₂
  · have h2gt : evenBlackCutoff (s :: rest) a₂ = -1 := evenBlackCutoff_gt_end hk _ ha2_gt
    by_cases ha1_le : a₁ ≤ 0; · rw [evenBlackCutoff_nonpos _ ha1_le, h2gt]; norm_num
    by_cases ha1_gt : ((twiceLen (s :: rest) / 2 : ℕ) : ℤ) < a₁
    · rw [evenBlackCutoff_gt_end hk _ ha1_gt, h2gt]; norm_num
    rw [h2gt]; rcases hend with hend0 | hend1
    · let steps' := (s :: rest) ++ [.down]
      have hlen' : twiceLen steps' / 2 = twiceLen (s :: rest) / 2 + k := by
        change twiceLen ((s :: rest) ++ [.down]) / 2 = _
        rw [twiceLen_append_div_two, twiceLen_singleton]; simp
      rw [← evenBlackCutoff_append_left hk (s :: rest) [.down] (a := a₁) (by omega),
        ← show evenBlackCutoff steps' a₂ = -1 by
          rw [evenBlackCutoff_append_right hk (s :: rest) [.down] (by omega) ha2_gt,
            hend0, evenBlackCutoffFrom_cons]; dsimp only; split_ifs <;> rfl]
      exact evenBlackCutoff_lipschitz_inside steps' (by omega)
        (by rw [hlen']; push_cast; omega) (by omega) (by rw [hlen']; push_cast; omega) hdist
    · by_cases ha2_eq : a₂ = (twiceLen (s :: rest) / 2 : ℕ) + (k : ℤ)
      · rw [show a₁ = (twiceLen (s :: rest) / 2 : ℕ) by omega,
          evenBlackCutoff_end_eq hk (s :: rest) (by simp), hend1]; norm_num
      let steps' := (s :: rest) ++ [.up]
      have hlen' : twiceLen steps' / 2 = twiceLen (s :: rest) / 2 + k := by
        change twiceLen ((s :: rest) ++ [.up]) / 2 = _
        rw [twiceLen_append_div_two, twiceLen_singleton]; simp
      have hk_div : ((BallotStep.up : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k := by simp
      rw [← evenBlackCutoff_append_left hk (s :: rest) [.up] (a := a₁) (by omega),
        ← show evenBlackCutoff steps' a₂ = -1 by
          rw [evenBlackCutoff_append_right hk (s :: rest) [.up] (by omega) ha2_gt,
            hend1, evenBlackCutoffFrom_cons]; dsimp only
          rw [hk_div, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]]
      exact evenBlackCutoff_lipschitz_inside steps' (by omega)
        (by rw [hlen']; push_cast; omega) (by omega) (by rw [hlen']; push_cast; omega) hdist
  · by_cases ha1_le : a₁ ≤ 0; swap
    · exact evenBlackCutoff_lipschitz_inside (s :: rest) (by omega) (by omega)
        (by omega) (by omega) hdist
    obtain rfl : a₁ = 0 := by omega
    rw [evenBlackCutoff_nonpos _ le_rfl]
    rcases eq_or_lt_of_le h2 with rfl | ha2_pos; · rw [evenBlackCutoff_nonpos _ le_rfl]; norm_num
    simp only [evenBlackCutoff, show ¬ a₂ ≤ 0 by omega, ↓reduceIte]
    have hval : evenBlackCutoffFrom 0 0 (s :: rest) a₂ = 0 ∨
        evenBlackCutoffFrom 0 0 (s :: rest) a₂ = -1 := by
      cases s with
      | up => exact absurd rfl hs₀_ne
      | down =>
        right; rw [evenBlackCutoffFrom_cons]; dsimp only
        have hk_div : ((BallotStep.down : BallotStep (2 * k)).twiceDx / 2 : ℕ) = k := by simp
        rw [hk_div, BallotStep.dy_down]; split_ifs <;> omega
      | horiz ℓ hp hl =>
        have hdiv : twiceLen (BallotStep.horiz ℓ hp hl :: rest) / 2 = ℓ + twiceLen rest / 2 := by
          rw [twiceLen_cons_div_two]; simp
        have hℓ_div : ((BallotStep.horiz ℓ hp hl : BallotStep (2 * k)).twiceDx / 2 : ℕ) = ℓ := by
          simp
        by_cases hle' : a₂ ≤ (ℓ : ℤ)
        · simpa using evenBlackCutoffFrom_le_bounds 0 0 (.horiz ℓ hp hl) rest (a := a₂)
            (by rw [hℓ_div, zero_add]; exact hle')
        · rw [evenBlackCutoffFrom_cons]; dsimp only; rw [hℓ_div, BallotStep.dy_horiz, zero_add]
          simp only [show ¬ a₂ < (ℓ : ℤ) by omega, show a₂ ≠ (ℓ : ℤ) by omega, ↓reduceIte]
          exact (evenBlackCutoffFrom_right_step_vals rest (ℓ : ℤ) 0 (ℓ : ℤ) a₂ le_rfl (by omega)
            (by rw [hdiv, Nat.cast_add] at ha2_gt; omega) (by omega)).resolve_right
            fun ⟨_, _, _⟩ ↦ by omega
    rcases hval with hv | hv <;> rw [hv] <;> norm_num

/-- Unit Lipschitz variation bound on `evenBlackCutoff (qEvenSteps P)` over horizontal distance at
most `k` for any path `P : QEvenSet m k` with $1 \le k$. -/
theorem evenBlackCutoff_lipschitz {m k : ℕ} (hk : 1 ≤ k) (P : QEvenSet m k)
    {a a' : ℤ} (ha0 : 0 ≤ a) (ha'0 : 0 ≤ a') (hdist : |a' - a| ≤ (k : ℤ)) :
    |evenBlackCutoff (qEvenSteps P) a' - evenBlackCutoff (qEvenSteps P) a| ≤ 1 := by
  rcases P with ⟨i, p⟩ | p
  · exact evenBlackCutoff_lipschitz_of_nonUp hk p.1.steps (Or.inr p.2) (Or.inl p.1.height_eq)
      ha'0 ha0 hdist
  · exact evenBlackCutoff_lipschitz_of_nonUp hk p.1.steps (Or.inr p.2) (Or.inr p.1.height_eq)
      ha'0 ha0 hdist

end Papers.arxiv_1905_00570

end
