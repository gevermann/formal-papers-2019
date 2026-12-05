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

public import Papers.arxiv_1905_00570.BallotPath

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Symmetric Dyck Path Bijections $\xi$ and $\delta$

This module formalizes the canonical middle decomposition of symmetric $(s, K)$-Dyck paths, the
shift bijection $\xi$ between $\mathcal{SD}(2m, 2k)$ and $\mathcal{SD}(2m + 1, 2k)$, and the
bijection $\delta : \mathcal{Q}(m, k) \simeq \mathcal{SD}(2m, 2k)$ in its exact sharp parameter
range $1 \le k \le m + 1$, together with a counterexample at $(m, k) = (1, 3)$, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_1905_00570.optHorizList`: optional horizontal step $H_\ell$
  ($\ell = 0 \mapsto []$, $1 \le \ell < k \mapsto [H_\ell]$).
- `Papers.arxiv_1905_00570.SymmDyckMid`, `Papers.arxiv_1905_00570.symmDyckMidEquiv`:
  canonical decomposition of symmetric $(s, K)$-Dyck paths into a middle step $H_c$ ($c < K$,
  $c \le s$), nonnegative height $h$, and left half $q$ of span $s - c$ and height $h$.
- `Papers.arxiv_1905_00570.xiEquiv`: bijection $\xi : \mathcal{SD}(2m, 2k) \simeq
  \mathcal{SD}(2m + 1, 2k)$ for all $m \ge 0$ and $k \ge 1$.
- `Papers.arxiv_1905_00570.deltaEquiv`: bijection $\delta : \mathcal{Q}(m, k) \simeq
  \mathcal{SD}(2m, 2k)$ for $1 \le k \le m + 1$.
- `Papers.arxiv_1905_00570.card_qEvenSet_one_three`,
  `Papers.arxiv_1905_00570.not_nonempty_delta_one_three`: sharpness counterexample showing
  $\mathcal{Q}(1, 3) \not\simeq \mathcal{SD}(2, 6)$ when $k = m + 2$.

## Source correspondence

Source file: `main.tex` (Section 2.1, lines 1111–1151):

- Bijection $\delta$ (`deltaEquiv`) for $\mathcal{Q}(m, k) \simeq \mathcal{SD}(2m, 2k)$ under
  $1 \le k \le m + 1$.
- Shift bijection $\xi$ (`xiEquiv`) for $\mathcal{SD}(2m, 2k) \simeq \mathcal{SD}(2m + 1, 2k)$.

## Formalization Notes

In `arXiv:1905.00570v1`, the statement for $\delta : \mathcal{Q}(m, k) \to \mathcal{SD}(2m, 2k)$
requires $k \le m + 1$: when $m + 2 \le k$, the path $[H_{2m}] \in \mathcal{SD}(2m, 2k)$ is not
in the image of $\delta$, and $|\mathcal{Q}(m, k)| = 2^m - 1 < 2^m = |\mathcal{SD}(2m, 2k)|$
(witnessed at $(m, k) = (1, 3)$ by `not_nonempty_delta_one_three`).
-/

@[expose] public section

namespace Papers.arxiv_1905_00570

/-! ### Optional Middle Step $H_0$, Span Casts, and Parity Helpers -/

/-- Optional horizontal step $H_\ell$ in `List (BallotStep k)`: empty when $\ell = 0$ and the
singleton `[BallotStep.horiz len h hlen_lt]` when $1 \le \ell < k$. -/
def optHorizList (k len : ℕ) (hlen_lt : len < k) : List (BallotStep k) :=
  if h : 1 ≤ len then [BallotStep.horiz len h hlen_lt] else []

@[simp, grind =]
theorem optHorizList_zero (k : ℕ) (h : 0 < k) : optHorizList k 0 h = [] := by
  simp [optHorizList]

@[simp, grind =]
theorem optHorizList_of_pos {k len : ℕ} (hp : 1 ≤ len) (hl : len < k) :
    optHorizList k len hl = [BallotStep.horiz len hp hl] := by
  simp [optHorizList, hp]

@[simp, grind =]
theorem twiceLen_optHorizList (k len : ℕ) (hl : len < k) :
    twiceLen (optHorizList k len hl) = 2 * len := by
  unfold optHorizList
  split_ifs with h
  · simp
  · have : len = 0 := by omega
    subst this; simp

@[simp, grind =]
theorem pathHeight_optHorizList (k len : ℕ) (hl : len < k) :
    pathHeight (optHorizList k len hl) = 0 := by
  unfold optHorizList
  split_ifs <;> simp

@[simp, grind =]
theorem pathRevComplement_optHorizList (k len : ℕ) (hl : len < k) :
    pathRevComplement (optHorizList k len hl) = optHorizList k len hl := by
  unfold optHorizList
  split_ifs <;> simp

@[simp]
theorem isNonnegPath_optHorizList (k len : ℕ) (hl : len < k) :
    IsNonnegPath (optHorizList k len hl) := by
  rw [isNonnegPath_iff_forall_take]
  intro i _
  unfold optHorizList
  split_ifs
  · rcases i with _ | i <;> simp
  · simp

theorem length_optHorizList (k len : ℕ) (hl : len < k) :
    (optHorizList k len hl).length = if len = 0 then 0 else 1 := by
  unfold optHorizList
  split_ifs with h h0 <;> simp_all

theorem optHorizList_congr {k l₁ l₂ : ℕ} (hl₁ : l₁ < k) (hl₂ : l₂ < k) (h : l₁ = l₂) :
    optHorizList k l₁ hl₁ = optHorizList k l₂ hl₂ := by
  subst h; rfl

theorem optHorizList_eq_nil_iff {k len : ℕ} (hl : len < k) :
    optHorizList k len hl = [] ↔ len = 0 := by
  unfold optHorizList
  split_ifs <;> simp <;> omega

/-- Extract the horizontal length of a `BallotStep`, returning `0` for `up` and `down`. -/
def horizLenOrZero {k : ℕ} : BallotStep k → ℕ
  | .horiz len _ _ => len
  | _ => 0

@[simp, grind =]
theorem horizLenOrZero_horiz {k len : ℕ} (hp : 1 ≤ len) (hl : len < k) :
    horizLenOrZero (BallotStep.horiz len hp hl) = len := rfl

@[simp, grind =]
theorem horizLenOrZero_up {k : ℕ} : horizLenOrZero (BallotStep.up : BallotStep k) = 0 := rfl

@[simp, grind =]
theorem horizLenOrZero_down {k : ℕ} : horizLenOrZero (BallotStep.down : BallotStep k) = 0 := rfl

/-- Cast a `FreeBallotPath` along an equality of doubled horizontal spans, preserving `steps`
definitionally. -/
def FreeBallotPath.castTwoS {t₁ t₂ k : ℕ} {n : ℤ} (h : t₁ = t₂)
    (p : FreeBallotPath t₁ k n) : FreeBallotPath t₂ k n :=
  ⟨p.steps, p.twiceLen_eq.trans h, p.height_eq⟩

/-- Cast a `FreeBallotPath` along equalities of span and height, preserving `steps`
definitionally. -/
def FreeBallotPath.cast {t₁ t₂ k : ℕ} {n₁ n₂ : ℤ} (ht : t₁ = t₂) (hn : n₁ = n₂)
    (p : FreeBallotPath t₁ k n₁) : FreeBallotPath t₂ k n₂ :=
  ⟨p.steps, p.twiceLen_eq.trans ht, p.height_eq.trans hn⟩

/-- Cast a `BallotPath` along an equality of doubled horizontal spans, preserving `steps`
definitionally. -/
def BallotPath.castTwoS {t₁ t₂ k : ℕ} {n : ℤ} (h : t₁ = t₂)
    (p : BallotPath t₁ k n) : BallotPath t₂ k n :=
  ⟨p.toFreeBallotPath.castTwoS h, p.nonneg⟩

/-- Cast a `BallotPath` along equalities of span and height, preserving `steps` definitionally. -/
def BallotPath.cast {t₁ t₂ k : ℕ} {n₁ n₂ : ℤ} (ht : t₁ = t₂) (hn : n₁ = n₂)
    (p : BallotPath t₁ k n₁) : BallotPath t₂ k n₂ :=
  ⟨p.toFreeBallotPath.cast ht hn, p.nonneg⟩

/-- Cast an `EvenBallotPath` along an equality of doubled horizontal spans. -/
def EvenBallotPath.castTwoS {t₁ t₂ k : ℕ} (h : t₁ = t₂)
    (p : EvenBallotPath t₁ k) : EvenBallotPath t₂ k :=
  ⟨p.1, p.2.castTwoS h⟩

/-- Cast an `OddBallotPath` along an equality of doubled horizontal spans. -/
def OddBallotPath.castTwoS {t₁ t₂ k : ℕ} (h : t₁ = t₂)
    (p : OddBallotPath t₁ k) : OddBallotPath t₂ k :=
  ⟨p.1, p.2.castTwoS h⟩

/-- Equivalence on `EvenBallotPath` induced by an equality of doubled horizontal spans. -/
def evenBallotCastEquiv {t₁ t₂ k : ℕ} (h : t₁ = t₂) :
    EvenBallotPath t₁ k ≃ EvenBallotPath t₂ k where
  toFun := EvenBallotPath.castTwoS h
  invFun := EvenBallotPath.castTwoS h.symm
  left_inv p := by rcases p with ⟨_, q⟩; rfl
  right_inv q := by rcases q with ⟨_, q⟩; rfl

/-- Equivalence on `OddBallotPath` induced by an equality of doubled horizontal spans. -/
def oddBallotCastEquiv {t₁ t₂ k : ℕ} (h : t₁ = t₂) :
    OddBallotPath t₁ k ≃ OddBallotPath t₂ k where
  toFun := OddBallotPath.castTwoS h
  invFun := OddBallotPath.castTwoS h.symm
  left_inv p := by rcases p with ⟨_, q⟩; rfl
  right_inv q := by rcases q with ⟨_, q⟩; rfl

@[simp, grind =]
theorem FreeBallotPath.steps_castTwoS {t₁ t₂ k : ℕ} {n : ℤ} (h : t₁ = t₂)
    (p : FreeBallotPath t₁ k n) : (p.castTwoS h).steps = p.steps := rfl

@[simp, grind =]
theorem BallotPath.steps_castTwoS {t₁ t₂ k : ℕ} {n : ℤ} (h : t₁ = t₂)
    (p : BallotPath t₁ k n) : (p.castTwoS h).steps = p.steps := rfl

theorem twiceLen_mod_two_two_mul {k : ℕ} (steps : List (BallotStep (2 * k))) :
    twiceLen steps % 2 = 0 := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    rw [twiceLen_cons]
    cases s <;> simp <;> omega

theorem twiceLen_mod_two_two_mul_add_one {k : ℕ} (steps : List (BallotStep (2 * k + 1))) :
    (twiceLen steps : ℤ) % 2 = pathHeight steps % 2 := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    rw [twiceLen_cons, pathHeight_cons]
    cases s with
    | up | down => simp; omega
    | horiz len _ _ => simp; omega

theorem BallotStep.eq_up_or_down_of_one (s : BallotStep 1) : s = .up ∨ s = .down := by
  cases s with
  | up => exact Or.inl rfl
  | down => exact Or.inr rfl
  | horiz len hp hl => omega

/-! ### Nonnegativity Helpers and Canonical Middle Decomposition of Symmetric Paths -/

/-- Concatenating $q$, a middle segment `mid` that stays nonnegative and has height $0$, and
$q^{rc}$ yields a nonnegative path. -/
theorem IsNonnegPath.append_nonneg_mid_pathRevComplement {k : ℕ}
    {q mid : List (BallotStep k)} (hq : IsNonnegPath q) (hmid_nn : IsNonnegPath mid)
    (hmid_ht : pathHeight mid = 0) :
    IsNonnegPath (q ++ mid ++ pathRevComplement q) :=
  hq.append_mid_pathRevComplement hmid_ht fun r s hrs => by
    have hq_nn := hq.height_nonneg
    have hr_nn := hmid_nn r s hrs
    omega

/-- Concatenating $q$ of height $\ge 1$, `[D_k] ++ optHorizList k c hc ++ [U_k]`, and $q^{rc}$
yields a nonnegative path. -/
theorem IsNonnegPath.append_down_optHoriz_up_pathRevComplement {k c : ℕ} (hc : c < k)
    {q : List (BallotStep k)} (hq : IsNonnegPath q) (hq_ht : 1 ≤ pathHeight q) :
    IsNonnegPath (q ++ [BallotStep.down] ++ optHorizList k c hc ++ [BallotStep.up] ++
      pathRevComplement q) := by
  have hmid_eq :
      q ++ [BallotStep.down] ++ optHorizList k c hc ++ [BallotStep.up] ++ pathRevComplement q =
        q ++ ([BallotStep.down] ++ optHorizList k c hc ++ [BallotStep.up]) ++
          pathRevComplement q := by
    simp [List.append_assoc]
  rw [hmid_eq]
  refine hq.append_mid_pathRevComplement (by simp) fun r s hrs => ?_
  have hopt_up : IsNonnegPath (optHorizList k c hc ++ [BallotStep.up]) := by
    refine (isNonnegPath_optHorizList k c hc).append_of_nonneg ?_
    rw [isNonnegPath_iff_forall_take]
    intro i _
    rcases i with _ | i <;> simp
  have hr_ge : -1 ≤ pathHeight r := by
    rcases r with _ | ⟨a, r'⟩
    · simp
    · simp only [List.cons_append] at hrs
      obtain ⟨rfl, hrs'⟩ := List.cons.inj hrs
      rw [pathHeight_cons]
      have h0 : 0 ≤ pathHeight r' := hopt_up r' s (by simpa using hrs')
      simp; omega
  omega

/-- Canonical middle-decomposition data for a symmetric $(s, K)$-Dyck path: a middle horizontal
step length $c < K$ with $c \le s$ (where $c = 0$ represents the empty step $H_0$), a nonnegative
height $h \in \mathbb{N}$, and a left-half ballot path $q$ of doubled span $s - c$ and height $h$.
-/
abbrev SymmDyckMid (s K : ℕ) : Type :=
  Σ (c : {c : ℕ // c < K ∧ c ≤ s}), Σ (h : ℕ), BallotPath (s - c.1) K (h : ℤ)

theorem symmDyckPath_mid_decomp_aux {s K : ℕ} (hK : 1 ≤ K) (p : SymmDyckPath s K) :
    let steps := p.1.toFreeBallotPath.steps
    let c := if h : steps.length % 2 = 0 then 0
      else horizLenOrZero (steps[steps.length / 2]'(Nat.div_lt_self
        (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h)) (by decide)))
    c < K ∧ c ≤ s ∧
      ∃ (hc : c < K),
        twiceLen (steps.take (steps.length / 2)) = s - c ∧
        0 ≤ pathHeight (steps.take (steps.length / 2)) ∧
        steps = steps.take (steps.length / 2) ++ optHorizList K c hc ++
          pathRevComplement (steps.take (steps.length / 2)) := by
  dsimp only
  rcases eq_append_pathRevComplement_or_horiz_of_pathRevComplement_eq_self p.2 with
    ⟨q, hq⟩ | ⟨q, len, hp, hl, hq⟩
  · have hlen : p.1.toFreeBallotPath.steps.length = 2 * q.length := by
      simp [hq]; omega
    have heven : p.1.toFreeBallotPath.steps.length % 2 = 0 := by omega
    have hdiv : p.1.toFreeBallotPath.steps.length / 2 = q.length := by omega
    have htake : p.1.toFreeBallotPath.steps.take (p.1.toFreeBallotPath.steps.length / 2) = q := by
      rw [hdiv, hq, List.take_left]
    have htw : twiceLen q = s := by
      have h1 := p.1.toFreeBallotPath.twiceLen_eq
      rw [hq, twiceLen_append, twiceLen_pathRevComplement] at h1
      omega
    have hnn : 0 ≤ pathHeight q := by
      have := p.1.nonneg.take (p.1.toFreeBallotPath.steps.length / 2)
      change IsNonnegPath (p.1.toFreeBallotPath.steps.take
        (p.1.toFreeBallotPath.steps.length / 2)) at this
      rw [htake] at this
      exact this.height_nonneg
    have hc0 : (if h : p.1.toFreeBallotPath.steps.length % 2 = 0 then 0
        else horizLenOrZero (p.1.toFreeBallotPath.steps[p.1.toFreeBallotPath.steps.length / 2]'
          (Nat.div_lt_self (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h))
            (by decide)))) = 0 := by
      simp [heven]
    rw [hc0]
    refine ⟨hK, Nat.zero_le s, hK, ?_, ?_, ?_⟩
    · rw [htake, htw]; omega
    · rw [htake]; exact hnn
    · rw [optHorizList_zero, htake, List.append_nil]; exact hq
  · have hlen : p.1.toFreeBallotPath.steps.length = 2 * q.length + 1 := by
      simp [hq]; omega
    have hodd : ¬ (p.1.toFreeBallotPath.steps.length % 2 = 0) := by omega
    have hdiv : p.1.toFreeBallotPath.steps.length / 2 = q.length := by omega
    have htake : p.1.toFreeBallotPath.steps.take (p.1.toFreeBallotPath.steps.length / 2) = q := by
      rw [hdiv, hq, List.append_assoc, List.take_left]
    have hget : p.1.toFreeBallotPath.steps[p.1.toFreeBallotPath.steps.length / 2]'(by omega) =
        BallotStep.horiz len hp hl := by
      simp only [hdiv]
      simp [hq, List.getElem_append_right]
    have hc_eq : (if h : p.1.toFreeBallotPath.steps.length % 2 = 0 then 0 else
        horizLenOrZero (p.1.toFreeBallotPath.steps[p.1.toFreeBallotPath.steps.length / 2]'
          (Nat.div_lt_self (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h))
            (by decide)))) = len := by
      simp [hodd, hget]
    have htw : twiceLen q + len = s := by
      have h1 := p.1.toFreeBallotPath.twiceLen_eq
      rw [hq, twiceLen_append, twiceLen_append, twiceLen_singleton, BallotStep.twiceDx_horiz,
        twiceLen_pathRevComplement] at h1
      omega
    have hnn : 0 ≤ pathHeight q := by
      have := p.1.nonneg.take (p.1.toFreeBallotPath.steps.length / 2)
      change IsNonnegPath (p.1.toFreeBallotPath.steps.take
        (p.1.toFreeBallotPath.steps.length / 2)) at this
      rw [htake] at this
      exact this.height_nonneg
    rw [hc_eq]
    refine ⟨hl, by omega, hl, ?_, ?_, ?_⟩
    · rw [htake]; omega
    · rw [htake]; exact hnn
    · rw [htake, optHorizList_of_pos hp hl]; exact hq

/-- Constructive equivalence between symmetric $(s, K)$-Dyck paths and their canonical middle
decomposition `SymmDyckMid s K` for $1 \le K$. -/
def symmDyckMidEquiv (s K : ℕ) (hK : 1 ≤ K) : SymmDyckPath s K ≃ SymmDyckMid s K where
  toFun p :=
    let steps := p.1.toFreeBallotPath.steps
    let m := steps.length / 2
    let c := if h : steps.length % 2 = 0 then 0
      else horizLenOrZero (steps[m]'(Nat.div_lt_self
        (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h)) (by decide)))
    have haux := symmDyckPath_mid_decomp_aux hK p
    let qSteps := steps.take m
    let hNat := (pathHeight qSteps).toNat
    ⟨⟨c, haux.1, haux.2.1⟩, hNat,
      ⟨⟨qSteps, haux.2.2.2.1, by
        have hnn := haux.2.2.2.2.1
        change 0 ≤ pathHeight qSteps at hnn
        omega⟩, p.1.nonneg.take m⟩⟩
  invFun d :=
    let c := d.1.1
    let hc_lt := d.1.2.1
    let hc_le := d.1.2.2
    let q := d.2.2
    ⟨{ toFreeBallotPath :=
        { steps := q.steps ++ optHorizList K c hc_lt ++ pathRevComplement q.steps
          twiceLen_eq := by
            rw [twiceLen_append, twiceLen_append, twiceLen_optHorizList,
              twiceLen_pathRevComplement, q.toFreeBallotPath.twiceLen_eq]
            omega
          height_eq := by
            rw [pathHeight_append, pathHeight_append, pathHeight_optHorizList,
              pathHeight_pathRevComplement, q.toFreeBallotPath.height_eq]
            omega }
       nonneg :=
         q.nonneg.append_nonneg_mid_pathRevComplement (isNonnegPath_optHorizList K c hc_lt)
           (pathHeight_optHorizList K c hc_lt) },
      by
        simp only [List.append_assoc, pathRevComplement_append, pathRevComplement_optHorizList,
          pathRevComplement_pathRevComplement]⟩
  left_inv p := by
    apply Subtype.ext
    apply BallotPath.ext_steps
    exact (symmDyckPath_mid_decomp_aux hK p).2.2.2.2.2.symm
  right_inv d := by
    have hinj : ∀ d₁ d₂ : SymmDyckMid s K,
        d₁.2.2.steps ++ optHorizList K d₁.1.1 d₁.1.2.1 ++
            pathRevComplement d₁.2.2.steps =
          d₂.2.2.steps ++ optHorizList K d₂.1.1 d₂.1.2.1 ++
            pathRevComplement d₂.2.2.steps →
        d₁ = d₂ := by
      rintro ⟨⟨c₁, hc₁_lt, hc₁_le⟩, h₁, q₁⟩ ⟨⟨c₂, hc₂_lt, hc₂_le⟩, h₂, q₂⟩ heq
      have hlen := congrArg List.length heq
      simp only [List.length_append, length_pathRevComplement, length_optHorizList] at hlen
      have hqlen : q₁.steps.length = q₂.steps.length := by split_ifs at hlen <;> omega
      have hqsteps : q₁.steps = q₂.steps := by
        have ht := congrArg (List.take q₁.steps.length) heq
        rw [List.append_assoc, List.take_left, hqlen, List.append_assoc, List.take_left] at ht
        exact ht
      have hc : c₁ = c₂ := by
        have h1 := q₁.toFreeBallotPath.twiceLen_eq
        have h2 := q₂.toFreeBallotPath.twiceLen_eq
        change twiceLen q₁.steps = s - c₁ at h1
        change twiceLen q₂.steps = s - c₂ at h2
        rw [hqsteps] at h1
        omega
      have hh : h₁ = h₂ := by
        have h1 := q₁.toFreeBallotPath.height_eq
        have h2 := q₂.toFreeBallotPath.height_eq
        change pathHeight q₁.steps = (h₁ : ℤ) at h1
        change pathHeight q₂.steps = (h₂ : ℤ) at h2
        rw [hqsteps] at h1
        omega
      subst hc hh
      exact congrArg
        (fun q : BallotPath (s - c₁) K (h₁ : ℤ) =>
          (⟨⟨c₁, hc₁_lt, hc₁_le⟩, h₁, q⟩ : SymmDyckMid s K))
        (BallotPath.ext_steps hqsteps)
    apply hinj
    exact (symmDyckPath_mid_decomp_aux hK _).2.2.2.2.2.symm

@[simp, grind =]
theorem symmDyckMidEquiv_symm_steps {s K : ℕ} (hK : 1 ≤ K) (d : SymmDyckMid s K) :
    ((symmDyckMidEquiv s K hK).symm d).1.toFreeBallotPath.steps =
      d.2.2.steps ++ optHorizList K d.1.1 d.1.2.1 ++ pathRevComplement d.2.2.steps := rfl

theorem symmDyckMidEquiv_eq_of_decomp {s K : ℕ} (hK : 1 ≤ K) (p : SymmDyckPath s K)
    (c : ℕ) (hc_lt : c < K) (hc_le : c ≤ s) (h : ℕ) (q : BallotPath (s - c) K (h : ℤ))
    (hsteps : p.1.toFreeBallotPath.steps =
      q.steps ++ optHorizList K c hc_lt ++ pathRevComplement q.steps) :
    symmDyckMidEquiv s K hK p = ⟨⟨c, hc_lt, hc_le⟩, h, q⟩ := by
  rw [← Equiv.eq_symm_apply]
  apply Subtype.ext
  apply BallotPath.ext_steps
  exact hsteps

/-! ### Free Ballot Tail Decompositions and Even-Height Last-Step Splitting -/

/-- Equivalence inverting height via `pathComplement` on `FreeBallotPath`. -/
def freeBallotComplementEquiv (twoS K : ℕ) (n : ℤ) :
    FreeBallotPath twoS K n ≃ FreeBallotPath twoS K (-n) where
  toFun := FreeBallotPath.complement
  invFun q := ⟨pathComplement q.steps, by simp [q.twiceLen_eq], by simp [q.height_eq]⟩
  left_inv p := FreeBallotPath.ext (pathComplement_pathComplement p.steps)
  right_inv q := FreeBallotPath.ext (pathComplement_pathComplement q.steps)

/-- Decomposition of `FreeBallotPath' twoS K n` into either a `down` first step (leaving a free
ballot path of doubled span `twoS - K` and height `n + 1`) or a horizontal first step $H_\ell$
($1 \le \ell < K$, $2\ell \le \mathrm{twoS}$, leaving a free ballot path of doubled span
`twoS - 2 * l` and height `n`). -/
def freeBallotPrimeEquiv (twoS K : ℕ) (n : ℤ) :
    FreeBallotPath' twoS K n ≃
      (PLift (K ≤ twoS) × FreeBallotPath (twoS - K) K (n + 1)) ⊕
        (Σ l : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS },
          FreeBallotPath (twoS - 2 * l.1) K n) where
  toFun p :=
    match hsteps : p.1.steps with
    | [] => False.elim (FreeBallotPath'.steps_ne_nil p hsteps)
    | s :: rest =>
      match s with
      | .up =>
        False.elim <| by
          obtain ⟨a, ha, hne⟩ := p.2
          rw [hsteps] at ha
          simp at ha
          exact hne ha.symm
      | .down =>
        have hK : K ≤ twoS := by
          have ht := p.1.twiceLen_eq
          rw [hsteps, twiceLen_cons, BallotStep.twiceDx_down] at ht; omega
        let q : FreeBallotPath (twoS - K) K (n + 1) :=
          ⟨rest,
           by have ht := p.1.twiceLen_eq
              rw [hsteps, twiceLen_cons, BallotStep.twiceDx_down] at ht; omega,
           by have hh := p.1.height_eq
              rw [hsteps, pathHeight_cons, BallotStep.dy_down] at hh; omega⟩
        Sum.inl ⟨PLift.up hK, q⟩
      | .horiz l hp hl =>
        have h2l : 2 * l ≤ twoS := by
          have ht := p.1.twiceLen_eq
          rw [hsteps, twiceLen_cons, BallotStep.twiceDx_horiz] at ht; omega
        let q : FreeBallotPath (twoS - 2 * l) K n :=
          ⟨rest,
           by have ht := p.1.twiceLen_eq
              rw [hsteps, twiceLen_cons, BallotStep.twiceDx_horiz] at ht; omega,
           by have hh := p.1.height_eq
              rw [hsteps, pathHeight_cons, BallotStep.dy_horiz] at hh; omega⟩
        Sum.inr ⟨⟨l, hp, hl, h2l⟩, q⟩
  invFun
    | .inl ⟨⟨hK⟩, q⟩ =>
      ⟨⟨BallotStep.down :: q.steps,
        by rw [twiceLen_cons, BallotStep.twiceDx_down, q.twiceLen_eq]; omega,
        by rw [pathHeight_cons, BallotStep.dy_down, q.height_eq]; omega⟩,
       ⟨.down, rfl, by simp⟩⟩
    | .inr ⟨l, q⟩ =>
      ⟨⟨BallotStep.horiz l.1 l.2.1 l.2.2.1 :: q.steps,
        by rw [twiceLen_cons, BallotStep.twiceDx_horiz, q.twiceLen_eq]; omega,
        by rw [pathHeight_cons, BallotStep.dy_horiz, q.height_eq]; omega⟩,
       ⟨.horiz l.1 l.2.1 l.2.2.1, rfl, by simp⟩⟩
  left_inv p := by
    rcases p with ⟨⟨steps, htw, hht⟩, hp⟩
    apply Subtype.ext
    apply FreeBallotPath.ext
    cases steps with
    | nil =>
      obtain ⟨a, ha, _⟩ := hp
      simp at ha
    | cons s rest =>
      cases s with
      | up =>
        obtain ⟨a, ha, hne⟩ := hp
        simp at ha
        exact absurd ha.symm hne
      | down => rfl
      | horiz l hp' hl => rfl
  right_inv := by
    rintro (⟨⟨hK⟩, q⟩ | ⟨⟨l, hp, hl, h2l⟩, q⟩) <;> rfl

/-- Bijection between `FreeBallotPath' twoS K 0` and `(PLift (K ≤ twoS) × OddBallotPath) ⊕ (Σ l,
EvenBallotPath)`, applying $\beta$ after complementing the tail after `down` and $\alpha$ after
$H_\ell$. -/
def freeBallotPrimeZeroEquiv (twoS K : ℕ) :
    FreeBallotPath' twoS K 0 ≃
      (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K) ⊕
        (Σ l : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS },
          EvenBallotPath (twoS - 2 * l.1) K) :=
  (freeBallotPrimeEquiv twoS K 0).trans <|
    Equiv.sumCongr
      (Equiv.prodCongrRight fun _ =>
        (freeBallotComplementEquiv (twoS - K) K 1).trans (betaEquiv (twoS - K) K))
      (Equiv.sigmaCongrRight fun l => alphaEquiv (twoS - 2 * l.1) K)

/-- Bijection between `FreeBallotPath' twoS K (-1)` and `(PLift (K ≤ twoS) × EvenBallotPath) ⊕
(Σ l, OddBallotPath)`, applying $\alpha$ after `down` and $\beta$ after $H_\ell$. -/
def freeBallotPrimeNegOneEquiv (twoS K : ℕ) :
    FreeBallotPath' twoS K (-1) ≃
      (PLift (K ≤ twoS) × EvenBallotPath (twoS - K) K) ⊕
        (Σ l : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS },
          OddBallotPath (twoS - 2 * l.1) K) :=
  (freeBallotPrimeEquiv twoS K (-1)).trans <|
    Equiv.sumCongr
      (Equiv.prodCongrRight fun _ => alphaEquiv (twoS - K) K)
      (Equiv.sigmaCongrRight fun l => betaEquiv (twoS - 2 * l.1) K)

/-- Inverse of `evenBallotSplitLastEquiv`, appending the final step (`horiz l`, `down`, or `up`).
-/
def evenBallotJoinLast (twoS K : ℕ) :
    (Σ l : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS },
      EvenBallotPath (twoS - 2 * l.1) K) ⊕
    (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K) ⊕
    (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K) → EvenBallotPath twoS K
  | .inl ⟨l, ⟨ℓ, q'⟩⟩ =>
    ⟨ℓ,
      ⟨⟨q'.steps ++ [BallotStep.horiz l.1 l.2.1 l.2.2.1],
        by rw [twiceLen_append, twiceLen_singleton, BallotStep.twiceDx_horiz,
          q'.toFreeBallotPath.twiceLen_eq]; omega,
        by rw [pathHeight_append, pathHeight_singleton, BallotStep.dy_horiz,
          q'.toFreeBallotPath.height_eq]; omega⟩,
       q'.nonneg.append_of_nonneg (by
         rw [isNonnegPath_iff_forall_take]
         rintro (_ | j) _ <;> simp)⟩⟩
  | .inr (.inl ⟨⟨hK_le⟩, ⟨ℓ, q'⟩⟩) =>
    ⟨ℓ,
      ⟨⟨q'.steps ++ [BallotStep.down],
        by rw [twiceLen_append, twiceLen_singleton, BallotStep.twiceDx_down,
          q'.toFreeBallotPath.twiceLen_eq]; omega,
        by rw [pathHeight_append, pathHeight_singleton, BallotStep.dy_down,
          q'.toFreeBallotPath.height_eq]; omega⟩,
       q'.nonneg.append fun r s hrs => by
         rcases r with _ | ⟨a, r'⟩
         · have := q'.nonneg.height_nonneg; simp; omega
         · simp only [List.cons_append] at hrs
           obtain ⟨rfl, hrs'⟩ := List.cons.inj hrs
           obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp hrs'.symm
           rw [q'.toFreeBallotPath.height_eq]; simp; omega⟩⟩
  | .inr (.inr ⟨⟨hK_le⟩, ⟨ℓ, q'⟩⟩) =>
    ⟨ℓ + 1,
      ⟨⟨q'.steps ++ [BallotStep.up],
        by rw [twiceLen_append, twiceLen_singleton, BallotStep.twiceDx_up,
          q'.toFreeBallotPath.twiceLen_eq]; omega,
        by rw [pathHeight_append, pathHeight_singleton, BallotStep.dy_up,
          q'.toFreeBallotPath.height_eq]; omega⟩,
       q'.nonneg.append_of_nonneg (by
         rw [isNonnegPath_iff_forall_take]
         rintro (_ | j) _ <;> simp)⟩⟩

theorem evenBallotJoinLast_injective (twoS K : ℕ) :
    Function.Injective (evenBallotJoinLast twoS K) := by
  intro y₁ y₂ hmk
  have hsteps := congrArg (fun p : EvenBallotPath twoS K => p.2.toFreeBallotPath.steps) hmk
  have hfst := congrArg Sigma.fst hmk
  rcases y₁ with ⟨⟨l₁, hp₁, hl₁, h2l₁⟩, ⟨ℓ₁, q₁⟩⟩ |
      ⟨⟨hK₁⟩, ⟨ℓ₁, q₁⟩⟩ | ⟨⟨hK₁⟩, ⟨ℓ₁, q₁⟩⟩ <;>
    rcases y₂ with ⟨⟨l₂, hp₂, hl₂, h2l₂⟩, ⟨ℓ₂, q₂⟩⟩ |
      ⟨⟨hK₂⟩, ⟨ℓ₂, q₂⟩⟩ | ⟨⟨hK₂⟩, ⟨ℓ₂, q₂⟩⟩
  all_goals
    dsimp [evenBallotJoinLast] at hsteps hfst
    have hlen := congrArg List.length hsteps
    simp only [List.length_append, List.length_singleton] at hlen
    have hqlen : q₁.steps.length = q₂.steps.length := by omega
    have hq : q₁.steps = q₂.steps := by
      have ht := congrArg (List.take q₁.steps.length) hsteps
      rw [List.take_left, hqlen, List.take_left] at ht
      exact ht
    have hlast := congrArg (List.drop q₁.steps.length) hsteps
    rw [List.drop_left] at hlast
    rw [hqlen, List.drop_left] at hlast
  · obtain ⟨rfl, _, _⟩ := BallotStep.horiz.inj (List.singleton_injective hlast)
    have hℓ : ℓ₁ = ℓ₂ := hfst
    subst hℓ
    exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (EvenBallotPath.ext_steps rfl hq)))
  · simp at hlast
  · simp at hlast
  · simp at hlast
  · have hℓ : ℓ₁ = ℓ₂ := hfst
    subst hℓ
    exact congrArg (Sum.inr ∘ Sum.inl)
      (congrArg (Prod.mk (PLift.up hK₁)) (OddBallotPath.ext_steps rfl hq))
  · simp at hlast
  · simp at hlast
  · simp at hlast
  · have hℓ : ℓ₁ = ℓ₂ := by omega
    subst hℓ
    exact congrArg (Sum.inr ∘ Sum.inr)
      (congrArg (Prod.mk (PLift.up hK₁)) (OddBallotPath.ext_steps rfl hq))

/-- Auxiliary splitter on a free final step `last`, reducing definitionally on `last`. -/
def evenBallotSplitLastAux {twoS K ℓ : ℕ} (qInit : List (BallotStep K))
    (hnn : IsNonnegPath qInit) :
    (last : BallotStep K) →
    twiceLen qInit + last.twiceDx = twoS →
    pathHeight qInit + last.dy = (2 * ℓ : ℤ) →
    (Σ l : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS },
      EvenBallotPath (twoS - 2 * l.1) K) ⊕
    (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K) ⊕
    (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K)
  | .horiz l hp hl, htw, hht =>
    have h2l : 2 * l ≤ twoS := by
      simp only [BallotStep.twiceDx_horiz] at htw; omega
    let lsub : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS } := ⟨l, hp, hl, h2l⟩
    let q' : EvenBallotPath (twoS - 2 * lsub.1) K :=
      ⟨ℓ, ⟨⟨qInit,
        by simp only [BallotStep.twiceDx_horiz] at htw; dsimp only [lsub]; omega,
        by simp only [BallotStep.dy_horiz] at hht; omega⟩, hnn⟩⟩
    Sum.inl ⟨lsub, q'⟩
  | .down, htw, hht =>
    have hK_le : K ≤ twoS := by
      simp only [BallotStep.twiceDx_down] at htw; omega
    Sum.inr <| Sum.inl
      ⟨PLift.up hK_le,
       ⟨ℓ, ⟨⟨qInit,
         by simp only [BallotStep.twiceDx_down] at htw; omega,
         by simp only [BallotStep.dy_down] at hht; omega⟩, hnn⟩⟩⟩
  | .up, htw, hht =>
    have hK_le : K ≤ twoS := by
      simp only [BallotStep.twiceDx_up] at htw; omega
    have hq_nn := hnn.height_nonneg
    have hℓ : 1 ≤ ℓ := by simp only [BallotStep.dy_up] at hht; omega
    Sum.inr <| Sum.inr
      ⟨PLift.up hK_le,
       ⟨ℓ - 1, ⟨⟨qInit,
         by simp only [BallotStep.twiceDx_up] at htw; omega,
         by simp only [BallotStep.dy_up] at hht; omega⟩, hnn⟩⟩⟩

theorem evenBallotJoinLast_splitLastAux {twoS K ℓ : ℕ} (q : BallotPath twoS K (2 * ℓ : ℤ))
    (qInit : List (BallotStep K)) (last : BallotStep K) (hsplit : qInit ++ [last] = q.steps) :
    evenBallotJoinLast twoS K
      (evenBallotSplitLastAux (ℓ := ℓ) qInit
        (by
          have hq_nn : IsNonnegPath q.steps := q.nonneg
          rw [← hsplit] at hq_nn
          exact hq_nn.of_append_left)
        last
        (by
          have ht := q.toFreeBallotPath.twiceLen_eq
          change twiceLen q.steps = twoS at ht
          rw [← hsplit, twiceLen_append, twiceLen_singleton] at ht
          exact ht)
        (by
          have hh := q.toFreeBallotPath.height_eq
          change pathHeight q.steps = (2 * ℓ : ℤ) at hh
          rw [← hsplit, pathHeight_append, pathHeight_singleton] at hh
          exact hh)) = ⟨ℓ, q⟩ := by
  cases last with
  | horiz l hp hl =>
    dsimp only [evenBallotSplitLastAux, evenBallotJoinLast]
    exact EvenBallotPath.ext_steps rfl hsplit
  | down =>
    dsimp only [evenBallotSplitLastAux, evenBallotJoinLast]
    exact EvenBallotPath.ext_steps rfl hsplit
  | up =>
    have hh := q.toFreeBallotPath.height_eq
    change pathHeight q.steps = (2 * ℓ : ℤ) at hh
    rw [← hsplit, pathHeight_append, pathHeight_singleton, BallotStep.dy_up] at hh
    have hq_nn : IsNonnegPath q.steps := q.nonneg
    rw [← hsplit] at hq_nn
    have hnn := hq_nn.of_append_left.height_nonneg
    have hℓ : 1 ≤ ℓ := by omega
    dsimp only [evenBallotSplitLastAux, evenBallotJoinLast]
    exact EvenBallotPath.ext_steps (by dsimp only; omega) hsplit

/-- Forward map of `evenBallotSplitLastEquiv`, splitting a nonempty even-height ballot path at its
final step. -/
def evenBallotSplitLast (twoS K : ℕ) (hpos : 0 < twoS) (p : EvenBallotPath twoS K) :
    (Σ l : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS },
      EvenBallotPath (twoS - 2 * l.1) K) ⊕
    (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K) ⊕
    (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K) :=
  let ⟨ℓ, q⟩ := p
  have hne : q.steps ≠ [] := fun h0 => by
    have ht := q.toFreeBallotPath.twiceLen_eq
    change twiceLen q.steps = twoS at ht
    rw [h0, twiceLen_nil] at ht
    omega
  evenBallotSplitLastAux (ℓ := ℓ) q.steps.dropLast
    (by
      have hq_nn : IsNonnegPath q.steps := q.nonneg
      rw [← List.dropLast_append_getLast hne] at hq_nn
      exact hq_nn.of_append_left)
    (q.steps.getLast hne)
    (by
      have ht := q.toFreeBallotPath.twiceLen_eq
      change twiceLen q.steps = twoS at ht
      rw [← List.dropLast_append_getLast hne, twiceLen_append, twiceLen_singleton] at ht
      exact ht)
    (by
      have hh := q.toFreeBallotPath.height_eq
      change pathHeight q.steps = (2 * ℓ : ℤ) at hh
      rw [← List.dropLast_append_getLast hne, pathHeight_append, pathHeight_singleton] at hh
      exact hh)

theorem evenBallotJoinLast_splitLast (twoS K : ℕ) (hpos : 0 < twoS) (p : EvenBallotPath twoS K) :
    evenBallotJoinLast twoS K (evenBallotSplitLast twoS K hpos p) = p := by
  rcases p with ⟨ℓ, q⟩
  exact evenBallotJoinLast_splitLastAux q _ _ (List.dropLast_append_getLast _)

/-- Split a nonempty even-height ballot path (`0 < twoS`) at its final step (`horiz l`, `down`,
or `up`). -/
def evenBallotSplitLastEquiv (twoS K : ℕ) (hpos : 0 < twoS) :
    EvenBallotPath twoS K ≃
      (Σ l : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS },
        EvenBallotPath (twoS - 2 * l.1) K) ⊕
      (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K) ⊕
      (PLift (K ≤ twoS) × OddBallotPath (twoS - K) K) where
  toFun := evenBallotSplitLast twoS K hpos
  invFun := evenBallotJoinLast twoS K
  left_inv := evenBallotJoinLast_splitLast twoS K hpos
  right_inv y :=
    evenBallotJoinLast_injective twoS K
      (evenBallotJoinLast_splitLast twoS K hpos (evenBallotJoinLast twoS K y))

/-! ### The $\xi$ Bijection ($\mathcal{SD}(2m, 2k) \simeq \mathcal{SD}(2m + 1, 2k)$) -/

/-- Middle-decomposition map for $\xi$: shifts $c = 2\ell$ to $c + 1 = 2\ell + 1$. -/
def xiMidMap (m k : ℕ) (d : SymmDyckMid (2 * m) (2 * k)) : SymmDyckMid (2 * m + 1) (2 * k) :=
  have hc_lt := d.1.2.1
  have hc_le := d.1.2.2
  have hev : d.1.1 % 2 = 0 := by
    have htw := d.2.2.toFreeBallotPath.twiceLen_eq
    have hmod := twiceLen_mod_two_two_mul d.2.2.steps
    change twiceLen d.2.2.steps = 2 * m - d.1.1 at htw
    omega
  ⟨⟨d.1.1 + 1, by omega, by omega⟩, d.2.1, d.2.2.castTwoS (by dsimp only; omega)⟩

/-- Middle-decomposition inverse map for $\xi$: shifts $c = 2\ell + 1$ to $c - 1 = 2\ell$. -/
def xiMidInv (m k : ℕ) (d : SymmDyckMid (2 * m + 1) (2 * k)) : SymmDyckMid (2 * m) (2 * k) :=
  have hc_lt := d.1.2.1
  have hc_le := d.1.2.2
  have hodd : d.1.1 % 2 = 1 := by
    have htw := d.2.2.toFreeBallotPath.twiceLen_eq
    have hmod := twiceLen_mod_two_two_mul d.2.2.steps
    change twiceLen d.2.2.steps = 2 * m + 1 - d.1.1 at htw
    omega
  ⟨⟨d.1.1 - 1, by omega, by omega⟩, d.2.1, d.2.2.castTwoS (by dsimp only; omega)⟩

/-- Forward middle-step shift map $\xi(Q H_{2\ell} Q^{rc}) = Q H_{2\ell + 1} Q^{rc}$. -/
def xiMap (m k : ℕ) (hk : 1 ≤ k) (p : SymmDyckPath (2 * m) (2 * k)) :
    SymmDyckPath (2 * m + 1) (2 * k) :=
  (symmDyckMidEquiv (2 * m + 1) (2 * k) (by omega)).symm
    (xiMidMap m k (symmDyckMidEquiv (2 * m) (2 * k) (by omega) p))

/-- Inverse middle-step shift map $\xi^{-1}(Q H_{2\ell + 1} Q^{rc}) = Q H_{2\ell} Q^{rc}$. -/
def xiInv (m k : ℕ) (hk : 1 ≤ k) (p : SymmDyckPath (2 * m + 1) (2 * k)) :
    SymmDyckPath (2 * m) (2 * k) :=
  (symmDyckMidEquiv (2 * m) (2 * k) (by omega)).symm
    (xiMidInv m k (symmDyckMidEquiv (2 * m + 1) (2 * k) (by omega) p))

/-- For all $m \ge 0$ and $k \ge 1$, the map $Q H_{2\ell} Q^{rc} \mapsto Q H_{2\ell + 1} Q^{rc}$
(interpreting $H_0$ as empty) gives a bijection $\xi : \mathcal{SD}(2m, 2k) \simeq
\mathcal{SD}(2m + 1, 2k)$. -/
def xiEquiv (m k : ℕ) (hk : 1 ≤ k) :
    SymmDyckPath (2 * m) (2 * k) ≃ SymmDyckPath (2 * m + 1) (2 * k) where
  toFun := xiMap m k hk
  invFun := xiInv m k hk
  left_inv p := by
    unfold xiInv xiMap
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply BallotPath.ext_steps
    refine Eq.trans ?_ (congrArg (fun x : SymmDyckPath (2 * m) (2 * k) =>
      x.1.toFreeBallotPath.steps)
      ((symmDyckMidEquiv (2 * m) (2 * k) (by omega)).symm_apply_apply p))
    rw [symmDyckMidEquiv_symm_steps]
    dsimp only [xiMidInv, xiMidMap]
    rw [BallotPath.steps_castTwoS, BallotPath.steps_castTwoS]
    congr 1
  right_inv p := by
    unfold xiInv xiMap
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply BallotPath.ext_steps
    refine Eq.trans ?_ (congrArg (fun x : SymmDyckPath (2 * m + 1) (2 * k) =>
      x.1.toFreeBallotPath.steps)
      ((symmDyckMidEquiv (2 * m + 1) (2 * k) (by omega)).symm_apply_apply p))
    rw [symmDyckMidEquiv_symm_steps]
    dsimp only [xiMidInv, xiMidMap]
    set d := symmDyckMidEquiv (2 * m + 1) (2 * k) (by omega) p
    have hc_le := d.1.2.2
    have hodd : d.1.1 % 2 = 1 := by
      have htw := d.2.2.toFreeBallotPath.twiceLen_eq
      have hmod := twiceLen_mod_two_two_mul d.2.2.steps
      change twiceLen d.2.2.steps = 2 * m + 1 - d.1.1 at htw
      omega
    rw [BallotPath.steps_castTwoS, BallotPath.steps_castTwoS]
    congr 1
    congr 1
    exact optHorizList_congr _ _ (by omega)

/-! ### Shared Parity-Filtering and Step-Splitting Helpers -/

/-- Split a horizontal-step sigma over `1 ≤ l < K` and `2 * l ≤ twoS` at threshold `cut`. -/
def horizSplitEquiv {twoS K : ℕ} (cut : ℕ) (P : ℕ → Type*) :
    (Σ l : { l : ℕ // 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS }, P l.1) ≃
      (Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ cut ∧ l < K ∧ 2 * l ≤ twoS }, P l.1) ⊕
      (Σ l : { l : ℕ // cut + 1 ≤ l ∧ l < K ∧ 2 * l ≤ twoS }, P l.1) where
  toFun
    | ⟨l, x⟩ =>
      if hle : l.1 ≤ cut then Sum.inl ⟨⟨l.1, l.2.1, hle, l.2.2.1, l.2.2.2⟩, x⟩
      else Sum.inr ⟨⟨l.1, by omega, l.2.2.1, l.2.2.2⟩, x⟩
  invFun
    | .inl ⟨l, x⟩ => ⟨⟨l.1, l.2.1, l.2.2.2.1, l.2.2.2.2⟩, x⟩
    | .inr ⟨l, x⟩ => ⟨⟨l.1, by have := l.2.1; omega, l.2.2.1, l.2.2.2⟩, x⟩
  left_inv
    | ⟨⟨l, hp, hl, h2l⟩, x⟩ => by dsimp only; split_ifs <;> rfl
  right_inv
    | .inl ⟨⟨l, hp, hle, hl, h2l⟩, x⟩ => by dsimp only; simp [hle]
    | .inr ⟨⟨l, hge, hl, h2l⟩, x⟩ => by
      dsimp only
      have hnot : ¬ l ≤ cut := by omega
      simp [hnot]

theorem BallotPath.heq_of_steps {t₁ t₂ k : ℕ} {n₁ n₂ : ℤ} (ht : t₁ = t₂) (hn : n₁ = n₂)
    {p₁ : BallotPath t₁ k n₁} {p₂ : BallotPath t₂ k n₂} (hs : p₁.steps = p₂.steps) :
    p₁ ≍ p₂ := by
  subst ht hn
  exact heq_of_eq (BallotPath.ext_steps hs)

theorem EvenBallotPath.heq_of_steps {t₁ t₂ k : ℕ} (ht : t₁ = t₂)
    {p₁ : EvenBallotPath t₁ k} {p₂ : EvenBallotPath t₂ k}
    (hfst : p₁.1 = p₂.1) (hs : p₁.2.steps = p₂.2.steps) : p₁ ≍ p₂ := by
  subst ht
  exact heq_of_eq (EvenBallotPath.ext_steps hfst hs)

theorem OddBallotPath.heq_of_steps {t₁ t₂ k : ℕ} (ht : t₁ = t₂)
    {p₁ : OddBallotPath t₁ k} {p₂ : OddBallotPath t₂ k}
    (hfst : p₁.1 = p₂.1) (hs : p₁.2.steps = p₂.2.steps) : p₁ ≍ p₂ := by
  subst ht
  exact heq_of_eq (OddBallotPath.ext_steps hfst hs)

theorem plift_prod_odd_heq {P₁ P₂ : Prop} {t₁ t₂ k : ℕ} (hP : P₁ = P₂) (ht : t₁ = t₂)
    {h₁ : P₁} {h₂ : P₂} {p₁ : OddBallotPath t₁ k} {p₂ : OddBallotPath t₂ k}
    (hfst : p₁.1 = p₂.1) (hs : p₁.2.steps = p₂.2.steps) :
    (⟨PLift.up h₁, p₁⟩ : PLift P₁ × OddBallotPath t₁ k) ≍
      (⟨PLift.up h₂, p₂⟩ : PLift P₂ × OddBallotPath t₂ k) := by
  subst hP ht
  exact heq_of_eq (Prod.ext rfl (OddBallotPath.ext_steps hfst hs))

/-- Forward map of `ballotParityEquiv`. -/
def ballotParityToFun (twoS K : ℕ) (p : Σ h : ℕ, BallotPath twoS K (h : ℤ)) :
    EvenBallotPath twoS K ⊕ OddBallotPath twoS K :=
  if h : p.1 % 2 = 0 then
    Sum.inl ⟨p.1 / 2, p.2.cast rfl (by omega)⟩
  else
    Sum.inr ⟨p.1 / 2, p.2.cast rfl (by omega)⟩

/-- Inverse map of `ballotParityEquiv`. -/
def ballotParityInvFun (twoS K : ℕ) :
    EvenBallotPath twoS K ⊕ OddBallotPath twoS K → Σ h : ℕ, BallotPath twoS K (h : ℤ)
  | .inl ⟨ℓ, q⟩ => ⟨2 * ℓ, q⟩
  | .inr ⟨ℓ, q⟩ => ⟨2 * ℓ + 1, q⟩

/-- Partition nonnegative-height ballot paths by parity of final height. -/
def ballotParityEquiv (twoS K : ℕ) :
    (Σ h : ℕ, BallotPath twoS K (h : ℤ)) ≃ EvenBallotPath twoS K ⊕ OddBallotPath twoS K where
  toFun := ballotParityToFun twoS K
  invFun := ballotParityInvFun twoS K
  left_inv p := by
    rcases p with ⟨h, q⟩
    dsimp only [ballotParityToFun]
    split_ifs with hp
    · dsimp only [ballotParityInvFun]
      rw [Sigma.ext_iff]
      refine ⟨by dsimp only; omega, BallotPath.heq_of_steps rfl (by dsimp only; omega) rfl⟩
    · dsimp only [ballotParityInvFun]
      rw [Sigma.ext_iff]
      refine ⟨by dsimp only; omega, BallotPath.heq_of_steps rfl (by dsimp only; omega) rfl⟩
  right_inv
    | .inl ⟨ℓ, q⟩ => by
      dsimp only [ballotParityToFun, ballotParityInvFun]
      have hev : (2 * ℓ) % 2 = 0 := by omega
      simp only [hev, ↓reduceDIte]
      apply congrArg Sum.inl
      rw [Sigma.ext_iff]
      exact ⟨by dsimp only; omega, BallotPath.heq_of_steps rfl (by dsimp only; omega) rfl⟩
    | .inr ⟨ℓ, q⟩ => by
      dsimp only [ballotParityToFun, ballotParityInvFun]
      have hodd : ¬ (2 * ℓ + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceDIte]
      apply congrArg Sum.inr
      rw [Sigma.ext_iff]
      exact ⟨by dsimp only; omega, BallotPath.heq_of_steps rfl (by dsimp only; omega) rfl⟩

theorem isEmpty_evenBallotPath_of_odd_two_mul {twoS k : ℕ} (hodd : twoS % 2 = 1) :
    IsEmpty (EvenBallotPath twoS (2 * k)) :=
  ⟨fun ⟨_, q⟩ => by
    have ht := q.toFreeBallotPath.twiceLen_eq
    have hm := twiceLen_mod_two_two_mul q.steps
    change twiceLen q.steps = twoS at ht
    omega⟩

theorem isEmpty_oddBallotPath_of_odd_two_mul {twoS k : ℕ} (hodd : twoS % 2 = 1) :
    IsEmpty (OddBallotPath twoS (2 * k)) :=
  ⟨fun ⟨_, q⟩ => by
    have ht := q.toFreeBallotPath.twiceLen_eq
    have hm := twiceLen_mod_two_two_mul q.steps
    change twiceLen q.steps = twoS at ht
    omega⟩

theorem isEmpty_evenBallotPath_of_odd_two_mul_add_one {twoS k : ℕ} (hodd : twoS % 2 = 1) :
    IsEmpty (EvenBallotPath twoS (2 * k + 1)) :=
  ⟨fun ⟨ℓ, q⟩ => by
    have ht := q.toFreeBallotPath.twiceLen_eq
    have hh := q.toFreeBallotPath.height_eq
    have hm := twiceLen_mod_two_two_mul_add_one q.steps
    change twiceLen q.steps = twoS at ht
    change pathHeight q.steps = (2 * ℓ : ℤ) at hh
    omega⟩

theorem isEmpty_oddBallotPath_of_even_two_mul_add_one {twoS k : ℕ} (hev : twoS % 2 = 0) :
    IsEmpty (OddBallotPath twoS (2 * k + 1)) :=
  ⟨fun ⟨ℓ, q⟩ => by
    have ht := q.toFreeBallotPath.twiceLen_eq
    have hh := q.toFreeBallotPath.height_eq
    have hm := twiceLen_mod_two_two_mul_add_one q.steps
    change twiceLen q.steps = twoS at ht
    change pathHeight q.steps = (2 * ℓ + 1 : ℤ) at hh
    omega⟩

/-! ### Bijection $\delta : \mathcal{Q}(m, k) \simeq \mathcal{SD}(2m, 2k)$ ($1 \le k \le m + 1$) -/

/-- Helper for case `(iv)` of `deltaToMid`: embeds an `OddBallotPath` from $\mathcal{FB}'_{-1}$
above threshold $k$ into $\mathrm{SymmDyckMid}(2m, 2k)$. -/
def deltaToMidInrAbove (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) (i : Fin (k - 1))
    (hle : 2 * k ≤ 2 * (m - i.1))
    (q' : OddBallotPath (2 * (m - i.1) - 2 * k) (2 * k)) : SymmDyckMid (2 * m) (2 * k) :=
  let e := evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inr (.inr ⟨⟨hle⟩, q'⟩))
  let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
  ⟨c, 2 * e.1, e.2.castTwoS (by dsimp only [c]; omega)⟩

theorem deltaToMidInrAbove_cast (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (i : Fin (k - 1)) (hle : 2 * k ≤ 2 * (m - i.1))
    (q' : OddBallotPath (2 * (m - i.1) - 2 * k) (2 * k))
    {i' : Fin (k - 1)} {hle' : 2 * k ≤ 2 * (m - i'.1)}
    {q'' : OddBallotPath (2 * (m - i'.1) - 2 * k) (2 * k)}
    (hi : i' = i) (hf : q''.1 = q'.1) (hs : q''.2.steps = q'.2.steps) :
    deltaToMidInrAbove m k hk hkm i' hle' q'' = deltaToMidInrAbove m k hk hkm i hle q' := by
  subst hi
  exact congrArg (deltaToMidInrAbove m k hk hkm i' hle') (OddBallotPath.ext_steps hf hs)

/-- Forward middle-decomposition map for $\delta : \mathcal{Q}(m, k) \to \mathrm{SymmDyckMid}(2m,
2k)$ ($1 \le k \le m + 1$). -/
def deltaToMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) (x : QEvenSet m k) :
    SymmDyckMid (2 * m) (2 * k) :=
  match x with
  | .inl ⟨i, p⟩ =>
    match freeBallotPrimeZeroEquiv (2 * (m - i.1)) (2 * k) p with
    | .inl ⟨⟨hle⟩, q⟩ =>
      let e := evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inr (.inl ⟨⟨hle⟩, q⟩))
      let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
      ⟨c, 2 * e.1, e.2.castTwoS (by dsimp only [c]; omega)⟩
    | .inr ⟨l, q⟩ =>
      let e := evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inl ⟨l, q⟩)
      let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
      ⟨c, 2 * e.1, e.2.castTwoS (by dsimp only [c]; omega)⟩
  | .inr p =>
    match freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k) p with
    | .inl ⟨_, q⟩ =>
      let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * (k - 1), by omega, by omega⟩
      ⟨c, 2 * q.1, q.2.castTwoS (by dsimp only [c]; omega)⟩
    | .inr ⟨l, q⟩ =>
      have hp := l.2.1
      have hl := l.2.2.1
      have h2l := l.2.2.2
      if hle : l.1 ≤ k then
        let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * (l.1 - 1), by omega, by omega⟩
        ⟨c, 2 * q.1 + 1, q.2.castTwoS (by dsimp only [c]; omega)⟩
      else
        let i : Fin (k - 1) := ⟨l.1 - k - 1, by omega⟩
        deltaToMidInrAbove m k hk hkm i (by dsimp only [i]; omega)
          (q.castTwoS (by dsimp only [i]; omega))

/-- Helper for the non-top even-height branch of `deltaFromMid`. -/
def deltaFromMidNonTop (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) (i : Fin (k - 1))
    (qEven' : EvenBallotPath (2 * (m - i.1)) (2 * k)) : QEvenSet m k :=
  match evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k) (by omega) qEven' with
  | .inl ⟨l, q'⟩ =>
    Sum.inl ⟨i, (freeBallotPrimeZeroEquiv (2 * (m - i.1)) (2 * k)).symm (.inr ⟨l, q'⟩)⟩
  | .inr (.inl ⟨⟨hle⟩, q'⟩) =>
    Sum.inl ⟨i, (freeBallotPrimeZeroEquiv (2 * (m - i.1)) (2 * k)).symm (.inl ⟨⟨hle⟩, q'⟩)⟩
  | .inr (.inr ⟨⟨hle⟩, q'⟩) =>
    let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k ∧ 2 * l ≤ 2 * (m + 1) } :=
      ⟨k + 1 + i.1, by omega, by omega, by omega⟩
    Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k)).symm
      (.inr ⟨l, q'.castTwoS (by dsimp only [l]; omega)⟩))

theorem deltaFromMidNonTop_cast (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (i : Fin (k - 1)) (e : EvenBallotPath (2 * (m - i.1)) (2 * k))
    {i' : Fin (k - 1)} {e' : EvenBallotPath (2 * (m - i'.1)) (2 * k)}
    (hi : i' = i) (hf : e'.1 = e.1) (hs : e'.2.steps = e.2.steps) :
    deltaFromMidNonTop m k hk hkm i' e' = deltaFromMidNonTop m k hk hkm i e := by
  subst hi
  exact congrArg (deltaFromMidNonTop m k hk hkm i') (EvenBallotPath.ext_steps hf hs)

/-- Inverse middle-decomposition map for $\delta : \mathrm{SymmDyckMid}(2m, 2k) \to \mathcal{Q}(m,
k)$ ($1 \le k \le m + 1$). -/
def deltaFromMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) (d : SymmDyckMid (2 * m) (2 * k)) :
    QEvenSet m k :=
  let ⟨c, h, q⟩ := d
  have hc_lt := c.2.1
  have hc_le := c.2.2
  if hodd_c : c.1 % 2 = 1 then
    False.elim (by
      have ht := q.toFreeBallotPath.twiceLen_eq
      have hm := twiceLen_mod_two_two_mul q.steps
      change twiceLen q.steps = 2 * m - c.1 at ht
      omega)
  else
    match ballotParityEquiv (2 * m - c.1) (2 * k) ⟨h, q⟩ with
    | .inr qOdd =>
      let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k ∧ 2 * l ≤ 2 * (m + 1) } :=
        ⟨c.1 / 2 + 1, by omega, by omega, by omega⟩
      Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k)).symm
        (.inr ⟨l, qOdd.castTwoS (by dsimp only [l]; omega)⟩))
    | .inl qEven =>
      if htop : c.1 / 2 = k - 1 then
        Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k)).symm
          (.inl ⟨PLift.up (by omega), qEven.castTwoS (by omega)⟩))
      else
        let i : Fin (k - 1) := ⟨c.1 / 2, by omega⟩
        deltaFromMidNonTop m k hk hkm i (qEven.castTwoS (by dsimp only [i]; omega))

theorem ballotParityEquiv_inl_cast {t₁ t₂ K : ℕ} (ht : t₁ = t₂) (e : EvenBallotPath t₁ K) :
    ballotParityEquiv t₂ K ⟨2 * e.1, e.2.castTwoS ht⟩ = Sum.inl (e.castTwoS ht) := by
  subst ht
  change ballotParityToFun t₁ K ⟨2 * e.1, e.2.castTwoS rfl⟩ = Sum.inl (e.castTwoS rfl)
  dsimp only [ballotParityToFun]
  split_ifs with h
  · apply congrArg Sum.inl
    apply EvenBallotPath.ext_steps
    · change 2 * e.1 / 2 = e.1; omega
    · rfl
  · exfalso; omega

theorem ballotParityEquiv_inr_cast {t₁ t₂ K : ℕ} (ht : t₁ = t₂) (e : OddBallotPath t₁ K) :
    ballotParityEquiv t₂ K ⟨2 * e.1 + 1, e.2.castTwoS ht⟩ = Sum.inr (e.castTwoS ht) := by
  subst ht
  change ballotParityToFun t₁ K ⟨2 * e.1 + 1, e.2.castTwoS rfl⟩ = Sum.inr (e.castTwoS rfl)
  dsimp only [ballotParityToFun]
  split_ifs with h
  · exfalso; omega
  · apply congrArg Sum.inr
    apply OddBallotPath.ext_steps
    · change (2 * e.1 + 1) / 2 = e.1; omega
    · rfl

theorem SymmDyckMid.ext {twoS K : ℕ} {d₁ d₂ : SymmDyckMid twoS K}
    (hc : d₁.1.1 = d₂.1.1) (hh : d₁.2.1 = d₂.2.1)
    (hs : d₁.2.2.steps = d₂.2.2.steps) : d₁ = d₂ := by
  rcases d₁ with ⟨⟨c₁, hc₁⟩, h₁, q₁⟩
  rcases d₂ with ⟨⟨c₂, hc₂⟩, h₂, q₂⟩
  dsimp only at hc hh hs
  subst hc hh
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (BallotPath.ext_steps hs))))

theorem ballotParityEquiv_eq_inl {twoS K h : ℕ} {q : BallotPath twoS K (h : ℤ)}
    {qEven : EvenBallotPath twoS K}
    (hbp : ballotParityEquiv twoS K ⟨h, q⟩ = Sum.inl qEven) :
    2 * qEven.1 = h ∧ qEven.2.steps = q.steps := by
  have hinv := congrArg (ballotParityEquiv twoS K).symm hbp
  rw [Equiv.symm_apply_apply] at hinv
  dsimp only [ballotParityEquiv, ballotParityInvFun] at hinv
  obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp hinv
  refine ⟨h1.symm, ?_⟩
  cases h1
  exact (congrArg BallotPath.steps (eq_of_heq h2)).symm

theorem ballotParityEquiv_eq_inr {twoS K h : ℕ} {q : BallotPath twoS K (h : ℤ)}
    {qOdd : OddBallotPath twoS K}
    (hbp : ballotParityEquiv twoS K ⟨h, q⟩ = Sum.inr qOdd) :
    2 * qOdd.1 + 1 = h ∧ qOdd.2.steps = q.steps := by
  have hinv := congrArg (ballotParityEquiv twoS K).symm hbp
  rw [Equiv.symm_apply_apply] at hinv
  dsimp only [ballotParityEquiv, ballotParityInvFun] at hinv
  obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp hinv
  refine ⟨h1.symm, ?_⟩
  cases h1
  exact (congrArg BallotPath.steps (eq_of_heq h2)).symm

theorem deltaFromMid_of_even_inl {m k t : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m }) (hc : c.1 % 2 = 0)
    (ht : t = 2 * m - c.1) (e : EvenBallotPath t (2 * k)) :
    deltaFromMid m k hk hkm ⟨c, 2 * e.1, e.2.castTwoS ht⟩ =
      if htop : c.1 / 2 = k - 1 then
        Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k)).symm
          (.inl ⟨PLift.up (by omega), e.castTwoS (by have := c.2.1; have := c.2.2; omega)⟩))
      else
        let i : Fin (k - 1) := ⟨c.1 / 2, by have := c.2.1; omega⟩
        deltaFromMidNonTop m k hk hkm i (e.castTwoS (by
          have := c.2.1; have := c.2.2; dsimp only [i]; omega)) := by
  have hc_lt := c.2.1
  have hc_le := c.2.2
  dsimp only [deltaFromMid]
  have hodd : ¬ c.1 % 2 = 1 := by omega
  simp only [hodd, ↓reduceDIte]
  rw [ballotParityEquiv_inl_cast ht e]
  dsimp only
  split_ifs with htop
  · apply congrArg Sum.inr
    exact congrArg (freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k)).symm
      (congrArg Sum.inl (congrArg (Prod.mk (PLift.up _)) (EvenBallotPath.ext_steps rfl rfl)))
  · exact deltaFromMidNonTop_cast m k hk hkm _ _ rfl rfl rfl

theorem deltaFromMid_of_even_inr {m k t : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m }) (hc : c.1 % 2 = 0)
    (ht : t = 2 * m - c.1) (e : OddBallotPath t (2 * k)) :
    deltaFromMid m k hk hkm ⟨c, 2 * e.1 + 1, e.2.castTwoS ht⟩ =
      let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k ∧ 2 * l ≤ 2 * (m + 1) } :=
        ⟨c.1 / 2 + 1, by omega, by have := c.2.1; omega,
          by have := c.2.1; have := c.2.2; omega⟩
      Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k)).symm
        (.inr ⟨l, e.castTwoS (by have := c.2.1; have := c.2.2; dsimp only [l]; omega)⟩)) := by
  have hc_lt := c.2.1
  have hc_le := c.2.2
  dsimp only [deltaFromMid]
  have hodd : ¬ c.1 % 2 = 1 := by omega
  simp only [hodd, ↓reduceDIte]
  rw [ballotParityEquiv_inr_cast ht e]
  dsimp only
  apply congrArg Sum.inr
  apply congrArg (freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k)).symm
  apply congrArg Sum.inr
  exact Sigma.ext rfl (heq_of_eq (OddBallotPath.ext_steps rfl rfl))

theorem deltaFromMid_deltaToMid_inl (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (i : Fin (k - 1)) (p : FreeBallotPath' (2 * (m - i.1)) (2 * k) 0) :
    deltaFromMid m k hk hkm (deltaToMid m k hk hkm (Sum.inl ⟨i, p⟩)) = Sum.inl ⟨i, p⟩ := by
  dsimp only [deltaToMid]
  cases hfp : freeBallotPrimeZeroEquiv (2 * (m - i.1)) (2 * k) p with
  | inl a =>
    rcases a with ⟨⟨hle⟩, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
    rw [deltaFromMid_of_even_inl hk hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (Sum.inr (Sum.inl ⟨⟨hle⟩, q⟩)))]
    have hnot : ¬ c.1 / 2 = k - 1 := by dsimp only [c]; omega
    simp only [hnot, ↓reduceDIte]
    rw [deltaFromMidNonTop_cast m k hk hkm i
      (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (Sum.inr (Sum.inl ⟨⟨hle⟩, q⟩)))]
    · dsimp only [deltaFromMidNonTop]
      rw [show evenBallotJoinLast (2 * (m - i.1)) (2 * k) =
        (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k) (by omega)).symm from rfl,
        Equiv.apply_symm_apply]
      dsimp only
      rw [← hfp, Equiv.symm_apply_apply]
    · exact Fin.ext (by dsimp only [c]; omega)
    · rfl
    · rfl
  | inr b =>
    rcases b with ⟨l, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
    rw [deltaFromMid_of_even_inl hk hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (Sum.inl ⟨l, q⟩))]
    have hnot : ¬ c.1 / 2 = k - 1 := by dsimp only [c]; omega
    simp only [hnot, ↓reduceDIte]
    rw [deltaFromMidNonTop_cast m k hk hkm i
      (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (Sum.inl ⟨l, q⟩))]
    · dsimp only [deltaFromMidNonTop]
      rw [show evenBallotJoinLast (2 * (m - i.1)) (2 * k) =
        (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k) (by omega)).symm from rfl,
        Equiv.apply_symm_apply]
      dsimp only
      rw [← hfp, Equiv.symm_apply_apply]
    · exact Fin.ext (by dsimp only [c]; omega)
    · rfl
    · rfl

theorem deltaFromMid_deltaToMid_inr (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (p : FreeBallotPath' (2 * (m + 1)) (2 * k) (-1)) :
    deltaFromMid m k hk hkm (deltaToMid m k hk hkm (Sum.inr p)) = Sum.inr p := by
  dsimp only [deltaToMid]
  cases hfp : freeBallotPrimeNegOneEquiv (2 * (m + 1)) (2 * k) p with
  | inl a =>
    rcases a with ⟨⟨hle⟩, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * (k - 1), by omega, by omega⟩
    rw [deltaFromMid_of_even_inl hk hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega) q]
    have htop : c.1 / 2 = k - 1 := by dsimp only [c]; omega
    simp only [htop, ↓reduceDIte]
    have hq : q.castTwoS (by omega) = q := EvenBallotPath.ext_steps rfl rfl
    rw [hq, ← hfp, Equiv.symm_apply_apply]
  | inr b =>
    rcases b with ⟨l, q⟩
    have hp := l.2.1
    have hl := l.2.2.1
    have h2l := l.2.2.2
    dsimp only
    by_cases hle : l.1 ≤ k
    · simp only [hle, ↓reduceDIte]
      let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * (l.1 - 1), by omega, by omega⟩
      rw [deltaFromMid_of_even_inr hk hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega) q]
      dsimp only
      let l' : { l : ℕ // 1 ≤ l ∧ l < 2 * k ∧ 2 * l ≤ 2 * (m + 1) } :=
        ⟨c.1 / 2 + 1, by omega, by dsimp only [c]; omega, by dsimp only [c]; omega⟩
      have hl_eq : l' = l := Subtype.ext (by dsimp only [l', c]; omega)
      have hsig :
          (⟨l', q.castTwoS (by dsimp only [l', c]; omega)⟩ :
              Σ l : { l : ℕ // 1 ≤ l ∧ l < 2 * k ∧ 2 * l ≤ 2 * (m + 1) },
                OddBallotPath (2 * (m + 1) - 2 * l.1) (2 * k)) = ⟨l, q⟩ :=
        Sigma.ext hl_eq (OddBallotPath.heq_of_steps (by dsimp only [l', c]; omega) rfl rfl)
      rw [hsig, ← hfp, Equiv.symm_apply_apply]
    · simp only [hle, ↓reduceDIte]
      dsimp only [deltaToMidInrAbove]
      set i : Fin (k - 1) := ⟨l.1 - k - 1, by omega⟩
      set q' : OddBallotPath (2 * (m - i.1) - 2 * k) (2 * k) :=
        q.castTwoS (by dsimp only [i]; omega)
      let c : { c : ℕ // c < 2 * k ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
      rw [deltaFromMid_of_even_inl hk hkm c (by dsimp only [c]; omega)
        (by dsimp only [c, i]; omega)
        (evenBallotJoinLast (2 * (m - i.1)) (2 * k)
          (Sum.inr (Sum.inr ⟨⟨by dsimp only [i]; omega⟩, q'⟩)))]
      have hnot : ¬ c.1 / 2 = k - 1 := by dsimp only [c]; omega
      simp only [hnot, ↓reduceDIte]
      rw [deltaFromMidNonTop_cast m k hk hkm i
        (evenBallotJoinLast (2 * (m - i.1)) (2 * k)
          (Sum.inr (Sum.inr ⟨⟨by dsimp only [i]; omega⟩, q'⟩)))]
      · dsimp only [deltaFromMidNonTop]
        rw [show evenBallotJoinLast (2 * (m - i.1)) (2 * k) =
          (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k) (by omega)).symm from rfl,
          Equiv.apply_symm_apply]
        dsimp only
        let l' : { l : ℕ // 1 ≤ l ∧ l < 2 * k ∧ 2 * l ≤ 2 * (m + 1) } :=
          ⟨k + 1 + i.1, by omega, by omega, by dsimp only [i]; omega⟩
        have hl_eq : l' = l := Subtype.ext (by dsimp only [l', i]; omega)
        have hsig :
            (⟨l', q'.castTwoS (by dsimp only [l', i]; omega)⟩ :
                Σ l : { l : ℕ // 1 ≤ l ∧ l < 2 * k ∧ 2 * l ≤ 2 * (m + 1) },
                  OddBallotPath (2 * (m + 1) - 2 * l.1) (2 * k)) = ⟨l, q⟩ :=
          Sigma.ext hl_eq (OddBallotPath.heq_of_steps (by dsimp only [l', i]; omega) rfl rfl)
        rw [hsig, ← hfp, Equiv.symm_apply_apply]
      · exact Fin.ext (by dsimp only [c]; omega)
      · rfl
      · rfl

theorem deltaFromMid_deltaToMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) (x : QEvenSet m k) :
    deltaFromMid m k hk hkm (deltaToMid m k hk hkm x) = x := by
  rcases x with ⟨i, p⟩ | p
  · exact deltaFromMid_deltaToMid_inl m k hk hkm i p
  · exact deltaFromMid_deltaToMid_inr m k hk hkm p

theorem deltaToMid_deltaFromMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (d : SymmDyckMid (2 * m) (2 * k)) :
    deltaToMid m k hk hkm (deltaFromMid m k hk hkm d) = d := by
  rcases d with ⟨⟨c, hc_lt, hc_le⟩, h, q⟩
  dsimp only [deltaFromMid]
  by_cases hodd_c : c % 2 = 1
  · exfalso
    have ht := q.toFreeBallotPath.twiceLen_eq
    have hm := twiceLen_mod_two_two_mul q.steps
    change twiceLen q.steps = 2 * m - c at ht
    omega
  · simp only [hodd_c, ↓reduceDIte]
    cases hbp : ballotParityEquiv (2 * m - c) (2 * k) ⟨h, q⟩ with
    | inr qOdd =>
      obtain ⟨hfst, hsteps⟩ := ballotParityEquiv_eq_inr hbp
      dsimp only [deltaToMid]
      rw [Equiv.apply_symm_apply]
      dsimp only
      have hle : c / 2 + 1 ≤ k := by omega
      simp only [hle, ↓reduceDIte]
      apply SymmDyckMid.ext (by dsimp only; omega) _ hsteps
      change 2 * qOdd.1 + 1 = h
      exact hfst
    | inl qEven =>
      obtain ⟨hfst, hsteps⟩ := ballotParityEquiv_eq_inl hbp
      by_cases htop : c / 2 = k - 1
      · simp only [htop, ↓reduceDIte]
        dsimp only [deltaToMid]
        rw [Equiv.apply_symm_apply]
        apply SymmDyckMid.ext (by dsimp only; omega) _ hsteps
        change 2 * qEven.1 = h
        exact hfst
      · simp only [htop, ↓reduceDIte]
        set i : Fin (k - 1) := ⟨c / 2, by omega⟩
        set qEven' : EvenBallotPath (2 * (m - i.1)) (2 * k) :=
          qEven.castTwoS (by dsimp only [i]; omega)
        dsimp only [deltaFromMidNonTop]
        cases hs : evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k) (by omega) qEven' with
        | inl a =>
          rcases a with ⟨l, q'⟩
          dsimp only [deltaToMid]
          rw [Equiv.apply_symm_apply]
          dsimp only
          have hs' := congrArg (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k) (by omega)).symm
            hs
          rw [Equiv.symm_apply_apply] at hs'
          dsimp only [evenBallotSplitLastEquiv] at hs'
          have h1 : (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inl ⟨l, q'⟩)).1 = qEven'.1 :=
            (congrArg Sigma.fst hs').symm
          have h2 := congrArg (fun x : EvenBallotPath (2 * (m - i.1)) (2 * k) => x.2.steps) hs'
          apply SymmDyckMid.ext (by dsimp only [i]; omega)
          · change 2 * (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inl ⟨l, q'⟩)).1 = h
            rw [h1]; exact hfst
          · exact h2.symm.trans hsteps
        | inr b =>
          rcases b with ⟨⟨hle⟩, q'⟩ | ⟨⟨hle⟩, q'⟩
          · dsimp only [deltaToMid]
            rw [Equiv.apply_symm_apply]
            dsimp only
            have hs' := congrArg
              (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k) (by omega)).symm hs
            rw [Equiv.symm_apply_apply] at hs'
            dsimp only [evenBallotSplitLastEquiv] at hs'
            have h1 :
                (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inr (.inl ⟨⟨hle⟩, q'⟩))).1 =
                  qEven'.1 :=
              (congrArg Sigma.fst hs').symm
            have h2 := congrArg
              (fun x : EvenBallotPath (2 * (m - i.1)) (2 * k) => x.2.steps) hs'
            apply SymmDyckMid.ext (by dsimp only [i]; omega)
            · change 2 *
                  (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inr (.inl ⟨⟨hle⟩, q'⟩))).1 = h
              rw [h1]; exact hfst
            · exact h2.symm.trans hsteps
          · dsimp only [deltaToMid]
            rw [Equiv.apply_symm_apply]
            dsimp only
            split_ifs with hle_k
            · exfalso; omega
            · rw [deltaToMidInrAbove_cast m k hk hkm i hle q']
              · dsimp only [deltaToMidInrAbove]
                have hs' := congrArg
                  (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k) (by omega)).symm hs
                rw [Equiv.symm_apply_apply] at hs'
                dsimp only [evenBallotSplitLastEquiv] at hs'
                have h1 :
                    (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inr (.inr ⟨⟨hle⟩, q'⟩))).1 =
                      qEven'.1 :=
                  (congrArg Sigma.fst hs').symm
                have h2 := congrArg
                  (fun x : EvenBallotPath (2 * (m - i.1)) (2 * k) => x.2.steps) hs'
                apply SymmDyckMid.ext (by dsimp only [i]; omega)
                · change 2 *
                      (evenBallotJoinLast (2 * (m - i.1)) (2 * k) (.inr (.inr ⟨⟨hle⟩, q'⟩))).1 = h
                  rw [h1]; exact hfst
                · exact h2.symm.trans hsteps
              · exact Fin.ext (by dsimp only [i]; omega)
              · rfl
              · rfl

/-- For $k \ge 1$ and $k \le m + 1$, there is an explicit bijection
$\delta : \mathcal{Q}(m, k) \simeq \mathcal{SD}(2m, 2k)$. -/
def deltaEquiv (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    QEvenSet m k ≃ SymmDyckPath (2 * m) (2 * k) :=
  Equiv.trans
    { toFun := deltaToMid m k hk hkm
      invFun := deltaFromMid m k hk hkm
      left_inv := deltaFromMid_deltaToMid m k hk hkm
      right_inv := deltaToMid_deltaFromMid m k hk hkm }
    (symmDyckMidEquiv (2 * m) (2 * k) (by omega)).symm

/-- Explicit cardinality of `QEvenSet 1 3` (equal to `1`), witnessing the sharpness of `k ≤ m + 1`
in `deltaEquiv`. -/
theorem card_qEvenSet_one_three : Fintype.card (QEvenSet 1 3) = 1 := by
  have h1 : IsEmpty (FreeBallotPath' 0 6 0) := isEmpty_freeBallotPath'_zero (by omega) 0
  have h2 : IsEmpty (FreeBallotPath' 4 6 (-1)) :=
    ⟨fun p => by
      rcases (freeBallotPrimeEquiv 4 6 (-1)) p with ⟨⟨h⟩, _⟩ | ⟨l, q⟩
      · omega
      · have hp := l.2.1
        have h2l := l.2.2.2
        have ht := q.twiceLen_eq
        have hh := q.height_eq
        rcases hq : q.steps with _ | ⟨s, rest⟩
        · rw [hq] at hh; simp at hh
        · rw [hq, twiceLen_cons] at ht
          rw [hq, pathHeight_cons] at hh
          cases s with
          | up => simp at ht; omega
          | down => simp at ht; omega
          | horiz l' hl'1 hl'6 =>
            simp only [BallotStep.twiceDx_horiz] at ht
            simp only [BallotStep.dy_horiz] at hh
            have hrest0 : rest = [] := by
              rcases rest with _ | ⟨s', r'⟩
              · rfl
              · rw [twiceLen_cons] at ht; cases s' <;> simp at ht <;> omega
            subst hrest0
            simp at hh⟩
  let only : FreeBallotPath' 2 6 0 :=
    ⟨⟨[BallotStep.horiz 1 (by decide) (by decide)], by simp, by simp⟩,
     ⟨.horiz 1 (by decide) (by decide), rfl, by simp⟩⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨Sum.inl ⟨0, only⟩, fun x => ?_⟩
  rcases x with ⟨i, p⟩ | p
  · rcases i with ⟨_ | _ | _, hi⟩
    · apply congrArg Sum.inl
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Subtype.ext
      apply FreeBallotPath.ext
      rcases p with ⟨⟨steps, htw, hht⟩, hp⟩
      rcases steps with _ | ⟨s, rest⟩
      · simp at htw
      · cases s with
        | up =>
          obtain ⟨a, ha, hne⟩ := hp
          simp at ha
          exact absurd ha.symm hne
        | down => rw [twiceLen_cons] at htw; simp at htw; omega
        | horiz l hl1 hl6 =>
          rw [twiceLen_cons, BallotStep.twiceDx_horiz] at htw
          have hl : l = 1 := by omega
          subst hl
          rcases rest with _ | ⟨s', rest'⟩
          · rfl
          · rw [twiceLen_cons] at htw
            cases s' <;> simp at htw; omega
    · exact False.elim (h1.false p)
    · omega
  · exact False.elim (h2.false p)

/-- Counterexample showing `k ≤ m + 1` is sharp in `deltaEquiv`: `QEvenSet 1 3` has cardinality `1`
whereas `SymmDyckPath 2 6` contains at least two distinct paths (`H_2` and `H_1 H_1`). -/
theorem not_nonempty_delta_one_three : IsEmpty (QEvenSet 1 3 ≃ SymmDyckPath 2 6) :=
  ⟨fun e => by
    let p₁ : SymmDyckPath 2 6 :=
      ⟨⟨⟨[.horiz 2 (by decide) (by decide)], by decide, by decide⟩, by decide⟩, by decide⟩
    let p₂ : SymmDyckPath 2 6 :=
      ⟨⟨⟨[.horiz 1 (by decide) (by decide), .horiz 1 (by decide) (by decide)],
          by decide, by decide⟩, by decide⟩, by decide⟩
    have hlt : 1 < Fintype.card (SymmDyckPath 2 6) :=
      Fintype.one_lt_card_iff.mpr ⟨p₁, p₂, by decide⟩
    have heq := Fintype.card_congr e
    rw [card_qEvenSet_one_three] at heq
    omega⟩

end Papers.arxiv_1905_00570

end
