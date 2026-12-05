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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Ballot $(s, k)$-Paths, Symmetric Dyck Paths, and $\alpha, \beta$ Bijections

This module formalizes free ballot $(s, k)$-paths, ballot $(s, k)$-paths, $(s, k)$-Dyck paths,
symmetric $(s, k)$-Dyck paths, the auxiliary path families $\mathcal{Q}(m, k)$,
$\mathcal{Q}'(m, k)$, and $\mathcal{Q}^*(m, k)$, and the explicit path-decomposition bijections
$\alpha$ and $\beta$ in Lean with standard axioms.

Horizontal span is indexed by `twoS : ℕ` representing $2s$ to handle integer ($k$ even) and
half-integer ($k$ odd) horizontal coordinates uniformly, while exact geometric coordinates in
$\mathbb{Q} \times \mathbb{Z}$ are given via `BallotStep.dx` and `pathVertices`.

## Main declarations

- `Papers.arxiv_1905_00570.BallotStep`: elementary up ($U_{k/2}$), down ($D_{k/2}$), and
  horizontal ($H_\ell$, $1 \le \ell < k$) steps, equipped with `DecidableEq` and `Fintype`.
- `Papers.arxiv_1905_00570.twiceLen`, `Papers.arxiv_1905_00570.pathHeight`,
  `Papers.arxiv_1905_00570.IsNonnegPath`, `Papers.arxiv_1905_00570.pathComplement`,
  `Papers.arxiv_1905_00570.pathRevComplement`: step-list length, height, nonnegativity,
  complement $P^c$, and reverse complement $P^{rc}$.
- `Papers.arxiv_1905_00570.pathVertices`,
  `Papers.arxiv_1905_00570.pathRevComplement_eq_self_iff_reflect_vertices`: lattice vertices in
  $\mathbb{Q} \times \mathbb{Z}$ and equivalence between $P^{rc} = P$ and reflection symmetry
  across $x = s / 2$.
- `Papers.arxiv_1905_00570.FreeBallotPath`, `Papers.arxiv_1905_00570.BallotPath`,
  `Papers.arxiv_1905_00570.DyckPath`, `Papers.arxiv_1905_00570.SymmDyckPath`,
  `Papers.arxiv_1905_00570.FreeBallotPath'`, `Papers.arxiv_1905_00570.EvenBallotPath`,
  `Papers.arxiv_1905_00570.OddBallotPath`, `Papers.arxiv_1905_00570.QEvenSet`,
  `Papers.arxiv_1905_00570.QOddSet`, `Papers.arxiv_1905_00570.QOddStarSet`: path carrier types
  and `Fintype` instances.
- `Papers.arxiv_1905_00570.alphaEquiv`: explicit bijection
  $\alpha : \mathcal{FB}_0(s, k) \simeq \mathcal{B}^e(s, k)$ via leftmost lowest vertex
  decomposition.
- `Papers.arxiv_1905_00570.betaEquiv`: explicit bijection
  $\beta : \mathcal{FB}_{-1}(s, k) \simeq \mathcal{B}^o(s, k)$ via rightmost $x$-axis vertex
  decomposition.

## Source correspondence

- Section 1 (lines 133–168, Figure 2): ballot $(s, k)$-paths, $(s, k)$-Dyck paths, symmetric
  $(s, k)$-Dyck paths, and the symmetric $(10, 4)$-Dyck path $U_2 H_2 H_2 H_2 D_2$.
- Section 2.1 (lines 705–714) & Section 2.2 (lines 1157, 1288): $\mathcal{FB}_n(s, k)$,
  $\mathcal{FB}'_n(m, k)$, $\mathcal{SD}(s, k)$, $\mathcal{Q}(m, k)$, $\mathcal{Q}'(m, k)$, and
  $\mathcal{Q}^*(m, k)$.
- Section 2.1 (lines 1065–1106, Figures 8–11): complement $P^c$, reverse complement $P^{rc}$,
  bijections $\alpha$ and $\beta$, and worked path decompositions.
-/

@[expose] public section

namespace Papers.arxiv_1905_00570

/-! ### Elementary Ballot Steps -/

/-- Elementary step of a (free) ballot $(s, k)$-path: an up step $U_{k/2} = (k/2, 1)$, a down step
$D_{k/2} = (k/2, -1)$, or a horizontal step $H_\ell = (\ell, 0)$ with $1 \le \ell < k$. -/
inductive BallotStep (k : ℕ) : Type
  | up : BallotStep k
  | down : BallotStep k
  | horiz (len : ℕ) (hlen_pos : 1 ≤ len) (hlen_lt : len < k) : BallotStep k
  deriving DecidableEq

/-- Equivalence between `BallotStep k` and `Option (Option (Fin (k - 1)))`. -/
def BallotStep.equivOption (k : ℕ) : BallotStep k ≃ Option (Option (Fin (k - 1))) where
  toFun
    | .up => none
    | .down => some none
    | .horiz len _ _ => some (some ⟨len - 1, by omega⟩)
  invFun
    | none => .up
    | some none => .down
    | some (some i) => .horiz (i.1 + 1) (by omega) (by omega)
  left_inv := by rintro (_ | _ | ⟨len, hp, hl⟩) <;> simp; omega
  right_inv := by rintro (_ | (_ | i)) <;> simp

instance instFintypeBallotStep (k : ℕ) : Fintype (BallotStep k) :=
  Fintype.ofEquiv (Option (Option (Fin (k - 1)))) (BallotStep.equivOption k).symm

@[simp, grind =]
theorem BallotStep.card_eq (k : ℕ) : Fintype.card (BallotStep k) = (k - 1) + 2 := by
  rw [Fintype.card_congr (BallotStep.equivOption k)]; simp [Nat.add_assoc]

/-- Doubled horizontal displacement $2 \Delta x \in \mathbb{N}$ of a ballot step. -/
def BallotStep.twiceDx {k : ℕ} : BallotStep k → ℕ
  | .up => k
  | .down => k
  | .horiz len _ _ => 2 * len

@[simp, grind =] theorem BallotStep.twiceDx_up {k : ℕ} :
    (BallotStep.up : BallotStep k).twiceDx = k := rfl
@[simp, grind =] theorem BallotStep.twiceDx_down {k : ℕ} :
    (BallotStep.down : BallotStep k).twiceDx = k := rfl
@[simp, grind =] theorem BallotStep.twiceDx_horiz {k : ℕ} (len : ℕ) (hp : 1 ≤ len) (hl : len < k) :
    (BallotStep.horiz len hp hl).twiceDx = 2 * len := rfl

theorem BallotStep.twiceDx_pos {k : ℕ} (hk : 1 ≤ k) (s : BallotStep k) : 0 < s.twiceDx := by
  cases s with
  | up | down => exact hk
  | horiz len hp _ => change 0 < 2 * len; omega

/-- Rational horizontal displacement $\Delta x \in \mathbb{Q}$ of a ballot step. -/
def BallotStep.dx {k : ℕ} (s : BallotStep k) : ℚ := (s.twiceDx : ℚ) / 2

theorem BallotStep.dx_def {k : ℕ} (s : BallotStep k) : s.dx = (s.twiceDx : ℚ) / 2 := rfl

@[simp, grind =] theorem BallotStep.dx_up {k : ℕ} :
    (BallotStep.up : BallotStep k).dx = (k : ℚ) / 2 := rfl
@[simp, grind =] theorem BallotStep.dx_down {k : ℕ} :
    (BallotStep.down : BallotStep k).dx = (k : ℚ) / 2 := rfl
@[simp, grind =] theorem BallotStep.dx_horiz {k : ℕ} (len : ℕ) (hp : 1 ≤ len) (hl : len < k) :
    (BallotStep.horiz len hp hl).dx = (len : ℚ) := by simp [BallotStep.dx]

/-- Vertical displacement $\Delta y \in \mathbb{Z}$ of a ballot step. -/
def BallotStep.dy {k : ℕ} : BallotStep k → ℤ
  | .up => 1
  | .down => -1
  | .horiz _ _ _ => 0

@[simp, grind =] theorem BallotStep.dy_up {k : ℕ} : (BallotStep.up : BallotStep k).dy = 1 := rfl
@[simp, grind =] theorem BallotStep.dy_down {k : ℕ} :
    (BallotStep.down : BallotStep k).dy = -1 := rfl
@[simp, grind =] theorem BallotStep.dy_horiz {k : ℕ} (len : ℕ) (hp : 1 ≤ len) (hl : len < k) :
    (BallotStep.horiz len hp hl).dy = 0 := rfl

theorem BallotStep.dy_bounds {k : ℕ} (s : BallotStep k) : -1 ≤ s.dy ∧ s.dy ≤ 1 := by
  cases s <;> simp [BallotStep.dy]

theorem BallotStep.dx_dy_injective {k : ℕ} {s₁ s₂ : BallotStep k}
    (hdx : s₁.dx = s₂.dx) (hdy : s₁.dy = s₂.dy) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all

/-- Complement of a ballot step, interchanging `up` and `down` while fixing horizontal steps. -/
def BallotStep.complement {k : ℕ} : BallotStep k → BallotStep k
  | .up => .down
  | .down => .up
  | .horiz len hp hl => .horiz len hp hl

@[simp, grind =] theorem BallotStep.complement_up {k : ℕ} :
    (BallotStep.up : BallotStep k).complement = .down := rfl
@[simp, grind =] theorem BallotStep.complement_down {k : ℕ} :
    (BallotStep.down : BallotStep k).complement = .up := rfl
@[simp, grind =] theorem BallotStep.complement_horiz {k : ℕ} (len : ℕ) (hp : 1 ≤ len)
    (hl : len < k) : (BallotStep.horiz len hp hl).complement = .horiz len hp hl := rfl

@[simp, grind =]
theorem BallotStep.complement_complement {k : ℕ} (s : BallotStep k) :
    s.complement.complement = s := by cases s <;> rfl

theorem BallotStep.complement_involutive {k : ℕ} :
    Function.Involutive (BallotStep.complement (k := k)) := BallotStep.complement_complement

theorem BallotStep.complement_injective {k : ℕ} :
    Function.Injective (BallotStep.complement (k := k)) :=
  BallotStep.complement_involutive.injective

@[simp, grind =] theorem BallotStep.twiceDx_complement {k : ℕ} (s : BallotStep k) :
    s.complement.twiceDx = s.twiceDx := by cases s <;> rfl
@[simp, grind =] theorem BallotStep.dx_complement {k : ℕ} (s : BallotStep k) :
    s.complement.dx = s.dx := by simp [BallotStep.dx]
@[simp, grind =] theorem BallotStep.dy_complement {k : ℕ} (s : BallotStep k) :
    s.complement.dy = -s.dy := by cases s <;> rfl

theorem BallotStep.complement_eq_self_iff {k : ℕ} (s : BallotStep k) :
    s.complement = s ↔ ∃ len hp hl, s = .horiz len hp hl := by
  cases s with
  | up | down => simp
  | horiz len hp hl => exact ⟨fun _ => ⟨len, hp, hl, rfl⟩, fun _ => rfl⟩

/-! ### Step-List Length, Height, Nonnegativity, Complement, and Reverse Complement -/

/-- Doubled horizontal span $2s = \sum_i 2 \Delta x_i$ of a sequence of ballot steps. -/
def twiceLen {k : ℕ} (steps : List (BallotStep k)) : ℕ :=
  (steps.map BallotStep.twiceDx).sum

theorem twiceLen_def {k : ℕ} (steps : List (BallotStep k)) :
    twiceLen steps = (steps.map BallotStep.twiceDx).sum := rfl

@[simp, grind =] theorem twiceLen_nil {k : ℕ} : twiceLen ([] : List (BallotStep k)) = 0 := rfl
@[simp, grind =] theorem twiceLen_cons {k : ℕ} (s : BallotStep k) (steps : List (BallotStep k)) :
    twiceLen (s :: steps) = s.twiceDx + twiceLen steps := by simp [twiceLen]
@[grind =] theorem twiceLen_singleton {k : ℕ} (s : BallotStep k) :
    twiceLen [s] = s.twiceDx := by simp [twiceLen]
@[simp, grind =] theorem twiceLen_append {k : ℕ} (p q : List (BallotStep k)) :
    twiceLen (p ++ q) = twiceLen p + twiceLen q := by simp [twiceLen]
@[simp, grind =] theorem twiceLen_reverse {k : ℕ} (steps : List (BallotStep k)) :
    twiceLen steps.reverse = twiceLen steps := by simp [twiceLen]

theorem twiceLen_take_add_drop {k : ℕ} (steps : List (BallotStep k)) (i : ℕ) :
    twiceLen (steps.take i) + twiceLen (steps.drop i) = twiceLen steps := by
  rw [← twiceLen_append, List.take_append_drop]

theorem length_le_twiceLen {k : ℕ} (hk : 1 ≤ k) (steps : List (BallotStep k)) :
    steps.length ≤ twiceLen steps := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    simp only [List.length_cons, twiceLen_cons]
    have hs := BallotStep.twiceDx_pos hk s; omega

theorem eq_nil_of_twiceLen_eq_zero {k : ℕ} (hk : 1 ≤ k) {steps : List (BallotStep k)}
    (h : twiceLen steps = 0) : steps = [] := by
  have hlen := length_le_twiceLen hk steps
  rwa [h, Nat.le_zero, List.length_eq_zero_iff] at hlen

/-- Total vertical displacement (ending height) $\sum_i \Delta y_i \in \mathbb{Z}$. -/
def pathHeight {k : ℕ} (steps : List (BallotStep k)) : ℤ :=
  (steps.map BallotStep.dy).sum

theorem pathHeight_def {k : ℕ} (steps : List (BallotStep k)) :
    pathHeight steps = (steps.map BallotStep.dy).sum := rfl

@[simp, grind =] theorem pathHeight_nil {k : ℕ} : pathHeight ([] : List (BallotStep k)) = 0 := rfl
@[simp, grind =] theorem pathHeight_cons {k : ℕ} (s : BallotStep k) (steps : List (BallotStep k)) :
    pathHeight (s :: steps) = s.dy + pathHeight steps := by simp [pathHeight]
@[grind =] theorem pathHeight_singleton {k : ℕ} (s : BallotStep k) :
    pathHeight [s] = s.dy := by simp [pathHeight]
@[simp, grind =] theorem pathHeight_append {k : ℕ} (p q : List (BallotStep k)) :
    pathHeight (p ++ q) = pathHeight p + pathHeight q := by simp [pathHeight]
@[simp, grind =] theorem pathHeight_reverse {k : ℕ} (steps : List (BallotStep k)) :
    pathHeight steps.reverse = pathHeight steps := by simp [pathHeight]

theorem pathHeight_take_add_drop {k : ℕ} (steps : List (BallotStep k)) (i : ℕ) :
    pathHeight (steps.take i) + pathHeight (steps.drop i) = pathHeight steps := by
  rw [← pathHeight_append, List.take_append_drop]

theorem pathHeight_take_succ_bounds {k : ℕ} (steps : List (BallotStep k)) (i : ℕ) :
    pathHeight (steps.take i) - 1 ≤ pathHeight (steps.take (i + 1)) ∧
      pathHeight (steps.take (i + 1)) ≤ pathHeight (steps.take i) + 1 := by
  induction steps generalizing i with
  | nil => simp
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, pathHeight_nil, List.take_succ_cons, pathHeight_cons]
      have hb := BallotStep.dy_bounds s; omega
    | succ j =>
      simp only [List.take_succ_cons, pathHeight_cons]
      have hj := ih j; omega

/-- Discrete intermediate value theorem for ballot-step sequences. -/
theorem exists_prefixHeight_eq {k : ℕ} (steps : List (BallotStep k)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ steps.length) (h : ℤ)
    (hbtw : (pathHeight (steps.take i) ≤ h ∧ h ≤ pathHeight (steps.take j)) ∨
      (pathHeight (steps.take j) ≤ h ∧ h ≤ pathHeight (steps.take i))) :
    ∃ m, i ≤ m ∧ m ≤ j ∧ pathHeight (steps.take m) = h := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact ⟨0, le_rfl, le_rfl, by omega⟩
  | succ j' ih =>
    by_cases heq : i = j' + 1
    · subst heq; exact ⟨j' + 1, le_rfl, le_rfl, by omega⟩
    · by_cases hlast : pathHeight (steps.take (j' + 1)) = h
      · exact ⟨j' + 1, hij, le_rfl, hlast⟩
      · have hstep := pathHeight_take_succ_bounds steps j'
        obtain ⟨m, him, hmj', hm⟩ := ih (by omega) (by omega) (by omega)
        exact ⟨m, him, by omega, hm⟩

/-- Complement $P^c$ of a step sequence, obtained by interchanging up and down steps. -/
def pathComplement {k : ℕ} (steps : List (BallotStep k)) : List (BallotStep k) :=
  steps.map BallotStep.complement

theorem pathComplement_def {k : ℕ} (steps : List (BallotStep k)) :
    pathComplement steps = steps.map BallotStep.complement := rfl

@[simp, grind =] theorem pathComplement_nil {k : ℕ} :
    pathComplement ([] : List (BallotStep k)) = [] := rfl
@[simp, grind =] theorem pathComplement_cons {k : ℕ} (s : BallotStep k)
    (steps : List (BallotStep k)) :
    pathComplement (s :: steps) = s.complement :: pathComplement steps := rfl
@[simp, grind =] theorem pathComplement_singleton {k : ℕ} (s : BallotStep k) :
    pathComplement [s] = [s.complement] := rfl
@[simp, grind =] theorem pathComplement_append {k : ℕ} (p q : List (BallotStep k)) :
    pathComplement (p ++ q) = pathComplement p ++ pathComplement q := by simp [pathComplement]
@[simp, grind =] theorem pathComplement_reverse {k : ℕ} (steps : List (BallotStep k)) :
    pathComplement steps.reverse = (pathComplement steps).reverse := by simp [pathComplement]
@[simp, grind =] theorem pathComplement_take {k : ℕ} (steps : List (BallotStep k)) (i : ℕ) :
    (pathComplement steps).take i = pathComplement (steps.take i) := by
  simp [pathComplement, List.map_take]
@[simp, grind =] theorem pathComplement_drop {k : ℕ} (steps : List (BallotStep k)) (i : ℕ) :
    (pathComplement steps).drop i = pathComplement (steps.drop i) := by
  simp [pathComplement, List.map_drop]
@[simp, grind =] theorem pathComplement_pathComplement {k : ℕ} (steps : List (BallotStep k)) :
    pathComplement (pathComplement steps) = steps := by
  induction steps <;> simp_all
@[simp, grind =] theorem length_pathComplement {k : ℕ} (steps : List (BallotStep k)) :
    (pathComplement steps).length = steps.length := by simp [pathComplement]
@[simp, grind =] theorem twiceLen_pathComplement {k : ℕ} (steps : List (BallotStep k)) :
    twiceLen (pathComplement steps) = twiceLen steps := by
  induction steps <;> simp_all
@[simp, grind =] theorem pathHeight_pathComplement {k : ℕ} (steps : List (BallotStep k)) :
    pathHeight (pathComplement steps) = -pathHeight steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [pathComplement_cons, pathHeight_cons, BallotStep.dy_complement, ih]; omega

/-- Reverse complement $P^{rc}$ of a step sequence, reading right-to-left and complementing. -/
def pathRevComplement {k : ℕ} (steps : List (BallotStep k)) : List (BallotStep k) :=
  steps.reverse.map BallotStep.complement

theorem pathRevComplement_def {k : ℕ} (steps : List (BallotStep k)) :
    pathRevComplement steps = steps.reverse.map BallotStep.complement := rfl

theorem pathRevComplement_eq_reverse_pathComplement {k : ℕ} (steps : List (BallotStep k)) :
    pathRevComplement steps = (pathComplement steps).reverse := by
  simp [pathRevComplement, pathComplement]

theorem pathRevComplement_eq_pathComplement_reverse {k : ℕ} (steps : List (BallotStep k)) :
    pathRevComplement steps = pathComplement steps.reverse := rfl

@[simp, grind =] theorem pathRevComplement_nil {k : ℕ} :
    pathRevComplement ([] : List (BallotStep k)) = [] := rfl
@[simp, grind =] theorem pathRevComplement_singleton {k : ℕ} (s : BallotStep k) :
    pathRevComplement [s] = [s.complement] := rfl
@[simp, grind =] theorem pathRevComplement_cons {k : ℕ} (s : BallotStep k)
    (steps : List (BallotStep k)) :
    pathRevComplement (s :: steps) = pathRevComplement steps ++ [s.complement] := by
  simp [pathRevComplement]
@[simp, grind =] theorem pathRevComplement_append {k : ℕ} (p q : List (BallotStep k)) :
    pathRevComplement (p ++ q) = pathRevComplement q ++ pathRevComplement p := by
  simp [pathRevComplement]
@[simp, grind =] theorem pathRevComplement_pathRevComplement {k : ℕ}
    (steps : List (BallotStep k)) : pathRevComplement (pathRevComplement steps) = steps := by
  induction steps <;> simp_all
@[simp, grind =] theorem pathComplement_pathRevComplement {k : ℕ} (steps : List (BallotStep k)) :
    pathComplement (pathRevComplement steps) = steps.reverse := by
  rw [pathRevComplement_eq_pathComplement_reverse, pathComplement_pathComplement]
@[simp, grind =] theorem pathRevComplement_pathComplement {k : ℕ} (steps : List (BallotStep k)) :
    pathRevComplement (pathComplement steps) = steps.reverse := by
  rw [pathRevComplement_eq_reverse_pathComplement, pathComplement_pathComplement]
@[simp, grind =] theorem length_pathRevComplement {k : ℕ} (steps : List (BallotStep k)) :
    (pathRevComplement steps).length = steps.length := by simp [pathRevComplement]
@[simp, grind =] theorem twiceLen_pathRevComplement {k : ℕ} (steps : List (BallotStep k)) :
    twiceLen (pathRevComplement steps) = twiceLen steps := by
  simp [pathRevComplement_eq_pathComplement_reverse]
@[simp, grind =] theorem pathHeight_pathRevComplement {k : ℕ} (steps : List (BallotStep k)) :
    pathHeight (pathRevComplement steps) = -pathHeight steps := by
  simp [pathRevComplement_eq_pathComplement_reverse]

theorem take_pathRevComplement {k : ℕ} (steps : List (BallotStep k)) (i : ℕ) :
    (pathRevComplement steps).take i = pathRevComplement (steps.drop (steps.length - i)) := by
  simp [pathRevComplement, List.take_reverse, List.map_reverse]

theorem drop_pathRevComplement {k : ℕ} (steps : List (BallotStep k)) (i : ℕ) :
    (pathRevComplement steps).drop i = pathRevComplement (steps.take (steps.length - i)) := by
  simp [pathRevComplement, List.drop_reverse, List.map_reverse]

/-- Structural characterization of reverse-complement-invariant step sequences. -/
theorem eq_append_pathRevComplement_or_horiz_of_pathRevComplement_eq_self {k : ℕ}
    {steps : List (BallotStep k)} (hsym : pathRevComplement steps = steps) :
    (∃ q : List (BallotStep k), steps = q ++ pathRevComplement q) ∨
      ∃ (q : List (BallotStep k)) (len : ℕ) (hp : 1 ≤ len) (hl : len < k),
        steps = q ++ [BallotStep.horiz len hp hl] ++ pathRevComplement q := by
  rcases Nat.even_or_odd' steps.length with ⟨m, hm | hm⟩
  · left
    refine ⟨steps.take m, ?_⟩
    have hsplit : steps = steps.take m ++ steps.drop m := (List.take_append_drop m steps).symm
    have hlen_take : (steps.take m).length = m := by simp; omega
    have hlen_drop : (steps.drop m).length = m := by simp; omega
    have hrc : pathRevComplement (steps.drop m) ++ pathRevComplement (steps.take m) =
        steps.take m ++ steps.drop m := by
      rw [← pathRevComplement_append, ← hsplit, hsym]
    have hdrop : steps.drop m = pathRevComplement (steps.take m) := by
      have h := congrArg (List.drop m) hrc
      rw [List.drop_append_of_le_length (by rw [length_pathRevComplement, hlen_drop]),
        List.drop_append_of_le_length (by rw [hlen_take])] at h
      have hnil1 : (pathRevComplement (steps.drop m)).drop m = [] := by
        simp [length_pathRevComplement, hlen_drop]
      have hnil2 : (steps.take m).drop m = [] := by simp
      simpa [length_pathRevComplement, hlen_drop, hlen_take, hnil1, hnil2] using h.symm
    exact hsplit.trans (congrArg (steps.take m ++ ·) hdrop)
  · right
    have hm_lt : m < steps.length := by omega
    let q := steps.take m
    let mid := steps[m]
    let r := steps.drop (m + 1)
    have hsplit : steps = q ++ [mid] ++ r := by
      conv_lhs => rw [← List.take_append_drop m steps, List.drop_eq_getElem_cons hm_lt]
      simp [q, mid, r]
    have hq_len : q.length = m := by dsimp [q]; simp; omega
    have hr_len : r.length = m := by dsimp [r]; simp; omega
    have hrc : pathRevComplement r ++ [mid.complement] ++ pathRevComplement q =
        q ++ [mid] ++ r := by
      calc pathRevComplement r ++ [mid.complement] ++ pathRevComplement q
          = pathRevComplement (q ++ [mid] ++ r) := by simp [List.append_assoc]
        _ = q ++ [mid] ++ r := by rw [← hsplit, hsym]
    have htail : mid.complement :: pathRevComplement q = mid :: r := by
      have h := congrArg (List.drop m) hrc
      simp only [List.append_assoc, List.singleton_append] at h
      rw [List.drop_append_of_le_length (by rw [length_pathRevComplement, hr_len]),
        List.drop_append_of_le_length (by rw [hq_len])] at h
      have hnil1 : (pathRevComplement r).drop m = [] := by simp [length_pathRevComplement, hr_len]
      have hnil2 : q.drop m = [] := by simp [hq_len]
      simpa [length_pathRevComplement, hr_len, hq_len, hnil1, hnil2] using h
    obtain ⟨len, hp, hl, hmid_horiz⟩ :=
      (BallotStep.complement_eq_self_iff mid).mp (List.cons.inj htail).1
    exact ⟨q, len, hp, hl, by rw [hsplit, hmid_horiz, (List.cons.inj htail).2.symm]⟩

/-- Boolean check that every prefix of `steps` starting at height `acc` stays at height $\ge 0$. -/
def nonnegPrefixesFrom {k : ℕ} (acc : ℤ) : List (BallotStep k) → Bool
  | [] => decide (0 ≤ acc)
  | s :: rest => decide (0 ≤ acc) && nonnegPrefixesFrom (acc + s.dy) rest

theorem nonnegPrefixesFrom_eq_true_iff {k : ℕ} (acc : ℤ) (steps : List (BallotStep k)) :
    nonnegPrefixesFrom acc steps = true ↔
      ∀ i ≤ steps.length, 0 ≤ acc + pathHeight (steps.take i) := by
  induction steps generalizing acc with
  | nil => simp [nonnegPrefixesFrom]
  | cons s rest ih =>
    simp only [nonnegPrefixesFrom, Bool.and_eq_true, decide_eq_true_eq, ih, List.length_cons]
    constructor
    · rintro ⟨h0, hrest⟩ (_ | j) hi
      · simpa using h0
      · have hj := hrest j (by omega)
        simp only [List.take_succ_cons, pathHeight_cons]; omega
    · intro h
      refine ⟨by simpa using h 0 (Nat.zero_le _), fun j hj => ?_⟩
      have hj' := h (j + 1) (by omega)
      simp only [List.take_succ_cons, pathHeight_cons] at hj'; omega

/-- A step sequence is nonnegative (never lies below the $x$-axis) if every prefix has nonnegative
height. -/
def IsNonnegPath {k : ℕ} (steps : List (BallotStep k)) : Prop :=
  ∀ p q : List (BallotStep k), steps = p ++ q → 0 ≤ pathHeight p

theorem isNonnegPath_def {k : ℕ} (steps : List (BallotStep k)) :
    IsNonnegPath steps ↔ ∀ p q : List (BallotStep k), steps = p ++ q → 0 ≤ pathHeight p :=
  Iff.rfl

theorem isNonnegPath_iff_forall_take {k : ℕ} (steps : List (BallotStep k)) :
    IsNonnegPath steps ↔ ∀ i ≤ steps.length, 0 ≤ pathHeight (steps.take i) := by
  constructor
  · intro h i _
    exact h (steps.take i) (steps.drop i) (List.take_append_drop i steps).symm
  · intro h p q hpq
    have hp_len : p.length ≤ steps.length := by simp [hpq]
    have htake : steps.take p.length = p := by simp [hpq]
    rw [← htake]; exact h p.length hp_len

instance instDecidableIsNonnegPath {k : ℕ} (steps : List (BallotStep k)) :
    Decidable (IsNonnegPath steps) :=
  decidable_of_iff (nonnegPrefixesFrom 0 steps = true) <| by
    rw [nonnegPrefixesFrom_eq_true_iff, isNonnegPath_iff_forall_take]; simp

@[simp]
theorem isNonnegPath_nil {k : ℕ} : IsNonnegPath ([] : List (BallotStep k)) := by
  intro p q hpq
  simp [(List.append_eq_nil_iff.mp hpq.symm).1]

theorem IsNonnegPath.height_nonneg {k : ℕ} {steps : List (BallotStep k)}
    (h : IsNonnegPath steps) : 0 ≤ pathHeight steps :=
  h steps [] (List.append_nil steps).symm

theorem IsNonnegPath.take_height_nonneg {k : ℕ} {steps : List (BallotStep k)}
    (h : IsNonnegPath steps) (i : ℕ) : 0 ≤ pathHeight (steps.take i) :=
  h (steps.take i) (steps.drop i) (List.take_append_drop i steps).symm

theorem IsNonnegPath.of_append_left {k : ℕ} {p q : List (BallotStep k)}
    (h : IsNonnegPath (p ++ q)) : IsNonnegPath p :=
  fun r s hrs => h r (s ++ q) (by rw [hrs, List.append_assoc])

theorem IsNonnegPath.take {k : ℕ} {steps : List (BallotStep k)}
    (h : IsNonnegPath steps) (i : ℕ) : IsNonnegPath (steps.take i) :=
  IsNonnegPath.of_append_left (q := steps.drop i) (by rwa [List.take_append_drop])

theorem IsNonnegPath.append {k : ℕ} {p q : List (BallotStep k)}
    (hp : IsNonnegPath p)
    (hq : ∀ r s : List (BallotStep k), q = r ++ s → 0 ≤ pathHeight p + pathHeight r) :
    IsNonnegPath (p ++ q) := by
  rw [isNonnegPath_iff_forall_take]
  intro i _
  by_cases hip : i ≤ p.length
  · rw [List.take_append_of_le_length hip]; exact hp.take_height_nonneg i
  · rw [List.take_append, pathHeight_append, List.take_of_length_le (by omega)]
    exact hq (q.take (i - p.length)) (q.drop (i - p.length))
      (List.take_append_drop (i - p.length) q).symm

theorem IsNonnegPath.append_of_nonneg {k : ℕ} {p q : List (BallotStep k)}
    (hp : IsNonnegPath p) (hq : IsNonnegPath q) : IsNonnegPath (p ++ q) :=
  hp.append fun r s hrs => by have := hp.height_nonneg; have := hq r s hrs; omega

theorem pathHeight_add_prefix_pathRevComplement_nonneg {k : ℕ}
    {steps r s : List (BallotStep k)} (h : IsNonnegPath steps)
    (hrs : pathRevComplement steps = r ++ s) :
    0 ≤ pathHeight steps + pathHeight r := by
  have hdecomp : steps = pathRevComplement s ++ pathRevComplement r := by
    calc steps = pathRevComplement (pathRevComplement steps) :=
          (pathRevComplement_pathRevComplement steps).symm
      _ = pathRevComplement s ++ pathRevComplement r := by rw [hrs, pathRevComplement_append]
  have hpref := h (pathRevComplement s) (pathRevComplement r) hdecomp
  have hsum : pathHeight (pathRevComplement steps) = pathHeight r + pathHeight s := by
    rw [hrs, pathHeight_append]
  rw [pathHeight_pathRevComplement] at hsum hpref; omega

/-- Concatenating $Q$, a height-preserving middle segment $M$ staying above $-\mathrm{height}(Q)$,
and $Q^{rc}$ yields a nonnegative path. -/
theorem IsNonnegPath.append_mid_pathRevComplement {k : ℕ}
    {q mid : List (BallotStep k)} (hq : IsNonnegPath q) (hmid_ht : pathHeight mid = 0)
    (hmid : ∀ r s : List (BallotStep k), mid = r ++ s → 0 ≤ pathHeight q + pathHeight r) :
    IsNonnegPath (q ++ mid ++ pathRevComplement q) := by
  refine (hq.append hmid).append fun r s hrs => ?_
  rw [pathHeight_append, hmid_ht, add_zero]
  exact pathHeight_add_prefix_pathRevComplement_nonneg hq hrs

/-! ### Geometric Lattice Vertices and Reflection Symmetry -/

/-- Sequence of vertices in $\mathbb{Q} \times \mathbb{Z}$ traced by `steps` starting from `pt`. -/
def pathVerticesFrom {k : ℕ} (pt : ℚ × ℤ) : List (BallotStep k) → List (ℚ × ℤ)
  | [] => [pt]
  | s :: rest => pt :: pathVerticesFrom (pt.1 + s.dx, pt.2 + s.dy) rest

/-- Sequence of lattice vertices $P_0, \dots, P_m \in \mathbb{Q} \times \mathbb{Z}$. -/
def pathVertices {k : ℕ} (steps : List (BallotStep k)) : List (ℚ × ℤ) :=
  pathVerticesFrom (0, 0) steps

/-- Reflection of a planar point $(x, y) \in \mathbb{Q} \times \mathbb{Z}$ across $x = s / 2$. -/
def reflectPoint (s : ℕ) (pt : ℚ × ℤ) : ℚ × ℤ := ((s : ℚ) - pt.1, pt.2)

@[simp, grind =]
theorem reflectPoint_reflectPoint (s : ℕ) (pt : ℚ × ℤ) :
    reflectPoint s (reflectPoint s pt) = pt := by ext <;> simp [reflectPoint]

@[simp, grind =]
theorem length_pathVerticesFrom {k : ℕ} (pt : ℚ × ℤ) (steps : List (BallotStep k)) :
    (pathVerticesFrom pt steps).length = steps.length + 1 := by
  induction steps generalizing pt with
  | nil => rfl
  | cons s rest ih => simp [pathVerticesFrom, ih]

@[simp, grind =]
theorem length_pathVertices {k : ℕ} (steps : List (BallotStep k)) :
    (pathVertices steps).length = steps.length + 1 :=
  length_pathVerticesFrom (0, 0) steps

theorem head?_pathVerticesFrom {k : ℕ} (pt : ℚ × ℤ) (steps : List (BallotStep k)) :
    (pathVerticesFrom pt steps).head? = some pt := by cases steps <;> rfl

theorem getElem_pathVerticesFrom {k : ℕ} (pt : ℚ × ℤ) (steps : List (BallotStep k))
    (i : ℕ) (hi : i < (pathVerticesFrom pt steps).length) :
    (pathVerticesFrom pt steps)[i] =
      (pt.1 + (twiceLen (steps.take i) : ℚ) / 2, pt.2 + pathHeight (steps.take i)) := by
  induction steps generalizing pt i with
  | nil =>
    obtain rfl : i = 0 := by simp [pathVerticesFrom] at hi; omega
    simp [pathVerticesFrom]
  | cons s rest ih =>
    cases i with
    | zero => simp [pathVerticesFrom]
    | succ j =>
      simp only [pathVerticesFrom, List.getElem_cons_succ, List.take_succ_cons, twiceLen_cons,
        pathHeight_cons]
      have hj : j < (pathVerticesFrom (pt.1 + s.dx, pt.2 + s.dy) rest).length := by
        simp only [length_pathVerticesFrom, List.length_cons] at hi ⊢; omega
      rw [ih (pt.1 + s.dx, pt.2 + s.dy) j hj]
      ext
      · simp only [BallotStep.dx, Nat.cast_add]; ring
      · simp only; omega

theorem getElem_pathVertices {k : ℕ} (steps : List (BallotStep k))
    (i : ℕ) (hi : i < (pathVertices steps).length) :
    (pathVertices steps)[i] =
      ((twiceLen (steps.take i) : ℚ) / 2, pathHeight (steps.take i)) := by
  refine (getElem_pathVerticesFrom (0, 0) steps i hi).trans ?_
  ext <;> simp

theorem pathVerticesFrom_injective {k : ℕ} (pt : ℚ × ℤ) :
    Function.Injective (pathVerticesFrom (k := k) pt) := by
  intro steps₁
  induction steps₁ generalizing pt with
  | nil =>
    rintro (_ | ⟨s₂, r₂⟩) h
    · rfl
    · have hlen := congrArg List.length h; simp [pathVerticesFrom] at hlen
  | cons s₁ r₁ ih =>
    rintro (_ | ⟨s₂, r₂⟩) h
    · have hlen := congrArg List.length h; simp [pathVerticesFrom] at hlen
    · simp only [pathVerticesFrom, List.cons.injEq, true_and] at h
      have hhead := congrArg List.head? h
      rw [head?_pathVerticesFrom, head?_pathVerticesFrom, Option.some.injEq, Prod.mk.injEq] at hhead
      obtain rfl : s₁ = s₂ :=
        BallotStep.dx_dy_injective (add_left_cancel hhead.1) (add_left_cancel hhead.2)
      exact congrArg (s₁ :: ·) (ih _ h)

theorem pathVertices_injective {k : ℕ} : Function.Injective (pathVertices (k := k)) :=
  pathVerticesFrom_injective (0, 0)

theorem pathVertices_pathRevComplement {s k : ℕ} {steps : List (BallotStep k)}
    (hlen : twiceLen steps = 2 * s) (hht : pathHeight steps = 0) :
    pathVertices (pathRevComplement steps) =
      (pathVertices steps).reverse.map (reflectPoint s) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i ≤ steps.length := by
      simp only [length_pathVertices, length_pathRevComplement] at hi₁; omega
    rw [getElem_pathVertices (pathRevComplement steps) i hi₁]
    simp only [List.getElem_map, List.getElem_reverse, length_pathVertices]
    have hidx : steps.length + 1 - 1 - i = steps.length - i := by omega
    have hrev_lt : steps.length - i < (pathVertices steps).length := by
      simp only [length_pathVertices]; omega
    simp only [hidx]
    rw [getElem_pathVertices steps (steps.length - i) hrev_lt, take_pathRevComplement]
    have hlen_split := twiceLen_take_add_drop steps (steps.length - i)
    have hht_split := pathHeight_take_add_drop steps (steps.length - i)
    rw [twiceLen_pathRevComplement, pathHeight_pathRevComplement]
    simp only [reflectPoint, Prod.mk.injEq]
    refine ⟨?_, by omega⟩
    have hcast : (twiceLen (steps.drop (steps.length - i)) : ℚ) =
        (2 * s : ℕ) - (twiceLen (steps.take (steps.length - i)) : ℚ) := by
      have hnat : twiceLen (steps.drop (steps.length - i)) +
          twiceLen (steps.take (steps.length - i)) = 2 * s := by omega
      exact eq_sub_of_add_eq (by exact_mod_cast hnat)
    rw [hcast, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Geometric characterization of symmetric $(s, k)$-paths of height $0$: $P^{rc} = P$ if and only
if reflecting the vertex sequence of $P$ across $x = s / 2$ yields $P$ itself. -/
theorem pathRevComplement_eq_self_iff_reflect_vertices {s k : ℕ} {steps : List (BallotStep k)}
    (hlen : twiceLen steps = 2 * s) (hht : pathHeight steps = 0) :
    pathRevComplement steps = steps ↔
      (pathVertices steps).reverse.map (reflectPoint s) = pathVertices steps := by
  rw [← pathVertices_pathRevComplement hlen hht]
  exact ⟨congrArg pathVertices, fun h => pathVertices_injective h⟩

/-! ### Path Carrier Types and `Fintype` Instances -/

/-- Finite set of all lists over `α` of length at most `m`. -/
def listsOfLengthAtMost {α : Type*} [DecidableEq α] [Fintype α] : ℕ → Finset (List α)
  | 0 => {[]}
  | m + 1 => insert [] (Finset.univ.biUnion fun a => (listsOfLengthAtMost m).image (a :: ·))

theorem mem_listsOfLengthAtMost {α : Type*} [DecidableEq α] [Fintype α] {l : List α} {m : ℕ} :
    l ∈ listsOfLengthAtMost m ↔ l.length ≤ m := by
  induction m generalizing l with
  | zero => simp [listsOfLengthAtMost, List.length_eq_zero_iff]
  | succ m ih => cases l <;> simp [listsOfLengthAtMost, ih]

/-- A free ballot $(s, k)$-path of height $n$ (`twoS = 2s`), starting at $(0, 0)$ and ending at
$(s, n)$. -/
@[ext]
structure FreeBallotPath (twoS k : ℕ) (n : ℤ) : Type where
  /-- Underlying sequence of elementary ballot steps. -/
  steps : List (BallotStep k)
  /-- Doubled horizontal span equals `twoS`. -/
  twiceLen_eq : twiceLen steps = twoS
  /-- Total vertical displacement equals `n`. -/
  height_eq : pathHeight steps = n
  deriving DecidableEq

/-- Construct a `Fintype` structure on `FreeBallotPath twoS k n` given $1 \le k$. -/
@[instance_reducible]
def FreeBallotPath.fintypeOfOneLe (twoS k : ℕ) (n : ℤ) (hk : 1 ≤ k) :
    Fintype (FreeBallotPath twoS k n) :=
  let S : Finset (List (BallotStep k)) :=
    (listsOfLengthAtMost twoS).filter (fun l => twiceLen l = twoS ∧ pathHeight l = n)
  Fintype.ofEquiv {l : List (BallotStep k) // l ∈ S}
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2.1, (Finset.mem_filter.mp x.2).2.2⟩
      invFun := fun p =>
        ⟨p.steps, Finset.mem_filter.mpr
          ⟨mem_listsOfLengthAtMost.mpr (le_trans (length_le_twiceLen hk p.steps) p.twiceLen_eq.le),
            p.twiceLen_eq, p.height_eq⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance instFintypeFreeBallotPath (twoS k : ℕ) (n : ℤ) [NeZero k] :
    Fintype (FreeBallotPath twoS k n) :=
  FreeBallotPath.fintypeOfOneLe twoS k n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))

/-- Empty free ballot path of horizontal span $0$ and height $0$. -/
def FreeBallotPath.nil (k : ℕ) : FreeBallotPath 0 k 0 := ⟨[], by rfl, by rfl⟩

/-- Prepend an elementary step `s` to a free ballot path `p`. -/
def FreeBallotPath.cons {twoS k : ℕ} {n : ℤ} (s : BallotStep k)
    (p : FreeBallotPath twoS k n) : FreeBallotPath (s.twiceDx + twoS) k (s.dy + n) :=
  ⟨s :: p.steps, by simp [p.twiceLen_eq], by simp [p.height_eq]⟩

/-- Concatenate two free ballot paths `p` and `q`. -/
def FreeBallotPath.append {twoS₁ twoS₂ k : ℕ} {n₁ n₂ : ℤ}
    (p : FreeBallotPath twoS₁ k n₁) (q : FreeBallotPath twoS₂ k n₂) :
    FreeBallotPath (twoS₁ + twoS₂) k (n₁ + n₂) :=
  ⟨p.steps ++ q.steps, by simp [p.twiceLen_eq, q.twiceLen_eq], by simp [p.height_eq, q.height_eq]⟩

/-- Complement $P^c$ of a free ballot path, negating its ending height. -/
def FreeBallotPath.complement {twoS k : ℕ} {n : ℤ}
    (p : FreeBallotPath twoS k n) : FreeBallotPath twoS k (-n) :=
  ⟨pathComplement p.steps, by simp [p.twiceLen_eq], by simp [p.height_eq]⟩

/-- Reverse complement $P^{rc}$ of a free ballot path, negating its ending height. -/
def FreeBallotPath.revComplement {twoS k : ℕ} {n : ℤ}
    (p : FreeBallotPath twoS k n) : FreeBallotPath twoS k (-n) :=
  ⟨pathRevComplement p.steps, by simp [p.twiceLen_eq], by simp [p.height_eq]⟩

/-- A ballot $(s, k)$-path of height $n$ (`twoS = 2s`): a free ballot path never lying below the
$x$-axis. -/
@[ext]
structure BallotPath (twoS k : ℕ) (n : ℤ) : Type where
  /-- Underlying free ballot path. -/
  toFreeBallotPath : FreeBallotPath twoS k n
  /-- Every prefix has nonnegative height. -/
  nonneg : IsNonnegPath toFreeBallotPath.steps
  deriving DecidableEq

/-- Underlying step list of a ballot path. -/
abbrev BallotPath.steps {twoS k : ℕ} {n : ℤ} (p : BallotPath twoS k n) : List (BallotStep k) :=
  p.toFreeBallotPath.steps

theorem BallotPath.ext_steps {twoS k : ℕ} {n : ℤ} {p q : BallotPath twoS k n}
    (h : p.toFreeBallotPath.steps = q.toFreeBallotPath.steps) : p = q :=
  BallotPath.ext (FreeBallotPath.ext h)

/-- `Fintype` instance constructor for `BallotPath twoS k n` when `1 ≤ k`. -/
@[instance_reducible]
def BallotPath.fintypeOfOneLe (twoS k : ℕ) (n : ℤ) (hk : 1 ≤ k) :
    Fintype (BallotPath twoS k n) :=
  let _ : Fintype (FreeBallotPath twoS k n) := FreeBallotPath.fintypeOfOneLe twoS k n hk
  Fintype.ofEquiv {p : FreeBallotPath twoS k n // IsNonnegPath p.steps}
    ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp⟩, fun p ↦ ⟨p.toFreeBallotPath, p.nonneg⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeBallotPath (twoS k : ℕ) (n : ℤ) [NeZero k] :
    Fintype (BallotPath twoS k n) :=
  BallotPath.fintypeOfOneLe twoS k n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))

/-- An $(s, k)$-Dyck path is a ballot $(s, k)$-path of height $0$. -/
abbrev DyckPath (s k : ℕ) : Type := BallotPath (2 * s) k 0

/-- A symmetric $(s, k)$-Dyck path ($\mathcal{SD}(s, k)$) is an $(s, k)$-Dyck path equal to its own
reverse complement (equivalently, invariant under reflection across $x = s / 2$). -/
abbrev SymmDyckPath (s k : ℕ) : Type :=
  {p : DyckPath s k // pathRevComplement p.toFreeBallotPath.steps = p.toFreeBallotPath.steps}

/-- `Fintype` instance constructor for `SymmDyckPath s k` when `1 ≤ k`. -/
@[instance_reducible]
def SymmDyckPath.fintypeOfOneLe (s k : ℕ) (hk : 1 ≤ k) : Fintype (SymmDyckPath s k) :=
  let _ : Fintype (DyckPath s k) := BallotPath.fintypeOfOneLe (2 * s) k 0 hk
  inferInstance

theorem SymmDyckPath.reflect_vertices_eq {s k : ℕ} (p : SymmDyckPath s k) :
    (pathVertices p.1.toFreeBallotPath.steps).reverse.map (reflectPoint s) =
      pathVertices p.1.toFreeBallotPath.steps :=
  (pathRevComplement_eq_self_iff_reflect_vertices
    p.1.toFreeBallotPath.twiceLen_eq p.1.toFreeBallotPath.height_eq).mp p.2

/-- A free ballot path in $\mathcal{FB}'_n(s, k)$ (`twoS = 2s`), starting with a horizontal step or
a down step. -/
abbrev FreeBallotPath' (twoS k : ℕ) (n : ℤ) : Type :=
  {p : FreeBallotPath twoS k n // ∃ s ∈ p.steps.head?, s ≠ BallotStep.up}

instance instDecidableStartsNonUp {twoS k : ℕ} {n : ℤ} (p : FreeBallotPath twoS k n) :
    Decidable (∃ s ∈ p.steps.head?, s ≠ BallotStep.up) :=
  match p.steps with
  | [] => isFalse (by simp)
  | s :: _ => decidable_of_iff (s ≠ BallotStep.up) (by simp)

theorem FreeBallotPath'.steps_ne_nil {twoS k : ℕ} {n : ℤ} (p : FreeBallotPath' twoS k n) :
    p.1.steps ≠ [] := by
  obtain ⟨s, hs, _⟩ := p.2; intro hnil; simp [hnil] at hs

theorem FreeBallotPath'.twoS_pos {twoS k : ℕ} {n : ℤ} (hk : 1 ≤ k)
    (p : FreeBallotPath' twoS k n) : 0 < twoS := by
  obtain ⟨s, hs, _⟩ := p.2
  cases hsteps : p.1.steps with
  | nil => simp [hsteps] at hs
  | cons a rest =>
    have hlen := p.1.twiceLen_eq
    rw [hsteps, twiceLen_cons] at hlen
    have ha := BallotStep.twiceDx_pos hk a; omega

theorem isEmpty_freeBallotPath'_zero {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    IsEmpty (FreeBallotPath' 0 k n) :=
  ⟨fun p => Nat.lt_irrefl 0 (FreeBallotPath'.twoS_pos hk p)⟩

/-- Ballot $(s, k)$-paths of even height ($\mathcal{B}^e(s, k)$, indexed by `twoS = 2s`). -/
abbrev EvenBallotPath (twoS k : ℕ) : Type := Σ ℓ : ℕ, BallotPath twoS k (2 * ℓ : ℤ)

/-- Ballot $(s, k)$-paths of odd height ($\mathcal{B}^o(s, k)$, indexed by `twoS = 2s`). -/
abbrev OddBallotPath (twoS k : ℕ) : Type := Σ ℓ : ℕ, BallotPath twoS k (2 * ℓ + 1 : ℤ)

/-- The disjoint union $\mathcal{Q}(m, k) = \bigl(\bigcup_{i=0}^{k-2} \mathcal{FB}'_0(m - i, 2k)
\bigr) \cup \mathcal{FB}'_{-1}(m + 1, 2k)$. -/
abbrev QEvenSet (m k : ℕ) : Type :=
  (Σ i : Fin (k - 1), FreeBallotPath' (2 * (m - i.1)) (2 * k) 0) ⊕
    FreeBallotPath' (2 * (m + 1)) (2 * k) (-1)

/-- The disjoint union $\mathcal{Q}'(m, k) = \bigl(\bigcup_{i=0}^{k-1} \mathcal{FB}'_0(m - i,
2k + 1)\bigr) \cup \mathcal{FB}'_{-1}(m + 1/2, 2k + 1)$. -/
abbrev QOddSet (m k : ℕ) : Type :=
  (Σ i : Fin k, FreeBallotPath' (2 * (m - i.1)) (2 * k + 1) 0) ⊕
    FreeBallotPath' (2 * m + 1) (2 * k + 1) (-1)

/-- The subset $\mathcal{Q}^*(m, k) = \mathcal{Q}'(m, k) \setminus \mathcal{FB}'_0(m, 2k + 1)$. -/
abbrev QOddStarSet (m k : ℕ) : Type :=
  (Σ i : {i : Fin k // 1 ≤ i.1}, FreeBallotPath' (2 * (m - i.1.1)) (2 * k + 1) 0) ⊕
    FreeBallotPath' (2 * m + 1) (2 * k + 1) (-1)

instance instFintypeQEvenSet (m k : ℕ) [NeZero k] : Fintype (QEvenSet m k) :=
  let _ : NeZero (2 * k) := ⟨by have := NeZero.ne k; omega⟩
  inferInstance

/-! ### Leftmost Minimum and Rightmost Level-Set Decompositions -/

/-- Minimum prefix height $\min_{0 \le i \le \mathrm{length}} \mathrm{height}(P_{\le i}) \le 0$. -/
def minPrefixHeight {k : ℕ} : List (BallotStep k) → ℤ
  | [] => 0
  | s :: rest => min 0 (s.dy + minPrefixHeight rest)

/-- Index $i \in [0, \mathrm{length}]$ of the leftmost lowest vertex of a step sequence. -/
def leftmostMinIdx {k : ℕ} : List (BallotStep k) → ℕ
  | [] => 0
  | s :: rest => if 0 ≤ s.dy + minPrefixHeight rest then 0 else leftmostMinIdx rest + 1

theorem minPrefixHeight_nonpos {k : ℕ} (steps : List (BallotStep k)) :
    minPrefixHeight steps ≤ 0 := by
  cases steps <;> simp [minPrefixHeight]

theorem leftmostMinIdx_le_length {k : ℕ} (steps : List (BallotStep k)) :
    leftmostMinIdx steps ≤ steps.length := by
  induction steps with
  | nil => exact le_rfl
  | cons s rest ih => simp only [leftmostMinIdx, List.length_cons]; split_ifs <;> omega

theorem pathHeight_take_leftmostMinIdx {k : ℕ} (steps : List (BallotStep k)) :
    pathHeight (steps.take (leftmostMinIdx steps)) = minPrefixHeight steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [leftmostMinIdx, minPrefixHeight]
    split_ifs with h
    · simp [min_eq_left h]
    · simp only [List.take_succ_cons, pathHeight_cons, ih]; omega

theorem minPrefixHeight_le_take {k : ℕ} (steps : List (BallotStep k)) (i : ℕ) :
    minPrefixHeight steps ≤ pathHeight (steps.take i) := by
  induction steps generalizing i with
  | nil => simp [minPrefixHeight]
  | cons s rest ih =>
    rcases i with _ | j
    · simp [minPrefixHeight]
    · simp only [minPrefixHeight, List.take_succ_cons, pathHeight_cons]
      have hj := ih j; omega

theorem minPrefixHeight_lt_take_of_lt {k : ℕ} (steps : List (BallotStep k)) {i : ℕ}
    (hi : i < leftmostMinIdx steps) :
    minPrefixHeight steps < pathHeight (steps.take i) := by
  induction steps generalizing i with
  | nil => simp [leftmostMinIdx] at hi
  | cons s rest ih =>
    simp only [leftmostMinIdx] at hi
    split_ifs at hi with h
    · omega
    · rcases i with _ | j
      · simp only [minPrefixHeight, List.take_zero, pathHeight_nil]; omega
      · simp only [minPrefixHeight, List.take_succ_cons, pathHeight_cons]
        have hj := ih (i := j) (by omega); omega

theorem leftmostMinIdx_eq_of_isLeftmostMin {k : ℕ} (steps : List (BallotStep k)) {m : ℕ}
    (_hm_le : m ≤ steps.length)
    (hmin : ∀ i ≤ steps.length, pathHeight (steps.take m) ≤ pathHeight (steps.take i))
    (hstrict : ∀ i < m, pathHeight (steps.take m) < pathHeight (steps.take i)) :
    leftmostMinIdx steps = m := by
  rcases lt_trichotomy (leftmostMinIdx steps) m with hlt | heq | hgt
  · have h1 := hstrict (leftmostMinIdx steps) hlt
    have h2 := minPrefixHeight_le_take steps m
    rw [← pathHeight_take_leftmostMinIdx] at h2; omega
  · exact heq
  · have h1 := minPrefixHeight_lt_take_of_lt steps hgt
    have h2 := hmin (leftmostMinIdx steps) (leftmostMinIdx_le_length steps)
    rw [pathHeight_take_leftmostMinIdx] at h2; omega

/-- Rightmost vertex index $i \in [0, \mathrm{length}]$ at which `steps` attains height `h`. -/
def rightmostEqIdx {k : ℕ} (h : ℤ) : List (BallotStep k) → Option ℕ
  | [] => if h = 0 then some 0 else none
  | s :: rest =>
    match rightmostEqIdx (h - s.dy) rest with
    | some j => some (j + 1)
    | none => if h = 0 then some 0 else none

/-- Defaulted rightmost index at height `h` (`0` when `none`). -/
def rightmostEqIdxD {k : ℕ} (h : ℤ) (steps : List (BallotStep k)) : ℕ :=
  (rightmostEqIdx h steps).getD 0

theorem rightmostEqIdx_eq_none_iff {k : ℕ} (h : ℤ) (steps : List (BallotStep k)) :
    rightmostEqIdx h steps = none ↔ ∀ i ≤ steps.length, pathHeight (steps.take i) ≠ h := by
  induction steps generalizing h with
  | nil => simp [rightmostEqIdx, eq_comm]
  | cons s rest ih =>
    simp only [rightmostEqIdx]
    cases hrec : rightmostEqIdx (h - s.dy) rest with
    | some j =>
      simp only [reduceCtorEq, false_iff, not_forall]
      have hnot := mt (ih (h - s.dy)).mpr (by simp [hrec])
      push Not at hnot; obtain ⟨i, hi, hht⟩ := hnot
      refine ⟨i + 1, by simp; omega, ?_⟩
      simp only [List.take_succ_cons, pathHeight_cons]; omega
    | none =>
      have hrest := (ih (h - s.dy)).mp hrec
      split_ifs with hh0
      · subst hh0; simp only [false_iff, not_forall]; exact ⟨0, Nat.zero_le _, by simp⟩
      · simp only [true_iff]; rintro (_ | j) hi
        · simpa using Ne.symm hh0
        · simp only [List.length_cons] at hi
          have hj := hrest j (by omega)
          simp only [List.take_succ_cons, pathHeight_cons]; omega

theorem rightmostEqIdx_eq_some_iff {k : ℕ} (h : ℤ) (steps : List (BallotStep k)) (m : ℕ) :
    rightmostEqIdx h steps = some m ↔
      m ≤ steps.length ∧ pathHeight (steps.take m) = h ∧
        ∀ i, m < i → i ≤ steps.length → pathHeight (steps.take i) ≠ h := by
  induction steps generalizing h m with
  | nil =>
    simp only [rightmostEqIdx, List.length_nil, Nat.le_zero]
    split_ifs with hh0
    · subst hh0
      refine ⟨fun hm => ?_, by rintro ⟨rfl, _, _⟩; rfl⟩
      injection hm with hm0; subst hm0; exact ⟨rfl, rfl, fun _ h1 h2 => by omega⟩
    · exact ⟨by simp, by rintro ⟨rfl, hht, _⟩; simp at hht; exact absurd hht.symm hh0⟩
  | cons s rest ih =>
    simp only [rightmostEqIdx, List.length_cons]
    cases hrec : rightmostEqIdx (h - s.dy) rest with
    | some j =>
      obtain ⟨hj_le, hj_ht, hj_max⟩ := (ih (h - s.dy) j).mp hrec
      simp only [Option.some.injEq]
      refine ⟨?_, ?_⟩
      · rintro rfl
        refine ⟨by omega, by simp only [List.take_succ_cons, pathHeight_cons]; omega, ?_⟩
        rintro (_ | i') hi hi_le
        · omega
        · have hi' := hj_max i' (by omega) (by omega)
          simp only [List.take_succ_cons, pathHeight_cons]; omega
      · rintro ⟨hm_le, hm_ht, hm_max⟩
        rcases m with _ | m'
        · exfalso; have h1 := hm_max (j + 1) (by omega) (by omega)
          simp only [List.take_succ_cons, pathHeight_cons] at h1; omega
        · have hm'_eq : rightmostEqIdx (h - s.dy) rest = some m' := by
            rw [ih]; refine ⟨by omega, ?_, fun i' hi' hi'_le => ?_⟩
            · simp only [List.take_succ_cons, pathHeight_cons] at hm_ht; omega
            · have h1 := hm_max (i' + 1) (by omega) (by omega)
              simp only [List.take_succ_cons, pathHeight_cons] at h1; omega
          rw [hrec, Option.some.injEq] at hm'_eq; omega
    | none =>
      have hnone := (rightmostEqIdx_eq_none_iff (h - s.dy) rest).mp hrec
      split_ifs with hh0
      · simp only [Option.some.injEq]
        refine ⟨?_, ?_⟩
        · rintro rfl; refine ⟨Nat.zero_le _, by simp [hh0], ?_⟩
          rintro (_ | i') hi hi_le
          · omega
          · have hi' := hnone i' (by omega)
            simp only [List.take_succ_cons, pathHeight_cons]; omega
        · rintro ⟨_, hm_ht, _⟩
          rcases m with _ | m'
          · rfl
          · exfalso; have hm' := hnone m' (by omega)
            simp only [List.take_succ_cons, pathHeight_cons] at hm_ht; omega
      · simp only [false_iff]
        rintro ⟨_, hm_ht, _⟩
        rcases m with _ | m'
        · simp at hm_ht; exact hh0 hm_ht.symm
        · have hm' := hnone m' (by omega)
          simp only [List.take_succ_cons, pathHeight_cons] at hm_ht; omega

theorem rightmostEqIdxD_spec_of_exists {k : ℕ} {h : ℤ} {steps : List (BallotStep k)}
    (hex : ∃ i ≤ steps.length, pathHeight (steps.take i) = h) :
    rightmostEqIdxD h steps ≤ steps.length ∧
      pathHeight (steps.take (rightmostEqIdxD h steps)) = h ∧
      ∀ i, rightmostEqIdxD h steps < i → i ≤ steps.length → pathHeight (steps.take i) ≠ h := by
  cases hopt : rightmostEqIdx h steps with
  | none =>
    obtain ⟨i, hi, hht⟩ := hex
    exact absurd hht (((rightmostEqIdx_eq_none_iff h steps).mp hopt) i hi)
  | some m =>
    simp only [rightmostEqIdxD, hopt, Option.getD_some]
    exact (rightmostEqIdx_eq_some_iff h steps m).mp hopt

theorem rightmostEqIdxD_eq_of_isRightmost {k : ℕ} {h : ℤ} (steps : List (BallotStep k)) {m : ℕ}
    (hm_le : m ≤ steps.length) (hm_ht : pathHeight (steps.take m) = h)
    (hmax : ∀ i, m < i → i ≤ steps.length → pathHeight (steps.take i) ≠ h) :
    rightmostEqIdxD h steps = m := by
  have hsome := (rightmostEqIdx_eq_some_iff h steps m).mpr ⟨hm_le, hm_ht, hmax⟩
  simp [rightmostEqIdxD, hsome]

theorem EvenBallotPath.ext_steps {twoS k : ℕ} {p q : EvenBallotPath twoS k}
    (h1 : p.1 = q.1) (h2 : p.2.toFreeBallotPath.steps = q.2.toFreeBallotPath.steps) : p = q := by
  rcases p with ⟨ℓ₁, pPath⟩; rcases q with ⟨ℓ₂, qPath⟩
  dsimp at h1 h2; subst h1; exact congrArg (Sigma.mk ℓ₁) (BallotPath.ext_steps h2)

theorem OddBallotPath.ext_steps {twoS k : ℕ} {p q : OddBallotPath twoS k}
    (h1 : p.1 = q.1) (h2 : p.2.toFreeBallotPath.steps = q.2.toFreeBallotPath.steps) : p = q := by
  rcases p with ⟨ℓ₁, pPath⟩; rcases q with ⟨ℓ₂, qPath⟩
  dsimp at h1 h2; subst h1; exact congrArg (Sigma.mk ℓ₁) (BallotPath.ext_steps h2)

/-! ### The $\alpha$ Bijection ($\mathcal{FB}_0(s, k) \simeq \mathcal{B}^e(s, k)$) -/

theorem strict_prefix_duality {k : ℕ} {p₁ : List (BallotStep k)} {ℓ : ℕ}
    (hp₁ : pathHeight p₁ = -(ℓ : ℤ)) :
    (∀ i < p₁.length, -(ℓ : ℤ) < pathHeight (p₁.take i)) ↔
      (∀ j, 1 ≤ j → j ≤ (pathRevComplement p₁).length →
        0 < pathHeight ((pathRevComplement p₁).take j)) := by
  constructor
  · intro hstrict j hj1 hj_le
    rw [length_pathRevComplement] at hj_le
    rw [take_pathRevComplement, pathHeight_pathRevComplement]
    have hsplit := pathHeight_take_add_drop p₁ (p₁.length - j)
    have hi := hstrict (p₁.length - j) (by omega); omega
  · intro hpos i hi_lt
    let j := p₁.length - i
    have hj := hpos j (by omega) (by rw [length_pathRevComplement]; omega)
    rw [take_pathRevComplement, pathHeight_pathRevComplement] at hj
    have hidx : p₁.length - j = i := by omega
    rw [hidx] at hj
    have hsplit := pathHeight_take_add_drop p₁ i; omega

private theorem take_add_eq_take_append_take_drop {α : Type*} (l : List α) {m : ℕ}
    (hm : m ≤ l.length) (j : ℕ) :
    l.take (m + j) = l.take m ++ (l.drop m).take j := by
  have hlen : (l.take m).length = m := List.length_take_of_le hm
  conv_lhs => rw [← List.take_append_drop m l]
  rw [List.take_append, List.take_of_length_le (by omega), hlen]
  simp

/-- Forward map $\alpha : \mathcal{FB}_0(s, k) \to \mathcal{B}^e(s, k)$, decomposing $P = P_1 P_2$
at its leftmost lowest vertex $a$ and returning $P_2 P_1^{rc}$. -/
def alphaMap (twoS k : ℕ) (p : FreeBallotPath twoS k 0) : EvenBallotPath twoS k :=
  let m := leftmostMinIdx p.steps
  let ℓ := (-minPrefixHeight p.steps).toNat
  let p₁ := p.steps.take m
  let p₂ := p.steps.drop m
  ⟨ℓ,
    { toFreeBallotPath :=
        { steps := p₂ ++ pathRevComplement p₁
          twiceLen_eq := by
            rw [twiceLen_append, twiceLen_pathRevComplement, add_comm,
              twiceLen_take_add_drop, p.twiceLen_eq]
          height_eq := by
            have hmin_nonpos := minPrefixHeight_nonpos p.steps
            have hp₁_ht : pathHeight (p.steps.take m) = -(ℓ : ℤ) := by
              dsimp [m, ℓ]; rw [pathHeight_take_leftmostMinIdx]; omega
            have htot := pathHeight_take_add_drop p.steps m
            rw [p.height_eq] at htot
            dsimp [p₁, p₂]; rw [pathHeight_append, pathHeight_pathRevComplement]; omega }
      nonneg := by
        have hmin_nonpos := minPrefixHeight_nonpos p.steps
        have hp₁_ht : pathHeight p₁ = -(ℓ : ℤ) := by
          dsimp [p₁, m, ℓ]; rw [pathHeight_take_leftmostMinIdx]; omega
        have hp₂_nonneg : IsNonnegPath p₂ := by
          rw [isNonnegPath_iff_forall_take]
          intro j _
          have hge := minPrefixHeight_le_take p.steps (m + j)
          rw [take_add_eq_take_append_take_drop p.steps (leftmostMinIdx_le_length p.steps) j,
            pathHeight_append] at hge
          change minPrefixHeight p.steps ≤ pathHeight p₁ + pathHeight (p₂.take j) at hge
          have hmin_eq : minPrefixHeight p.steps = -(ℓ : ℤ) := by dsimp [ℓ]; omega
          omega
        have hpos_rc : ∀ j, 1 ≤ j → j ≤ (pathRevComplement p₁).length →
            0 < pathHeight ((pathRevComplement p₁).take j) := by
          refine (strict_prefix_duality hp₁_ht).mp fun i hi_lt => ?_
          have hm_len : p₁.length = m := List.length_take_of_le (leftmostMinIdx_le_length p.steps)
          have hlt := minPrefixHeight_lt_take_of_lt p.steps (i := i) (by omega)
          have htake_i : p₁.take i = p.steps.take i := by
            dsimp [p₁]; rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [htake_i]
          have hmin_eq : minPrefixHeight p.steps = -(ℓ : ℤ) := by dsimp [ℓ]; omega
          omega
        refine hp₂_nonneg.append_of_nonneg ?_
        rw [isNonnegPath_iff_forall_take]
        rintro (_ | j') hj_le
        · simp
        · have hj' := hpos_rc (j' + 1) (by omega) hj_le; omega }⟩

theorem exists_prefixHeight_half {twoS k : ℕ} {ℓ : ℕ} (q : BallotPath twoS k (2 * ℓ : ℤ)) :
    ∃ i ≤ q.toFreeBallotPath.steps.length,
      pathHeight (q.toFreeBallotPath.steps.take i) = (ℓ : ℤ) := by
  obtain ⟨i, _, hi_le, hi_ht⟩ :=
    exists_prefixHeight_eq q.toFreeBallotPath.steps (Nat.zero_le _) le_rfl (ℓ : ℤ)
      (Or.inl ⟨by simp, by rw [List.take_length, q.toFreeBallotPath.height_eq]; omega⟩)
  exact ⟨i, hi_le, hi_ht⟩

/-- Inverse map $\alpha^{-1} : \mathcal{B}^e(s, k) \to \mathcal{FB}_0(s, k)$, decomposing
$Q = Q_1 Q_2$ at its rightmost vertex on $y = \ell$ and returning $Q_2^{rc} Q_1$. -/
def alphaInv (twoS k : ℕ) (q : EvenBallotPath twoS k) : FreeBallotPath twoS k 0 :=
  let ℓ := q.1
  let steps := q.2.toFreeBallotPath.steps
  let m := rightmostEqIdxD (ℓ : ℤ) steps
  let q₁ := steps.take m
  let q₂ := steps.drop m
  { steps := pathRevComplement q₂ ++ q₁
    twiceLen_eq := by
      rw [twiceLen_append, twiceLen_pathRevComplement, add_comm,
        twiceLen_take_add_drop, q.2.toFreeBallotPath.twiceLen_eq]
    height_eq := by
      obtain ⟨_, hm_ht, _⟩ := rightmostEqIdxD_spec_of_exists (exists_prefixHeight_half q.2)
      have htot := pathHeight_take_add_drop steps m
      rw [q.2.toFreeBallotPath.height_eq] at htot
      dsimp [q₁, q₂, m, steps, ℓ] at hm_ht htot ⊢
      rw [pathHeight_append, pathHeight_pathRevComplement]; omega }

theorem alphaInv_alphaMap (twoS k : ℕ) (p : FreeBallotPath twoS k 0) :
    alphaInv twoS k (alphaMap twoS k p) = p := by
  ext1
  dsimp [alphaMap, alphaInv]
  set m := leftmostMinIdx p.steps
  set ℓ := (-minPrefixHeight p.steps).toNat
  set p₁ := p.steps.take m
  set p₂ := p.steps.drop m
  have hmin_nonpos := minPrefixHeight_nonpos p.steps
  have hp₁_ht : pathHeight p₁ = -(ℓ : ℤ) := by
    dsimp [p₁, m, ℓ]; rw [pathHeight_take_leftmostMinIdx]; omega
  have htot := pathHeight_take_add_drop p.steps m
  rw [p.height_eq] at htot
  have hp₂_ht : pathHeight p₂ = (ℓ : ℤ) := by
    change pathHeight (p.steps.take m) = -(ℓ : ℤ) at hp₁_ht
    change pathHeight (p.steps.drop m) = (ℓ : ℤ); omega
  have hpos_rc : ∀ j, 1 ≤ j → j ≤ (pathRevComplement p₁).length →
      0 < pathHeight ((pathRevComplement p₁).take j) := by
    refine (strict_prefix_duality hp₁_ht).mp fun i hi_lt => ?_
    have hm_len : p₁.length = m := List.length_take_of_le (leftmostMinIdx_le_length p.steps)
    have hlt := minPrefixHeight_lt_take_of_lt p.steps (i := i) (by omega)
    have htake_i : p₁.take i = p.steps.take i := by
      dsimp [p₁]; rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htake_i]
    have hmin_eq : minPrefixHeight p.steps = -(ℓ : ℤ) := by dsimp [ℓ]; omega
    omega
  set qSteps := p₂ ++ pathRevComplement p₁
  have hrm : rightmostEqIdxD (ℓ : ℤ) qSteps = p₂.length := by
    refine rightmostEqIdxD_eq_of_isRightmost qSteps (by simp [qSteps])
      (by simp [qSteps, hp₂_ht]) fun idx hgt hle => ?_
    have hq_len : qSteps.length = p₂.length + (pathRevComplement p₁).length := List.length_append
    have htake : qSteps.take idx = p₂ ++ (pathRevComplement p₁).take (idx - p₂.length) := by
      dsimp [qSteps]; rw [List.take_append, List.take_of_length_le (by omega)]
    rw [htake, pathHeight_append, hp₂_ht]
    have hj_pos := hpos_rc (idx - p₂.length) (by omega) (by omega)
    omega
  rw [hrm]
  have hq₁ : qSteps.take p₂.length = p₂ := by simp [qSteps]
  have hq₂ : qSteps.drop p₂.length = pathRevComplement p₁ := by simp [qSteps]
  rw [hq₁, hq₂, pathRevComplement_pathRevComplement]
  exact List.take_append_drop m p.steps

theorem alphaMap_alphaInv (twoS k : ℕ) (q : EvenBallotPath twoS k) :
    alphaMap twoS k (alphaInv twoS k q) = q := by
  rcases q with ⟨ℓ, qPath⟩
  set steps := qPath.toFreeBallotPath.steps
  obtain ⟨hm_le, hm_ht, hm_max⟩ := rightmostEqIdxD_spec_of_exists (exists_prefixHeight_half qPath)
  set m := rightmostEqIdxD (ℓ : ℤ) steps
  set q₁ := steps.take m
  set q₂ := steps.drop m
  have htot := pathHeight_take_add_drop steps m
  rw [qPath.toFreeBallotPath.height_eq] at htot
  have hq₂_ht : pathHeight q₂ = (ℓ : ℤ) := by
    change pathHeight (steps.take m) = (ℓ : ℤ) at hm_ht
    change pathHeight (steps.drop m) = (ℓ : ℤ); omega
  have hq₂_len : q₂.length = steps.length - m := List.length_drop
  have hq₂_pos : ∀ j, 1 ≤ j → j ≤ q₂.length → 0 < pathHeight (q₂.take j) := by
    intro j hj1 hj_le
    have hidx_le : m + j ≤ steps.length := by omega
    have hne : pathHeight (steps.take (m + j)) ≠ (ℓ : ℤ) := hm_max (m + j) (by omega) hidx_le
    have hlt_2l : (ℓ : ℤ) < 2 * (ℓ : ℤ) := by
      by_contra hnot; have hℓ0 : ℓ = 0 := by omega
      have hm_end : pathHeight (steps.take steps.length) = (ℓ : ℤ) := by
        rw [List.take_length, qPath.toFreeBallotPath.height_eq, hℓ0]; simp
      exact hm_max steps.length (by omega) le_rfl hm_end
    have hgt : (ℓ : ℤ) < pathHeight (steps.take (m + j)) := by
      by_contra hle; push Not at hle
      have hlt : pathHeight (steps.take (m + j)) < (ℓ : ℤ) := lt_of_le_of_ne hle hne
      obtain ⟨m', _, hm'_le, hm'_ht⟩ :=
        exists_prefixHeight_eq steps (i := m + j) (j := steps.length) hidx_le le_rfl (ℓ : ℤ)
          (Or.inl ⟨by omega, by rw [List.take_length, qPath.toFreeBallotPath.height_eq]; omega⟩)
      exact hm_max m' (by omega) hm'_le hm'_ht
    rw [take_add_eq_take_append_take_drop steps hm_le j, pathHeight_append, hm_ht] at hgt
    change (ℓ : ℤ) < (ℓ : ℤ) + pathHeight (q₂.take j) at hgt; omega
  set p₁ := pathRevComplement q₂
  have hp₁_ht : pathHeight p₁ = -(ℓ : ℤ) := by simp [p₁, hq₂_ht]
  have hp₁_strict : ∀ i < p₁.length, -(ℓ : ℤ) < pathHeight (p₁.take i) :=
    (strict_prefix_duality hp₁_ht).mpr (by simpa [p₁] using hq₂_pos)
  have hq₁_nonneg : IsNonnegPath q₁ := qPath.nonneg.take m
  set pSteps := p₁ ++ q₁
  have hlmin : leftmostMinIdx pSteps = p₁.length := by
    refine leftmostMinIdx_eq_of_isLeftmostMin pSteps (by simp [pSteps]) ?_ ?_
    · intro i _
      simp only [pSteps, List.take_left, hp₁_ht]
      by_cases hip : i < p₁.length
      · rw [List.take_append_of_le_length (Nat.le_of_lt hip)]
        have hi := hp₁_strict i hip; omega
      · rw [List.take_append, List.take_of_length_le (by omega), pathHeight_append, hp₁_ht]
        have hnn := hq₁_nonneg.take_height_nonneg (i - p₁.length); omega
    · intro i hi_lt
      simp only [pSteps, List.take_left, hp₁_ht]
      rw [List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
      exact hp₁_strict i hi_lt
  have hmin_val : minPrefixHeight pSteps = -(ℓ : ℤ) := by
    rw [← pathHeight_take_leftmostMinIdx, hlmin]; simp [pSteps, hp₁_ht]
  apply EvenBallotPath.ext_steps
  · dsimp [alphaInv, alphaMap]
    change (-minPrefixHeight pSteps).toNat = ℓ
    rw [hmin_val]; omega
  · dsimp [alphaInv, alphaMap]
    change pSteps.drop (leftmostMinIdx pSteps) ++
      pathRevComplement (pSteps.take (leftmostMinIdx pSteps)) = steps
    rw [hlmin]
    simp only [pSteps, List.take_left, List.drop_left, p₁, pathRevComplement_pathRevComplement]
    exact List.take_append_drop m steps

/-- Explicit bijection $\alpha : \mathcal{FB}_0(s, k) \simeq \mathcal{B}^e(s, k)$. -/
def alphaEquiv (twoS k : ℕ) : FreeBallotPath twoS k 0 ≃ EvenBallotPath twoS k where
  toFun := alphaMap twoS k
  invFun := alphaInv twoS k
  left_inv := alphaInv_alphaMap twoS k
  right_inv := alphaMap_alphaInv twoS k

@[simp, grind =] theorem alphaEquiv_apply (twoS k : ℕ) (p : FreeBallotPath twoS k 0) :
    alphaEquiv twoS k p = alphaMap twoS k p := rfl
@[simp, grind =] theorem alphaEquiv_symm_apply (twoS k : ℕ) (q : EvenBallotPath twoS k) :
    (alphaEquiv twoS k).symm q = alphaInv twoS k q := rfl

/-! ### The $\beta$ Bijection ($\mathcal{FB}_{-1}(s, k) \simeq \mathcal{B}^o(s, k)$) -/

/-- Forward map $\beta : \mathcal{FB}_{-1}(s, k) \to \mathcal{B}^o(s, k)$, decomposing $P = P_1 P_2$
at its rightmost vertex on the $x$-axis and returning $\alpha(P_1) P_2^c$. -/
def betaMap (twoS k : ℕ) (p : FreeBallotPath twoS k (-1)) : OddBallotPath twoS k :=
  let m := rightmostEqIdxD 0 p.steps
  let p₁_steps := p.steps.take m
  let p₂_steps := p.steps.drop m
  have hex0 : ∃ i ≤ p.steps.length, pathHeight (p.steps.take i) = 0 := ⟨0, Nat.zero_le _, by simp⟩
  have hm_spec := rightmostEqIdxD_spec_of_exists hex0
  let p₁ : FreeBallotPath (twiceLen p₁_steps) k 0 := ⟨p₁_steps, by rfl, hm_spec.2.1⟩
  let a := alphaMap (twiceLen p₁_steps) k p₁
  ⟨a.1,
    { toFreeBallotPath :=
        { steps := a.2.toFreeBallotPath.steps ++ pathComplement p₂_steps
          twiceLen_eq := by
            rw [twiceLen_append, a.2.toFreeBallotPath.twiceLen_eq, twiceLen_pathComplement,
              twiceLen_take_add_drop, p.twiceLen_eq]
          height_eq := by
            have htot := pathHeight_take_add_drop p.steps m
            have hm_ht : pathHeight (p.steps.take m) = 0 := hm_spec.2.1
            rw [p.height_eq, hm_ht] at htot
            rw [pathHeight_append, a.2.toFreeBallotPath.height_eq, pathHeight_pathComplement]
            have hp₂_ht : pathHeight p₂_steps = -1 := by dsimp [p₂_steps]; omega
            rw [hp₂_ht]; omega }
      nonneg := by
        refine a.2.nonneg.append_of_nonneg ?_
        rw [isNonnegPath_iff_forall_take]
        rintro (_ | j') hj_le
        · simp
        · rw [length_pathComplement] at hj_le
          rw [pathComplement_take, pathHeight_pathComplement]
          have hp₂_len : p₂_steps.length = p.steps.length - m := List.length_drop
          have hidx_le : m + (j' + 1) ≤ p.steps.length := by have := hm_spec.1; omega
          have hneg : pathHeight (p.steps.take (m + (j' + 1))) < 0 := by
            by_contra hge0; push Not at hge0
            obtain ⟨m', _, hm'_le, hm'_ht⟩ :=
              exists_prefixHeight_eq p.steps (i := m + (j' + 1)) (j := p.steps.length)
                hidx_le le_rfl 0 (Or.inr ⟨by rw [List.take_length, p.height_eq]; omega, hge0⟩)
            exact hm_spec.2.2 m' (by omega) hm'_le hm'_ht
          have hm_ht : pathHeight (p.steps.take m) = 0 := hm_spec.2.1
          rw [take_add_eq_take_append_take_drop p.steps hm_spec.1 (j' + 1),
            pathHeight_append, hm_ht] at hneg
          change 0 + pathHeight (p₂_steps.take (j' + 1)) < 0 at hneg; omega }⟩

theorem exists_prefixHeight_evenPred {twoS k : ℕ} {ℓ : ℕ}
    (q : BallotPath twoS k (2 * ℓ + 1 : ℤ)) :
    ∃ i ≤ q.toFreeBallotPath.steps.length,
      pathHeight (q.toFreeBallotPath.steps.take i) = (2 * ℓ : ℤ) := by
  obtain ⟨i, _, hi_le, hi_ht⟩ :=
    exists_prefixHeight_eq q.toFreeBallotPath.steps (Nat.zero_le _) le_rfl (2 * ℓ : ℤ)
      (Or.inl ⟨by simp; omega, by rw [List.take_length, q.toFreeBallotPath.height_eq]; omega⟩)
  exact ⟨i, hi_le, hi_ht⟩

/-- Inverse map $\beta^{-1} : \mathcal{B}^o(s, k) \to \mathcal{FB}_{-1}(s, k)$, decomposing
$Q = Q_1 Q_2$ at its rightmost vertex on $y = 2\ell$ and returning $\alpha^{-1}(Q_1) Q_2^c$. -/
def betaInv (twoS k : ℕ) (q : OddBallotPath twoS k) : FreeBallotPath twoS k (-1) :=
  let ℓ := q.1
  let steps := q.2.toFreeBallotPath.steps
  let m := rightmostEqIdxD (2 * ℓ : ℤ) steps
  let q₁_steps := steps.take m
  let q₂_steps := steps.drop m
  have hm_spec := rightmostEqIdxD_spec_of_exists (exists_prefixHeight_evenPred q.2)
  let q₁ : EvenBallotPath (twiceLen q₁_steps) k :=
    ⟨ℓ, ⟨⟨q₁_steps, by rfl, hm_spec.2.1⟩, q.2.nonneg.take m⟩⟩
  let p₁ := alphaInv (twiceLen q₁_steps) k q₁
  { steps := p₁.steps ++ pathComplement q₂_steps
    twiceLen_eq := by
      rw [twiceLen_append, p₁.twiceLen_eq, twiceLen_pathComplement,
        twiceLen_take_add_drop, q.2.toFreeBallotPath.twiceLen_eq]
    height_eq := by
      have htot := pathHeight_take_add_drop steps m
      have hm_ht : pathHeight (steps.take m) = (2 * ℓ : ℤ) := hm_spec.2.1
      rw [q.2.toFreeBallotPath.height_eq, hm_ht] at htot
      rw [pathHeight_append, p₁.height_eq, pathHeight_pathComplement]
      have hq₂_ht : pathHeight q₂_steps = 1 := by dsimp [q₂_steps]; omega
      rw [hq₂_ht]; omega }

theorem betaInv_betaMap (twoS k : ℕ) (p : FreeBallotPath twoS k (-1)) :
    betaInv twoS k (betaMap twoS k p) = p := by
  ext1
  set m := rightmostEqIdxD 0 p.steps
  set p₁_steps := p.steps.take m
  set p₂_steps := p.steps.drop m
  have hex0 : ∃ i ≤ p.steps.length, pathHeight (p.steps.take i) = 0 := ⟨0, Nat.zero_le _, by simp⟩
  obtain ⟨hm_le, hm_ht, hm_max⟩ := rightmostEqIdxD_spec_of_exists hex0
  let p₁ : FreeBallotPath (twiceLen p₁_steps) k 0 := ⟨p₁_steps, rfl, hm_ht⟩
  set a := alphaMap (twiceLen p₁_steps) k p₁
  set aSteps := a.2.toFreeBallotPath.steps
  have hp₂_len : p₂_steps.length = p.steps.length - m := List.length_drop
  have hp₂_neg : ∀ j, 1 ≤ j → j ≤ p₂_steps.length → pathHeight (p₂_steps.take j) < 0 := by
    intro j hj1 hj_le
    have hidx_le : m + j ≤ p.steps.length := by omega
    have hneg : pathHeight (p.steps.take (m + j)) < 0 := by
      by_contra hge0; push Not at hge0
      obtain ⟨m', _, hm'_le, hm'_ht⟩ :=
        exists_prefixHeight_eq p.steps (i := m + j) (j := p.steps.length)
          hidx_le le_rfl 0 (Or.inr ⟨by rw [List.take_length, p.height_eq]; omega, hge0⟩)
      exact hm_max m' (by omega) hm'_le hm'_ht
    rw [take_add_eq_take_append_take_drop p.steps hm_le j, pathHeight_append, hm_ht] at hneg
    change 0 + pathHeight (p₂_steps.take j) < 0 at hneg; omega
  set qSteps := aSteps ++ pathComplement p₂_steps
  have hrm : rightmostEqIdxD (2 * (a.1 : ℤ)) qSteps = aSteps.length := by
    refine rightmostEqIdxD_eq_of_isRightmost qSteps (by simp [qSteps])
      (by simp [qSteps, aSteps, a.2.toFreeBallotPath.height_eq]) fun idx hgt hle => ?_
    have hq_len : qSteps.length = aSteps.length + p₂_steps.length := by simp [qSteps]
    have htake :
        qSteps.take idx = aSteps ++ (pathComplement p₂_steps).take (idx - aSteps.length) := by
      dsimp [qSteps]; rw [List.take_append, List.take_of_length_le (by omega)]
    rw [htake, pathHeight_append, a.2.toFreeBallotPath.height_eq, pathComplement_take,
      pathHeight_pathComplement]
    have hj_neg := hp₂_neg (idx - aSteps.length) (by omega) (by omega); omega
  have hq₁ : qSteps.take (rightmostEqIdxD (2 * (a.1 : ℤ)) qSteps) = aSteps := by simp [hrm, qSteps]
  have hq₂ : qSteps.drop (rightmostEqIdxD (2 * (a.1 : ℤ)) qSteps) = pathComplement p₂_steps := by
    simp [hrm, qSteps]
  have hinv := congrArg FreeBallotPath.steps (alphaInv_alphaMap (twiceLen p₁_steps) k p₁)
  dsimp [alphaInv] at hinv
  change pathRevComplement
      ((qSteps.take (rightmostEqIdxD (2 * (a.1 : ℤ)) qSteps)).drop
        (rightmostEqIdxD (a.1 : ℤ) (qSteps.take (rightmostEqIdxD (2 * (a.1 : ℤ)) qSteps)))) ++
      (qSteps.take (rightmostEqIdxD (2 * (a.1 : ℤ)) qSteps)).take
        (rightmostEqIdxD (a.1 : ℤ) (qSteps.take (rightmostEqIdxD (2 * (a.1 : ℤ)) qSteps))) ++
      pathComplement (qSteps.drop (rightmostEqIdxD (2 * (a.1 : ℤ)) qSteps)) = p.steps
  rw [hq₁, hq₂, hinv, pathComplement_pathComplement]
  exact List.take_append_drop m p.steps

theorem betaMap_betaInv (twoS k : ℕ) (q : OddBallotPath twoS k) :
    betaMap twoS k (betaInv twoS k q) = q := by
  rcases q with ⟨ℓ, qPath⟩
  set steps := qPath.toFreeBallotPath.steps
  obtain ⟨hm_le, hm_ht, hm_max⟩ :=
    rightmostEqIdxD_spec_of_exists (exists_prefixHeight_evenPred qPath)
  set m := rightmostEqIdxD (2 * ℓ : ℤ) steps
  set q₁_steps := steps.take m
  set q₂_steps := steps.drop m
  let q₁ : EvenBallotPath (twiceLen q₁_steps) k :=
    ⟨ℓ, ⟨⟨q₁_steps, rfl, hm_ht⟩, qPath.nonneg.take m⟩⟩
  set p₁ := alphaInv (twiceLen q₁_steps) k q₁
  have hq₂_len : q₂_steps.length = steps.length - m := List.length_drop
  have hq₂_pos : ∀ j, 1 ≤ j → j ≤ q₂_steps.length → 0 < pathHeight (q₂_steps.take j) := by
    intro j hj1 hj_le
    have hidx_le : m + j ≤ steps.length := by omega
    have hne : pathHeight (steps.take (m + j)) ≠ (2 * ℓ : ℤ) := hm_max (m + j) (by omega) hidx_le
    have hgt : (2 * ℓ : ℤ) < pathHeight (steps.take (m + j)) := by
      by_contra hle; push Not at hle
      have hlt : pathHeight (steps.take (m + j)) < (2 * ℓ : ℤ) := lt_of_le_of_ne hle hne
      obtain ⟨m', _, hm'_le, hm'_ht⟩ :=
        exists_prefixHeight_eq steps (i := m + j) (j := steps.length) hidx_le le_rfl (2 * ℓ : ℤ)
          (Or.inl ⟨by omega, by rw [List.take_length, qPath.toFreeBallotPath.height_eq]; omega⟩)
      exact hm_max m' (by omega) hm'_le hm'_ht
    rw [take_add_eq_take_append_take_drop steps hm_le j, pathHeight_append, hm_ht] at hgt
    change (2 * ℓ : ℤ) < (2 * ℓ : ℤ) + pathHeight (q₂_steps.take j) at hgt; omega
  set pSteps := p₁.steps ++ pathComplement q₂_steps
  have hrm0 : rightmostEqIdxD 0 pSteps = p₁.steps.length := by
    refine rightmostEqIdxD_eq_of_isRightmost pSteps (by simp [pSteps])
      (by simp [pSteps, p₁.height_eq]) fun idx hgt hle => ?_
    have hp_len : pSteps.length = p₁.steps.length + q₂_steps.length := by simp [pSteps]
    have htake :
        pSteps.take idx = p₁.steps ++ (pathComplement q₂_steps).take (idx - p₁.steps.length) := by
      dsimp [pSteps]; rw [List.take_append, List.take_of_length_le (by omega)]
    rw [htake, pathHeight_append, p₁.height_eq, zero_add, pathComplement_take,
      pathHeight_pathComplement]
    have hj_pos := hq₂_pos (idx - p₁.steps.length) (by omega) (by omega); omega
  have hp₁_take : pSteps.take (rightmostEqIdxD 0 pSteps) = p₁.steps := by simp [hrm0, pSteps]
  have hp₂_drop : pSteps.drop (rightmostEqIdxD 0 pSteps) = pathComplement q₂_steps := by
    simp [hrm0, pSteps]
  have hright := alphaMap_alphaInv (twiceLen q₁_steps) k q₁
  apply OddBallotPath.ext_steps
  · have h1 := congrArg Sigma.fst hright; dsimp [alphaMap] at h1
    change (-minPrefixHeight (pSteps.take (rightmostEqIdxD 0 pSteps))).toNat = ℓ
    rw [hp₁_take]; exact h1
  · have h2 := congrArg (fun s : EvenBallotPath (twiceLen q₁_steps) k =>
      s.2.toFreeBallotPath.steps) hright
    dsimp [alphaMap] at h2
    change (pSteps.take (rightmostEqIdxD 0 pSteps)).drop
          (leftmostMinIdx (pSteps.take (rightmostEqIdxD 0 pSteps))) ++
        pathRevComplement ((pSteps.take (rightmostEqIdxD 0 pSteps)).take
          (leftmostMinIdx (pSteps.take (rightmostEqIdxD 0 pSteps)))) ++
        pathComplement (pSteps.drop (rightmostEqIdxD 0 pSteps)) = steps
    rw [hp₁_take, h2, hp₂_drop, pathComplement_pathComplement]
    exact List.take_append_drop m steps

/-- Explicit bijection $\beta : \mathcal{FB}_{-1}(s, k) \simeq \mathcal{B}^o(s, k)$. -/
def betaEquiv (twoS k : ℕ) : FreeBallotPath twoS k (-1) ≃ OddBallotPath twoS k where
  toFun := betaMap twoS k
  invFun := betaInv twoS k
  left_inv := betaInv_betaMap twoS k
  right_inv := betaMap_betaInv twoS k

@[simp, grind =] theorem betaEquiv_apply (twoS k : ℕ) (p : FreeBallotPath twoS k (-1)) :
    betaEquiv twoS k p = betaMap twoS k p := rfl
@[simp, grind =] theorem betaEquiv_symm_apply (twoS k : ℕ) (q : OddBallotPath twoS k) :
    (betaEquiv twoS k).symm q = betaInv twoS k q := rfl

instance instFintypeEvenBallotPath (twoS k : ℕ) [NeZero k] : Fintype (EvenBallotPath twoS k) :=
  Fintype.ofEquiv (FreeBallotPath twoS k 0) (alphaEquiv twoS k)

instance instFintypeOddBallotPath (twoS k : ℕ) [NeZero k] : Fintype (OddBallotPath twoS k) :=
  Fintype.ofEquiv (FreeBallotPath twoS k (-1)) (betaEquiv twoS k)

/-! ### Worked Examples -/

section Examples

/-- Shorthand horizontal step $H_1$ for $k = 4$. -/
abbrev stepH1_4 : BallotStep 4 := .horiz 1 (by decide) (by decide)
/-- Shorthand horizontal step $H_2$ for $k = 4$. -/
abbrev stepH2_4 : BallotStep 4 := .horiz 2 (by decide) (by decide)
/-- Shorthand horizontal step $H_3$ for $k = 4$. -/
abbrev stepH3_4 : BallotStep 4 := .horiz 3 (by decide) (by decide)

/-- The symmetric $(10, 4)$-Dyck path $U_2 H_2 H_2 H_2 D_2$. -/
def exampleSymmDyckPath10_4 : SymmDyckPath 10 4 :=
  ⟨⟨⟨[.up, stepH2_4, stepH2_4, stepH2_4, .down], by decide, by decide⟩, by decide⟩, by decide⟩

/-- The free ballot $(24, 4)$-path $P = H_3 U_2 H_1 U_2 D_2 D_2 D_2 H_1 D_2 H_2 H_1 U_2 U_2$ of
height $0$, whose leftmost lowest vertex occurs at $(17, -2)$. -/
def exampleAlphaFreePath : FreeBallotPath 48 4 0 :=
  ⟨[stepH3_4, .up, stepH1_4, .up, .down, .down, .down, stepH1_4, .down, stepH2_4, stepH1_4,
    .up, .up], by decide, by decide⟩

/-- The even-height ballot $(24, 4)$-path
$Q = H_2 H_1 U_2 U_2 U_2 H_1 U_2 U_2 U_2 D_2 H_1 D_2 H_3$ of height $4 = 2 \cdot 2$. -/
def exampleAlphaEvenPath : EvenBallotPath 48 4 :=
  ⟨2, ⟨⟨[stepH2_4, stepH1_4, .up, .up, .up, stepH1_4, .up, .up, .up, .down, stepH1_4, .down,
    stepH3_4], by decide, by decide⟩, by decide⟩⟩

theorem alphaMap_exampleAlphaFreePath :
    alphaMap 48 4 exampleAlphaFreePath = exampleAlphaEvenPath := by decide

theorem alphaInv_exampleAlphaEvenPath :
    alphaInv 48 4 exampleAlphaEvenPath = exampleAlphaFreePath := by decide

/-- The free ballot $(24, 4)$-path $P = D_2 U_2 H_1 U_2 D_2 H_2 D_2 H_1 D_2 H_3 U_2 H_1 H_2$ of
height $-1$, whose rightmost $x$-axis vertex occurs at $(11, 0)$. -/
def exampleBetaFreePath : FreeBallotPath 48 4 (-1) :=
  ⟨[.down, .up, stepH1_4, .up, .down, stepH2_4, .down, stepH1_4, .down, stepH3_4, .up, stepH1_4,
    stepH2_4], by decide, by decide⟩

/-- The odd-height ballot $(24, 4)$-path
$Q = U_2 H_1 U_2 D_2 H_2 U_2 U_2 H_1 U_2 H_3 D_2 H_1 H_2$ of height $3 = 2 \cdot 1 + 1$. -/
def exampleBetaOddPath : OddBallotPath 48 4 :=
  ⟨1, ⟨⟨[.up, stepH1_4, .up, .down, stepH2_4, .up, .up, stepH1_4, .up, stepH3_4, .down, stepH1_4,
    stepH2_4], by decide, by decide⟩, by decide⟩⟩

theorem betaMap_exampleBetaFreePath :
    betaMap 48 4 exampleBetaFreePath = exampleBetaOddPath := by decide

theorem betaInv_exampleBetaOddPath :
    betaInv 48 4 exampleBetaOddPath = exampleBetaFreePath := by decide

end Examples

end Papers.arxiv_1905_00570
