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
public import Papers.arxiv_1905_00570.CorePoset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Width Lattice Coloring, Greedy Walk $\psi$, and Vertical Cutoff

This module formalizes the foundational odd-width coordinate poset realization on doubled horizontal
coordinates, the black/white coloring `isBlackOdd`, vertical monotonicity of black points, the
greedy walk $\psi$ (`psiWalkFrom`, `psiSteps`), and the vertical cutoff `oddBlackCutoff` together
with its discrete Lipschitz bound in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_1905_00570.IsVisibleOdd`, `Papers.arxiv_1905_00570.isBlackOdd`: visible
  lattice points $(a, b) \in \frac{1}{2}\mathbb{Z} \times \mathbb{Z}$ and black/white coloring
  associated with an order ideal $I \in J(P'(2m, 2k + 1))$.
- `Papers.arxiv_1905_00570.coordPoset_two_mul_odd_repr`,
  `Papers.arxiv_1905_00570.coordPoset_two_mul_add_two_odd_repr`,
  `Papers.arxiv_1905_00570.coordPoset_two_mul_add_one_odd_repr`: integer doubled-coordinate
  representations of elements of $P'(2m, 2k + 1)$, $P'(2m + 2, 2k + 1)$, and
  $P'(2m + 1, 2k + 1)$.
- `Papers.arxiv_1905_00570.isBlackOdd_mono_down`,
  `Papers.arxiv_1905_00570.not_isBlackOdd_mono_up`:
  vertical propagation of black and white points within horizontal step width $2k + 1$.
- `Papers.arxiv_1905_00570.psiWalkFrom`, `Papers.arxiv_1905_00570.psiStepsFrom`,
  `Papers.arxiv_1905_00570.psiSteps`, `Papers.arxiv_1905_00570.psiStepsFrom_unfold`:
  computable and classical greedy walk $\psi$.
- `Papers.arxiv_1905_00570.oddBlackCutoffFrom`, `Papers.arxiv_1905_00570.oddBlackCutoff`,
  `Papers.arxiv_1905_00570.oddBlackCutoff_lipschitz_inside`,
  `Papers.arxiv_1905_00570.oddBlackCutoff_lipschitz_of_nonUp`: vertical black-point cutoff and
  unit Lipschitz variation over intervals of width at most $2k + 1$.

## Source correspondence

Source file: `main.tex` (Section 2.2, lines 1156–1173):
- Visible points and parity characterization: `IsVisibleOdd`.
- Black/white coloring rules: `isBlackOdd`, `isBlackOdd_nonneg`, `isBlackOdd_neg`.
- Recursive walk procedure $\psi$: `psiWalkFrom`, `psiStepsFrom`, `psiSteps`.
-/

@[expose] public section

namespace Papers.arxiv_1905_00570

/-! ### Visible Lattice Points and Odd Black/White Coloring -/

/-- A doubled-coordinate lattice point `(twoA, b) : ℤ × ℤ` (representing `(twoA / 2, b) : ℚ × ℤ`)
is **visible** if `twoA` and `b` have the same parity: half-integers at odd heights and integers
at even heights. -/
def IsVisibleOdd (twoA b : ℤ) : Prop := (twoA - b) % 2 = 0

/-- Definitional formula for `IsVisibleOdd`. -/
theorem isVisibleOdd_def (twoA b : ℤ) : IsVisibleOdd twoA b ↔ (twoA - b) % 2 = 0 := Iff.rfl

/-- Constructive decidability of `IsVisibleOdd`. -/
instance instDecidableIsVisibleOdd (twoA b : ℤ) : Decidable (IsVisibleOdd twoA b) :=
  inferInstanceAs (Decidable ((twoA - b) % 2 = 0))

@[simp, grind =]
theorem isVisibleOdd_iff_mod_eq (twoA b : ℤ) : IsVisibleOdd twoA b ↔ twoA % 2 = b % 2 := by
  simp only [IsVisibleOdd]; omega

theorem isVisibleOdd_step (twoA b : ℤ) {k : ℕ} (s : BallotStep (2 * k + 1)) :
    IsVisibleOdd twoA b → IsVisibleOdd (twoA + s.twiceDx) (b + s.dy) := by
  cases s <;> simp [IsVisibleOdd] <;> omega

theorem isVisibleOdd_add_two (twoA b : ℤ) (ℓ : ℤ) :
    IsVisibleOdd twoA b → IsVisibleOdd (twoA + 2 * ℓ) b := by
  simp only [IsVisibleOdd]; omega

private theorem coordRat_eq_iff {twoA₁ twoA₂ : ℤ} :
    ((twoA₁ : ℚ) / 2) = ((twoA₂ : ℚ) / 2) ↔ twoA₁ = twoA₂ := by
  constructor
  · intro h
    have hq : (twoA₁ : ℚ) = (twoA₂ : ℚ) := by linarith
    exact_mod_cast hq
  · rintro rfl; rfl

private theorem coordPt_eq_iff {twoA₁ twoA₂ b₁ b₂ : ℤ} :
    (((twoA₁ : ℚ) / 2, b₁) : ℚ × ℤ) = ((twoA₂ : ℚ) / 2, b₂) ↔ twoA₁ = twoA₂ ∧ b₁ = b₂ := by
  simp [Prod.mk.injEq]

private theorem mem_leftCoordSet_odd_repr {s k : ℕ} {p : ℚ × ℤ}
    (hp : p ∈ leftCoordSet s (2 * k + 1)) :
    ∃ twoA b : ℤ, p = ((twoA : ℚ) / 2, b) ∧ IsVisibleOdd twoA b ∧
      0 ≤ b ∧ 2 ≤ twoA ∧ twoA ≤ 2 * ((s / 2 : ℕ) : ℤ) := by
  obtain ⟨j, _, i, hij, his, rfl⟩ := mem_leftCoordSet_iff_le.mp hp
  let twoA : ℤ := 2 * (i : ℤ) - ((2 * k + 1 : ℕ) : ℤ) * (j : ℤ)
  refine ⟨twoA, (j : ℤ), ?_, ?_, by omega, ?_, ?_⟩
  · ext
    · dsimp [twoA]; push_cast; ring
    · rfl
  · have hvis_eq : twoA - (j : ℤ) = 2 * ((i : ℤ) - ((k : ℤ) + 1) * (j : ℤ)) := by
      dsimp [twoA]; ring
    rw [IsVisibleOdd, hvis_eq]; omega
  · have hmul : (j : ℤ) * (2 * (k : ℤ) + 1) + 1 ≤ (i : ℤ) := by exact_mod_cast hij
    have hjk : (0 : ℤ) ≤ (j : ℤ) * (2 * (k : ℤ) + 1) := by nlinarith
    dsimp [twoA]; nlinarith
  · have his' : (i : ℤ) ≤ ((s / 2 : ℕ) : ℤ) := by exact_mod_cast his
    have hjk : (0 : ℤ) ≤ (2 * (k : ℤ) + 1) * (j : ℤ) := by nlinarith
    dsimp [twoA]; omega

private theorem mem_rightCoordSet_odd_repr {s k : ℕ} {p : ℚ × ℤ}
    (hp : p ∈ rightCoordSet s (2 * k + 1)) :
    ∃ twoA b : ℤ, p = ((twoA : ℚ) / 2, b) ∧ IsVisibleOdd twoA b ∧ b < 0 ∧
      2 * (k : ℤ) + 3 ≤ twoA ∧
      twoA ≤ 2 * (s : ℤ) - 2 * (((s + 2 * k + 2) / 2 : ℕ) : ℤ) + 2 * (k : ℤ) + 1 := by
  obtain ⟨j, _, i, hij, his, rfl⟩ := mem_rightCoordSet_iff_le.mp hp
  let twoA : ℤ :=
    2 * (s : ℤ) + 2 - 2 * (i : ℤ) + ((2 * k + 1 : ℕ) : ℤ) * ((j : ℤ) + 1)
  refine ⟨twoA, -(j : ℤ) - 1, ?_, ?_, by omega, ?_, ?_⟩
  · ext
    · dsimp [twoA]; push_cast; ring
    · rfl
  · have hvis_eq : twoA - (-(j : ℤ) - 1) =
        2 * ((s : ℤ) + 1 - (i : ℤ) + ((k : ℤ) + 1) * ((j : ℤ) + 1)) := by
      dsimp [twoA]; ring
    rw [IsVisibleOdd, hvis_eq]; omega
  · have his' : (i : ℤ) ≤ s := by exact_mod_cast his
    have hjk : (0 : ℤ) ≤ (2 * (k : ℤ) + 1) * (j : ℤ) := by nlinarith
    dsimp [twoA]; nlinarith
  · have hdiv : s + (2 * k + 1) + 1 = s + 2 * k + 2 := by omega
    rw [hdiv] at hij
    have hij' : (j : ℤ) * (2 * (k : ℤ) + 1) + (((s + 2 * k + 2) / 2 : ℕ) : ℤ) + 1 ≤ (i : ℤ) := by
      exact_mod_cast hij
    have hcomm : (j : ℤ) * (2 * (k : ℤ) + 1) = (2 * (k : ℤ) + 1) * (j : ℤ) := mul_comm _ _
    have hjk : (0 : ℤ) ≤ (2 * (k : ℤ) + 1) * (j : ℤ) := by nlinarith
    dsimp [twoA]; linarith

/-- Every element of `CoordPoset (2 * m) (2 * k + 1)` has doubled coordinates `(twoA, b)` with
`IsVisibleOdd twoA b` and `1 ≤ twoA ≤ 2 * m`. -/
theorem coordPoset_two_mul_odd_repr (m k : ℕ) (u : CoordPoset (2 * m) (2 * k + 1)) :
    ∃ twoA b : ℤ, u.pt = ((twoA : ℚ) / 2, b) ∧ IsVisibleOdd twoA b ∧
      1 ≤ twoA ∧ twoA ≤ 2 * (m : ℤ) := by
  rcases mem_coordPosetSet_iff.mp u.mem with huL | huR
  · obtain ⟨twoA, b, hpt, hvis, _, h1, h2⟩ := mem_leftCoordSet_odd_repr huL
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv] at h2
    exact ⟨twoA, b, hpt, hvis, by omega, by omega⟩
  · obtain ⟨twoA, b, hpt, hvis, _, h1, h2⟩ := mem_rightCoordSet_odd_repr huR
    have hdiv : (2 * m + 2 * k + 2) / 2 = m + k + 1 := by omega
    rw [hdiv] at h2
    exact ⟨twoA, b, hpt, hvis, by omega, by omega⟩

/-- Every element of `CoordPoset (2 * m + 2) (2 * k + 1)` has doubled coordinates `(twoA, b)` with
`IsVisibleOdd twoA b` and `1 ≤ twoA ≤ 2 * m + 2`. -/
theorem coordPoset_two_mul_add_two_odd_repr (m k : ℕ)
    (u : CoordPoset (2 * m + 2) (2 * k + 1)) :
    ∃ twoA b : ℤ, u.pt = ((twoA : ℚ) / 2, b) ∧ IsVisibleOdd twoA b ∧
      1 ≤ twoA ∧ twoA ≤ 2 * (m : ℤ) + 2 := by
  simpa [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.cast_add, mul_add] using
    coordPoset_two_mul_odd_repr (m + 1) k u

/-- Every element of `CoordPoset (2 * m + 1) (2 * k + 1)` has doubled coordinates `(twoA, b)` with
`IsVisibleOdd twoA b` and `1 ≤ twoA ≤ 2 * m + 1`. -/
theorem coordPoset_two_mul_add_one_odd_repr (m k : ℕ)
    (u : CoordPoset (2 * m + 1) (2 * k + 1)) :
    ∃ twoA b : ℤ, u.pt = ((twoA : ℚ) / 2, b) ∧ IsVisibleOdd twoA b ∧
      1 ≤ twoA ∧ twoA ≤ 2 * (m : ℤ) + 1 := by
  rcases mem_coordPosetSet_iff.mp u.mem with huL | huR
  · obtain ⟨twoA, b, hpt, hvis, _, h1, h2⟩ := mem_leftCoordSet_odd_repr huL
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv] at h2
    exact ⟨twoA, b, hpt, hvis, by omega, by omega⟩
  · obtain ⟨twoA, b, hpt, hvis, _, h1, h2⟩ := mem_rightCoordSet_odd_repr huR
    have hdiv : (2 * m + 1 + 2 * k + 2) / 2 = m + k + 1 := by omega
    rw [hdiv] at h2
    exact ⟨twoA, b, hpt, hvis, by omega, by omega⟩

/-- Membership of `p` in `coordPosetSet s k` together with membership in `I : LowerSet`. -/
def memCoordIdealAt (s k : ℕ) (I : LowerSet (CoordPoset s k)) (p : ℚ × ℤ) : Prop :=
  ∃ hmem : p ∈ coordPosetSet s k, ⟨p, hmem⟩ ∈ I.1

/-- Black/white coloring of visible points `(twoA / 2, b)` for
`I : NiceCoordIdeal (2 * m) (2 * k + 1)`: `(twoA, b)` is black iff `0 ≤ twoA ≤ 2 * m + 1`,
`IsVisibleOdd twoA b`, and either `b ≥ 0` with `(twoA / 2, b) ∈ I` or `b < 0` with
`(twoA / 2, b) ∉ I`. -/
def isBlackOdd (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) (twoA b : ℤ) : Prop :=
  0 ≤ twoA ∧ twoA ≤ 2 * (m : ℤ) + 1 ∧ IsVisibleOdd twoA b ∧
    ((0 ≤ b → memCoordIdealAt (2 * m) (2 * k + 1) I.1 ((twoA : ℚ) / 2, b)) ∧
     (b < 0 → ¬ memCoordIdealAt (2 * m) (2 * k + 1) I.1 ((twoA : ℚ) / 2, b)))

theorem isBlackOdd_def (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) (twoA b : ℤ) :
    isBlackOdd m k I twoA b ↔
      0 ≤ twoA ∧ twoA ≤ 2 * (m : ℤ) + 1 ∧ IsVisibleOdd twoA b ∧
        ((0 ≤ b → memCoordIdealAt (2 * m) (2 * k + 1) I.1 ((twoA : ℚ) / 2, b)) ∧
         (b < 0 → ¬ memCoordIdealAt (2 * m) (2 * k + 1) I.1 ((twoA : ℚ) / 2, b))) :=
  Iff.rfl

theorem isBlackOdd_nonneg {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)} {twoA b : ℤ}
    (hb : 0 ≤ b) :
    isBlackOdd m k I twoA b ↔
      0 ≤ twoA ∧ twoA ≤ 2 * (m : ℤ) + 1 ∧ IsVisibleOdd twoA b ∧
        memCoordIdealAt (2 * m) (2 * k + 1) I.1 ((twoA : ℚ) / 2, b) := by
  rw [isBlackOdd_def]; constructor
  · rintro ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4 hb⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, fun _ ↦ h4, fun hneg ↦ by omega⟩

theorem isBlackOdd_neg {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)} {twoA b : ℤ}
    (hb : b < 0) :
    isBlackOdd m k I twoA b ↔
      0 ≤ twoA ∧ twoA ≤ 2 * (m : ℤ) + 1 ∧ IsVisibleOdd twoA b ∧
        ¬ memCoordIdealAt (2 * m) (2 * k + 1) I.1 ((twoA : ℚ) / 2, b) := by
  rw [isBlackOdd_def]; constructor
  · rintro ⟨h1, h2, h3, _, h5⟩; exact ⟨h1, h2, h3, h5 hb⟩
  · rintro ⟨h1, h2, h3, h5⟩; exact ⟨h1, h2, h3, fun hnn ↦ by omega, fun _ ↦ h5⟩

theorem mem_leftCoordSet_two_mul_odd_iff {m k : ℕ} {twoA b : ℤ} :
    (((twoA : ℚ) / 2, b) ∈ leftCoordSet (2 * m) (2 * k + 1)) ↔
      IsVisibleOdd twoA b ∧ 0 ≤ b ∧
        2 + (2 * (k : ℤ) + 1) * b ≤ twoA ∧ twoA + (2 * (k : ℤ) + 1) * b ≤ 2 * (m : ℤ) := by
  rw [mem_leftCoordSet_iff_le]
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]
  constructor
  · rintro ⟨j, _, i, hij, him, hpt⟩
    rw [Prod.mk.injEq] at hpt
    obtain rfl : b = (j : ℤ) := hpt.2
    have h2i : (twoA : ℚ) = 2 * (i : ℚ) - (2 * (k : ℚ) + 1) * (j : ℚ) := by
      have := hpt.1; push_cast at this ⊢; linarith
    have h2i_z : twoA = 2 * (i : ℤ) - (2 * (k : ℤ) + 1) * (j : ℤ) := by exact_mod_cast h2i
    have hij_z : (j : ℤ) * (2 * (k : ℤ) + 1) + 1 ≤ (i : ℤ) := by exact_mod_cast hij
    have him_z : (i : ℤ) ≤ (m : ℤ) := by exact_mod_cast him
    have hcomm : (j : ℤ) * (2 * (k : ℤ) + 1) = (2 * (k : ℤ) + 1) * (j : ℤ) := mul_comm _ _
    have hvis_eq : twoA - (j : ℤ) = 2 * ((i : ℤ) - ((k : ℤ) + 1) * (j : ℤ)) := by
      rw [h2i_z]; ring
    refine ⟨?_, by omega, by linarith, by linarith⟩
    rw [IsVisibleOdd, hvis_eq]; omega
  · rintro ⟨hvis, hb0, hlo, hhi⟩
    have hev_eq : twoA + (2 * (k : ℤ) + 1) * b = (twoA - b) + 2 * (((k : ℤ) + 1) * b) := by ring
    have hev : 2 ∣ (twoA + (2 * (k : ℤ) + 1) * b) := by
      rw [Int.dvd_iff_emod_eq_zero, hev_eq]
      simp only [IsVisibleOdd] at hvis; omega
    have hmul_div : 2 * ((twoA + (2 * (k : ℤ) + 1) * b) / 2) =
        twoA + (2 * (k : ℤ) + 1) * b := Int.mul_ediv_cancel' hev
    have hsum_ge : 2 + 2 * ((2 * (k : ℤ) + 1) * b) ≤ twoA + (2 * (k : ℤ) + 1) * b := by
      nlinarith
    let i : ℕ := ((twoA + (2 * (k : ℤ) + 1) * b) / 2).toNat
    let j : ℕ := b.toNat
    have hj_eq : (j : ℤ) = b := Int.toNat_of_nonneg hb0
    have hkb_nonneg : (0 : ℤ) ≤ (2 * (k : ℤ) + 1) * b := by nlinarith
    have hi_eq : (i : ℤ) = (twoA + (2 * (k : ℤ) + 1) * b) / 2 := by
      dsimp [i]; exact Int.toNat_of_nonneg (by omega)
    have hcomm : (j : ℤ) * (2 * (k : ℤ) + 1) = (2 * (k : ℤ) + 1) * b := by
      rw [hj_eq, mul_comm]
    have hmul_j : (j : ℤ) ≤ (m : ℤ) := by
      have hjk : (j : ℤ) ≤ (2 * (k : ℤ) + 1) * b := by rw [← hj_eq]; nlinarith
      omega
    refine ⟨j, by exact_mod_cast hmul_j, i, ?_, ?_, ?_⟩
    · have : (j : ℤ) * (2 * (k : ℤ) + 1) + 1 ≤ (i : ℤ) := by
        rw [hi_eq, hcomm]; omega
      exact_mod_cast this
    · have : (i : ℤ) ≤ (m : ℤ) := by rw [hi_eq]; omega
      exact_mod_cast this
    · ext
      · have hq : (twoA : ℚ) = 2 * (i : ℚ) - (2 * (k : ℚ) + 1) * (j : ℚ) := by
          exact_mod_cast (show twoA = 2 * (i : ℤ) - (2 * (k : ℤ) + 1) * (j : ℤ) by
            rw [hj_eq, hi_eq]; omega)
        push_cast; linarith
      · exact hj_eq.symm

theorem mem_rightCoordSet_two_mul_odd_iff {m k : ℕ} {twoA b : ℤ} :
    (((twoA : ℚ) / 2, b) ∈ rightCoordSet (2 * m) (2 * k + 1)) ↔
      IsVisibleOdd twoA b ∧ b < 0 ∧
        2 + (2 * (k : ℤ) + 1) * (-b) ≤ twoA ∧
        twoA ≤ 2 * (m : ℤ) + 2 * (k : ℤ) - (2 * (k : ℤ) + 1) * (-b) := by
  rw [mem_rightCoordSet_iff_le]
  have hdiv1 : 2 * m / 2 = m := by omega
  have hdiv2 : (2 * m + (2 * k + 1) + 1) / 2 = m + k + 1 := by omega
  rw [hdiv1, hdiv2]
  constructor
  · rintro ⟨j, _, i, hij, him, hpt⟩
    rw [Prod.mk.injEq] at hpt
    obtain rfl : b = -(j : ℤ) - 1 := hpt.2
    have h2i : (twoA : ℚ) =
        2 * (2 * (m : ℚ)) + 2 - 2 * (i : ℚ) + (2 * (k : ℚ) + 1) * ((j : ℚ) + 1) := by
      have := hpt.1; push_cast at this ⊢; linarith
    have h2i_z : twoA =
        2 * (2 * (m : ℤ)) + 2 - 2 * (i : ℤ) + (2 * (k : ℤ) + 1) * ((j : ℤ) + 1) := by
      exact_mod_cast h2i
    have hij_z : (j : ℤ) * (2 * (k : ℤ) + 1) + ((m + k + 1 : ℕ) : ℤ) + 1 ≤ (i : ℤ) := by
      exact_mod_cast hij
    push_cast at hij_z
    have him_z : (i : ℤ) ≤ 2 * (m : ℤ) := by exact_mod_cast him
    have hcomm : (j : ℤ) * (2 * (k : ℤ) + 1) = (2 * (k : ℤ) + 1) * (j : ℤ) := mul_comm _ _
    have hnb : -( -(j : ℤ) - 1) = (j : ℤ) + 1 := by omega
    have hvis_eq : twoA - (-(j : ℤ) - 1) =
        2 * (2 * (m : ℤ) + 1 - (i : ℤ) + ((k : ℤ) + 1) * ((j : ℤ) + 1)) := by
      rw [h2i_z]; ring
    refine ⟨?_, by omega, ?_, ?_⟩
    · rw [IsVisibleOdd, hvis_eq]; omega
    · rw [hnb]; nlinarith
    · rw [hnb]; nlinarith
  · rintro ⟨hvis, hb0, hlo, hhi⟩
    let j : ℕ := (-b - 1).toNat
    have hj_eq : (j : ℤ) = -b - 1 := Int.toNat_of_nonneg (by omega)
    have hnb : -b = (j : ℤ) + 1 := by omega
    have hev_eq : 4 * (m : ℤ) + 2 - twoA + (2 * (k : ℤ) + 1) * (-b) =
        -(twoA - b) + 2 * (2 * (m : ℤ) + 1 - ((k : ℤ) + 1) * b) := by ring
    have hev : 2 ∣ (4 * (m : ℤ) + 2 - twoA + (2 * (k : ℤ) + 1) * (-b)) := by
      rw [Int.dvd_iff_emod_eq_zero, hev_eq]
      simp only [IsVisibleOdd] at hvis; omega
    have hmul_div : 2 * ((4 * (m : ℤ) + 2 - twoA + (2 * (k : ℤ) + 1) * (-b)) / 2) =
        4 * (m : ℤ) + 2 - twoA + (2 * (k : ℤ) + 1) * (-b) := Int.mul_ediv_cancel' hev
    have hnum_ge : 2 * ((2 * (k : ℤ) + 1) * (j : ℤ) + (m : ℤ) + (k : ℤ) + 2) ≤
        4 * (m : ℤ) + 2 - twoA + (2 * (k : ℤ) + 1) * (-b) := by
      rw [hnb] at hhi ⊢; linarith
    let i : ℕ := ((4 * (m : ℤ) + 2 - twoA + (2 * (k : ℤ) + 1) * (-b)) / 2).toNat
    have hjk_nonneg : (0 : ℤ) ≤ (2 * (k : ℤ) + 1) * (j : ℤ) := by nlinarith
    have hi_eq : (i : ℤ) = (4 * (m : ℤ) + 2 - twoA + (2 * (k : ℤ) + 1) * (-b)) / 2 := by
      dsimp [i]; exact Int.toNat_of_nonneg (by omega)
    have hcomm : (j : ℤ) * (2 * (k : ℤ) + 1) = (2 * (k : ℤ) + 1) * (j : ℤ) := mul_comm _ _
    have hj_le : (j : ℤ) ≤ (m : ℤ) := by
      have : 2 + (2 * (k : ℤ) + 1) * ((j : ℤ) + 1) ≤
          2 * (m : ℤ) + 2 * (k : ℤ) - (2 * (k : ℤ) + 1) * ((j : ℤ) + 1) := by
        rw [← hnb]; exact le_trans hlo hhi
      have hjk : (j : ℤ) ≤ (2 * (k : ℤ) + 1) * (j : ℤ) := by nlinarith
      nlinarith
    refine ⟨j, by exact_mod_cast hj_le, i, ?_, ?_, ?_⟩
    · have : (j : ℤ) * (2 * (k : ℤ) + 1) + ((m + k + 1 : ℕ) : ℤ) + 1 ≤ (i : ℤ) := by
        rw [hi_eq, hcomm]; push_cast; omega
      exact_mod_cast this
    · have : (i : ℤ) ≤ 2 * (m : ℤ) := by rw [hi_eq]; omega
      exact_mod_cast this
    · ext
      · have hq : (twoA : ℚ) =
            2 * (2 * (m : ℚ)) + 2 - 2 * (i : ℚ) + (2 * (k : ℚ) + 1) * ((j : ℚ) + 1) := by
          exact_mod_cast (show twoA =
              2 * (2 * (m : ℤ)) + 2 - 2 * (i : ℤ) + (2 * (k : ℤ) + 1) * ((j : ℤ) + 1) by
            rw [hi_eq, ← hnb]; omega)
        push_cast; linarith
      · omega

private theorem rat_half_abs_le {x y : ℤ} {K : ℕ} (h : |x - y| ≤ (K : ℤ)) :
    |((x : ℚ) / 2 - (y : ℚ) / 2)| ≤ (K : ℚ) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (show |(x : ℚ) - (y : ℚ)| ≤ (K : ℚ) from by exact_mod_cast h)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unified vertical monotonicity of black points: if `(twoA, b)` is black and `(twoA', b - 1)` is
a visible point in `[0, 2m + 1]` with `|twoA' - twoA| ≤ 2k + 1`, then `(twoA', b - 1)` is black. -/
theorem isBlackOdd_mono_down {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {twoA twoA' b : ℤ} (hblack : isBlackOdd m k I twoA b)
    (h0' : 0 ≤ twoA') (hm' : twoA' ≤ 2 * (m : ℤ) + 1) (hvis' : IsVisibleOdd twoA' (b - 1))
    (hstep : |twoA' - twoA| ≤ 2 * (k : ℤ) + 1) :
    isBlackOdd m k I twoA' (b - 1) := by
  have hbot : ∀ {u v : CoordPoset (2 * m) (2 * k + 1)},
      CoordStep (2 * m) (2 * k + 1) u v → v ∈ I.1 → u ∈ I.1 :=
    fun huv hv ↦ I.1.lower (.single huv) hv
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · rw [isBlackOdd_neg hb_neg] at hblack
    rw [isBlackOdd_neg (by omega)]
    refine ⟨h0', hm', hvis', ?_⟩
    rintro ⟨hmem', hu'⟩
    have hR' : (((twoA' : ℚ) / 2, b - 1) ∈ rightCoordSet (2 * m) (2 * k + 1)) :=
      (mem_rightCoordSet_iff_snd_neg hmem').mpr (by omega)
    rw [mem_rightCoordSet_two_mul_odd_iff] at hR'
    have hR : (((twoA : ℚ) / 2, b) ∈ rightCoordSet (2 * m) (2 * k + 1)) := by
      rw [mem_rightCoordSet_two_mul_odd_iff]
      obtain ⟨hlo, hhi⟩ := abs_le.mp hstep
      have hsub : -(b - 1) = -b + 1 := by omega
      rw [hsub] at hR'
      exact ⟨hblack.2.2.1, hb_neg, by nlinarith, by nlinarith⟩
    have hmem : (((twoA : ℚ) / 2, b) ∈ coordPosetSet (2 * m) (2 * k + 1)) :=
      mem_coordPosetSet_iff.mpr (Or.inr hR)
    have hcs : CoordStep (2 * m) (2 * k + 1) ⟨((twoA : ℚ) / 2, b), hmem⟩
        ⟨((twoA' : ℚ) / 2, b - 1), hmem'⟩ := by
      rw [coordStep_iff_snd]
      refine ⟨?_, Or.inr ⟨hb_neg, by simp⟩⟩
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        rat_half_abs_le (K := 2 * k + 1) (by exact_mod_cast hstep)
    exact hblack.2.2.2 ⟨hmem, hbot hcs hu'⟩
  · rw [isBlackOdd_nonneg le_rfl] at hblack
    rw [isBlackOdd_neg (by omega)]
    refine ⟨h0', hm', hvis', ?_⟩
    rintro ⟨hmem', hv'⟩
    obtain ⟨hmem, hu⟩ := hblack.2.2.2
    have hnice := isNiceCoordIdeal_iff.mp I.2 ⟨((twoA : ℚ) / 2, 0), hmem⟩ hu
      ⟨((twoA' : ℚ) / 2, (0 : ℤ) - 1), hmem'⟩ hv' rfl rfl
    apply hnice
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      rat_half_abs_le (K := 2 * k + 1) (by rw [abs_sub_comm]; exact_mod_cast hstep)
  · rw [isBlackOdd_nonneg (by omega)] at hblack
    rw [isBlackOdd_nonneg (by omega)]
    refine ⟨h0', hm', hvis', ?_⟩
    obtain ⟨hmem, hu⟩ := hblack.2.2.2
    have hL : (((twoA : ℚ) / 2, b) ∈ leftCoordSet (2 * m) (2 * k + 1)) :=
      (mem_leftCoordSet_iff_snd_nonneg hmem).mpr (by omega)
    rw [mem_leftCoordSet_two_mul_odd_iff] at hL
    have hL' : (((twoA' : ℚ) / 2, b - 1) ∈ leftCoordSet (2 * m) (2 * k + 1)) := by
      rw [mem_leftCoordSet_two_mul_odd_iff]
      obtain ⟨hlo, hhi⟩ := abs_le.mp hstep
      have hmul : (2 * (k : ℤ) + 1) * (b - 1) =
          (2 * (k : ℤ) + 1) * b - (2 * (k : ℤ) + 1) := by ring
      exact ⟨hvis', by omega, by linarith, by linarith⟩
    have hmem' : (((twoA' : ℚ) / 2, b - 1) ∈ coordPosetSet (2 * m) (2 * k + 1)) :=
      mem_coordPosetSet_iff.mpr (Or.inl hL')
    refine ⟨hmem', hbot ?_ hu⟩
    rw [coordStep_iff_snd]
    refine ⟨?_, Or.inl ⟨by dsimp; omega, by simp⟩⟩
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      rat_half_abs_le (K := 2 * k + 1) (by rw [abs_sub_comm]; exact_mod_cast hstep)

/-- Contrapositive of `isBlackOdd_mono_down`: white points propagate upward within horizontal
distance `2k + 1`. -/
theorem not_isBlackOdd_mono_up {m k : ℕ} {I : NiceCoordIdeal (2 * m) (2 * k + 1)}
    {twoA twoA' b : ℤ} (hwhite : ¬ isBlackOdd m k I twoA b)
    (h0 : 0 ≤ twoA) (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b)
    (hstep : |twoA' - twoA| ≤ 2 * (k : ℤ) + 1) :
    ¬ isBlackOdd m k I twoA' (b + 1) := fun hblack' ↦
  hwhite (by
    have hvis' : IsVisibleOdd twoA (b + 1 - 1) := by simpa [add_sub_cancel_right] using hvis
    simpa [add_sub_cancel_right] using
      isBlackOdd_mono_down hblack' h0 hm hvis' (by rwa [abs_sub_comm]))

theorem not_mem_coordPosetSet_two_mul_of_le_zero {m k : ℕ} {twoA b : ℤ} (h : twoA ≤ 0) :
    (((twoA : ℚ) / 2, b) ∉ coordPosetSet (2 * m) (2 * k + 1)) := by
  rw [mem_coordPosetSet_iff, mem_leftCoordSet_two_mul_odd_iff, mem_rightCoordSet_two_mul_odd_iff]
  rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> nlinarith

theorem not_mem_coordPosetSet_two_mul_of_gt {m k : ℕ} {twoA b : ℤ}
    (h : 2 * (m : ℤ) + 1 ≤ twoA) :
    (((twoA : ℚ) / 2, b) ∉ coordPosetSet (2 * m) (2 * k + 1)) := by
  rw [mem_coordPosetSet_iff, mem_leftCoordSet_two_mul_odd_iff, mem_rightCoordSet_two_mul_odd_iff]
  rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> nlinarith

theorem isBlackOdd_zero_iff {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1)) (b : ℤ) :
    isBlackOdd m k I 0 b ↔ b < 0 ∧ IsVisibleOdd 0 b := by
  rw [isBlackOdd_def]
  constructor
  · rintro ⟨_, _, hvis, hnn, _⟩
    refine ⟨?_, hvis⟩
    by_contra! hb
    obtain ⟨hmem, _⟩ := hnn hb
    exact not_mem_coordPosetSet_two_mul_of_le_zero le_rfl hmem
  · rintro ⟨hb, hvis⟩
    refine ⟨le_rfl, by omega, hvis, fun hnn ↦ by omega, fun _ ⟨hmem, _⟩ ↦
      not_mem_coordPosetSet_two_mul_of_le_zero le_rfl hmem⟩

theorem isBlackOdd_top_iff {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1)) (b : ℤ) :
    isBlackOdd m k I (2 * (m : ℤ) + 1) b ↔ b < 0 ∧ IsVisibleOdd (2 * (m : ℤ) + 1) b := by
  rw [isBlackOdd_def]
  constructor
  · rintro ⟨_, _, hvis, hnn, _⟩
    refine ⟨?_, hvis⟩
    by_contra! hb
    obtain ⟨hmem, _⟩ := hnn hb
    exact not_mem_coordPosetSet_two_mul_of_gt le_rfl hmem
  · rintro ⟨hb, hvis⟩
    refine ⟨by omega, le_rfl, hvis, fun hnn ↦ by omega, fun _ ⟨hmem, _⟩ ↦
      not_mem_coordPosetSet_two_mul_of_gt le_rfl hmem⟩

theorem not_isBlackOdd_start_up (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    ¬ isBlackOdd m k I (2 * (k : ℤ) + 1) 1 := by
  rw [isBlackOdd_nonneg (by omega)]
  rintro ⟨_, _, _, ⟨hmem, _⟩⟩
  have hL := (mem_leftCoordSet_iff_snd_nonneg hmem).mpr (by dsimp; omega)
  rw [mem_leftCoordSet_two_mul_odd_iff] at hL
  omega

theorem isBlackOdd_neg_one_of_le_top {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA : ℤ} (h0 : 0 ≤ twoA) (hm : twoA ≤ 2 * (m : ℤ) + 1)
    (hvis : IsVisibleOdd twoA (-1)) (hbound : twoA ≤ 2 * (k : ℤ) + 2 ∨ twoA = 2 * (m : ℤ) + 1) :
    isBlackOdd m k I twoA (-1) := by
  rw [isBlackOdd_neg (by omega)]
  refine ⟨h0, hm, hvis, ?_⟩
  rintro ⟨hmem, _⟩
  have hR := (mem_rightCoordSet_iff_snd_neg hmem).mpr (by dsimp; omega)
  rw [mem_rightCoordSet_two_mul_odd_iff] at hR
  rcases hbound with hlo | hhi <;> omega

theorem isBlackOdd_below_right_boundary {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (h0 : 0 ≤ twoA) (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b)
    (hb : b < 0) (hle : twoA ≤ 2 * (k : ℤ) + 1) : isBlackOdd m k I twoA b := by
  rw [isBlackOdd_neg hb]
  refine ⟨h0, hm, hvis, ?_⟩
  rintro ⟨hmem, _⟩
  have hR := (mem_rightCoordSet_iff_snd_neg hmem).mpr hb
  rw [mem_rightCoordSet_two_mul_odd_iff] at hR
  nlinarith

/-! ### Greedy Walk $\psi$ and Vertical Cutoff Characterization -/

/-- Computable greedy walk from `(twoA, b)` parameterized by a boolean coloring oracle `black`
and remaining horizontal fuel `fuel`. -/
def psiWalkFrom (k : ℕ) (black : ℤ → ℤ → Bool) :
    ℕ → ℤ → ℤ → List (BallotStep (2 * k + 1))
  | 0, _, _ => []
  | fuel + 1, twoA, b =>
    if black (twoA + (2 * (k : ℤ) + 1)) (b + 1) then
      if h : 2 * k + 1 ≤ fuel + 1 then
        .up :: psiWalkFrom k black (fuel + 1 - (2 * k + 1))
          (twoA + (2 * (k : ℤ) + 1)) (b + 1)
      else []
    else
      match ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
          (fun ℓ : ℕ ↦ black (twoA + 2 * (ℓ : ℤ)) b) with
      | some ℓ =>
        if h₁ : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 ∧ 2 * ℓ ≤ fuel + 1 then
          .horiz ℓ h₁.1 h₁.2.1 ::
            psiWalkFrom k black (fuel + 1 - 2 * ℓ) (twoA + 2 * (ℓ : ℤ)) b
        else []
      | none =>
        if black (twoA + (2 * (k : ℤ) + 1)) (b - 1) then
          if h : 2 * k + 1 ≤ fuel + 1 then
            .down :: psiWalkFrom k black (fuel + 1 - (2 * k + 1))
              (twoA + (2 * (k : ℤ) + 1)) (b - 1)
          else []
        else []

theorem find?_range_map_succ {n : ℕ} {p : ℕ → Bool} {ℓ : ℕ}
    (h : ((List.range n).map (fun x : ℕ ↦ x + 1)).find? p = some ℓ) :
    1 ≤ ℓ ∧ ℓ ≤ n ∧ p ℓ = true ∧ ∀ ℓ', 1 ≤ ℓ' → ℓ' < ℓ → p ℓ' = false := by
  have hp := List.find?_some h
  have hmem := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at hmem
  obtain ⟨r, hr, rfl⟩ := hmem
  refine ⟨by omega, by omega, hp, fun ℓ' h1 hlt ↦ ?_⟩
  by_contra hnt
  have htrue : p ℓ' = true := by cases h' : p ℓ' <;> simp_all
  have hmem' : ℓ' ∈ (List.range n).map (fun x : ℕ ↦ x + 1) := by
    simp only [List.mem_map, List.mem_range]
    exact ⟨ℓ' - 1, by omega, by omega⟩
  obtain ⟨_, pre, suf, hsplit, hnone⟩ := List.find?_eq_some_iff_append.mp h
  have hmem_split : ℓ' ∈ pre ++ (r + 1) :: suf := hsplit ▸ hmem'
  simp only [List.mem_append, List.mem_cons] at hmem_split
  rcases hmem_split with hpre | heq | hsuf
  · exact absurd (hnone ℓ' hpre) (by simp [htrue])
  · omega
  · have hnodup : ((List.range n).map (fun x : ℕ ↦ x + 1)).Pairwise (· < ·) :=
      List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab ↦ by omega)
    rw [hsplit, List.pairwise_append] at hnodup
    have hlt' := List.rel_of_pairwise_cons hnodup.2.1 hsuf
    omega

/-- Greedy walk $\psi$ starting from `(twoA, b)` for `I : NiceCoordIdeal (2 * m) (2 * k + 1)`. -/
noncomputable def psiStepsFrom (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    (twoA b : ℤ) : List (BallotStep (2 * k + 1)) :=
  let _ := Classical.propDecidable
  psiWalkFrom k (fun x y ↦ decide (isBlackOdd m k I x y))
    (2 * (m : ℤ) + 1 - twoA).toNat twoA b

/-- The greedy walk $\psi(I)$ from `(0, 0)` for `I : NiceCoordIdeal (2 * m) (2 * k + 1)`. -/
noncomputable def psiSteps (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    List (BallotStep (2 * k + 1)) :=
  psiStepsFrom m k I 0 0

theorem psiSteps_def (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k + 1)) :
    psiSteps m k I = psiStepsFrom m k I 0 0 := rfl

theorem psiWalkFrom_congr {k : ℕ} {b₁ b₂ : ℤ → ℤ → Bool}
    (h : ∀ x y, b₁ x y = b₂ x y) (fuel : ℕ) (twoA y : ℤ) :
    psiWalkFrom k b₁ fuel twoA y = psiWalkFrom k b₂ fuel twoA y := by
  induction fuel using Nat.strong_induction_on generalizing twoA y with
  | _ fuel ih =>
    cases fuel with
    | zero => simp only [psiWalkFrom]
    | succ fuel =>
      simp only [psiWalkFrom]
      rw [h (twoA + (2 * (k : ℤ) + 1)) (y + 1)]
      by_cases hup : b₂ (twoA + (2 * (k : ℤ) + 1)) (y + 1) = true
      · simp only [hup, ↓reduceIte]
        split_ifs with h2k
        · exact congrArg (.up :: ·) (ih (fuel + 1 - (2 * k + 1)) (by omega) _ _)
        · rfl
      · simp only [hup, Bool.false_eq_true, ↓reduceIte]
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
          split_ifs with h1 h2
          · exact congrArg (.down :: ·) (ih (fuel + 1 - (2 * k + 1)) (by omega) _ _)
          · rfl
          · rfl
        | some ℓ =>
          dsimp only
          split_ifs with h3
          · exact congrArg (.horiz ℓ h3.1 h3.2.1 :: ·) (ih (fuel + 1 - 2 * ℓ) (by omega) _ _)
          · rfl

theorem psiStepsFrom_eq_psiWalkFrom {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {black : ℤ → ℤ → Bool} (hblack : ∀ x y, black x y = true ↔ isBlackOdd m k I x y)
    (twoA b : ℤ) :
    psiStepsFrom m k I twoA b =
      psiWalkFrom k black (2 * (m : ℤ) + 1 - twoA).toNat twoA b := by
  dsimp only [psiStepsFrom]
  refine psiWalkFrom_congr (fun x y ↦ ?_) _ _ _
  apply Bool.eq_iff_iff.mpr
  simp [hblack]

theorem psiStepsFrom_unfold {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k + 1))
    {twoA b : ℤ} (hm : twoA ≤ 2 * (m : ℤ) + 1) :
    psiStepsFrom m k I twoA b =
      let _ := Classical.propDecidable
      if isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1) then
        .up :: psiStepsFrom m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)
      else
        match ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
            (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)) with
        | some ℓ =>
          if h₁ : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 then
            .horiz ℓ h₁.1 h₁.2 :: psiStepsFrom m k I (twoA + 2 * (ℓ : ℤ)) b
          else []
        | none =>
          if isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1) then
            .down :: psiStepsFrom m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1)
          else [] := by
  classical
  rcases eq_or_lt_of_le hm with rfl | hlt
  · have hfuel : (2 * (m : ℤ) + 1 - (2 * (m : ℤ) + 1)).toNat = 0 := by omega
    have hnone : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
        (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (2 * (m : ℤ) + 1 + 2 * (ℓ : ℤ)) b)) = none := by
      rw [List.find?_eq_none]
      intro ℓ hℓ
      simp only [List.mem_map, List.mem_range] at hℓ
      obtain ⟨r, _, rfl⟩ := hℓ
      simp only [decide_eq_true_eq]
      intro hb
      have := hb.2.1
      omega
    have hup : ¬ isBlackOdd m k I ((2 * (m : ℤ) + 1) + (2 * (k : ℤ) + 1)) (b + 1) := fun h ↦ by
      have := h.2.1; omega
    have hdown : ¬ isBlackOdd m k I ((2 * (m : ℤ) + 1) + (2 * (k : ℤ) + 1)) (b - 1) := fun h ↦ by
      have := h.2.1; omega
    dsimp only [psiStepsFrom]
    rw [hfuel, psiWalkFrom]
    simp [hup, hnone, hdown]
  · have hpos : 0 < (2 * (m : ℤ) + 1 - twoA).toNat := by omega
    obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    dsimp only [psiStepsFrom]
    rw [hfuel, psiWalkFrom]
    by_cases hup : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)
    · have h2k1 : 2 * k + 1 ≤ fuel + 1 := by
        have := hup.2.1; omega
      have hrem : fuel + 1 - (2 * k + 1) =
          (2 * (m : ℤ) + 1 - (twoA + (2 * (k : ℤ) + 1))).toNat := by omega
      simp only [hup, decide_true, ↓reduceIte, h2k1, ↓reduceDIte, hrem]
    · simp only [hup, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hfind : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
          (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)) with
      | some ℓ =>
        dsimp only
        obtain ⟨hℓ1, hℓ2k, _, _⟩ := find?_range_map_succ hfind
        have hblack_ℓ : isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b := by
          simpa using List.find?_some hfind
        have h2ℓ : 2 * ℓ ≤ fuel + 1 := by
          have := hblack_ℓ.2.1; omega
        have hrem : fuel + 1 - 2 * ℓ =
            (2 * (m : ℤ) + 1 - (twoA + 2 * (ℓ : ℤ))).toNat := by omega
        have hbound : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 := ⟨hℓ1, by omega⟩
        have hbound3 : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 ∧ 2 * ℓ ≤ fuel + 1 := ⟨hℓ1, by omega, h2ℓ⟩
        split_ifs
        exact congrArg (BallotStep.horiz ℓ hℓ1 (by omega) :: ·) (by rw [hrem])
      | none =>
        dsimp only
        by_cases hdown : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1)
        · have h2k1 : 2 * k + 1 ≤ fuel + 1 := by
            have := hdown.2.1; omega
          have hrem : fuel + 1 - (2 * k + 1) =
              (2 * (m : ℤ) + 1 - (twoA + (2 * (k : ℤ) + 1))).toNat := by omega
          simp only [hdown, decide_true, ↓reduceIte, h2k1, ↓reduceDIte, hrem]
        · simp only [hdown, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem psiStepsFrom_unfold_of_one_le {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k + 1)) {twoA b : ℤ}
    (h0 : 0 ≤ twoA) (hm : twoA ≤ 2 * (m : ℤ) + 1) (hvis : IsVisibleOdd twoA b) :
    psiStepsFrom m k I twoA b =
      let _ := Classical.propDecidable
      match ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
          (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)) with
      | some ℓ =>
        if isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1) then
          .up :: psiStepsFrom m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)
        else
          if h₁ : 1 ≤ ℓ ∧ ℓ < 2 * k + 1 then
            .horiz ℓ h₁.1 h₁.2 :: psiStepsFrom m k I (twoA + 2 * (ℓ : ℤ)) b
          else []
      | none =>
        if isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1) then
          .down :: psiStepsFrom m k I (twoA + (2 * (k : ℤ) + 1)) (b - 1)
        else [] := by
  classical
  rw [psiStepsFrom_unfold I hm]
  by_cases hup : isBlackOdd m k I (twoA + (2 * (k : ℤ) + 1)) (b + 1)
  · have hℓ1 : isBlackOdd m k I (twoA + 2 * ((1 : ℕ) : ℤ)) b := by
      have hm1 : twoA + 2 * ((1 : ℕ) : ℤ) ≤ 2 * (m : ℤ) + 1 := by
        have := hup.2.1; omega
      have hdist : |(twoA + 2 * ((1 : ℕ) : ℤ)) - (twoA + (2 * (k : ℤ) + 1))| ≤
          2 * (k : ℤ) + 1 := by
        have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
        rw [abs_of_neg (by omega)]; omega
      simpa [add_sub_cancel_right] using
        isBlackOdd_mono_down hup (by omega) hm1
          (by simpa [add_sub_cancel_right] using isVisibleOdd_add_two twoA b 1 hvis) hdist
    have hsome : ∃ ℓ, ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
        (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)) = some ℓ := by
      cases hfind : ((List.range (2 * k)).map (fun x : ℕ ↦ x + 1)).find?
          (fun ℓ : ℕ ↦ decide (isBlackOdd m k I (twoA + 2 * (ℓ : ℤ)) b)) with
      | some ℓ => exact ⟨ℓ, rfl⟩
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind 1 (by
          simp only [List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩)
        simp only [Nat.cast_one, mul_one, decide_eq_true_eq] at hnone
        simp only [Nat.cast_one, mul_one] at hℓ1
        exact hnone hℓ1
    obtain ⟨ℓ, hℓ⟩ := hsome
    simp only [hup, ↓reduceIte, hℓ]
  · simp only [hup, ↓reduceIte]

/-- Recursive vertical cutoff from `(x, y)` along `steps`: `-1` before `x` or past the end,
`y₁` at step endpoint `(x₁, y₁)`, and `y₀` (for `.up`) or `y₀ - 1` (for `.horiz`/`.down`)
strictly inside `(x₀, x₁)`. -/
def oddBlackCutoffFrom {K : ℕ} (x y : ℤ) : List (BallotStep K) → ℤ → ℤ
  | [], _ => -1
  | .up :: rest, twoA =>
    if twoA < x + (K : ℤ) then y
    else if twoA = x + (K : ℤ) then y + 1
    else oddBlackCutoffFrom (x + (K : ℤ)) (y + 1) rest twoA
  | .down :: rest, twoA =>
    if twoA < x + (K : ℤ) then y - 1
    else if twoA = x + (K : ℤ) then y - 1
    else oddBlackCutoffFrom (x + (K : ℤ)) (y - 1) rest twoA
  | .horiz ℓ _ _ :: rest, twoA =>
    if twoA < x + (2 * ℓ : ℤ) then y - 1
    else if twoA = x + (2 * ℓ : ℤ) then y
    else oddBlackCutoffFrom (x + (2 * ℓ : ℤ)) y rest twoA

/-- Vertical black-point cutoff of a ballot-step sequence starting from `(0, 0)`. -/
def oddBlackCutoff {K : ℕ} (steps : List (BallotStep K)) (twoA : ℤ) : ℤ :=
  if twoA ≤ 0 then -1 else oddBlackCutoffFrom 0 0 steps twoA

theorem oddBlackCutoff_def {K : ℕ} (steps : List (BallotStep K)) (twoA : ℤ) :
    oddBlackCutoff steps twoA =
      if twoA ≤ 0 then -1 else oddBlackCutoffFrom 0 0 steps twoA := rfl

@[simp, grind =]
theorem oddBlackCutoff_nil {K : ℕ} (twoA : ℤ) :
    oddBlackCutoff ([] : List (BallotStep K)) twoA = -1 := by
  simp [oddBlackCutoff, oddBlackCutoffFrom]

theorem oddBlackCutoff_of_le_zero {K : ℕ} (steps : List (BallotStep K)) {twoA : ℤ}
    (h : twoA ≤ 0) : oddBlackCutoff steps twoA = -1 := by
  simp [oddBlackCutoff, h]

theorem oddBlackCutoff_cons_pos {K : ℕ} (s : BallotStep K) (rest : List (BallotStep K))
    {twoA : ℤ} (hpos : 0 < twoA) :
    oddBlackCutoff (s :: rest) twoA =
      if twoA < (s.twiceDx : ℤ) then (match s with | .up => 0 | _ => -1)
      else if twoA = (s.twiceDx : ℤ) then s.dy
      else oddBlackCutoffFrom (s.twiceDx : ℤ) s.dy rest twoA := by
  have hle : ¬ twoA ≤ 0 := by omega
  simp only [oddBlackCutoff, hle, ↓reduceIte]
  cases s with
  | up =>
    rw [oddBlackCutoffFrom]
    simp only [BallotStep.twiceDx_up, BallotStep.dy_up, zero_add]
    split_ifs <;> simp [*]
  | down =>
    rw [oddBlackCutoffFrom]
    simp only [BallotStep.twiceDx_down, BallotStep.dy_down, zero_add, zero_sub]
    split_ifs <;> simp [*]
  | horiz ℓ hp hl =>
    simp only [oddBlackCutoffFrom, BallotStep.twiceDx_horiz, BallotStep.dy_horiz, zero_add,
      Nat.cast_mul, Nat.cast_ofNat]
    split_ifs <;> rfl

theorem oddBlackCutoffFrom_cons_lt {K : ℕ} (x y : ℤ) (s : BallotStep K)
    (rest : List (BallotStep K)) {a : ℤ} (hlt : a < x + (s.twiceDx : ℤ)) :
    oddBlackCutoffFrom x y (s :: rest) a = match s with | .up => y | _ => y - 1 := by
  cases s with
  | up => simp only [BallotStep.twiceDx_up] at hlt; simp [oddBlackCutoffFrom, hlt]
  | down => simp only [BallotStep.twiceDx_down] at hlt; simp [oddBlackCutoffFrom, hlt]
  | horiz ℓ hp hl =>
    simp only [BallotStep.twiceDx_horiz, Nat.cast_mul, Nat.cast_ofNat] at hlt
    simp [oddBlackCutoffFrom, hlt]

theorem oddBlackCutoffFrom_cons_eq {K : ℕ} (x y : ℤ) (s : BallotStep K)
    (rest : List (BallotStep K)) :
    oddBlackCutoffFrom x y (s :: rest) (x + (s.twiceDx : ℤ)) = y + s.dy := by
  cases s with
  | up => simp [oddBlackCutoffFrom]
  | down => simp [oddBlackCutoffFrom]; omega
  | horiz ℓ hp hl => simp [oddBlackCutoffFrom]

theorem oddBlackCutoffFrom_cons_gt {K : ℕ} (x y : ℤ) (s : BallotStep K)
    (rest : List (BallotStep K)) {a : ℤ} (hgt : x + (s.twiceDx : ℤ) < a) :
    oddBlackCutoffFrom x y (s :: rest) a =
      oddBlackCutoffFrom (x + (s.twiceDx : ℤ)) (y + s.dy) rest a := by
  cases s with
  | up =>
    simp only [BallotStep.twiceDx_up, BallotStep.dy_up] at hgt ⊢
    have h1 : ¬ a < x + (K : ℤ) := by omega
    have h2 : a ≠ x + (K : ℤ) := by omega
    simp [oddBlackCutoffFrom, h1, h2]
  | down =>
    simp only [BallotStep.twiceDx_down, BallotStep.dy_down] at hgt ⊢
    have h1 : ¬ a < x + (K : ℤ) := by omega
    have h2 : a ≠ x + (K : ℤ) := by omega
    simp [oddBlackCutoffFrom, h1, h2]; rfl
  | horiz ℓ hp hl =>
    simp only [BallotStep.twiceDx_horiz, BallotStep.dy_horiz, Nat.cast_mul,
      Nat.cast_ofNat] at hgt ⊢
    have h1 : ¬ a < x + 2 * (ℓ : ℤ) := by omega
    have h2 : a ≠ x + 2 * (ℓ : ℤ) := by omega
    simp [oddBlackCutoffFrom, h1, h2]

theorem oddBlackCutoffFrom_cons_le_bounds {K : ℕ} (x y : ℤ) (s : BallotStep K)
    (rest : List (BallotStep K)) {a : ℤ} (hle : a ≤ x + (s.twiceDx : ℤ)) :
    oddBlackCutoffFrom x y (s :: rest) a = y + s.dy ∨
      oddBlackCutoffFrom x y (s :: rest) a = y + s.dy - 1 := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rw [oddBlackCutoffFrom_cons_lt x y s rest hlt]
    cases s with
    | up => simp
    | down => simp; omega
    | horiz _ _ _ => simp
  · left; exact oddBlackCutoffFrom_cons_eq x y s rest

theorem oddBlackCutoffFrom_end_val {K : ℕ} (x y : ℤ) (s : BallotStep K)
    (rest : List (BallotStep K)) (hpos : 1 ≤ K) :
    oddBlackCutoffFrom x y (s :: rest) (x + (s.twiceDx : ℤ) + (twiceLen rest : ℤ)) =
      y + s.dy + pathHeight rest := by
  induction rest generalizing x y s with
  | nil =>
    simpa [twiceLen_nil, pathHeight_nil] using oddBlackCutoffFrom_cons_eq x y s []
  | cons s' rest' ih =>
    have hdx : 0 < s'.twiceDx := BallotStep.twiceDx_pos hpos s'
    have hgt : x + (s.twiceDx : ℤ) <
        x + (s.twiceDx : ℤ) + (twiceLen (s' :: rest') : ℤ) := by
      simp only [twiceLen_cons, Nat.cast_add]; omega
    rw [oddBlackCutoffFrom_cons_gt x y s (s' :: rest') hgt]
    simp only [twiceLen_cons, pathHeight_cons, Nat.cast_add]
    have hih := ih (x + (s.twiceDx : ℤ)) (y + s.dy) s'
    have heq : x + (s.twiceDx : ℤ) + ((s'.twiceDx : ℤ) + (twiceLen rest' : ℤ)) =
        x + (s.twiceDx : ℤ) + (s'.twiceDx : ℤ) + (twiceLen rest' : ℤ) := by omega
    rw [heq, hih]
    omega

theorem oddBlackCutoffFrom_of_gt_end {K : ℕ} (x y : ℤ)
    (steps : List (BallotStep K)) {a : ℤ} (ha : x + (twiceLen steps : ℤ) < a) :
    oddBlackCutoffFrom x y steps a = -1 := by
  induction steps generalizing x y with
  | nil => rfl
  | cons s rest ih =>
    simp only [twiceLen_cons, Nat.cast_add] at ha
    rw [oddBlackCutoffFrom_cons_gt x y s rest (by omega)]
    exact ih (x + (s.twiceDx : ℤ)) (y + s.dy) (by omega)

theorem oddBlackCutoffFrom_append_of_gt {K : ℕ} (x y : ℤ)
    (p q : List (BallotStep K)) {a : ℤ} (ha : x + (twiceLen p : ℤ) < a) :
    oddBlackCutoffFrom x y (p ++ q) a =
      oddBlackCutoffFrom (x + (twiceLen p : ℤ)) (y + pathHeight p) q a := by
  induction p generalizing x y with
  | nil => simp
  | cons s rest ih =>
    simp only [twiceLen_cons, Nat.cast_add] at ha
    rw [List.cons_append, oddBlackCutoffFrom_cons_gt x y s (rest ++ q) (by omega)]
    rw [ih (x + (s.twiceDx : ℤ)) (y + s.dy) (by omega)]
    simp only [twiceLen_cons, pathHeight_cons, Nat.cast_add]
    have hx : x + (s.twiceDx : ℤ) + (twiceLen rest : ℤ) =
        x + ((s.twiceDx : ℤ) + (twiceLen rest : ℤ)) := by omega
    have hy : y + s.dy + pathHeight rest = y + (s.dy + pathHeight rest) := by omega
    rw [hx, hy]

theorem oddBlackCutoffFrom_append_of_in {K : ℕ} (x y : ℤ)
    (p q : List (BallotStep K)) {a : ℤ} (hlo : x < a) (hhi : a ≤ x + (twiceLen p : ℤ)) :
    oddBlackCutoffFrom x y (p ++ q) a = oddBlackCutoffFrom x y p a := by
  induction p generalizing x y with
  | nil => simp at hhi; omega
  | cons s rest ih =>
    simp only [twiceLen_cons, Nat.cast_add] at hhi
    rcases lt_trichotomy a (x + (s.twiceDx : ℤ)) with hlt | heq | hgt
    · rw [List.cons_append, oddBlackCutoffFrom_cons_lt _ _ _ _ hlt,
        oddBlackCutoffFrom_cons_lt _ _ _ _ hlt]
    · rw [heq, List.cons_append, oddBlackCutoffFrom_cons_eq, oddBlackCutoffFrom_cons_eq]
    · rw [List.cons_append, oddBlackCutoffFrom_cons_gt _ _ _ _ hgt,
        oddBlackCutoffFrom_cons_gt _ _ _ _ hgt]
      exact ih (x + (s.twiceDx : ℤ)) (y + s.dy) hgt (by omega)

private theorem oddBlackCutoffFrom_lipschitz_aux {K : ℕ} :
    ∀ (steps : List (BallotStep K)) (x y a₁ a₂ : ℤ),
      x < a₁ → a₁ ≤ a₂ → a₂ ≤ x + (twiceLen steps : ℤ) → a₂ - a₁ ≤ (K : ℤ) →
      |oddBlackCutoffFrom x y steps a₁ - oddBlackCutoffFrom x y steps a₂| ≤ 1 := by
  intro steps
  induction steps with
  | nil =>
    intro x y a₁ a₂ h1 h12 h2 _
    simp at h2; omega
  | cons s rest ih =>
    intro x y a₁ a₂ h1 h12 h2 hdist
    simp only [twiceLen_cons, Nat.cast_add] at h2
    by_cases h₂_in : a₂ ≤ x + (s.twiceDx : ℤ)
    · -- Both a₁ and a₂ lie in the first step s
      have h1' : a₁ ≤ x + (s.twiceDx : ℤ) := le_trans h12 h₂_in
      rcases lt_or_eq_of_le h₂_in with h2lt | h2eq
      · have h1lt : a₁ < x + (s.twiceDx : ℤ) := lt_of_le_of_lt h12 h2lt
        rw [oddBlackCutoffFrom_cons_lt x y s rest h1lt,
          oddBlackCutoffFrom_cons_lt x y s rest h2lt]
        cases s <;> norm_num
      · subst h2eq
        rw [oddBlackCutoffFrom_cons_eq x y s rest]
        rcases oddBlackCutoffFrom_cons_le_bounds x y s rest h1' with h | h <;> rw [h] <;> norm_num
    · push Not at h₂_in
      by_cases h₁_in : x + (s.twiceDx : ℤ) < a₁
      · -- Both a₁ and a₂ lie in rest
        rw [oddBlackCutoffFrom_cons_gt x y s rest h₁_in,
          oddBlackCutoffFrom_cons_gt x y s rest h₂_in]
        exact ih (x + (s.twiceDx : ℤ)) (y + s.dy) a₁ a₂ h₁_in h12 (by omega) hdist
      · -- a₁ ≤ x + s.twiceDx < a₂
        push Not at h₁_in
        have hval1 := oddBlackCutoffFrom_cons_le_bounds x y s rest h₁_in
        have hval2 :
            (oddBlackCutoffFrom (x + (s.twiceDx : ℤ)) (y + s.dy) rest a₂ = y + s.dy ∨
              oddBlackCutoffFrom (x + (s.twiceDx : ℤ)) (y + s.dy) rest a₂ = y + s.dy - 1) ∨
            (a₁ = x + (s.twiceDx : ℤ) ∧ a₂ = x + (s.twiceDx : ℤ) + (K : ℤ) ∧
              oddBlackCutoffFrom (x + (s.twiceDx : ℤ)) (y + s.dy) rest a₂ = y + s.dy + 1) := by
          clear hval1 ih
          generalize hx1 : x + (s.twiceDx : ℤ) = x₁ at h₂_in h₁_in ⊢
          generalize hy1 : y + s.dy = y₁
          have h2' : a₂ ≤ x₁ + (twiceLen rest : ℤ) := by omega
          have h2d : a₂ - x₁ ≤ (K : ℤ) := by omega
          have h1x : a₁ ≤ x₁ := h₁_in
          have h1lt2 : x₁ < a₂ := h₂_in
          clear hx1 hy1 h2 h₁_in h₂_in
          induction rest generalizing x₁ y₁ with
          | nil => simp at h2'; omega
          | cons s' rest' ih_r =>
            simp only [twiceLen_cons, Nat.cast_add] at h2'
            cases s' with
            | up =>
              have hle' : a₂ ≤ x₁ + (K : ℤ) := by omega
              rcases lt_or_eq_of_le hle' with hlt | heq
              · left; left
                simpa using oddBlackCutoffFrom_cons_lt x₁ y₁ .up rest' hlt
              · right
                refine ⟨by omega, heq, ?_⟩
                rw [heq]
                simpa using oddBlackCutoffFrom_cons_eq x₁ y₁ .up rest'
            | down =>
              have hle' : a₂ ≤ x₁ + ((BallotStep.down (k := K)).twiceDx : ℤ) := by
                simp only [BallotStep.twiceDx_down]; omega
              rcases lt_or_eq_of_le hle' with hlt | heq
              · left; right
                simpa using oddBlackCutoffFrom_cons_lt x₁ y₁ .down rest' hlt
              · left; right
                rw [heq]
                have heq_down := oddBlackCutoffFrom_cons_eq x₁ y₁ .down rest'
                simp only [BallotStep.twiceDx_down, BallotStep.dy_down] at heq_down ⊢
                omega
            | horiz ℓ hp hl =>
              by_cases hle' : a₂ ≤ x₁ + 2 * (ℓ : ℤ)
              · left
                simpa [Nat.cast_mul, Nat.cast_ofNat] using
                  oddBlackCutoffFrom_cons_le_bounds x₁ y₁ (.horiz ℓ hp hl) rest'
                    (by simp only [BallotStep.twiceDx_horiz]; push_cast; exact hle')
              · push Not at hle'
                have hgt' : x₁ + ((BallotStep.horiz ℓ hp hl).twiceDx : ℤ) < a₂ := by
                  simp only [BallotStep.twiceDx_horiz]; omega
                rw [oddBlackCutoffFrom_cons_gt x₁ y₁ (.horiz ℓ hp hl) rest' hgt']
                simp only [BallotStep.twiceDx_horiz, BallotStep.dy_horiz, Nat.cast_mul,
                  Nat.cast_ofNat, add_zero] at h2' ⊢
                have hih := ih_r (x₁ + 2 * (ℓ : ℤ)) y₁ (by omega) (by omega) (by omega) (by omega)
                rcases hih with (h | h) | ⟨_, _, _⟩
                · left; left; simpa [Nat.cast_mul, Nat.cast_ofNat, add_zero] using h
                · left; right; simpa [Nat.cast_mul, Nat.cast_ofNat, add_zero] using h
                · exfalso; omega
        rw [oddBlackCutoffFrom_cons_gt x y s rest h₂_in]
        rcases hval2 with (h2a | h2b) | ⟨rfl, _, h2c⟩
        · rcases hval1 with h1 | h1 <;> rw [h1, h2a] <;> norm_num
        · rcases hval1 with h1 | h1 <;> rw [h1, h2b] <;> norm_num
        · rw [oddBlackCutoffFrom_cons_eq x y s rest, h2c]
          norm_num

/-- Within `(0, twiceLen steps]`, `oddBlackCutoff steps` varies by at most `1` over intervals of
width at most `K`. -/
theorem oddBlackCutoff_lipschitz_inside {K : ℕ} (steps : List (BallotStep K))
    {a₁ a₂ : ℤ} (h1 : 0 < a₁) (h1e : a₁ ≤ (twiceLen steps : ℤ))
    (h2 : 0 < a₂) (h2e : a₂ ≤ (twiceLen steps : ℤ)) (hdist : |a₁ - a₂| ≤ (K : ℤ)) :
    |oddBlackCutoff steps a₁ - oddBlackCutoff steps a₂| ≤ 1 := by
  have hn1 : ¬ a₁ ≤ 0 := by omega
  have hn2 : ¬ a₂ ≤ 0 := by omega
  simp only [oddBlackCutoff, hn1, hn2, ↓reduceIte]
  rcases le_total a₁ a₂ with hle | hle
  · exact oddBlackCutoffFrom_lipschitz_aux steps 0 0 a₁ a₂ h1 hle
      (by simpa using h2e) (by rw [abs_sub_comm, abs_of_nonneg (by omega)] at hdist; exact hdist)
  · rw [abs_sub_comm]
    exact oddBlackCutoffFrom_lipschitz_aux steps 0 0 a₂ a₁ h2 hle
      (by simpa using h1e) (by rw [abs_of_nonneg (by omega)] at hdist; exact hdist)

/-- Full Lipschitz property of `oddBlackCutoff` for any path not starting with `.up` and ending at
height `0` or `-1`. -/
theorem oddBlackCutoff_lipschitz_of_nonUp {K : ℕ} (hK : 1 ≤ K)
    (steps : List (BallotStep K))
    (hnonUp : steps = [] ∨ ∃ s ∈ steps.head?, s ≠ BallotStep.up)
    (hend : pathHeight steps = 0 ∨ pathHeight steps = -1)
    {a₁ a₂ : ℤ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (hdist : |a₁ - a₂| ≤ (K : ℤ)) :
    |oddBlackCutoff steps a₁ - oddBlackCutoff steps a₂| ≤ 1 := by
  wlog hle : a₁ ≤ a₂ generalizing a₁ a₂
  · rw [abs_sub_comm]
    exact this h2 h1 (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  rcases hnonUp with rfl | ⟨s₀, hs₀, hs₀_ne⟩
  · simp
  cases steps with
  | nil => simp at hs₀
  | cons s rest =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs₀
    subst hs₀
    have hdx_pos : 0 < s.twiceDx := BallotStep.twiceDx_pos hK s
    have hval1 : oddBlackCutoff (s :: rest) 1 = -1 := by
      rw [oddBlackCutoff_cons_pos s rest (by omega)]
      cases s with
      | up => exact absurd rfl hs₀_ne
      | down =>
        simp only [BallotStep.twiceDx_down, BallotStep.dy_down]
        split_ifs <;> omega
      | horiz ℓ hp hl =>
        simp only [BallotStep.twiceDx_horiz, BallotStep.dy_horiz]
        have hlt : (1 : ℤ) < (2 * ℓ : ℤ) := by omega
        simp [hlt]
    have hxend_pos : 0 < (twiceLen (s :: rest) : ℤ) := by
      simp only [twiceLen_cons, Nat.cast_add]; omega
    by_cases ha2_gt : (twiceLen (s :: rest) : ℤ) < a₂
    · by_cases ha1_le : a₁ ≤ 0
      · have h1z : oddBlackCutoff (s :: rest) a₁ = -1 := oddBlackCutoff_of_le_zero _ ha1_le
        have h2gt : oddBlackCutoff (s :: rest) a₂ = -1 := by
          simp only [oddBlackCutoff, show ¬ a₂ ≤ 0 by omega, ↓reduceIte]
          exact oddBlackCutoffFrom_of_gt_end 0 0 (s :: rest) (by simpa using ha2_gt)
        rw [h1z, h2gt]; norm_num
      · push Not at ha1_le
        by_cases ha1_gt : (twiceLen (s :: rest) : ℤ) < a₁
        · have h1gt : oddBlackCutoff (s :: rest) a₁ = -1 := by
            simp only [oddBlackCutoff, show ¬ a₁ ≤ 0 by omega, ↓reduceIte]
            exact oddBlackCutoffFrom_of_gt_end 0 0 (s :: rest) (by simpa using ha1_gt)
          have h2gt : oddBlackCutoff (s :: rest) a₂ = -1 := by
            simp only [oddBlackCutoff, show ¬ a₂ ≤ 0 by omega, ↓reduceIte]
            exact oddBlackCutoffFrom_of_gt_end 0 0 (s :: rest) (by simpa using ha2_gt)
          rw [h1gt, h2gt]; norm_num
        · push Not at ha1_gt
          have h2gt : oddBlackCutoff (s :: rest) a₂ = -1 := by
            simp only [oddBlackCutoff, show ¬ a₂ ≤ 0 by omega, ↓reduceIte]
            exact oddBlackCutoffFrom_of_gt_end 0 0 (s :: rest) (by simpa using ha2_gt)
          rw [h2gt]
          rcases hend with hend0 | hend1
          · -- Append [.down]
            let steps' := (s :: rest) ++ [.down]
            have hlen' : (twiceLen steps' : ℤ) = (twiceLen (s :: rest) : ℤ) + (K : ℤ) := by
              simp [steps', twiceLen_append, Nat.cast_add]; omega
            have h1_eq : oddBlackCutoff steps' a₁ = oddBlackCutoff (s :: rest) a₁ := by
              simp only [oddBlackCutoff, show ¬ a₁ ≤ 0 by omega, ↓reduceIte]
              exact oddBlackCutoffFrom_append_of_in 0 0 (s :: rest) [.down] ha1_le
                (by simpa using ha1_gt)
            have h2_eq : oddBlackCutoff steps' a₂ = -1 := by
              simp only [oddBlackCutoff, show ¬ a₂ ≤ 0 by omega, ↓reduceIte, steps']
              rw [oddBlackCutoffFrom_append_of_gt 0 0 (s :: rest) [.down] (by simpa using ha2_gt)]
              simp only [zero_add, hend0, oddBlackCutoffFrom]
              split_ifs <;> rfl
            rw [← h1_eq, ← h2_eq]
            have ha2_le : a₂ ≤ (twiceLen steps' : ℤ) := by
              rw [hlen']
              rw [abs_sub_comm, abs_of_nonneg (by omega)] at hdist
              omega
            exact oddBlackCutoff_lipschitz_inside steps' ha1_le
              (by rw [hlen']; omega) (by omega) ha2_le hdist
          · -- Append [.up]
            by_cases ha2_eq : a₂ = (twiceLen (s :: rest) : ℤ) + (K : ℤ)
            · have ha1_end : a₁ = (twiceLen (s :: rest) : ℤ) := by
                rw [abs_sub_comm, abs_of_nonneg (by omega)] at hdist; omega
              have h1_end : oddBlackCutoff (s :: rest) a₁ = -1 := by
                simp only [oddBlackCutoff, show ¬ a₁ ≤ 0 by omega, ↓reduceIte]
                rw [ha1_end]
                have hend_val := oddBlackCutoffFrom_end_val 0 0 s rest hK
                simp only [zero_add] at hend_val
                rw [twiceLen_cons, Nat.cast_add, hend_val]
                simpa [pathHeight_cons] using hend1
              rw [h1_end]; norm_num
            · have ha2_lt : a₂ < (twiceLen (s :: rest) : ℤ) + (K : ℤ) := by
                rw [abs_sub_comm, abs_of_nonneg (by omega)] at hdist; omega
              let steps' := (s :: rest) ++ [.up]
              have hlen' : (twiceLen steps' : ℤ) = (twiceLen (s :: rest) : ℤ) + (K : ℤ) := by
                simp [steps', twiceLen_append, Nat.cast_add]; omega
              have h1_eq : oddBlackCutoff steps' a₁ = oddBlackCutoff (s :: rest) a₁ := by
                simp only [oddBlackCutoff, show ¬ a₁ ≤ 0 by omega, ↓reduceIte]
                exact oddBlackCutoffFrom_append_of_in 0 0 (s :: rest) [.up] ha1_le
                  (by simpa using ha1_gt)
              have h2_eq : oddBlackCutoff steps' a₂ = -1 := by
                simp only [oddBlackCutoff, show ¬ a₂ ≤ 0 by omega, ↓reduceIte, steps']
                rw [oddBlackCutoffFrom_append_of_gt 0 0 (s :: rest) [.up] (by simpa using ha2_gt)]
                simp only [zero_add, hend1]
                exact oddBlackCutoffFrom_cons_lt (twiceLen (s :: rest)) (-1) .up [] ha2_lt
              rw [← h1_eq, ← h2_eq]
              exact oddBlackCutoff_lipschitz_inside steps' ha1_le
                (by rw [hlen']; omega) (by omega) (by rw [hlen']; omega) hdist
    · push Not at ha2_gt
      by_cases ha1_le : a₁ ≤ 0
      · have h1z : oddBlackCutoff (s :: rest) a₁ = -1 := oddBlackCutoff_of_le_zero _ ha1_le
        by_cases ha2_le : a₂ ≤ 0
        · rw [h1z, oddBlackCutoff_of_le_zero _ ha2_le]; norm_num
        · push Not at ha2_le
          rw [h1z, ← hval1, abs_sub_comm]
          exact oddBlackCutoff_lipschitz_inside (s :: rest) ha2_le ha2_gt (by omega)
            (by omega) (by
              rw [abs_of_nonneg (by omega)]
              rw [abs_sub_comm, abs_of_nonneg (by omega)] at hdist
              omega)
      · push Not at ha1_le
        exact oddBlackCutoff_lipschitz_inside (s :: rest) ha1_le (le_trans hle ha2_gt)
          (lt_of_lt_of_le ha1_le hle) ha2_gt hdist

end Papers.arxiv_1905_00570

end
