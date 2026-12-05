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

public import Papers.arxiv_1905_00570.CorePoset
public import Papers.arxiv_1905_00570.BallotPath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-Width Lattice Coloring and Greedy Walk $\varphi$

This module formalizes the integer-grid realization of the even-parameter coordinate poset
$P'(2m, 2k)$, the planar black/white coloring `isBlackEven` (together with its computable boolean
counterpart `isBlackEvenBool`), vertical and diagonal monotonicity of black points, and the greedy
walk $\varphi$ (`phiStepsAuxGen`, `phiSteps`, `phiVertices`, `phiStepsBool`) with fuel-irrelevance
lemmas in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_00570.coordPoset_even_fst_int`: every point of `CoordPoset (2 * m) (2 * k)`
  has an integer first coordinate in $[1, m]$.
- `Papers.arxiv_1905_00570.isBlackEven`, `Papers.arxiv_1905_00570.isBlackEvenBool`: planar
  black/white coloring of integer grid points $(a, b)$ with $0 \le a \le m + 1$.
- `Papers.arxiv_1905_00570.isBlackEven_step_down`, `Papers.arxiv_1905_00570.isBlackEven_of_le`:
  diagonal and vertical downward monotonicity of black grid points.
- `Papers.arxiv_1905_00570.phiStepsAuxGen`, `Papers.arxiv_1905_00570.phiSteps`,
  `Papers.arxiv_1905_00570.phiVertices`, `Papers.arxiv_1905_00570.phiStepsBool`: greedy walk
  construction of $\varphi(I)$ and equivalence with its computable `Finset`-backed counterpart.
- `Papers.arxiv_1905_00570.qEvenSteps`, `Papers.arxiv_1905_00570.phiStepsAuxGen_fuel_irrel`,
  `Papers.arxiv_1905_00570.phiStepsAux_eq_unfolded`: step extraction on $\mathcal{Q}(m, k)$ and
  fuel irrelevance once fuel covers the remaining horizontal span.

## Source correspondence

Source file: `main.tex` (`arXiv:1905.00570`, Section 2.1,
lines 715–725):
- Planar black/white coloring on $0 \le a \le m + 1$: `isBlackEven`, `isBlackEvenBool`.
- Recursive greedy walk $P_0, P_1, \ldots, P_n$ for $\varphi(I)$: `phiStepsAuxGen`, `phiSteps`,
  `phiVertices`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1905_00570

/-! ### Integer Grid Realization of $P'(2m, 2k)$ and Black Coloring -/

/-- Membership in `leftCoordSet (2 * m) (2 * k)` at an integer-first point `(a, b)` when `1 ≤ k`. -/
theorem mem_leftCoordSet_two_mul_iff {m k : ℕ} (hk : 1 ≤ k) {a b : ℤ} :
    ((a : ℚ), b) ∈ leftCoordSet (2 * m) (2 * k) ↔
      0 ≤ b ∧ 1 + (k : ℤ) * b ≤ a ∧ a + (k : ℤ) * b ≤ (m : ℤ) := by
  rw [mem_leftCoordSet_iff_le]
  have hdiv2 : 2 * m / 2 = m := by omega
  rw [hdiv2]
  constructor
  · rintro ⟨j, hj, i, hi1, hi2, hpt⟩
    rw [Prod.mk.injEq] at hpt
    obtain ⟨ha, rfl⟩ := hpt
    have hk_div : ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) := by push_cast; ring
    rw [hk_div] at ha
    have hq : ((a : ℤ) : ℚ) = (((i : ℤ) - (k : ℤ) * (j : ℤ) : ℤ) : ℚ) := by
      push_cast; linarith
    have ha_eq : a = (i : ℤ) - (k : ℤ) * (j : ℤ) := Int.cast_injective hq
    have hi1_z : (j : ℤ) * (2 * (k : ℤ)) + 1 ≤ (i : ℤ) := by exact_mod_cast hi1
    have hi2_z : (i : ℤ) ≤ (m : ℤ) := by exact_mod_cast hi2
    refine ⟨Int.natCast_nonneg j, by nlinarith, by nlinarith⟩
  · rintro ⟨hb0, h1, h2⟩
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hkb : 0 ≤ (k : ℤ) * b := by nlinarith
    have hpos : 0 ≤ a + (k : ℤ) * b := by omega
    have hb_nat : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
    have ha_nat : ((a + (k : ℤ) * b).toNat : ℤ) = a + (k : ℤ) * b :=
      Int.toNat_of_nonneg hpos
    have hlo : b.toNat * (2 * k) + 1 ≤ (a + (k : ℤ) * b).toNat := by
      zify [hb_nat, ha_nat]; nlinarith
    have hhi : (a + (k : ℤ) * b).toNat ≤ m := by
      zify [ha_nat]; omega
    have hj_le : b.toNat ≤ m := by
      have hbm : b ≤ (k : ℤ) * b := by nlinarith
      zify [hb_nat]; omega
    refine ⟨b.toNat, hj_le, (a + (k : ℤ) * b).toNat, hlo, hhi, ?_⟩
    ext
    · have hb_eq : (b.toNat : ℚ) = (b : ℚ) := by exact_mod_cast hb_nat
      have hi_eq : ((a + (k : ℤ) * b).toNat : ℚ) = (a : ℚ) + (k : ℚ) * (b : ℚ) := by
        exact_mod_cast ha_nat
      have hk_div : ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) := by push_cast; ring
      dsimp only
      rw [hi_eq, hk_div, hb_eq]
      ring
    · exact hb_nat.symm

/-- Membership in `rightCoordSet (2 * m) (2 * k)` at an integer-first point `(a, b)`. -/
theorem mem_rightCoordSet_two_mul_iff {m k : ℕ} {a b : ℤ} :
    ((a : ℚ), b) ∈ rightCoordSet (2 * m) (2 * k) ↔
      b < 0 ∧ -b - 1 ≤ (m : ℤ) ∧
        1 + (k : ℤ) * (-b) ≤ a ∧ a + (k : ℤ) * (-b - 1) ≤ (m : ℤ) := by
  rw [mem_rightCoordSet_iff_le]
  have hdiv2 : 2 * m / 2 = m := by omega
  have hceil : (2 * m + 2 * k + 1) / 2 = m + k := by omega
  rw [hdiv2, hceil]
  constructor
  · rintro ⟨j, hj, i, hi1, hi2, hpt⟩
    rw [Prod.mk.injEq] at hpt
    obtain ⟨ha, hb⟩ := hpt
    have hk_div : ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) := by push_cast; ring
    have ha_rw : (a : ℚ) = 2 * (m : ℚ) + 1 - (i : ℚ) + (k : ℚ) * ((j : ℚ) + 1) := by
      rw [hk_div] at ha
      push_cast at ha
      exact ha
    have hq : ((a : ℤ) : ℚ) =
        ((2 * (m : ℤ) + 1 - (i : ℤ) + (k : ℤ) * ((j : ℤ) + 1) : ℤ) : ℚ) := by
      push_cast; exact ha_rw
    have ha_eq : a = 2 * (m : ℤ) + 1 - (i : ℤ) + (k : ℤ) * ((j : ℤ) + 1) :=
      Int.cast_injective hq
    have hi1_z : (j : ℤ) * (2 * (k : ℤ)) + ((m : ℤ) + (k : ℤ)) + 1 ≤ (i : ℤ) := by
      exact_mod_cast hi1
    have hi2_z : (i : ℤ) ≤ 2 * (m : ℤ) := by exact_mod_cast hi2
    have hj_z : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj
    have hb_neg : b < 0 := by omega
    have hnb : -b = (j : ℤ) + 1 := by omega
    rw [hnb]
    refine ⟨hb_neg, by omega, by nlinarith, by nlinarith⟩
  · rintro ⟨hbneg, hbm, h1, h2⟩
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have hkb0 : 0 ≤ (k : ℤ) * (-b) := by nlinarith
    have hkb1 : 0 ≤ (k : ℤ) * (-b - 1) := by nlinarith
    have hpos : 0 ≤ 2 * (m : ℤ) + 1 + (k : ℤ) * (-b) - a := by omega
    have hbm1 : ((-b - 1).toNat : ℤ) = -b - 1 := Int.toNat_of_nonneg (by omega)
    have ha_nat : ((2 * (m : ℤ) + 1 + (k : ℤ) * (-b) - a).toNat : ℤ) =
        2 * (m : ℤ) + 1 + (k : ℤ) * (-b) - a := Int.toNat_of_nonneg hpos
    have hi_lo : (-b - 1).toNat * (2 * k) + (m + k) + 1 ≤
        (2 * (m : ℤ) + 1 + (k : ℤ) * (-b) - a).toNat := by
      zify [hbm1, ha_nat]; nlinarith
    have hi_hi : (2 * (m : ℤ) + 1 + (k : ℤ) * (-b) - a).toNat ≤ 2 * m := by
      zify [ha_nat]; nlinarith
    refine ⟨(-b - 1).toNat, by zify [hbm1]; omega,
      (2 * (m : ℤ) + 1 + (k : ℤ) * (-b) - a).toNat, hi_lo, hi_hi, ?_⟩
    ext
    · have hj_eq : ((-b - 1).toNat : ℚ) = -(b : ℚ) - 1 := by exact_mod_cast hbm1
      have hi_eq : ((2 * (m : ℤ) + 1 + (k : ℤ) * (-b) - a).toNat : ℚ) =
          2 * (m : ℚ) + 1 + (k : ℚ) * (-(b : ℚ)) - (a : ℚ) := by
        exact_mod_cast ha_nat
      have hk_div : (2 * (k : ℚ)) / 2 = (k : ℚ) := by ring
      dsimp only
      push_cast
      rw [hi_eq, hk_div, hj_eq]
      ring
    · omega

/-- Every element of `CoordPoset (2 * m) (2 * k)` has an integer first coordinate in $[1, m]$. -/
theorem coordPoset_even_fst_int {m k : ℕ} (u : CoordPoset (2 * m) (2 * k)) :
    ∃ a : ℤ, u.pt.1 = (a : ℚ) ∧ 1 ≤ a ∧ a ≤ m := by
  rcases mem_coordPosetSet_iff.mp u.mem with hL | hR
  · obtain ⟨j, hj, i, hi1, hi2, hpt⟩ := mem_leftCoordSet_iff_le.mp hL
    have hdiv2 : 2 * m / 2 = m := by omega
    rw [hdiv2] at hj hi2
    have hi1_z : (j : ℤ) * (2 * (k : ℤ)) + 1 ≤ (i : ℤ) := by exact_mod_cast hi1
    have hi2_z : (i : ℤ) ≤ (m : ℤ) := by exact_mod_cast hi2
    refine ⟨(i : ℤ) - (k : ℤ) * (j : ℤ), ?_, ?_, ?_⟩
    · rw [hpt]; push_cast; ring
    · nlinarith
    · nlinarith
  · obtain ⟨j, hj, i, hi1, hi2, hpt⟩ := mem_rightCoordSet_iff_le.mp hR
    have hdiv2 : 2 * m / 2 = m := by omega
    have hceil : (2 * m + 2 * k + 1) / 2 = m + k := by omega
    rw [hdiv2] at hj
    rw [hceil] at hi1
    have hi1_z : (j : ℤ) * (2 * (k : ℤ)) + ((m : ℤ) + (k : ℤ)) + 1 ≤ (i : ℤ) := by
      exact_mod_cast hi1
    have hi2_z : (i : ℤ) ≤ 2 * (m : ℤ) := by exact_mod_cast hi2
    refine ⟨2 * (m : ℤ) + 1 - (i : ℤ) + (k : ℤ) * ((j : ℤ) + 1), ?_, ?_, ?_⟩
    · rw [hpt]; push_cast; ring
    · nlinarith
    · nlinarith

/-- Integer $x$-coordinate of a point in `CoordPoset (2 * m) (2 * k)`. -/
def coordFstInt {m k : ℕ} (u : CoordPoset (2 * m) (2 * k)) : ℤ := u.pt.1.num

/-- Specification of `coordFstInt`: casts back to `u.pt.1` and lies in $[1, m]$. -/
theorem coordFstInt_spec {m k : ℕ} (u : CoordPoset (2 * m) (2 * k)) :
    u.pt.1 = (coordFstInt u : ℚ) ∧ 1 ≤ coordFstInt u ∧ coordFstInt u ≤ m := by
  obtain ⟨a, ha, h1, h2⟩ := coordPoset_even_fst_int u
  have hnum : coordFstInt u = a := by
    simp [coordFstInt, ha]
  rw [hnum]
  exact ⟨ha, h1, h2⟩

/-- Point constructor in `CoordPoset (2 * m) (2 * k)` from integer coordinates `(a, b)`. -/
def mkEvenCoord {m k : ℕ} {a b : ℤ} (hmem : ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k)) :
    CoordPoset (2 * m) (2 * k) := ⟨((a : ℚ), b), hmem⟩

/-- Underlying coordinate pair of `mkEvenCoord`. -/
@[simp, grind =]
theorem mkEvenCoord_pt {m k : ℕ} {a b : ℤ}
    (hmem : ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k)) :
    (mkEvenCoord hmem).pt = ((a : ℚ), b) := rfl

/-- Membership in `coordPosetSet (2 * m) (2 * k)` when `1 ≤ k` in terms of integer coordinates. -/
theorem mem_coordPosetSet_two_mul_iff {m k : ℕ} (hk : 1 ≤ k) {a b : ℤ} :
    ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k) ↔
      (0 ≤ b ∧ 1 + (k : ℤ) * b ≤ a ∧ a + (k : ℤ) * b ≤ (m : ℤ)) ∨
        (b < 0 ∧ 1 + (k : ℤ) * (-b) ≤ a ∧ a + (k : ℤ) * (-b - 1) ≤ (m : ℤ)) := by
  rw [mem_coordPosetSet_iff, mem_leftCoordSet_two_mul_iff hk, mem_rightCoordSet_two_mul_iff]
  constructor
  · rintro (h | ⟨hb, _, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hb, h1, h2⟩
  · rintro (h | ⟨hb, h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hb, ?_, h1, h2⟩
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hkb : (k : ℤ) * (-b) = (k : ℤ) * (-b - 1) + (k : ℤ) := by ring
      have hkb_pos : 0 ≤ (k : ℤ) * (-b - 1) := by nlinarith
      have hbm : -b - 1 ≤ (k : ℤ) * (-b - 1) := by nlinarith
      omega

/-- Planar black coloring of an integer lattice point $(a, b)$ induced by
`I : NiceCoordIdeal (2 * m) (2 * k)`: points with $0 \le a \le m + 1$ are black iff $(a, b) \in I$
(for $b \ge 0$) or $(a, b) \notin I$ (for $b < 0$). -/
def isBlackEven {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k)) (a b : ℤ) : Prop :=
  0 ≤ a ∧ a ≤ m + 1 ∧
    if 0 ≤ b then
      ∃ hmem : ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k), ⟨((a : ℚ), b), hmem⟩ ∈ I.1
    else
      ¬ ∃ hmem : ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k), ⟨((a : ℚ), b), hmem⟩ ∈ I.1

/-- Definitional formula for `isBlackEven`. -/
theorem isBlackEven_def {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k)) (a b : ℤ) :
    isBlackEven I a b ↔
      0 ≤ a ∧ a ≤ m + 1 ∧
        if 0 ≤ b then ∃ hmem, ⟨((a : ℚ), b), hmem⟩ ∈ I.1
        else ¬ ∃ hmem, ⟨((a : ℚ), b), hmem⟩ ∈ I.1 := Iff.rfl

/-- Characterization of `isBlackEven` for $b \ge 0$. -/
theorem isBlackEven_iff_nonneg {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k))
    {a b : ℤ} (hb : 0 ≤ b) :
    isBlackEven I a b ↔
      0 ≤ a ∧ a ≤ m + 1 ∧ ∃ hmem, ⟨((a : ℚ), b), hmem⟩ ∈ I.1 := by
  simp only [isBlackEven, hb, ↓reduceIte]

/-- Characterization of `isBlackEven` for $b < 0$. -/
theorem isBlackEven_iff_neg {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k))
    {a b : ℤ} (hb : b < 0) :
    isBlackEven I a b ↔
      0 ≤ a ∧ a ≤ m + 1 ∧ ¬ ∃ hmem, ⟨((a : ℚ), b), hmem⟩ ∈ I.1 := by
  simp only [isBlackEven, show ¬ 0 ≤ b by omega, ↓reduceIte]

/-- Decidable `Bool`-valued black predicate with respect to an explicit finite set `S` representing
the underlying elements of an ideal in `coordPosetSet (2 * m) (2 * k)`. -/
def isBlackEvenBool (m : ℕ) (S : Finset (ℚ × ℤ)) (a b : ℤ) : Bool :=
  decide (0 ≤ a ∧ a ≤ m + 1) &&
    if 0 ≤ b then decide (((a : ℚ), b) ∈ S) else !decide (((a : ℚ), b) ∈ S)

/-- Equivalence between `isBlackEvenBool` and `isBlackEven`. -/
theorem isBlackEvenBool_eq_true_iff {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k))
    (S : Finset (ℚ × ℤ)) (hS : ∀ p : ℚ × ℤ, p ∈ S ↔ ∃ hmem, ⟨p, hmem⟩ ∈ I.1) (a b : ℤ) :
    isBlackEvenBool m S a b = true ↔ isBlackEven I a b := by
  simp only [isBlackEvenBool, Bool.and_eq_true, decide_eq_true_eq, isBlackEven]
  split_ifs with hb <;> simp [hS, and_assoc]

/-- Classical decidability of `isBlackEven I a b`. -/
noncomputable instance instDecidableIsBlackEven {m k : ℕ}
    (I : NiceCoordIdeal (2 * m) (2 * k)) (a b : ℤ) : Decidable (isBlackEven I a b) :=
  Classical.propDecidable _

/-- Along column $a = 0$, a grid point is black if and only if $b < 0$. -/
theorem isBlackEven_zero_iff {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k)) (b : ℤ) :
    isBlackEven I 0 b ↔ b < 0 := by
  rw [isBlackEven_def]
  have hnot : ¬ (((0 : ℤ) : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k) := by
    intro hmem
    let u : CoordPoset (2 * m) (2 * k) := ⟨((0 : ℚ), b), hmem⟩
    obtain ⟨a', ha', h1, _⟩ := coordPoset_even_fst_int u
    have hq : (0 : ℚ) = (a' : ℚ) := ha'
    have : (0 : ℤ) = a' := Int.cast_injective hq
    omega
  change (0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ ↑m + 1 ∧
      if 0 ≤ b then ∃ hmem, ⟨(((0 : ℤ) : ℚ), b), hmem⟩ ∈ I.1
      else ¬ ∃ hmem, ⟨(((0 : ℤ) : ℚ), b), hmem⟩ ∈ I.1) ↔ b < 0
  split_ifs with hb
  · refine ⟨fun h ↦ by obtain ⟨_, _, hmem, _⟩ := h; exact False.elim (hnot hmem),
      fun h ↦ by omega⟩
  · refine ⟨fun _ ↦ by omega, fun _ ↦ ⟨le_rfl, by omega, fun ⟨hmem, _⟩ ↦ hnot hmem⟩⟩

/-- Along column $a = m + 1$, a grid point is black if and only if $b < 0$. -/
theorem isBlackEven_m_add_one_iff {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k))
    (b : ℤ) :
    isBlackEven I ((m : ℤ) + 1) b ↔ b < 0 := by
  rw [isBlackEven_def]
  have hnot : ¬ (((((m : ℤ) + 1 : ℤ) : ℚ)), b) ∈ coordPosetSet (2 * m) (2 * k) := by
    intro hmem
    obtain ⟨a', ha', _, h2⟩ := coordPoset_even_fst_int
      (⟨(((((m : ℤ) + 1 : ℤ) : ℚ)), b), hmem⟩ : CoordPoset (2 * m) (2 * k))
    have hq : (((m : ℤ) + 1 : ℤ) : ℚ) = (a' : ℚ) := ha'
    have : (m : ℤ) + 1 = a' := Int.cast_injective hq
    omega
  split_ifs with hb
  · refine ⟨fun h ↦ by obtain ⟨_, _, hmem, _⟩ := h; exact False.elim (hnot hmem),
      fun h ↦ by omega⟩
  · refine ⟨fun _ ↦ by omega, fun _ ↦ ⟨by omega, le_rfl, fun ⟨hmem, _⟩ ↦ hnot hmem⟩⟩

/-! ### Vertical and Diagonal Monotonicity of `isBlackEven` -/

/-- Integer-coordinate criterion for a single generator step in `CoordPoset (2 * m) (2 * k)`. -/
theorem coordStep_even_of_abs_le {m k : ℕ} {a a' b b' : ℤ}
    (hmem : ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k))
    (hmem' : ((a' : ℚ), b') ∈ coordPosetSet (2 * m) (2 * k))
    (habs : |a' - a| ≤ k)
    (hb : (0 ≤ b ∧ b' = b + 1) ∨ (b < 0 ∧ b' = b - 1)) :
    CoordStep (2 * m) (2 * k) ⟨((a : ℚ), b), hmem⟩ ⟨((a' : ℚ), b'), hmem'⟩ := by
  rw [coordStep_iff_snd]
  refine ⟨?_, hb⟩
  have hq : |((a' : ℚ) - (a : ℚ))| ≤ ((2 * k : ℕ) : ℚ) / 2 := by
    push_cast
    have : |(a' : ℚ) - (a : ℚ)| = ((|a' - a| : ℤ) : ℚ) := by
      rw [← Int.cast_sub, ← Int.cast_abs]
    rw [this]
    have hk : ((|a' - a| : ℤ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast habs
    linarith
  exact hq

/-- If `(a', b + 1)` is black and `|a' - a| ≤ k` with `0 ≤ a ≤ m + 1`, then `(a, b)` is black
(valid for all `m, k : ℕ`, `1 ≤ k`). -/
theorem isBlackEven_step_down {m k : ℕ} (hk : 1 ≤ k) (I : NiceCoordIdeal (2 * m) (2 * k))
    {a a' b : ℤ} (ha0 : 0 ≤ a) (ham : a ≤ m + 1) (habs : |a' - a| ≤ k)
    (hblk : isBlackEven I a' (b + 1)) :
    isBlackEven I a b := by
  obtain ⟨ha'0, ha'm, hI'⟩ := hblk
  rcases lt_trichotomy b (-1) with hb_lt | rfl | hb_gt
  · have hb1_neg : b + 1 < 0 := by omega
    simp only [show ¬ 0 ≤ b + 1 by omega, ↓reduceIte] at hI'
    rw [isBlackEven_iff_neg I (by omega)]
    refine ⟨ha0, ham, ?_⟩
    rintro ⟨hmem, huI⟩
    have hmem' : ((a' : ℚ), b + 1) ∈ coordPosetSet (2 * m) (2 * k) := by
      have hR := mem_rightCoordSet_two_mul_iff.mp
        ((mem_rightCoordSet_iff_snd_neg hmem).mpr (by omega))
      refine mem_coordPosetSet_iff.mpr (Or.inr (mem_rightCoordSet_two_mul_iff.mpr ?_))
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hsub1 : -(b + 1) = -b - 1 := by ring
      have ha'_low : 1 + (k : ℤ) * (-(b + 1)) ≤ a' := by
        rw [hsub1]; linarith [abs_le.mp habs]
      have ha'_high : a' + (k : ℤ) * (-(b + 1) - 1) ≤ (m : ℤ) := by
        have : (k : ℤ) * (-(b + 1) - 1) + (k : ℤ) = (k : ℤ) * (-b - 1) := by ring
        linarith [abs_le.mp habs]
      refine ⟨hb1_neg, by omega, ha'_low, ha'_high⟩
    have hstep : CoordStep (2 * m) (2 * k) ⟨((a' : ℚ), b + 1), hmem'⟩ ⟨((a : ℚ), b), hmem⟩ :=
      coordStep_even_of_abs_le hmem' hmem (by rw [abs_sub_comm]; exact habs)
        (Or.inr ⟨hb1_neg, by omega⟩)
    exact hI' ⟨hmem', I.1.lower (.single hstep) huI⟩
  · simp only [show (0 : ℤ) ≤ -1 + 1 by omega, ↓reduceIte] at hI'
    obtain ⟨hmem', huI'⟩ := hI'
    rw [isBlackEven_iff_neg I (by omega)]
    refine ⟨ha0, ham, ?_⟩
    rintro ⟨hmem, hvI⟩
    have hnice := isNiceCoordIdeal_iff.mp I.2 ⟨((a' : ℚ), 0), hmem'⟩ huI'
      ⟨((a : ℚ), -1), hmem⟩ hvI rfl rfl
    apply hnice
    push_cast
    have : |(a' : ℚ) - (a : ℚ)| = ((|a' - a| : ℤ) : ℚ) := by
      rw [← Int.cast_sub, ← Int.cast_abs]
    rw [this]
    have : ((|a' - a| : ℤ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast habs
    linarith
  · have hb0 : 0 ≤ b := by omega
    simp only [show 0 ≤ b + 1 by omega, ↓reduceIte] at hI'
    obtain ⟨hmem', hvI'⟩ := hI'
    have hL' := (mem_leftCoordSet_two_mul_iff hk).mp
      ((mem_leftCoordSet_iff_snd_nonneg hmem').mpr (by omega))
    have hmem : ((a : ℚ), b) ∈ coordPosetSet (2 * m) (2 * k) := by
      refine mem_coordPosetSet_iff.mpr (Or.inl ((mem_leftCoordSet_two_mul_iff hk).mpr ?_))
      have : 1 + (k : ℤ) * b ≤ a := by
        have : (k : ℤ) * (b + 1) = (k : ℤ) * b + k := by ring
        linarith [abs_le.mp habs]
      have : a + (k : ℤ) * b ≤ (m : ℤ) := by
        have : (k : ℤ) * (b + 1) = (k : ℤ) * b + k := by ring
        linarith [abs_le.mp habs]
      exact ⟨hb0, ‹_›, ‹_›⟩
    have hstep : CoordStep (2 * m) (2 * k) ⟨((a : ℚ), b), hmem⟩ ⟨((a' : ℚ), b + 1), hmem'⟩ :=
      coordStep_even_of_abs_le hmem hmem' habs (Or.inl ⟨hb0, rfl⟩)
    exact (isBlackEven_iff_nonneg I hb0).mpr ⟨ha0, ham, hmem, I.1.lower (.single hstep) hvI'⟩

/-- Vertical monotonicity of `isBlackEven`: if `(a, b₂)` is black and `b₁ ≤ b₂`, then `(a, b₁)`
is black. -/
theorem isBlackEven_of_le {m k : ℕ} (hk : 1 ≤ k) (I : NiceCoordIdeal (2 * m) (2 * k))
    {a b₁ b₂ : ℤ} (hble : b₁ ≤ b₂) (hblk : isBlackEven I a b₂) : isBlackEven I a b₁ := by
  have hstep : ∀ n : ℕ, ∀ b : ℤ, isBlackEven I a (b + n) → isBlackEven I a b := by
    intro n
    induction n with
    | zero => intro b h; simpa using h
    | succ n ih =>
      intro b h
      rw [show b + (↑(n + 1) : ℤ) = b + 1 + ↑n by push_cast; ring] at h
      exact isBlackEven_step_down hk I h.1 h.2.1 (by simp) (ih (b + 1) h)
  have heq : b₂ = b₁ + (b₂ - b₁).toNat := by omega
  rw [heq] at hblk
  exact hstep (b₂ - b₁).toNat b₁ hblk

/-- Points `(x, -1)` with `0 ≤ x ≤ m + 1` and `x ≤ k` lie outside `P'(2m, 2k)` and are black. -/
theorem isBlackEven_of_coord_nonneg_le_zero {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) {x : ℤ} (hx0 : 0 ≤ x) (hxm : x ≤ m + 1)
    (hxk : x ≤ k) : isBlackEven I x (-1) := by
  rw [isBlackEven_iff_neg I (by omega)]
  refine ⟨hx0, hxm, ?_⟩
  rintro ⟨hmem, _⟩
  rcases (mem_coordPosetSet_two_mul_iff hk).mp hmem with ⟨hb, _⟩ | ⟨_, h1, _⟩ <;> omega

/-! ### Greedy Walk $\varphi$ (`phiSteps`, `phiVertices`) -/

/-- Generic fuel-bounded greedy walk on a decidable black predicate `black : ℤ → ℤ → Bool`,
taking half-step `k` and producing `List (BallotStep (2 * k))`. -/
def phiStepsAuxGen (k : ℕ) (black : ℤ → ℤ → Bool) (a b : ℤ) : ℕ → List (BallotStep (2 * k))
  | 0 => []
  | fuel + 1 =>
    match ((List.range' 1 (2 * k - 1)).find? fun (ℓ : ℕ) ↦ black (a + (ℓ : ℤ)) b) with
    | some ℓ =>
      if black (a + (k : ℤ)) (b + 1) then
        .up :: phiStepsAuxGen k black (a + (k : ℤ)) (b + 1) fuel
      else
        if h : 1 ≤ ℓ ∧ ℓ < 2 * k then
          .horiz ℓ h.1 h.2 :: phiStepsAuxGen k black (a + (ℓ : ℤ)) b fuel
        else []
    | none =>
      if black (a + (k : ℤ)) (b - 1) then
        .down :: phiStepsAuxGen k black (a + (k : ℤ)) (b - 1) fuel
      else []

/-- Specification of `List.find?` on `List.range' 1 n` when returning `some ℓ`. -/
theorem find?_range'_one_eq_some_iff (n : ℕ) (p : ℕ → Bool) (ℓ : ℕ) :
    (List.range' 1 n).find? p = some ℓ ↔
      1 ≤ ℓ ∧ ℓ ≤ n ∧ p ℓ = true ∧ ∀ j, 1 ≤ j → j < ℓ → p j = false := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hpℓ, as, bs, hsplit, hnone⟩
    have hmem : ℓ ∈ List.range' 1 n := by rw [hsplit]; simp
    rw [List.mem_range'] at hmem
    obtain ⟨i_mem, hi_mem, hi_eq⟩ := hmem
    refine ⟨by omega, by omega, hpℓ, fun j hj1 hjℓ ↦ ?_⟩
    have hidx_len : as.length < (List.range' 1 n).length := by rw [hsplit]; simp
    have hget : (List.range' 1 n)[as.length] = ℓ := by simp [hsplit]
    rw [List.getElem_range'] at hget
    have hj_mem : j ∈ as := by
      have hj_lt : j - 1 < as.length := by omega
      have hlen_lt : j - 1 < (List.range' 1 n).length := by simp; omega
      have hlen_app : j - 1 < (as ++ ℓ :: bs).length := by rw [← hsplit]; exact hlen_lt
      have h1 : as[j - 1] = (as ++ ℓ :: bs)[j - 1]'hlen_app :=
        (List.getElem_append_left hj_lt).symm
      have h2 : (as ++ ℓ :: bs)[j - 1]'hlen_app = (List.range' 1 n)[j - 1]'hlen_lt := by
        simp [hsplit]
      rw [List.getElem_range'] at h2
      have hj_get : as[j - 1] = j := by rw [h1, h2]; omega
      rw [← hj_get]; exact List.getElem_mem hj_lt
    have := hnone j hj_mem
    cases h : p j <;> simp_all
  · rintro ⟨hℓ1, hℓn, hpℓ, hmin⟩
    refine ⟨hpℓ, List.range' 1 (ℓ - 1), List.range' (ℓ + 1) (n - ℓ), ?_, ?_⟩
    · have h1 : ℓ - 1 + (n - ℓ + 1) = n := by omega
      have happ1 := List.range'_append (s := 1) (m := ℓ - 1) (n := n - ℓ + 1) (step := 1)
      have happ2 := List.range'_append (s := ℓ) (m := 1) (n := n - ℓ) (step := 1)
      rw [show 1 + 1 * (ℓ - 1) = ℓ by omega, h1] at happ1
      rw [show ℓ + 1 * 1 = ℓ + 1 by omega, show 1 + (n - ℓ) = n - ℓ + 1 by omega,
        List.range'_one] at happ2
      rw [← happ1, ← happ2]; rfl
    · intro x hx
      rw [List.mem_range'] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hp := hmin (1 + 1 * i) (by omega) (by omega)
      simp only [Bool.not_eq_true']
      exact hp

/-- Specification of `List.find?` on `List.range' 1 n` when returning `none`. -/
theorem find?_range'_one_eq_none_iff (n : ℕ) (p : ℕ → Bool) :
    (List.range' 1 n).find? p = none ↔ ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → p ℓ = false := by
  rw [List.find?_eq_none]
  simp only [List.mem_range', Bool.not_eq_true]
  exact ⟨fun h ℓ h1 hn ↦ h ℓ ⟨ℓ - 1, by omega, by omega⟩,
    fun h ℓ ⟨i, hi, hℓ⟩ ↦ h ℓ (by omega) (by omega)⟩

/-- Recursive step function for the greedy walk $\varphi(I)$ with explicit `fuel`. -/
noncomputable def phiStepsAux (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k)) (a b : ℤ)
    (fuel : ℕ) : List (BallotStep (2 * k)) :=
  phiStepsAuxGen k (fun x y ↦ decide (isBlackEven I x y)) a b fuel

/-- Greedy walk step list $\varphi(I)$ starting at $(0, 0)$ with fuel `m + 1`. -/
noncomputable def phiSteps (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k)) :
    List (BallotStep (2 * k)) :=
  phiStepsAux m k I 0 0 (m + 1)

/-- Lattice vertices traced by $\varphi(I)$ starting at $(0, 0)$. -/
noncomputable def phiVertices (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k)) : List (ℚ × ℤ) :=
  pathVertices (phiSteps m k I)

/-- Computable greedy walk on a `Finset (ℚ × ℤ)` ideal representation. -/
def phiStepsBool (m k : ℕ) (S : Finset (ℚ × ℤ)) : List (BallotStep (2 * k)) :=
  phiStepsAuxGen k (isBlackEvenBool m S) 0 0 (m + 1)

/-- Agreement between `phiSteps` and its computable `Finset`-backed counterpart `phiStepsBool`. -/
theorem phiSteps_eq_phiStepsBool {m k : ℕ} (I : NiceCoordIdeal (2 * m) (2 * k))
    (S : Finset (ℚ × ℤ)) (hS : ∀ p : ℚ × ℤ, p ∈ S ↔ ∃ hmem, ⟨p, hmem⟩ ∈ I.1) :
    phiSteps m k I = phiStepsBool m k S := by
  have hfun : (fun x y ↦ decide (isBlackEven I x y)) = isBlackEvenBool m S := by
    ext x y
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (isBlackEvenBool_eq_true_iff I S hS x y).symm
  rw [phiSteps, phiStepsAux, phiStepsBool, hfun]

/-- Underlying step list of a path in `QEvenSet m k`. -/
def qEvenSteps {m k : ℕ} : QEvenSet m k → List (BallotStep (2 * k))
  | Sum.inl ⟨_, p⟩ => p.1.steps
  | Sum.inr p => p.1.steps

/-- Left-summand evaluation of `qEvenSteps`. -/
@[simp, grind =]
theorem qEvenSteps_inl {m k : ℕ} (i : Fin (k - 1))
    (p : FreeBallotPath' (2 * (m - i.1)) (2 * k) 0) :
    qEvenSteps (Sum.inl ⟨i, p⟩ : QEvenSet m k) = p.1.steps := rfl

/-- Right-summand evaluation of `qEvenSteps`. -/
@[simp, grind =]
theorem qEvenSteps_inr {m k : ℕ} (p : FreeBallotPath' (2 * (m + 1)) (2 * k) (-1)) :
    qEvenSteps (Sum.inr p : QEvenSet m k) = p.1.steps := rfl

/-- Fuel irrelevance for `phiStepsAuxGen` once `fuel` exceeds the remaining horizontal span. -/
theorem phiStepsAuxGen_fuel_irrel (m k : ℕ) (black : ℤ → ℤ → Bool)
    (hbound : ∀ x y, black x y = true → 0 ≤ x ∧ x ≤ m + 1)
    (hk : 1 ≤ k) :
    ∀ (fuel₁ fuel₂ : ℕ) (a b : ℤ),
      (m + 1 - a).toNat ≤ fuel₁ → (m + 1 - a).toNat ≤ fuel₂ →
      phiStepsAuxGen k black a b fuel₁ = phiStepsAuxGen k black a b fuel₂
  | 0, 0, _, _, _, _ => rfl
  | 0, fuel₂ + 1, a, b, _, _ => by
    have ha : (m : ℤ) + 1 ≤ a := by omega
    have hnone :
        (List.range' 1 (2 * k - 1)).find? (fun (ℓ : ℕ) ↦ black (a + (ℓ : ℤ)) b) = none := by
      rw [find?_range'_one_eq_none_iff]
      intro ℓ _ _
      cases hblk : black (a + (ℓ : ℤ)) b with
      | false => rfl
      | true => have := (hbound _ _ hblk).2; omega
    have hdown : black (a + (k : ℤ)) (b - 1) = false := by
      cases hblk : black (a + (k : ℤ)) (b - 1) with
      | false => rfl
      | true => have := (hbound _ _ hblk).2; omega
    simp [phiStepsAuxGen, hnone, hdown]
  | fuel₁ + 1, 0, a, b, _, _ => by
    have ha : (m : ℤ) + 1 ≤ a := by omega
    have hnone :
        (List.range' 1 (2 * k - 1)).find? (fun (ℓ : ℕ) ↦ black (a + (ℓ : ℤ)) b) = none := by
      rw [find?_range'_one_eq_none_iff]
      intro ℓ _ _
      cases hblk : black (a + (ℓ : ℤ)) b with
      | false => rfl
      | true => have := (hbound _ _ hblk).2; omega
    have hdown : black (a + (k : ℤ)) (b - 1) = false := by
      cases hblk : black (a + (k : ℤ)) (b - 1) with
      | false => rfl
      | true => have := (hbound _ _ hblk).2; omega
    simp [phiStepsAuxGen, hnone, hdown]
  | fuel₁ + 1, fuel₂ + 1, a, b, _, _ => by
    dsimp only [phiStepsAuxGen]
    cases hfind : (List.range' 1 (2 * k - 1)).find? (fun (ℓ : ℕ) ↦ black (a + (ℓ : ℤ)) b) with
    | none =>
      simp only
      split_ifs with hdown
      · have hle1 : (m + 1 - (a + (k : ℤ))).toNat ≤ fuel₁ := by omega
        have hle2 : (m + 1 - (a + (k : ℤ))).toNat ≤ fuel₂ := by omega
        rw [phiStepsAuxGen_fuel_irrel m k black hbound hk fuel₁ fuel₂ (a + k) (b - 1) hle1 hle2]
      · rfl
    | some ℓ =>
      have hmem := (find?_range'_one_eq_some_iff _ _ _).mp hfind
      have hℓ_bound : 1 ≤ ℓ ∧ ℓ < 2 * k := ⟨hmem.1, by omega⟩
      dsimp only
      split_ifs with hup
      · have hle1 : (m + 1 - (a + (k : ℤ))).toNat ≤ fuel₁ := by omega
        have hle2 : (m + 1 - (a + (k : ℤ))).toNat ≤ fuel₂ := by omega
        rw [phiStepsAuxGen_fuel_irrel m k black hbound hk fuel₁ fuel₂ (a + k) (b + 1) hle1 hle2]
      · have hle1 : (m + 1 - (a + (ℓ : ℤ))).toNat ≤ fuel₁ := by omega
        have hle2 : (m + 1 - (a + (ℓ : ℤ))).toNat ≤ fuel₂ := by omega
        rw [phiStepsAuxGen_fuel_irrel m k black hbound hk fuel₁ fuel₂ (a + ℓ) b hle1 hle2]

/-- Unfolding fuel normalization for `phiStepsAux` once `fuel ≥ (m + 1 - a).toNat`. -/
theorem phiStepsAux_eq_unfolded {m k : ℕ} (hk : 1 ≤ k)
    (I : NiceCoordIdeal (2 * m) (2 * k)) (a b : ℤ)
    {fuel : ℕ} (hfuel : (m + 1 - a).toNat ≤ fuel) :
    phiStepsAux m k I a b fuel =
      phiStepsAuxGen k (fun x y ↦ decide (isBlackEven I x y)) a b
        ((m + 1 - a).toNat + 1) := by
  have hbound : ∀ x y, decide (isBlackEven I x y) = true → 0 ≤ x ∧ x ≤ m + 1 := by
    intro x y h
    rw [decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  exact phiStepsAuxGen_fuel_irrel m k _ hbound hk fuel ((m + 1 - a).toNat + 1) a b hfuel (by omega)

end Papers.arxiv_1905_00570

end
