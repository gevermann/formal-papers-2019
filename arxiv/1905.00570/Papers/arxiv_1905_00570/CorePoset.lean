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

public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.SelfConjugate
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Cover
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Posets $P(s, k)$ and $P'(s, k)$ for Self-Conjugate Multi-Core Partitions

This module formalizes the odd-hook core poset $P(s, k)$, its coordinate realization $P'(s, k)$ in
$\mathbb{Q} \times \mathbb{Z}$, the bijections between self-conjugate
$(s, s + 1, \ldots, s + k)$-core partitions and nice order ideals of $P(s, k)$ and $P'(s, k)$, and
the even-shift invariance $P'(2m, 2k) = P'(2m + 1, 2k)$ in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_1905_00570.leftCoreSet`, `Papers.arxiv_1905_00570.rightCoreSet`,
  `Papers.arxiv_1905_00570.corePosetSet`, `Papers.arxiv_1905_00570.CorePoset`,
  `Papers.arxiv_1905_00570.covBy_iff_corePoset`: odd-hook sets $L(s, k), R(s, k), P(s, k)$,
  downward $2t$-step characterizations (`mem_leftCoreSet_iff_forall_sub_mem`,
  `mem_rightCoreSet_iff_forall_sub_mem`, `mem_corePosetSet_iff_forall_sub_mem`), and covering
  relation.
- `Papers.arxiv_1905_00570.IsNiceCoreIdeal`, `Papers.arxiv_1905_00570.NiceCoreIdeal`,
  `Papers.arxiv_1905_00570.SelfConjugateCoreDiagram`,
  `Papers.arxiv_1905_00570.SelfConjugateCorePartition`,
  `Papers.arxiv_1905_00570.selfConjugateCoreDiagramEquivNiceCoreIdeal`,
  `Papers.arxiv_1905_00570.selfConjugateCorePartitionEquivNiceCoreIdeal`: nice order ideals of
  $P(s, k)$ and main-diagonal hook bijections.
- `Papers.arxiv_1905_00570.leftCoordSet`, `Papers.arxiv_1905_00570.rightCoordSet`,
  `Papers.arxiv_1905_00570.coordPosetSet`, `Papers.arxiv_1905_00570.CoordPoset`,
  `Papers.arxiv_1905_00570.IsNiceCoordIdeal`, `Papers.arxiv_1905_00570.NiceCoordIdeal`,
  `Papers.arxiv_1905_00570.chiOrderIso`,
  `Papers.arxiv_1905_00570.niceCoreIdealEquivNiceCoordIdeal`: coordinate poset $P'(s, k)$,
  poset isomorphism $\chi$, and nice-ideal bijection.
- `Papers.arxiv_1905_00570.coordPosetSet_two_mul_eq_two_mul_add_one`,
  `Papers.arxiv_1905_00570.niceCoordIdealEvenEquivOdd`,
  `Papers.arxiv_1905_00570.selfConjugateCoreDiagramEvenEquivOdd`,
  `Papers.arxiv_1905_00570.selfConjugateCorePartitionEvenEquivOdd`,
  `Papers.arxiv_1905_00570.mainth2_as_stated_counterexample`: even-width shift bijection and
  $(m, k) = (1, 1)$ counterexample to the undoubled statement.

## Source correspondence

Source file: `main.tex` (Section 1, Figure 1; Section 2, lines
203–700): Figure  (`exists_partition_five_three_three_one_one`); Theorem
 (`YoungDiagram.IsSelfConjugate.isCore_iff_mainDiagHooks`); Definition 2.1 & Lemma
2.2  (`leftCoreSet`, `rightCoreSet`, `mem_*_iff_forall_sub_mem`); Definition 2.2 &
Theorem 2.3  (`CorePoset`, `covBy_iff_corePoset`, `NiceCoreIdeal`,
`isMultiCore_Icc_iff_isNiceCoreIdeal`, `selfConjugateCoreDiagramEquivNiceCoreIdeal`); Definitions
2.3–2.4 & Theorem 2.4  (`CoordPoset`, `chiOrderIso`, `NiceCoordIdeal`,
`niceCoreIdealEquivNiceCoordIdeal`); Section 2.1, Theorem 2.5
(`coordPosetSet_two_mul_eq_two_mul_add_one`, `selfConjugateCorePartitionEvenEquivOdd`,
`mainth2_as_stated_counterexample`).

## Formalization Notes

In `arXiv:1905.00570v1`, Section 2.1 ("On self-conjugate $(s, s+1, \ldots, s+2k)$-core partitions"),
$P'(2m, 2k) = P'(2m + 1, 2k)$ gives equinumerosity for even step width $2k$ (as used in Theorem
). Theorem 2.5 writes $k$ instead of $2k$: at $m = 1, k = 1$,
there are $2$ self-conjugate $(2, 3)$-cores versus $3$ self-conjugate $(3, 4)$-cores; see
`mainth2_as_stated_counterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1905_00570

/-! ### Odd-Hook Sets $L(s, k)$, $R(s, k)$, and $P(s, k)$ -/

/-- The left odd-hook set $L(s, k)$. -/
def leftCoreSet (s k : ℕ) : Finset ℕ :=
  (Finset.range (s / 2 + 1)).biUnion fun j ↦
    (Finset.Icc (j * k + 1) (s / 2)).image fun i ↦ 2 * i - 1 + 2 * s * j

/-- Definitional formula for `leftCoreSet`. -/
theorem leftCoreSet_def (s k : ℕ) :
    leftCoreSet s k = (Finset.range (s / 2 + 1)).biUnion fun j ↦
      (Finset.Icc (j * k + 1) (s / 2)).image fun i ↦ 2 * i - 1 + 2 * s * j := rfl

/-- The right odd-hook set $R(s, k)$. -/
def rightCoreSet (s k : ℕ) : Finset ℕ :=
  (Finset.range (s / 2 + 1)).biUnion fun j ↦
    (Finset.Icc (j * k + (s + k + 1) / 2 + 1) s).image fun i ↦ 2 * i - 1 + 2 * s * j

/-- Definitional formula for `rightCoreSet`. -/
theorem rightCoreSet_def (s k : ℕ) :
    rightCoreSet s k = (Finset.range (s / 2 + 1)).biUnion fun j ↦
      (Finset.Icc (j * k + (s + k + 1) / 2 + 1) s).image fun i ↦ 2 * i - 1 + 2 * s * j := rfl

/-- The underlying finite set $P(s, k) = L(s, k) \cup R(s, k)$ of the core poset. -/
def corePosetSet (s k : ℕ) : Finset ℕ := leftCoreSet s k ∪ rightCoreSet s k

/-- Definitional formula for `corePosetSet`. -/
theorem corePosetSet_def (s k : ℕ) : corePosetSet s k = leftCoreSet s k ∪ rightCoreSet s k := rfl

/-- Membership characterization for `corePosetSet`. -/
@[simp, grind =]
theorem mem_corePosetSet_iff {s k x : ℕ} :
    x ∈ corePosetSet s k ↔ x ∈ leftCoreSet s k ∨ x ∈ rightCoreSet s k := Finset.mem_union

/-- Bounded-$j$ membership characterization for `leftCoreSet`. -/
theorem mem_leftCoreSet_iff_le {s k x : ℕ} :
    x ∈ leftCoreSet s k ↔
      ∃ j ≤ s / 2, ∃ i : ℕ, j * k + 1 ≤ i ∧ i ≤ s / 2 ∧ x = 2 * i - 1 + 2 * s * j := by
  simp [leftCoreSet_def, eq_comm, and_assoc]

/-- Bounded-$j$ membership characterization for `rightCoreSet`. -/
theorem mem_rightCoreSet_iff_le {s k x : ℕ} :
    x ∈ rightCoreSet s k ↔
      ∃ j ≤ s / 2, ∃ i : ℕ,
        j * k + (s + k + 1) / 2 + 1 ≤ i ∧ i ≤ s ∧ x = 2 * i - 1 + 2 * s * j := by
  simp [rightCoreSet_def, eq_comm, and_assoc]

/-- Unbounded-$j$ membership characterization for `leftCoreSet` when $1 \le k$. -/
theorem mem_leftCoreSet_iff {s k x : ℕ} (hk : 1 ≤ k) :
    x ∈ leftCoreSet s k ↔
      ∃ j i : ℕ, j * k + 1 ≤ i ∧ i ≤ s / 2 ∧ x = 2 * i - 1 + 2 * s * j :=
  mem_leftCoreSet_iff_le.trans ⟨fun ⟨j, _, i, h⟩ ↦ ⟨j, i, h⟩, fun ⟨j, i, h1, h2, hx⟩ ↦
    ⟨j, by have := Nat.le_mul_of_pos_right j hk; omega, i, h1, h2, hx⟩⟩

/-- Unbounded-$j$ membership characterization for `rightCoreSet` when $1 \le k$. -/
theorem mem_rightCoreSet_iff {s k x : ℕ} (hk : 1 ≤ k) :
    x ∈ rightCoreSet s k ↔
      ∃ j i : ℕ, j * k + (s + k + 1) / 2 + 1 ≤ i ∧ i ≤ s ∧ x = 2 * i - 1 + 2 * s * j :=
  mem_rightCoreSet_iff_le.trans ⟨fun ⟨j, _, i, h⟩ ↦ ⟨j, i, h⟩, fun ⟨j, i, h1, h2, hx⟩ ↦
    ⟨j, by have := Nat.le_mul_of_pos_right j hk; omega, i, h1, h2, hx⟩⟩

private theorem unique_core_repr {s i₁ j₁ i₂ j₂ : ℕ}
    (hi₁1 : 1 ≤ i₁) (hi₁s : i₁ ≤ s) (hi₂1 : 1 ≤ i₂) (hi₂s : i₂ ≤ s)
    (heq : 2 * i₁ - 1 + 2 * s * j₁ = 2 * i₂ - 1 + 2 * s * j₂) : j₁ = j₂ ∧ i₁ = i₂ := by
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hmul : 2 * s * (j₁ + 1) ≤ 2 * s * j₂ := Nat.mul_le_mul_left (2 * s) hlt
      rw [Nat.mul_add, mul_one] at hmul; omega
    · rfl
    · have hmul : 2 * s * (j₂ + 1) ≤ 2 * s * j₁ := Nat.mul_le_mul_left (2 * s) hgt
      rw [Nat.mul_add, mul_one] at hmul; omega
  subst hj; exact ⟨rfl, by omega⟩

/-- The sets $L(s, k)$ and $R(s, k)$ are disjoint for all $s, k \in \mathbb{N}$. -/
theorem disjoint_leftCoreSet_rightCoreSet (s k : ℕ) :
    Disjoint (leftCoreSet s k) (rightCoreSet s k) := by
  rw [Finset.disjoint_left]; intro x hxL hxR
  obtain ⟨j₁, _, i₁, hi₁1, hi₁2, hxL'⟩ := mem_leftCoreSet_iff_le.mp hxL
  obtain ⟨j₂, _, i₂, hi₂1, hi₂2, hxR'⟩ := mem_rightCoreSet_iff_le.mp hxR
  obtain ⟨_, rfl⟩ := unique_core_repr (by omega) (by omega) (by omega) hi₂2 (hxL'.symm.trans hxR')
  omega

/-- Every element of `leftCoreSet s k` is odd. -/
theorem odd_of_mem_leftCoreSet {s k x : ℕ} (hx : x ∈ leftCoreSet s k) : Odd x := by
  obtain ⟨j, _, i, hi1, _, rfl⟩ := mem_leftCoreSet_iff_le.mp hx
  exact ⟨i - 1 + s * j, by rw [mul_assoc]; omega⟩

/-- Every element of `rightCoreSet s k` is odd. -/
theorem odd_of_mem_rightCoreSet {s k x : ℕ} (hx : x ∈ rightCoreSet s k) : Odd x := by
  obtain ⟨j, _, i, hi1, _, rfl⟩ := mem_rightCoreSet_iff_le.mp hx
  exact ⟨i - 1 + s * j, by rw [mul_assoc]; omega⟩

/-- Every element of `corePosetSet s k` is odd. -/
theorem odd_of_mem_corePosetSet {s k x : ℕ} (hx : x ∈ corePosetSet s k) : Odd x :=
  (mem_corePosetSet_iff.mp hx).elim odd_of_mem_leftCoreSet odd_of_mem_rightCoreSet

/-- Every element of `corePosetSet s k` is strictly positive. -/
theorem pos_of_mem_corePosetSet {s k x : ℕ} (hx : x ∈ corePosetSet s k) : 0 < x := by
  obtain ⟨_, rfl⟩ := odd_of_mem_corePosetSet hx; omega

/-- Every element of `leftCoreSet s k` is strictly positive. -/
theorem pos_of_mem_leftCoreSet {s k x : ℕ} (hx : x ∈ leftCoreSet s k) : 0 < x :=
  pos_of_mem_corePosetSet (mem_corePosetSet_iff.mpr (Or.inl hx))

/-- Every element of `rightCoreSet s k` is strictly positive. -/
theorem pos_of_mem_rightCoreSet {s k x : ℕ} (hx : x ∈ rightCoreSet s k) : 0 < x :=
  pos_of_mem_corePosetSet (mem_corePosetSet_iff.mpr (Or.inr hx))

/-! ### Downward $2t$-Step Characterization of $L(s, k)$, $R(s, k)$, and $P(s, k)$ -/

private theorem odd_gt_two_mul_repr {s x : ℕ} (hs : 1 ≤ s) (hodd : Odd x) (hgt : 2 * s < x) :
    ∃ j i : ℕ, 1 ≤ j ∧ 1 ≤ i ∧ i ≤ s ∧ x = 2 * i - 1 + 2 * s * j := by
  let j := x / (2 * s); let r := x % (2 * s)
  have hdiv : r + 2 * s * j = x := by dsimp [j, r]; linarith [Nat.div_add_mod x (2 * s)]
  have hr_lt : r < 2 * s := Nat.mod_lt x (by omega)
  have h2sj : 2 * (s * j) = 2 * s * j := (mul_assoc 2 s j).symm
  obtain ⟨a, ha⟩ : Odd r := by obtain ⟨m, hm⟩ := hodd; exact ⟨m - s * j, by omega⟩
  have hj1 : 1 ≤ j := by
    rcases eq_or_ne j 0 with hjz | hjpos
    · rw [hjz, mul_zero, add_zero] at hdiv; omega
    · exact Nat.pos_of_ne_zero hjpos
  exact ⟨j, a + 1, hj1, by omega, by omega, by omega⟩

private theorem sub_two_mul_step_eq {s i j t : ℕ} (hj1 : 1 ≤ j) (hts : s ≤ t) (hti : t - s < i) :
    2 * i - 1 + 2 * s * j - 2 * t = 2 * (i - (t - s)) - 1 + 2 * s * (j - 1) := by
  have : 2 * s * j = 2 * s * (j - 1) + 2 * s := by
    conv_lhs => rw [← Nat.sub_add_cancel hj1, Nat.mul_add, mul_one]
  omega

private theorem coreSide_iff_forall_sub {s k A U x : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (_hUs : U ≤ s)
    (hodd : Odd x) (hgt : 2 * s < x) (S : Finset ℕ)
    (hS : ∀ y, y ∈ S ↔ ∃ j i : ℕ, j * k + A + 1 ≤ i ∧ i ≤ U ∧ y = 2 * i - 1 + 2 * s * j) :
    x ∈ S ↔ ∀ t ∈ Set.Icc s (s + k), x - 2 * t ∈ S := by
  constructor
  · intro hx t ⟨hts, htsk⟩
    obtain ⟨j, i, hi1, hi2, rfl⟩ := (hS _).mp hx
    have hj1 : 1 ≤ j := by rcases eq_or_ne j 0 with rfl | _ <;> omega
    have := Nat.mul_le_mul_right k hj1
    refine (hS _).mpr ⟨j - 1, i - (t - s), ?_, by omega, sub_two_mul_step_eq hj1 hts (by omega)⟩
    rw [Nat.sub_mul, one_mul]; omega
  · intro hall
    obtain ⟨j, i, hj1, hi1, his, hxeq⟩ := odd_gt_two_mul_repr hs hodd hgt
    obtain ⟨j₁, i₁, hi₁1, hi₁2, heq₁⟩ := (hS _).mp (hall s ⟨le_rfl, by omega⟩)
    obtain ⟨j₂, i₂, hi₂1, hi₂2, heq₂⟩ := (hS _).mp (hall (s + k) ⟨by omega, le_rfl⟩)
    have hsub_s : x - 2 * s = 2 * i - 1 + 2 * s * (j - 1) := by
      simpa [hxeq] using sub_two_mul_step_eq hj1 le_rfl (by omega : s - s < i)
    obtain ⟨hjeq₁, hieq₁⟩ :=
      unique_core_repr hi1 his (by omega) (by omega) (hsub_s.symm.trans heq₁)
    subst hjeq₁ hieq₁
    have hxsk_pos : 0 < x - 2 * (s + k) := by omega
    have hik : k + 1 ≤ i := by
      rcases eq_or_lt_of_le hj1 with rfl | _
      · omega
      · have := Nat.mul_le_mul_right k (by omega : 1 ≤ j - 1); omega
    have hsub_sk : x - 2 * (s + k) = 2 * (i - k) - 1 + 2 * s * (j - 1) := by
      simpa [hxeq] using sub_two_mul_step_eq hj1 (Nat.le_add_right s k) (by omega)
    obtain ⟨hjeq₂, hieq₂⟩ :=
      unique_core_repr (by omega) (by omega) (by omega) (by omega) (hsub_sk.symm.trans heq₂)
    subst hjeq₂ hieq₂
    refine (hS _).mpr ⟨j, i, ?_, hi₁2, hxeq⟩
    have : (j - 1) * k + k = j * k := by
      conv_rhs => rw [← Nat.sub_add_cancel hj1, Nat.add_mul, one_mul]
    omega

/-- For $1 \le s$, $1 \le k$, and any odd integer $x > 2s$, $x \in L(s, k)$ if and only if
$x - 2t \in L(s, k)$ for every $t \in [s, s + k]$. -/
theorem mem_leftCoreSet_iff_forall_sub_mem {s k x : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hodd : Odd x) (hgt : 2 * s < x) :
    x ∈ leftCoreSet s k ↔ ∀ t ∈ Set.Icc s (s + k), x - 2 * t ∈ leftCoreSet s k :=
  coreSide_iff_forall_sub (A := 0) (U := s / 2) hs hk (Nat.div_le_self s 2) hodd hgt _
    fun _ ↦ by simp [mem_leftCoreSet_iff hk]

/-- For $1 \le s$, $1 \le k$, and any odd integer $x > 2s$, $x \in R(s, k)$ if and only if
$x - 2t \in R(s, k)$ for every $t \in [s, s + k]$. -/
theorem mem_rightCoreSet_iff_forall_sub_mem {s k x : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hodd : Odd x) (hgt : 2 * s < x) :
    x ∈ rightCoreSet s k ↔ ∀ t ∈ Set.Icc s (s + k), x - 2 * t ∈ rightCoreSet s k :=
  coreSide_iff_forall_sub (A := (s + k + 1) / 2) (U := s) hs hk le_rfl hodd hgt _
    fun _ ↦ mem_rightCoreSet_iff hk

/-- For $1 \le s$, $1 \le k$, and any odd integer $x > 2s$, $x \in P(s, k)$ if and only if
$x - 2t \in P(s, k)$ for every $t \in [s, s + k]$. -/
theorem mem_corePosetSet_iff_forall_sub_mem {s k x : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hodd : Odd x) (hgt : 2 * s < x) :
    x ∈ corePosetSet s k ↔ ∀ t ∈ Set.Icc s (s + k), x - 2 * t ∈ corePosetSet s k := by
  refine ⟨fun hx t ht ↦ (mem_corePosetSet_iff.mp hx).elim
    (fun h ↦ mem_corePosetSet_iff.mpr <|
      Or.inl ((mem_leftCoreSet_iff_forall_sub_mem hs hk hodd hgt).mp h t ht))
    (fun h ↦ mem_corePosetSet_iff.mpr <|
      Or.inr ((mem_rightCoreSet_iff_forall_sub_mem hs hk hodd hgt).mp h t ht)), fun hall ↦ ?_⟩
  obtain ⟨j, i, hj1, hi1, his, hxeq⟩ := odd_gt_two_mul_repr hs hodd hgt
  have hxs := hall s ⟨le_rfl, by omega⟩; have hxsk := hall (s + k) ⟨by omega, le_rfl⟩
  have hxsk_pos := pos_of_mem_corePosetSet hxsk
  have hsub_s : x - 2 * s = 2 * i - 1 + 2 * s * (j - 1) := by
    simpa [hxeq] using sub_two_mul_step_eq hj1 le_rfl (by omega : s - s < i)
  rcases mem_corePosetSet_iff.mp hxs with hxsL | hxsR
  · refine mem_corePosetSet_iff.mpr <|
      Or.inl ((mem_leftCoreSet_iff_forall_sub_mem hs hk hodd hgt).mpr fun t ⟨hts, htsk⟩ ↦ ?_)
    obtain ⟨j₁, i₁, hi₁1, hi₁2, heq₁⟩ := (mem_leftCoreSet_iff hk).mp hxsL
    obtain ⟨rfl, rfl⟩ := unique_core_repr hi1 his (by omega) (by omega) (hsub_s.symm.trans heq₁)
    have hik : k + 1 ≤ i := by
      rcases eq_or_lt_of_le hj1 with rfl | _
      · omega
      · have := Nat.mul_le_mul_right k (by omega : 1 ≤ j - 1); omega
    have hsub_t : x - 2 * t = 2 * (i - (t - s)) - 1 + 2 * s * (j - 1) := by
      simpa [hxeq] using sub_two_mul_step_eq hj1 hts (by omega)
    refine (mem_corePosetSet_iff.mp (hall t ⟨hts, htsk⟩)).elim id fun hR ↦ ?_
    obtain ⟨_, i₂, hi₂1, hi₂2, heq₂⟩ := (mem_rightCoreSet_iff hk).mp hR
    obtain ⟨_, _⟩ := unique_core_repr (by omega) (by omega) (by omega) hi₂2 (hsub_t.symm.trans heq₂)
    omega
  · obtain ⟨j₁, i₁, hi₁1, hi₁2, heq₁⟩ := (mem_rightCoreSet_iff hk).mp hxsR
    obtain ⟨rfl, rfl⟩ := unique_core_repr hi1 his (by omega) hi₁2 (hsub_s.symm.trans heq₁)
    have hik : k + 1 ≤ i := by
      rcases eq_or_lt_of_le hj1 with rfl | _
      · omega
      · have := Nat.mul_le_mul_right k (by omega : 1 ≤ j - 1); omega
    have hsub_sk : x - 2 * (s + k) = 2 * (i - k) - 1 + 2 * s * (j - 1) := by
      simpa [hxeq] using sub_two_mul_step_eq hj1 (Nat.le_add_right s k) (by omega)
    rcases mem_corePosetSet_iff.mp hxsk with hxskL | hxskR
    · obtain ⟨j₂, i₂, hi₂1, hi₂2, heq₂⟩ := (mem_leftCoreSet_iff hk).mp hxskL
      obtain ⟨rfl, rfl⟩ :=
        unique_core_repr (by omega) (by omega) (by omega) (by omega) (hsub_sk.symm.trans heq₂)
      let m := s / 2 + 1; let t₀ := s + (i - m)
      have hsub_m : x - 2 * t₀ = 2 * m - 1 + 2 * s * (j - 1) := by
        have := sub_two_mul_step_eq (s := s) (i := i) (j := j) (t := t₀) hj1
          (by dsimp [t₀]; omega) (by dsimp [t₀, m]; omega)
        rw [← hxeq] at this; convert this using 2; dsimp [t₀, m]; omega
      rcases mem_corePosetSet_iff.mp (hall t₀ ⟨by dsimp [t₀]; omega, by dsimp [t₀, m]; omega⟩)
        with hmL | hmR
      · obtain ⟨_, im, him1, him2, heqm⟩ := (mem_leftCoreSet_iff hk).mp hmL
        obtain ⟨_, _⟩ := unique_core_repr (by dsimp [m]; omega) (by dsimp [m]; omega)
          (by omega) (by omega) (hsub_m.symm.trans heqm); omega
      · obtain ⟨_, im, him1, him2, heqm⟩ := (mem_rightCoreSet_iff hk).mp hmR
        obtain ⟨_, _⟩ := unique_core_repr (by dsimp [m]; omega) (by dsimp [m]; omega)
          (by omega) him2 (hsub_m.symm.trans heqm); omega
    · refine mem_corePosetSet_iff.mpr <|
        Or.inr ((mem_rightCoreSet_iff_forall_sub_mem hs hk hodd hgt).mpr fun t ⟨hts, htsk⟩ ↦ ?_)
      obtain ⟨j₂, i₂, hi₂1, hi₂2, heq₂⟩ := (mem_rightCoreSet_iff hk).mp hxskR
      obtain ⟨rfl, rfl⟩ :=
        unique_core_repr (by omega) (by omega) (by omega) hi₂2 (hsub_sk.symm.trans heq₂)
      have hsub_t : x - 2 * t = 2 * (i - (t - s)) - 1 + 2 * s * (j - 1) := by
        simpa [hxeq] using sub_two_mul_step_eq hj1 hts (by omega)
      refine (mem_corePosetSet_iff.mp (hall t ⟨hts, htsk⟩)).elim (fun hL ↦ ?_) id
      obtain ⟨_, i₃, hi₃1, hi₃2, heq₃⟩ := (mem_leftCoreSet_iff hk).mp hL
      obtain ⟨_, _⟩ :=
        unique_core_repr (by omega) (by omega) (by omega) (by omega) (hsub_t.symm.trans heq₃)
      omega

/-! ### The Core Poset $P(s, k)$ and Its Covering Relation -/

/-- Bounded-step reachability for an arbitrary decidable step relation on a finite type. -/
def ReachIn {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | n + 1, x, y => x = y ∨ ∃ z : α, x ≠ z ∧ R x z ∧ ReachIn R n z y

/-- Constructive decidability of `ReachIn`. -/
instance instDecidableReachIn {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop)
    [DecidableRel R] : (n : ℕ) → (x y : α) → Decidable (ReachIn R n x y)
  | 0, x, y => inferInstanceAs (Decidable (x = y))
  | n + 1, x, y =>
    let _ := instDecidableReachIn R n
    inferInstanceAs (Decidable (x = y ∨ ∃ z : α, x ≠ z ∧ R x z ∧ ReachIn R n z y))

/-- Monotonicity of a rank function along `ReflTransGen R`. -/
theorem rk_le_of_reflTransGen {α : Type*} {R : α → α → Prop} {rk : α → ℕ}
    (hrk : ∀ u v : α, u ≠ v → R u v → rk u < rk v) {x y : α} (h : Relation.ReflTransGen R x y) :
    rk x ≤ rk y := by
  induction h with
  | refl => exact le_rfl
  | @tail u v _ huv ih =>
    rcases eq_or_ne u v with rfl | hne; · exact ih
    have := hrk u v hne huv; omega

/-- Equivalence between bounded-step reachability `ReachIn` and `ReflTransGen`. -/
theorem reachIn_iff_reflTransGen {α : Type*} {R : α → α → Prop} {rk : α → ℕ}
    (hrk : ∀ u v : α, u ≠ v → R u v → rk u < rk v) :
    ∀ (n : ℕ) (x y : α), rk y - rk x ≤ n → (ReachIn R n x y ↔ Relation.ReflTransGen R x y)
  | 0, x, y, hn =>
    ⟨(· ▸ .refl), fun h ↦ by
      induction h with
      | refl => rfl
      | @tail u v huv_rt huv ih =>
        rcases eq_or_ne u v with rfl | hne; · exact ih hn
        have := hrk u v hne huv; have := rk_le_of_reflTransGen hrk huv_rt; omega⟩
  | n + 1, x, y, hn => by
    dsimp only [ReachIn]
    refine ⟨fun h ↦ h.elim (· ▸ .refl) fun ⟨z, hne, hxz, hr⟩ ↦
      (Relation.ReflTransGen.single hxz).trans
        ((reachIn_iff_reflTransGen hrk n z y (by have := hrk x z hne hxz; omega)).mp hr),
      fun hxy ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hne; · exact Or.inl rfl
    right; induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => exact False.elim (hne rfl)
    | @head u z huz hzy ih =>
      rcases eq_or_ne u z with rfl | huz_ne; · exact ih hn hne
      exact ⟨z, huz_ne, huz, (reachIn_iff_reflTransGen hrk n z y
        (by have := hrk u z huz_ne huz; omega)).mpr hzy⟩

private theorem covBy_iff_step_of_grade {α : Type*} [PartialOrder α] {R : α → α → Prop}
    (hle : ∀ x y : α, x ≤ y ↔ Relation.ReflTransGen R x y) {rk : α → ℕ}
    (hgrade : ∀ u v : α, R u v → rk v = rk u + 1) {x y : α} : x ⋖ y ↔ R x y := by
  have hrk_le : ∀ a b : α, a ≤ b → rk a ≤ rk b := fun a b hab ↦
    rk_le_of_reflTransGen (fun u v _ h ↦ by have := hgrade u v h; omega) ((hle a b).mp hab)
  have hrk_lt : ∀ a b : α, a < b → rk a + 1 ≤ rk b := by
    intro a b hab; have hr := (hle a b).mp hab.le; have hne := hab.ne
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact False.elim (hne rfl)
    | @head u w huw hwb _ =>
      have := hgrade u w huw; have := hrk_le w b ((hle w b).mpr hwb); omega
  refine ⟨fun hcov ↦ ?_, fun hstep ↦ ?_⟩
  · have hr := (hle x y).mp hcov.lt.le; have hne := hcov.lt.ne
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact False.elim (hne rfl)
    | @head u z huz hzy _ =>
      rcases eq_or_ne z y with rfl | hzy_ne; · exact huz
      have huz_lt : u < z := lt_of_le_of_ne ((hle u z).mpr (.single huz)) fun h ↦ by
        have := hgrade u z huz; rw [h] at this; omega
      exact False.elim (hcov.2 huz_lt (lt_of_le_of_ne ((hle z y).mpr hzy) hzy_ne))
  · refine ⟨lt_of_le_of_ne ((hle x y).mpr (.single hstep)) fun h ↦ by
        have := hgrade x y hstep; rw [h] at this; omega, fun z hxz hzy ↦ ?_⟩
    have := hgrade x y hstep; have := hrk_lt x z hxz; have := hrk_lt z y hzy; omega

/-- Antisymmetry of `ReflTransGen R` from a monotone rank function injective on steps. -/
theorem partialOrderOfRank {α : Type*} (R : α → α → Prop) {rk : α → ℕ}
    (hrk : ∀ u v : α, R u v → rk u ≤ rk v)
    (hinj : ∀ u v : α, R u v → rk u = rk v → u = v) :
    ∀ x y : α, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x → x = y := by
  have hle : ∀ a b : α, Relation.ReflTransGen R a b → rk a ≤ rk b := fun a b h ↦ by
    induction h with
    | refl => exact le_rfl
    | @tail u v _ huv ih => exact ih.trans (hrk u v huv)
  intro x y hxy hyx
  induction hxy with
  | refl => rfl
  | @tail u v huv_rt huv ih =>
    have h1 := hle x u huv_rt; have h2 := hle v x hyx; have h3 := hrk u v huv
    have heq : u = v := hinj u v huv (by omega)
    subst heq; exact ih hyx

/-- Elements of the odd-hook core poset $P(s, k) = L(s, k) \cup R(s, k)$. -/
@[ext]
structure CorePoset (s k : ℕ) where
  /-- Underlying positive odd integer in `corePosetSet s k`. -/
  val : ℕ
  /-- Membership witness in `corePosetSet s k`. -/
  mem : val ∈ corePosetSet s k

/-- Single upward generator step in `CorePoset s k`: $v = u + 2s + 2t$ for some $0 \le t \le k$. -/
def CoreStep (s k : ℕ) (u v : CorePoset s k) : Prop := ∃ t ≤ k, v.val = u.val + 2 * s + 2 * t

/-- Characterization of `CoreStep`. -/
@[simp, grind =]
theorem coreStep_iff {s k : ℕ} {u v : CorePoset s k} :
    CoreStep s k u v ↔ ∃ t ≤ k, v.val = u.val + 2 * s + 2 * t := Iff.rfl

/-- Constructive decidability of `CoreStep`. -/
instance instDecidableCoreStep (s k : ℕ) (u v : CorePoset s k) : Decidable (CoreStep s k u v) :=
  decidable_of_iff (∃ t : Fin (k + 1), v.val = u.val + 2 * s + 2 * t.1)
    ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, Nat.lt_succ_iff.mp t.2, ht⟩,
     fun ⟨t, htk, ht⟩ ↦ ⟨⟨t, Nat.lt_succ_of_le htk⟩, ht⟩⟩

namespace CorePoset

/-- Projection `CorePoset.val` is injective. -/
theorem val_injective (s k : ℕ) : Function.Injective (CorePoset.val : CorePoset s k → ℕ) :=
  fun _ _ h ↦ CorePoset.ext h

/-- Constructive decidable equality on `CorePoset s k`. -/
instance instDecidableEq (s k : ℕ) : DecidableEq (CorePoset s k) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) CorePoset.ext_iff.symm

/-- Constructive `Fintype` instance on `CorePoset s k`. -/
instance instFintype (s k : ℕ) : Fintype (CorePoset s k) where
  elems := (corePosetSet s k).attach.map
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ h ↦ Subtype.ext (CorePoset.ext_iff.mp h)⟩
  complete x := Finset.mem_map.mpr ⟨⟨x.val, x.mem⟩, Finset.mem_attach _ _, rfl⟩

/-- Every element of `CorePoset s k` has odd value. -/
theorem odd {s k : ℕ} (x : CorePoset s k) : Odd x.val := odd_of_mem_corePosetSet x.mem

/-- Every element of `CorePoset s k` has positive value. -/
theorem pos {s k : ℕ} (x : CorePoset s k) : 0 < x.val := pos_of_mem_corePosetSet x.mem

/-- Partial order on `CorePoset s k` generated by `CoreStep s k`. -/
instance instPartialOrder (s k : ℕ) : PartialOrder (CorePoset s k) where
  le := Relation.ReflTransGen (CoreStep s k)
  le_refl _ := .refl
  le_trans _ _ _ := .trans
  le_antisymm := by
    exact partialOrderOfRank (CoreStep s k) (rk := val)
      (fun _ _ ⟨_, _, hv⟩ ↦ by omega) (fun _ _ _ h ↦ CorePoset.ext h)

/-- `CorePoset.val` is monotone with respect to `≤`. -/
theorem val_le_of_le {s k : ℕ} {x y : CorePoset s k} (h : x ≤ y) : x.val ≤ y.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => obtain ⟨_, _, _⟩ := hstep; omega

/-- `CorePoset.val` is strictly monotone with respect to `<`. -/
theorem val_lt_of_lt {s k : ℕ} {x y : CorePoset s k} (h : x < y) : x.val < y.val :=
  lt_of_le_of_ne (val_le_of_le h.le) fun heq ↦ h.ne (CorePoset.ext heq)

/-- Constructive decidability of `≤` on `CorePoset s k`. -/
instance instDecidableLE (s k : ℕ) : DecidableRel ((· ≤ ·) : CorePoset s k → _ → Prop) :=
  fun x y ↦ decidable_of_iff (ReachIn (CoreStep s k) (y.val - x.val) x y)
    (reachIn_iff_reflTransGen (rk := val)
      (fun u v hne ⟨_, _, _⟩ ↦ by by_contra! hge; exact hne (CorePoset.ext (by omega)))
      (y.val - x.val) x y le_rfl)

/-- Constructive decidability of `<` on `CorePoset s k`. -/
instance instDecidableLT (s k : ℕ) : DecidableRel ((· < ·) : CorePoset s k → _ → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

end CorePoset

/-- Order characterization on `CorePoset s k`. -/
@[simp, grind =]
theorem corePoset_le_iff {s k : ℕ} {x y : CorePoset s k} :
    x ≤ y ↔ Relation.ReflTransGen (CoreStep s k) x y := Iff.rfl

private theorem div_mod_two_mul_core {s i j : ℕ} (hi1 : 1 ≤ i) (his : i ≤ s) :
    (2 * i - 1 + 2 * s * j) / (2 * s) = j ∧
      ((2 * i - 1 + 2 * s * j) % (2 * s) + 1) / 2 = i := by
  have heq : 2 * i - 1 + 2 * s * j = (2 * i - 1) + j * (2 * s) := by rw [mul_comm j]
  rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

private theorem coreStep_div_two_mul {s k : ℕ} (_hs : 1 ≤ s) (hk : 1 ≤ k) {u v : CorePoset s k}
    (hstep : CoreStep s k u v) : v.val / (2 * s) = u.val / (2 * s) + 1 := by
  obtain ⟨t, htk, hv⟩ := hstep
  have ⟨jv, iv, hiv1, hiv2, hv_repr⟩ : ∃ j i, j * k + 1 ≤ i ∧ i ≤ s ∧
      v.val = 2 * i - 1 + 2 * s * j := (mem_corePosetSet_iff.mp v.mem).elim
    (fun h ↦ let ⟨j, i, h1, h2, hr⟩ := (mem_leftCoreSet_iff hk).mp h; ⟨j, i, h1, by omega, hr⟩)
    (fun h ↦ let ⟨j, i, h1, h2, hr⟩ := (mem_rightCoreSet_iff hk).mp h; ⟨j, i, by omega, h2, hr⟩)
  have hjv1 : 1 ≤ jv := by have := u.pos; rcases eq_or_ne jv 0 with rfl | _ <;> omega
  have := Nat.mul_le_mul_right k hjv1
  have hu_repr : u.val = 2 * (iv - t) - 1 + 2 * s * (jv - 1) := by
    have := sub_two_mul_step_eq (s := s) (i := iv) (j := jv) (t := s + t) hjv1 (by omega) (by omega)
    omega
  rw [hv_repr, hu_repr, (div_mod_two_mul_core (by omega) hiv2).1,
    (div_mod_two_mul_core (by omega) (by omega)).1]; omega

/-- Exact covering characterization in `CorePoset s k` for $1 \le s$ and $1 \le k$: $y$ covers $x$
if and only if $y = x + 2s + 2t$ for some $0 \le t \le k$. -/
theorem covBy_iff_corePoset {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) {x y : CorePoset s k} :
    x ⋖ y ↔ ∃ t ≤ k, y.val = x.val + 2 * s + 2 * t :=
  covBy_iff_step_of_grade (R := CoreStep s k) (fun _ _ ↦ Iff.rfl)
    (fun _ _ h ↦ coreStep_div_two_mul hs hk h)

/-! ### Nice Order Ideals of $P(s, k)$ and Main-Diagonal Bijection -/

/-- Decidable finitary lower-set predicate on `Finset α`. -/
def IsLowerFinset {α : Type*} [LE α] (S : Finset α) : Prop := ∀ y ∈ S, ∀ x : α, x ≤ y → x ∈ S

/-- Constructive decidability of `IsLowerFinset`. -/
instance instDecidableIsLowerFinset {α : Type*} [LE α] [Fintype α]
    [DecidableRel ((· ≤ ·) : α → α → Prop)] [DecidableEq α] (S : Finset α) :
    Decidable (IsLowerFinset S) := inferInstanceAs (Decidable (∀ y ∈ S, ∀ x : α, x ≤ y → x ∈ S))

/-- Constructive `Fintype` structure on `{I : LowerSet α // P I}` from a decidable predicate `Q`
matching `P` on lower sets. -/
@[instance_reducible]
def fintypeSubtypeLowerSet {α : Type*} [LE α] [Fintype α] [DecidableEq α]
    [DecidableRel ((· ≤ ·) : α → α → Prop)] (P : LowerSet α → Prop)
    (Q : Finset α → Prop) [DecidablePred Q]
    (hPQ : ∀ (I : LowerSet α) (S : Finset α), (S : Set α) = I → (Q S ↔ P I)) :
    Fintype {I : LowerSet α // P I} :=
  let toIdeal : {S : Finset α // S ∈ (Finset.univ : Finset (Finset α)).filter
      (fun S ↦ IsLowerFinset S ∧ Q S)} → {I : LowerSet α // P I} := fun S ↦
    let h := (Finset.mem_filter.mp S.2).2
    let L : LowerSet α := ⟨(S.1 : Set α), fun y x hxy hy ↦ h.1 y (Finset.mem_coe.mp hy) x hxy⟩
    ⟨L, (hPQ L S.1 rfl).mp h.2⟩
  have hinj : Function.Injective toIdeal := fun _ _ h ↦ Subtype.ext <| Finset.coe_injective
    (congrArg (fun x : {I : LowerSet α // P I} ↦ (x.1 : Set α)) h)
  { elems := ((Finset.univ : Finset (Finset α)).filter
      (fun S ↦ IsLowerFinset S ∧ Q S)).attach.map ⟨toIdeal, hinj⟩
    complete := fun I ↦ by
      classical
      let S : Finset α := Finset.univ.filter (· ∈ I.1)
      have hcoe : (S : Set α) = I.1 := by ext x; simp [S]
      have hS : S ∈ (Finset.univ : Finset (Finset α)).filter (fun S ↦ IsLowerFinset S ∧ Q S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun y hy x hxy ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, I.1.lower hxy (Finset.mem_filter.mp hy).2⟩,
           (hPQ I.1 S hcoe).mpr I.2⟩⟩
      refine Finset.mem_map.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext; ext x; exact Set.ext_iff.mp hcoe x }

/-- An order ideal $I$ of `CorePoset s k` is **nice** if no two elements $h_1, h_2 \in I$ satisfy
$h_1 + h_2 \in \{2s, 2s + 2, \ldots, 2s + 2k\}$. -/
def IsNiceCoreIdeal {s k : ℕ} (I : LowerSet (CorePoset s k)) : Prop :=
  ∀ h₁ ∈ I, ∀ h₂ ∈ I, h₁.val + h₂.val ∉ Set.image (fun t ↦ 2 * s + 2 * t) (Set.Icc 0 k)

/-- Definitional formula for `IsNiceCoreIdeal`. -/
theorem isNiceCoreIdeal_def {s k : ℕ} (I : LowerSet (CorePoset s k)) :
    IsNiceCoreIdeal I ↔
      ∀ h₁ ∈ I, ∀ h₂ ∈ I, h₁.val + h₂.val ∉ Set.image (fun t ↦ 2 * s + 2 * t) (Set.Icc 0 k) :=
  Iff.rfl

/-- Unfolded characterization of `IsNiceCoreIdeal`. -/
@[simp, grind =]
theorem isNiceCoreIdeal_iff {s k : ℕ} {I : LowerSet (CorePoset s k)} :
    IsNiceCoreIdeal I ↔ ∀ h₁ ∈ I, ∀ h₂ ∈ I, ¬ ∃ t ≤ k, h₁.val + h₂.val = 2 * s + 2 * t := by
  simp [IsNiceCoreIdeal, eq_comm]

/-- The type of nice order ideals of `CorePoset s k`. -/
abbrev NiceCoreIdeal (s k : ℕ) : Type := {I : LowerSet (CorePoset s k) // IsNiceCoreIdeal I}

/-- Decidable finitary niceness predicate on `Finset (CorePoset s k)`. -/
def IsNiceCoreFinset (s k : ℕ) (S : Finset (CorePoset s k)) : Prop :=
  ∀ h₁ ∈ S, ∀ h₂ ∈ S, ∀ t : Fin (k + 1), h₁.val + h₂.val ≠ 2 * s + 2 * t.1

/-- Constructive decidability of `IsNiceCoreFinset`. -/
instance instDecidableIsNiceCoreFinset (s k : ℕ) (S : Finset (CorePoset s k)) :
    Decidable (IsNiceCoreFinset s k S) :=
  inferInstanceAs
    (Decidable (∀ h₁ ∈ S, ∀ h₂ ∈ S, ∀ t : Fin (k + 1), h₁.val + h₂.val ≠ 2 * s + 2 * t.1))

/-- Constructive `Fintype` instance on `NiceCoreIdeal s k`. -/
instance instFintypeNiceCoreIdeal (s k : ℕ) : Fintype (NiceCoreIdeal s k) :=
  fintypeSubtypeLowerSet IsNiceCoreIdeal (IsNiceCoreFinset s k) fun I S hcoe ↦ by
    have hmem : ∀ u : CorePoset s k, u ∈ S ↔ u ∈ I := fun u ↦
      Finset.mem_coe.symm.trans (Set.ext_iff.mp hcoe u)
    rw [isNiceCoreIdeal_iff, IsNiceCoreFinset]
    exact ⟨fun h h₁ hh₁ h₂ hh₂ ⟨t, htk, heq⟩ ↦
        h h₁ ((hmem h₁).mpr hh₁) h₂ ((hmem h₂).mpr hh₂) ⟨t, Nat.lt_succ_of_le htk⟩ heq,
      fun h h₁ hh₁ h₂ hh₂ t heq ↦
        h h₁ ((hmem h₁).mp hh₁) h₂ ((hmem h₂).mp hh₂) ⟨t.1, Nat.lt_succ_iff.mp t.2, heq⟩⟩

/-- Cardinality formula for `NiceCoreIdeal s k` via decidable finset filtering. -/
theorem card_niceCoreIdeal_eq (s k : ℕ) :
    Fintype.card (NiceCoreIdeal s k) =
      ((Finset.univ : Finset (Finset (CorePoset s k))).filter
        (fun S ↦ IsLowerFinset S ∧ IsNiceCoreFinset s k S)).card := by
  change (((Finset.univ : Finset (Finset (CorePoset s k))).filter _).attach.map _).card = _
  rw [Finset.card_map, Finset.card_attach]

/-- Self-conjugate $(s, s + 1, \ldots, s + k)$-core Young diagrams. -/
abbrev SelfConjugateCoreDiagram (s k : ℕ) : Type :=
  {μ : YoungDiagram // μ.IsSelfConjugate ∧ μ.IsMultiCore (Set.Icc s (s + k))}

/-- Graded self-conjugate $(s, s + 1, \ldots, s + k)$-core integer partitions across all sizes. -/
abbrev SelfConjugateCorePartition (s k : ℕ) : Type :=
  Σ n : ℕ, {p : n.Partition // p.IsSelfConjugate ∧ p.IsMultiCore (Set.Icc s (s + k))}

/-- Canonical graded equivalence between `SelfConjugateCorePartition s k` and
`SelfConjugateCoreDiagram s k`. -/
def selfConjugateCorePartitionEquivDiagram (s k : ℕ) :
    SelfConjugateCorePartition s k ≃ SelfConjugateCoreDiagram s k where
  toFun x := ⟨YoungDiagram.ofPartition x.2.1,
    Nat.Partition.isSelfConjugate_iff_ofPartition.mp x.2.2.1,
    Nat.Partition.isMultiCore_iff.mp x.2.2.2⟩
  invFun μ := ⟨μ.1.card, ⟨TauCeti.shapePartition μ.1,
    by rw [Nat.Partition.isSelfConjugate_iff_ofPartition, TauCeti.ofPartition_shapePartition]
       exact μ.2.1,
    by rw [Nat.Partition.isMultiCore_iff, TauCeti.ofPartition_shapePartition]; exact μ.2.2⟩⟩
  left_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by
    have key : ∀ {m : ℕ} (_ : m = n) (q : m.Partition)
        (hq : q.IsSelfConjugate ∧ q.IsMultiCore (Set.Icc s (s + k))), q.parts = p.parts →
        (⟨m, ⟨q, hq⟩⟩ : SelfConjugateCorePartition s k) = ⟨n, ⟨p, hp⟩⟩ := by
      rintro m rfl q hq hparts
      exact congrArg (fun r ↦ (⟨m, r⟩ : SelfConjugateCorePartition s k))
        (Subtype.ext (Nat.Partition.ext hparts))
    exact key (YoungDiagram.card_ofPartition p) _ _ (by simp)
  right_inv μ := Subtype.ext (TauCeti.ofPartition_shapePartition μ.1)

/-- Forward evaluation of `selfConjugateCorePartitionEquivDiagram`. -/
@[simp, grind =]
theorem selfConjugateCorePartitionEquivDiagram_apply (s k : ℕ)
    (x : SelfConjugateCorePartition s k) :
    (selfConjugateCorePartitionEquivDiagram s k x).1 = YoungDiagram.ofPartition x.2.1 := rfl

/-- Inverse size evaluation of `selfConjugateCorePartitionEquivDiagram`. -/
@[simp, grind =]
theorem selfConjugateCorePartitionEquivDiagram_symm_fst (s k : ℕ)
    (μ : SelfConjugateCoreDiagram s k) :
    ((selfConjugateCorePartitionEquivDiagram s k).symm μ).1 = μ.1.card := rfl

private theorem mainDiagHooks_subset_corePosetSet {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    {μ : YoungDiagram} (hμ : μ.IsSelfConjugate) (hcore : μ.IsMultiCore (Set.Icc s (s + k))) :
    ∀ x ∈ μ.mainDiagHooks, x ∈ corePosetSet s k := by
  have hstep : ∀ t ∈ Set.Icc s (s + k), ∀ h ∈ μ.mainDiagHooks, 2 * t < h →
      h - 2 * t ∈ μ.mainDiagHooks :=
    fun t ht ↦ ((hμ.isCore_iff_mainDiagHooks t).mp (hcore t ht)).1
  have hndvd : ∀ t ∈ Set.Icc s (s + k), ∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks,
      ¬ (2 * t ∣ h₁ + h₂) := fun t ht ↦ ((hμ.isCore_iff_mainDiagHooks t).mp (hcore t ht)).2
  intro x; induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx; obtain ⟨a, ha⟩ := hμ.odd_of_mem_mainDiagHooks hx
    rcases le_or_gt x (2 * s) with hle2s | hgt2s
    · rcases le_or_gt (a + 1) (s / 2) with hL | hnotL
      · exact mem_corePosetSet_iff.mpr <| Or.inl <|
          (mem_leftCoreSet_iff hk).mpr ⟨0, a + 1, by omega, hL, by omega⟩
      · rcases le_or_gt ((s + k + 1) / 2 + 1) (a + 1) with hR | hgap
        · exact mem_corePosetSet_iff.mpr <| Or.inr <|
            (mem_rightCoreSet_iff hk).mpr ⟨0, a + 1, by omega, by omega, by omega⟩
        · exact False.elim (hndvd x ⟨by omega, by omega⟩ x hx x hx ⟨1, by omega⟩)
    · rcases le_or_gt x (2 * s + 2 * k) with hle2sk | hgt2sk
      · have h1 : 1 ∈ μ.mainDiagHooks := by
          have hsub := hstep (s + (a - s)) ⟨by omega, by omega⟩ x hx (by omega)
          have heq : x - 2 * (s + (a - s)) = 1 := by omega
          rwa [heq] at hsub
        exact False.elim (hndvd (s + (a - s) + 1) ⟨by omega, by omega⟩ x hx 1 h1 ⟨1, by omega⟩)
      · exact (mem_corePosetSet_iff_forall_sub_mem hs hk ⟨a, ha⟩ hgt2s).mpr fun t ht ↦
          ih (x - 2 * t) (by have := ht.1; omega) (hstep t ht x hx (by have := ht.2; omega))

/-- Reconstructing a diagram via `ofMainDiagHooks` from the underlying `Finset ℕ` of a nice core
order ideal produces an $(s, \ldots, s + k)$-core. -/
theorem isMultiCore_ofMainDiagHooks_of_niceCoreIdeal {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (I : NiceCoreIdeal s k) (S : Finset ℕ) (hS : ∀ x : ℕ, x ∈ S ↔ ∃ u ∈ I.1, u.val = x) :
    (YoungDiagram.ofMainDiagHooks S).IsMultiCore (Set.Icc s (s + k)) := by
  have hS_odd : ∀ h ∈ S, Odd h := fun h hh ↦ by obtain ⟨u, _, rfl⟩ := (hS h).mp hh; exact u.odd
  have hsc := YoungDiagram.isSelfConjugate_ofMainDiagHooks S
  intro t ⟨hts, htsk⟩
  rw [hsc.isCore_iff_mainDiagHooks t, YoungDiagram.mainDiagHooks_ofMainDiagHooks hS_odd]
  have hstep : ∀ h ∈ S, 2 * t < h → h - 2 * t ∈ S := by
    intro h hh hlt; obtain ⟨v, hvI, rfl⟩ := (hS h).mp hh
    let u : CorePoset s k := ⟨v.val - 2 * t,
      (mem_corePosetSet_iff_forall_sub_mem hs hk v.odd (by omega)).mp v.mem t ⟨hts, htsk⟩⟩
    exact (hS _).mpr ⟨u, I.1.lower (.single ⟨t - s, by omega, by dsimp [u]; omega⟩) hvI, rfl⟩
  refine ⟨hstep, fun h₁ hh₁ h₂ hh₂ ⟨m, hm⟩ ↦ ?_⟩
  have hpos : ∀ h ∈ S, 0 < h := fun h hh ↦ by obtain ⟨u, _, rfl⟩ := (hS h).mp hh; exact u.pos
  rcases eq_or_ne m 0 with rfl | hm0; · have := hpos h₁ hh₁; omega
  suffices ∀ m ≥ 1, ∀ x ∈ S, ∀ y ∈ S, x + y = 2 * t * m → False from
    this m (Nat.pos_of_ne_zero hm0) h₁ hh₁ h₂ hh₂ hm
  intro m hm1; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx y hy hxy
    have hmp : ∀ _ : 2 ≤ m, 2 * t * m = 2 * t * (m - 1) + 2 * t := fun _ ↦ by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mul_add, mul_one]
    rcases lt_or_ge x (2 * t) with hxlt | hxge
    · rcases lt_or_ge y (2 * t) with hylt | hyge
      · have hm_eq : m = 1 := by
          rcases eq_or_lt_of_le hm1 with rfl | hmgt; · rfl
          have := Nat.mul_le_mul_left (2 * t) hmgt; omega
        subst hm_eq; obtain ⟨u₁, hu₁, rfl⟩ := (hS x).mp hx; obtain ⟨u₂, hu₂, rfl⟩ := (hS y).mp hy
        exact isNiceCoreIdeal_iff.mp I.2 u₁ hu₁ u₂ hu₂ ⟨t - s, by omega, by omega⟩
      · have hygt : 2 * t < y := by obtain ⟨a, ha⟩ := hS_odd y hy; omega
        have hm2 : 2 ≤ m := by have := hpos x hx; rcases eq_or_lt_of_le hm1 with rfl | h <;> omega
        have := hmp hm2
        exact ih (m - 1) (by omega) (by omega) x hx (y - 2 * t) (hstep y hy hygt) (by omega)
    · have hxgt : 2 * t < x := by obtain ⟨a, ha⟩ := hS_odd x hx; omega
      have hm2 : 2 ≤ m := by have := hpos y hy; rcases eq_or_lt_of_le hm1 with rfl | h <;> omega
      have := hmp hm2
      exact ih (m - 1) (by omega) (by omega) (x - 2 * t) (hstep x hx hxgt) y hy (by omega)

/-- Nice core order ideal extracted from a self-conjugate $(s, \ldots, s + k)$-core diagram. -/
def niceCoreIdealOfMultiCore {s k : ℕ} {μ : YoungDiagram} (hμ : μ.IsSelfConjugate)
    (hcore : μ.IsMultiCore (Set.Icc s (s + k))) : NiceCoreIdeal s k :=
  ⟨⟨{u : CorePoset s k | u.val ∈ μ.mainDiagHooks}, fun _ _ huv hv ↦ by
      rw [corePoset_le_iff] at huv
      induction huv using Relation.ReflTransGen.head_induction_on with
      | refl => exact hv
      | @head w z hwz _ ih =>
        obtain ⟨r, hrk, hzval⟩ := hwz
        have hstep := ((hμ.isCore_iff_mainDiagHooks (s + r)).mp
          (hcore (s + r) ⟨by omega, by omega⟩)).1 z.val ih (by have := w.pos; omega)
        have heq : z.val - 2 * (s + r) = w.val := by omega
        rwa [heq] at hstep⟩,
   isNiceCoreIdeal_iff.mpr fun h₁ hh₁ h₂ hh₂ ⟨r, hrk, _⟩ ↦
    ((hμ.isCore_iff_mainDiagHooks (s + r)).mp
      (hcore (s + r) ⟨by omega, by omega⟩)).2 h₁.val hh₁ h₂.val hh₂ ⟨1, by omega⟩⟩

/-- A self-conjugate Young diagram $\mu$ is an $(s, s + 1, \ldots, s + k)$-core (for $1 \le s$,
$1 \le k$) if and only if its main-diagonal hook set $MD(\mu)$ is the underlying set of a nice order
ideal of `CorePoset s k`. -/
theorem isMultiCore_Icc_iff_isNiceCoreIdeal {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    {μ : YoungDiagram} (hμ : μ.IsSelfConjugate) :
    μ.IsMultiCore (Set.Icc s (s + k)) ↔
      ∃ I : NiceCoreIdeal s k, ∀ x : ℕ, x ∈ μ.mainDiagHooks ↔ ∃ u ∈ I.1, u.val = x :=
  ⟨fun hcore ↦ ⟨niceCoreIdealOfMultiCore hμ hcore, fun x ↦
    ⟨fun hx ↦ ⟨⟨x, mainDiagHooks_subset_corePosetSet hs hk hμ hcore x hx⟩, hx, rfl⟩,
     fun ⟨_, hu, hux⟩ ↦ hux ▸ hu⟩⟩,
   fun ⟨I, hI⟩ ↦ by
    have h := isMultiCore_ofMainDiagHooks_of_niceCoreIdeal hs hk I μ.mainDiagHooks hI
    rwa [YoungDiagram.ofMainDiagHooks_mainDiagHooks hμ] at h⟩

/-- Underlying finite hook-length set of a lower set of `CorePoset s k`. -/
noncomputable def hooksOfCoreLowerSet {s k : ℕ} (I : LowerSet (CorePoset s k)) : Finset ℕ :=
  let _ := Classical.decPred (· ∈ I)
  (Finset.univ.filter (· ∈ I)).image CorePoset.val

/-- Membership characterization for `hooksOfCoreLowerSet`. -/
theorem mem_hooksOfCoreLowerSet {s k : ℕ} (I : LowerSet (CorePoset s k)) (x : ℕ) :
    x ∈ hooksOfCoreLowerSet I ↔ ∃ u ∈ I, u.val = x := by simp [hooksOfCoreLowerSet]

/-- Canonical bijection between self-conjugate $(s, s + 1, \ldots, s + k)$-core Young diagrams and
nice order ideals of `CorePoset s k` (for $1 \le s$ and $1 \le k$). -/
noncomputable def selfConjugateCoreDiagramEquivNiceCoreIdeal (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    SelfConjugateCoreDiagram s k ≃ NiceCoreIdeal s k where
  toFun μ := niceCoreIdealOfMultiCore μ.2.1 μ.2.2
  invFun I := ⟨YoungDiagram.ofMainDiagHooks (hooksOfCoreLowerSet I.1),
    YoungDiagram.isSelfConjugate_ofMainDiagHooks _,
    by exact isMultiCore_ofMainDiagHooks_of_niceCoreIdeal hs hk I _ (mem_hooksOfCoreLowerSet I.1)⟩
  left_inv μ := by
    apply Subtype.ext
    have hsub := mainDiagHooks_subset_corePosetSet hs hk μ.2.1 μ.2.2
    have hS : hooksOfCoreLowerSet (niceCoreIdealOfMultiCore μ.2.1 μ.2.2).1 = μ.1.mainDiagHooks := by
      ext x; rw [mem_hooksOfCoreLowerSet]
      exact ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hsub x hx⟩, hx, rfl⟩⟩
    exact (congrArg YoungDiagram.ofMainDiagHooks hS).trans
      (YoungDiagram.ofMainDiagHooks_mainDiagHooks μ.2.1)
  right_inv I := by
    apply Subtype.ext; ext u
    have hodd : ∀ h ∈ hooksOfCoreLowerSet I.1, Odd h := fun h hh ↦ by
      obtain ⟨v, _, rfl⟩ := (mem_hooksOfCoreLowerSet I.1 h).mp hh; exact v.odd
    change u.val ∈ (YoungDiagram.ofMainDiagHooks (hooksOfCoreLowerSet I.1)).mainDiagHooks ↔ u ∈ I.1
    rw [YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd, mem_hooksOfCoreLowerSet]
    exact ⟨fun ⟨_, hv, hvu⟩ ↦ CorePoset.ext hvu ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- Membership characterization for `selfConjugateCoreDiagramEquivNiceCoreIdeal`. -/
@[simp, grind =]
theorem mem_selfConjugateCoreDiagramEquivNiceCoreIdeal_iff {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (μ : SelfConjugateCoreDiagram s k) (u : CorePoset s k) :
    u ∈ (selfConjugateCoreDiagramEquivNiceCoreIdeal s k hs hk μ).1 ↔ u.val ∈ μ.1.mainDiagHooks :=
  Iff.rfl

/-- Canonical bijection between graded self-conjugate $(s, s + 1, \ldots, s + k)$-core integer
partitions and nice order ideals of `CorePoset s k` (for $1 \le s$ and $1 \le k$). -/
noncomputable def selfConjugateCorePartitionEquivNiceCoreIdeal (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    SelfConjugateCorePartition s k ≃ NiceCoreIdeal s k :=
  (selfConjugateCorePartitionEquivDiagram s k).trans
    (selfConjugateCoreDiagramEquivNiceCoreIdeal s k hs hk)

/-! ### Coordinate Poset $P'(s, k)$ and Poset Isomorphism $\chi$ -/

/-- The left coordinate set $L'(s, k) \subset \mathbb{Q} \times \mathbb{Z}$. -/
def leftCoordSet (s k : ℕ) : Finset (ℚ × ℤ) :=
  (Finset.range (s / 2 + 1)).biUnion fun j ↦
    (Finset.Icc (j * k + 1) (s / 2)).image fun i : ℕ ↦ ((i : ℚ) - (k : ℚ) / 2 * (j : ℚ), (j : ℤ))

/-- Definitional formula for `leftCoordSet`. -/
theorem leftCoordSet_def (s k : ℕ) :
    leftCoordSet s k = (Finset.range (s / 2 + 1)).biUnion fun j ↦
      (Finset.Icc (j * k + 1) (s / 2)).image fun i : ℕ ↦
        ((i : ℚ) - (k : ℚ) / 2 * (j : ℚ), (j : ℤ)) := rfl

/-- The right coordinate set $R'(s, k) \subset \mathbb{Q} \times \mathbb{Z}$. -/
def rightCoordSet (s k : ℕ) : Finset (ℚ × ℤ) :=
  (Finset.range (s / 2 + 1)).biUnion fun j ↦
    (Finset.Icc (j * k + (s + k + 1) / 2 + 1) s).image fun i : ℕ ↦
      ((s : ℚ) + 1 - (i : ℚ) + (k : ℚ) / 2 * ((j : ℚ) + 1), -(j : ℤ) - 1)

/-- Definitional formula for `rightCoordSet`. -/
theorem rightCoordSet_def (s k : ℕ) :
    rightCoordSet s k = (Finset.range (s / 2 + 1)).biUnion fun j ↦
      (Finset.Icc (j * k + (s + k + 1) / 2 + 1) s).image fun i : ℕ ↦
        ((s : ℚ) + 1 - (i : ℚ) + (k : ℚ) / 2 * ((j : ℚ) + 1), -(j : ℤ) - 1) := rfl

/-- The underlying finite set $P'(s, k) = L'(s, k) \cup R'(s, k)$ of the coordinate poset. -/
def coordPosetSet (s k : ℕ) : Finset (ℚ × ℤ) := leftCoordSet s k ∪ rightCoordSet s k

/-- Definitional formula for `coordPosetSet`. -/
theorem coordPosetSet_def (s k : ℕ) : coordPosetSet s k = leftCoordSet s k ∪ rightCoordSet s k :=
  rfl

/-- Membership characterization for `coordPosetSet`. -/
@[simp, grind =]
theorem mem_coordPosetSet_iff {s k : ℕ} {p : ℚ × ℤ} :
    p ∈ coordPosetSet s k ↔ p ∈ leftCoordSet s k ∨ p ∈ rightCoordSet s k := Finset.mem_union

/-- Bounded-$j$ membership characterization for `leftCoordSet`. -/
theorem mem_leftCoordSet_iff_le {s k : ℕ} {p : ℚ × ℤ} :
    p ∈ leftCoordSet s k ↔ ∃ j ≤ s / 2, ∃ i : ℕ,
      j * k + 1 ≤ i ∧ i ≤ s / 2 ∧ p = ((i : ℚ) - (k : ℚ) / 2 * (j : ℚ), (j : ℤ)) := by
  simp [leftCoordSet_def, eq_comm, and_assoc]

/-- Bounded-$j$ membership characterization for `rightCoordSet`. -/
theorem mem_rightCoordSet_iff_le {s k : ℕ} {p : ℚ × ℤ} :
    p ∈ rightCoordSet s k ↔ ∃ j ≤ s / 2, ∃ i : ℕ, j * k + (s + k + 1) / 2 + 1 ≤ i ∧ i ≤ s ∧
      p = ((s : ℚ) + 1 - (i : ℚ) + (k : ℚ) / 2 * ((j : ℚ) + 1), -(j : ℤ) - 1) := by
  simp [rightCoordSet_def, eq_comm, and_assoc]

/-- Unbounded-$j$ membership characterization for `leftCoordSet` when $1 \le k$. -/
theorem mem_leftCoordSet_iff {s k : ℕ} (hk : 1 ≤ k) {p : ℚ × ℤ} :
    p ∈ leftCoordSet s k ↔
      ∃ j i : ℕ, j * k + 1 ≤ i ∧ i ≤ s / 2 ∧ p = ((i : ℚ) - (k : ℚ) / 2 * (j : ℚ), (j : ℤ)) :=
  mem_leftCoordSet_iff_le.trans ⟨fun ⟨j, _, i, h⟩ ↦ ⟨j, i, h⟩, fun ⟨j, i, h1, h2, hp⟩ ↦
    ⟨j, by have := Nat.le_mul_of_pos_right j hk; omega, i, h1, h2, hp⟩⟩

/-- Unbounded-$j$ membership characterization for `rightCoordSet` when $1 \le k$. -/
theorem mem_rightCoordSet_iff {s k : ℕ} (hk : 1 ≤ k) {p : ℚ × ℤ} :
    p ∈ rightCoordSet s k ↔ ∃ j i : ℕ, j * k + (s + k + 1) / 2 + 1 ≤ i ∧ i ≤ s ∧
      p = ((s : ℚ) + 1 - (i : ℚ) + (k : ℚ) / 2 * ((j : ℚ) + 1), -(j : ℤ) - 1) :=
  mem_rightCoordSet_iff_le.trans ⟨fun ⟨j, _, i, h⟩ ↦ ⟨j, i, h⟩, fun ⟨j, i, h1, h2, hp⟩ ↦
    ⟨j, by have := Nat.le_mul_of_pos_right j hk; omega, i, h1, h2, hp⟩⟩

/-- Every point of `leftCoordSet s k` has nonnegative second coordinate. -/
theorem snd_nonneg_of_mem_leftCoordSet {s k : ℕ} {p : ℚ × ℤ} (hp : p ∈ leftCoordSet s k) :
    0 ≤ p.2 := by obtain ⟨_, _, _, _, _, rfl⟩ := mem_leftCoordSet_iff_le.mp hp; omega

/-- Every point of `rightCoordSet s k` has negative second coordinate. -/
theorem snd_neg_of_mem_rightCoordSet {s k : ℕ} {p : ℚ × ℤ} (hp : p ∈ rightCoordSet s k) :
    p.2 < 0 := by obtain ⟨_, _, _, _, _, rfl⟩ := mem_rightCoordSet_iff_le.mp hp; omega

/-- The sets $L'(s, k)$ and $R'(s, k)$ are disjoint for all $s, k \in \mathbb{N}$. -/
theorem disjoint_leftCoordSet_rightCoordSet (s k : ℕ) :
    Disjoint (leftCoordSet s k) (rightCoordSet s k) :=
  Finset.disjoint_left.mpr fun _ hpL hpR ↦
    (snd_neg_of_mem_rightCoordSet hpR).not_ge (snd_nonneg_of_mem_leftCoordSet hpL)

/-- Within `coordPosetSet s k`, membership in `leftCoordSet s k` is equivalent to `0 ≤ p.2`. -/
theorem mem_leftCoordSet_iff_snd_nonneg {s k : ℕ} {p : ℚ × ℤ} (hp : p ∈ coordPosetSet s k) :
    p ∈ leftCoordSet s k ↔ 0 ≤ p.2 :=
  ⟨snd_nonneg_of_mem_leftCoordSet, fun hnonneg ↦ (mem_coordPosetSet_iff.mp hp).elim id
    fun hpR ↦ False.elim ((snd_neg_of_mem_rightCoordSet hpR).not_ge hnonneg)⟩

/-- Within `coordPosetSet s k`, membership in `rightCoordSet s k` is equivalent to `p.2 < 0`. -/
theorem mem_rightCoordSet_iff_snd_neg {s k : ℕ} {p : ℚ × ℤ} (hp : p ∈ coordPosetSet s k) :
    p ∈ rightCoordSet s k ↔ p.2 < 0 :=
  ⟨snd_neg_of_mem_rightCoordSet, fun hneg ↦ (mem_coordPosetSet_iff.mp hp).elim
    (fun hpL ↦ False.elim (hneg.not_ge (snd_nonneg_of_mem_leftCoordSet hpL))) id⟩

/-- Elements of the coordinate poset $P'(s, k) = L'(s, k) \cup R'(s, k)$ in
$\mathbb{Q} \times \mathbb{Z}$. -/
@[ext]
structure CoordPoset (s k : ℕ) where
  /-- Underlying point in $\mathbb{Q} \times \mathbb{Z}$. -/
  pt : ℚ × ℤ
  /-- Membership witness in `coordPosetSet s k`. -/
  mem : pt ∈ coordPosetSet s k

/-- Single upward generator step in `CoordPoset s k`. -/
def CoordStep (s k : ℕ) (u v : CoordPoset s k) : Prop :=
  (u.pt ∈ leftCoordSet s k ∧ v.pt ∈ leftCoordSet s k ∧
      v.pt.2 = u.pt.2 + 1 ∧ |v.pt.1 - u.pt.1| ≤ (k : ℚ) / 2) ∨
  (u.pt ∈ rightCoordSet s k ∧ v.pt ∈ rightCoordSet s k ∧
      v.pt.2 = u.pt.2 - 1 ∧ |v.pt.1 - u.pt.1| ≤ (k : ℚ) / 2)

/-- Sign-based characterization of `CoordStep` depending only on the underlying coordinates. -/
theorem coordStep_iff_snd {s k : ℕ} {u v : CoordPoset s k} :
    CoordStep s k u v ↔
      |v.pt.1 - u.pt.1| ≤ (k : ℚ) / 2 ∧
        ((0 ≤ u.pt.2 ∧ v.pt.2 = u.pt.2 + 1) ∨ (u.pt.2 < 0 ∧ v.pt.2 = u.pt.2 - 1)) := by
  rw [CoordStep, mem_leftCoordSet_iff_snd_nonneg u.mem, mem_leftCoordSet_iff_snd_nonneg v.mem,
    mem_rightCoordSet_iff_snd_neg u.mem, mem_rightCoordSet_iff_snd_neg v.mem]
  exact ⟨fun h ↦ h.elim (fun ⟨hu, _, hv2, habs⟩ ↦ ⟨habs, Or.inl ⟨hu, hv2⟩⟩)
      (fun ⟨hu, _, hv2, habs⟩ ↦ ⟨habs, Or.inr ⟨hu, hv2⟩⟩),
    fun ⟨habs, h⟩ ↦ h.elim (fun ⟨hu, hv2⟩ ↦ Or.inl ⟨hu, by omega, hv2, habs⟩)
      (fun ⟨hu, hv2⟩ ↦ Or.inr ⟨hu, by omega, hv2, habs⟩)⟩

/-- Constructive decidability of `CoordStep`. -/
instance instDecidableCoordStep (s k : ℕ) (u v : CoordPoset s k) : Decidable (CoordStep s k u v) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _)))

/-- Every `CoordStep` increments `|b|` by $1$. -/
theorem coordStep_natAbs_snd {s k : ℕ} {u v : CoordPoset s k} (h : CoordStep s k u v) :
    v.pt.2.natAbs = u.pt.2.natAbs + 1 := by
  obtain ⟨_, (⟨_, _⟩ | ⟨_, _⟩)⟩ := coordStep_iff_snd.mp h <;> omega

namespace CoordPoset

/-- Projection `CoordPoset.pt` is injective. -/
theorem pt_injective (s k : ℕ) : Function.Injective (CoordPoset.pt : CoordPoset s k → ℚ × ℤ) :=
  fun _ _ h ↦ CoordPoset.ext h

/-- Constructive decidable equality on `CoordPoset s k`. -/
instance instDecidableEq (s k : ℕ) : DecidableEq (CoordPoset s k) :=
  fun x y ↦ decidable_of_iff (x.pt = y.pt) CoordPoset.ext_iff.symm

/-- Constructive `Fintype` instance on `CoordPoset s k`. -/
instance instFintype (s k : ℕ) : Fintype (CoordPoset s k) where
  elems := (coordPosetSet s k).attach.map
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ h ↦ Subtype.ext (CoordPoset.ext_iff.mp h)⟩
  complete x := Finset.mem_map.mpr ⟨⟨x.pt, x.mem⟩, Finset.mem_attach _ _, rfl⟩

/-- Partial order on `CoordPoset s k` generated by `CoordStep`. -/
instance instPartialOrder (s k : ℕ) : PartialOrder (CoordPoset s k) where
  le := Relation.ReflTransGen (CoordStep s k)
  le_refl _ := .refl
  le_trans _ _ _ := .trans
  le_antisymm := by
    exact partialOrderOfRank (CoordStep s k) (rk := fun u ↦ u.pt.2.natAbs)
      (fun _ _ h ↦ by have := coordStep_natAbs_snd h; omega)
      (fun _ _ h heq ↦ by have := coordStep_natAbs_snd h; omega)

/-- Constructive decidability of `≤` on `CoordPoset s k`. -/
instance instDecidableLE (s k : ℕ) : DecidableRel ((· ≤ ·) : CoordPoset s k → _ → Prop) :=
  fun x y ↦ decidable_of_iff (ReachIn (CoordStep s k) (y.pt.2.natAbs - x.pt.2.natAbs) x y)
    (reachIn_iff_reflTransGen (rk := fun u : CoordPoset s k ↦ u.pt.2.natAbs)
      (fun _ _ _ h ↦ by have := coordStep_natAbs_snd h; omega)
      (y.pt.2.natAbs - x.pt.2.natAbs) x y le_rfl)

/-- Constructive decidability of `<` on `CoordPoset s k`. -/
instance instDecidableLT (s k : ℕ) : DecidableRel ((· < ·) : CoordPoset s k → _ → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

end CoordPoset

/-- Order characterization on `CoordPoset s k`. -/
@[simp, grind =]
theorem coordPoset_le_iff {s k : ℕ} {x y : CoordPoset s k} :
    x ≤ y ↔ Relation.ReflTransGen (CoordStep s k) x y := Iff.rfl

/-- Exact covering characterization in `CoordPoset s k`: $y$ covers $x$ iff `CoordStep s k x y`. -/
theorem covBy_iff_coordPoset {s k : ℕ} {x y : CoordPoset s k} : x ⋖ y ↔ CoordStep s k x y :=
  covBy_iff_step_of_grade (R := CoordStep s k) (fun _ _ ↦ Iff.rfl)
    (fun _ _ h ↦ coordStep_natAbs_snd h)

/-- An order ideal $I$ of `CoordPoset s k` is **nice** (lies in $J(P'(s, k))$) if $I$ contains no
pair $(a, 0) \in I$ and $(a', -1) \in I$ satisfying $|a - a'| \le k / 2$. -/
def IsNiceCoordIdeal {s k : ℕ} (I : LowerSet (CoordPoset s k)) : Prop :=
  ¬ ∃ u ∈ I, ∃ v ∈ I, u.pt.2 = 0 ∧ v.pt.2 = -1 ∧ |u.pt.1 - v.pt.1| ≤ (k : ℚ) / 2

/-- Definitional formula for `IsNiceCoordIdeal`. -/
theorem isNiceCoordIdeal_def {s k : ℕ} (I : LowerSet (CoordPoset s k)) :
    IsNiceCoordIdeal I ↔
      ¬ ∃ u ∈ I, ∃ v ∈ I, u.pt.2 = 0 ∧ v.pt.2 = -1 ∧ |u.pt.1 - v.pt.1| ≤ (k : ℚ) / 2 := Iff.rfl

/-- Universal-quantifier characterization of `IsNiceCoordIdeal`. -/
@[simp, grind =]
theorem isNiceCoordIdeal_iff {s k : ℕ} {I : LowerSet (CoordPoset s k)} :
    IsNiceCoordIdeal I ↔
      ∀ u ∈ I, ∀ v ∈ I, u.pt.2 = 0 → v.pt.2 = -1 → ¬ (|u.pt.1 - v.pt.1| ≤ (k : ℚ) / 2) := by
  simp [IsNiceCoordIdeal]

/-- The type $J(P'(s, k))$ of nice order ideals of `CoordPoset s k`. -/
abbrev NiceCoordIdeal (s k : ℕ) : Type := {I : LowerSet (CoordPoset s k) // IsNiceCoordIdeal I}

/-- Decidable finitary niceness predicate on `Finset (CoordPoset s k)`. -/
def IsNiceCoordFinset (s k : ℕ) (S : Finset (CoordPoset s k)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u.pt.2 = 0 → v.pt.2 = -1 → ¬ (|u.pt.1 - v.pt.1| ≤ (k : ℚ) / 2)

/-- Constructive decidability of `IsNiceCoordFinset`. -/
instance instDecidableIsNiceCoordFinset (s k : ℕ) (S : Finset (CoordPoset s k)) :
    Decidable (IsNiceCoordFinset s k S) :=
  inferInstanceAs
    (Decidable (∀ u ∈ S, ∀ v ∈ S, u.pt.2 = 0 → v.pt.2 = -1 → ¬ (|u.pt.1 - v.pt.1| ≤ (k : ℚ) / 2)))

/-- Constructive `Fintype` instance on `NiceCoordIdeal s k`. -/
instance instFintypeNiceCoordIdeal (s k : ℕ) : Fintype (NiceCoordIdeal s k) :=
  fintypeSubtypeLowerSet IsNiceCoordIdeal (IsNiceCoordFinset s k) fun I S hcoe ↦ by
    have hmem : ∀ u : CoordPoset s k, u ∈ S ↔ u ∈ I := fun u ↦
      Finset.mem_coe.symm.trans (Set.ext_iff.mp hcoe u)
    rw [isNiceCoordIdeal_iff, IsNiceCoordFinset]
    exact ⟨fun h u hu v hv ↦ h u ((hmem u).mpr hu) v ((hmem v).mpr hv),
      fun h u hu v hv ↦ h u ((hmem u).mp hu) v ((hmem v).mp hv)⟩

/-- Coordinate map $\chi : \mathbb{N} \to \mathbb{Q} \times \mathbb{Z}$. -/
def chiMap (s k x : ℕ) : ℚ × ℤ :=
  let j := x / (2 * s); let i := (x % (2 * s) + 1) / 2
  if i ≤ s / 2 then ((i : ℚ) - (k : ℚ) / 2 * (j : ℚ), (j : ℤ))
  else ((s : ℚ) + 1 - (i : ℚ) + (k : ℚ) / 2 * ((j : ℚ) + 1), -(j : ℤ) - 1)

/-- Explicit evaluation of `chiMap` on elements of `leftCoreSet s k`. -/
theorem chiMap_of_left {s k i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ s / 2) :
    chiMap s k (2 * i - 1 + 2 * s * j) = ((i : ℚ) - (k : ℚ) / 2 * (j : ℚ), (j : ℤ)) := by
  obtain ⟨hdiv, hmod⟩ := div_mod_two_mul_core hi1 (by omega : i ≤ s)
  dsimp only [chiMap]; rw [hdiv, hmod, ite_eq_left hi2]

/-- Explicit evaluation of `chiMap` on elements of `rightCoreSet s k`. -/
theorem chiMap_of_right {s k i j : ℕ} (hi1 : (s + k + 1) / 2 + 1 ≤ i) (hi2 : i ≤ s) :
    chiMap s k (2 * i - 1 + 2 * s * j) =
      ((s : ℚ) + 1 - (i : ℚ) + (k : ℚ) / 2 * ((j : ℚ) + 1), -(j : ℤ) - 1) := by
  obtain ⟨hdiv, hmod⟩ := div_mod_two_mul_core (by omega : 1 ≤ i) hi2
  dsimp only [chiMap]; rw [hdiv, hmod, ite_eq_right (by omega : ¬ (i ≤ s / 2))]

/-- `chiMap s k` maps `leftCoreSet s k` into `leftCoordSet s k`. -/
theorem chiMap_mem_leftCoordSet {s k x : ℕ} (hx : x ∈ leftCoreSet s k) :
    chiMap s k x ∈ leftCoordSet s k := by
  obtain ⟨j, hj, i, hi1, hi2, rfl⟩ := mem_leftCoreSet_iff_le.mp hx
  rw [chiMap_of_left (by omega) hi2]; exact mem_leftCoordSet_iff_le.mpr ⟨j, hj, i, hi1, hi2, rfl⟩

/-- `chiMap s k` maps `rightCoreSet s k` into `rightCoordSet s k`. -/
theorem chiMap_mem_rightCoordSet {s k x : ℕ} (hx : x ∈ rightCoreSet s k) :
    chiMap s k x ∈ rightCoordSet s k := by
  obtain ⟨j, hj, i, hi1, hi2, rfl⟩ := mem_rightCoreSet_iff_le.mp hx
  rw [chiMap_of_right (by omega) hi2]; exact mem_rightCoordSet_iff_le.mpr ⟨j, hj, i, hi1, hi2, rfl⟩

/-- `chiMap s k` maps `corePosetSet s k` into `coordPosetSet s k`. -/
theorem chiMap_mem_coordPosetSet {s k x : ℕ} (hx : x ∈ corePosetSet s k) :
    chiMap s k x ∈ coordPosetSet s k :=
  (mem_corePosetSet_iff.mp hx).elim
    (fun h ↦ mem_coordPosetSet_iff.mpr (Or.inl (chiMap_mem_leftCoordSet h)))
    (fun h ↦ mem_coordPosetSet_iff.mpr (Or.inr (chiMap_mem_rightCoordSet h)))

/-- `chiMap` intertwines single generator steps `CoreStep` and `CoordStep`. -/
theorem coreStep_iff_coordStep_chi {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (u v : CorePoset s k) :
    CoreStep s k u v ↔
      CoordStep s k ⟨chiMap s k u.val, chiMap_mem_coordPosetSet u.mem⟩
        ⟨chiMap s k v.val, chiMap_mem_coordPosetSet v.mem⟩ := by
  dsimp only [CoordStep]; constructor
  · rintro ⟨t, htk, hv⟩
    have hvgt : 2 * s < v.val := by have := u.pos; omega
    have ht0 : (0 : ℚ) ≤ t := Nat.cast_nonneg t; have htk_q : (t : ℚ) ≤ k := Nat.cast_le.mpr htk
    have hstep_coords : ∀ {A U : ℕ} {S : Finset ℕ}, U ≤ s →
        (∀ y, y ∈ S ↔ ∃ j i, j * k + A + 1 ≤ i ∧ i ≤ U ∧ y = 2 * i - 1 + 2 * s * j) →
        v.val ∈ S → u.val ∈ S →
        ∃ jv iv, 1 ≤ jv ∧ t < iv ∧ A + 1 ≤ iv - t ∧ iv ≤ U ∧
          v.val = 2 * iv - 1 + 2 * s * jv ∧ u.val = 2 * (iv - t) - 1 + 2 * s * (jv - 1) := by
      intro A U S hUs hS hvS huS
      obtain ⟨jv, iv, hiv1, hiv2, hv_eq⟩ := (hS _).mp hvS
      obtain ⟨ju, iu, hiu1, hiu2, hu_eq⟩ := (hS _).mp huS
      have hjv1 : 1 ≤ jv := by rcases eq_or_ne jv 0 with rfl | _ <;> omega
      have := Nat.mul_le_mul_right k hjv1
      have hu_eq' : u.val = 2 * (iv - t) - 1 + 2 * s * (jv - 1) := by
        have := sub_two_mul_step_eq (s := s) (i := iv) (j := jv) (t := s + t) hjv1
          (by omega) (by omega)
        omega
      obtain ⟨rfl, rfl⟩ :=
        unique_core_repr (by omega) (by omega) (by omega) (by omega) (hu_eq.symm.trans hu_eq')
      exact ⟨jv, iv, hjv1, by omega, by omega, hiv2, hv_eq, hu_eq⟩
    rcases mem_corePosetSet_iff.mp v.mem with hvL | hvR
    · have huL : u.val ∈ leftCoreSet s k := by
        have := (mem_leftCoreSet_iff_forall_sub_mem hs hk v.odd hvgt).mp hvL (s + t)
          ⟨by omega, by omega⟩
        rwa [show v.val - 2 * (s + t) = u.val by omega] at this
      obtain ⟨jv, iv, hjv1, hti, hiu1, hiv2, hv_eq, hu_eq⟩ :=
        hstep_coords (A := 0) (Nat.div_le_self s 2) (fun _ ↦ by simp [mem_leftCoreSet_iff hk])
          hvL huL
      refine Or.inl ⟨chiMap_mem_leftCoordSet huL, chiMap_mem_leftCoordSet hvL, ?_, ?_⟩ <;>
        rw [hv_eq, hu_eq, chiMap_of_left (by omega) hiv2, chiMap_of_left hiu1 (by omega)] <;>
        dsimp only
      · omega
      · rw [Nat.cast_sub (by omega), Nat.cast_sub hjv1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have huR : u.val ∈ rightCoreSet s k := by
        have := (mem_rightCoreSet_iff_forall_sub_mem hs hk v.odd hvgt).mp hvR (s + t)
          ⟨by omega, by omega⟩
        rwa [show v.val - 2 * (s + t) = u.val by omega] at this
      obtain ⟨jv, iv, hjv1, hti, hiu1, hiv2, hv_eq, hu_eq⟩ :=
        hstep_coords le_rfl (fun _ ↦ mem_rightCoreSet_iff hk) hvR huR
      refine Or.inr ⟨chiMap_mem_rightCoordSet huR, chiMap_mem_rightCoordSet hvR, ?_, ?_⟩ <;>
        rw [hv_eq, hu_eq, chiMap_of_right (by omega) hiv2, chiMap_of_right hiu1 (by omega)] <;>
        dsimp only
      · omega
      · rw [Nat.cast_sub (by omega), Nat.cast_sub hjv1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hback : ∀ (iu iv ju : ℕ), 1 ≤ iu → u.val = 2 * iu - 1 + 2 * s * ju →
        v.val = 2 * iv - 1 + 2 * s * (ju + 1) → |(iv : ℚ) - iu - (k : ℚ) / 2| ≤ (k : ℚ) / 2 →
        CoreStep s k u v := by
      intro iu iv ju hi1 hu_eq hv_eq habs
      obtain ⟨_, _⟩ := abs_le.mp habs
      have : iu ≤ iv := by exact_mod_cast (show (iu : ℚ) ≤ iv by linarith)
      have : iv ≤ iu + k := by exact_mod_cast (show (iv : ℚ) ≤ iu + k by linarith)
      exact ⟨iv - iu, by omega, by rw [hu_eq, hv_eq, Nat.mul_add, mul_one]; omega⟩
    rintro (⟨huL', hvL', hb, habs⟩ | ⟨huR', hvR', hb, habs⟩)
    · have hL : ∀ w : CorePoset s k,
          chiMap s k w.val ∈ leftCoordSet s k → w.val ∈ leftCoreSet s k := fun w hw ↦
        (mem_corePosetSet_iff.mp w.mem).elim id fun h ↦ False.elim <|
          Finset.disjoint_left.mp (disjoint_leftCoordSet_rightCoordSet s k) hw
            (chiMap_mem_rightCoordSet h)
      obtain ⟨ju, _, iu, hiu1, hiu2, hu_eq⟩ := mem_leftCoreSet_iff_le.mp (hL u huL')
      obtain ⟨jv, _, iv, hiv1, hiv2, hv_eq⟩ := mem_leftCoreSet_iff_le.mp (hL v hvL')
      rw [hu_eq, hv_eq, chiMap_of_left (by omega) hiu2, chiMap_of_left (by omega) hiv2] at hb habs
      dsimp only at hb habs; obtain rfl : jv = ju + 1 := by omega
      push_cast at habs
      exact hback iu iv ju (by omega) hu_eq hv_eq (by convert habs using 2; ring)
    · have hR : ∀ w : CorePoset s k,
          chiMap s k w.val ∈ rightCoordSet s k → w.val ∈ rightCoreSet s k := fun w hw ↦
        (mem_corePosetSet_iff.mp w.mem).elim (fun h ↦ False.elim <|
          Finset.disjoint_left.mp (disjoint_leftCoordSet_rightCoordSet s k)
            (chiMap_mem_leftCoordSet h) hw) id
      obtain ⟨ju, _, iu, hiu1, hiu2, hu_eq⟩ := mem_rightCoreSet_iff_le.mp (hR u huR')
      obtain ⟨jv, _, iv, hiv1, hiv2, hv_eq⟩ := mem_rightCoreSet_iff_le.mp (hR v hvR')
      rw [hu_eq, hv_eq, chiMap_of_right (by omega) hiu2, chiMap_of_right (by omega) hiv2] at hb habs
      dsimp only at hb habs; obtain rfl : jv = ju + 1 := by omega
      push_cast at habs
      refine hback iu iv ju (by omega) hu_eq hv_eq ?_
      rw [← abs_neg]; convert habs using 2; ring

/-- Poset isomorphism $\chi : P(s, k) \simeq_o P'(s, k)$ between `CorePoset s k` and
`CoordPoset s k` (for $1 \le s$ and $1 \le k$). -/
noncomputable def chiOrderIso (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    CorePoset s k ≃o CoordPoset s k := by
  classical
  let f : CorePoset s k → CoordPoset s k :=
    fun u ↦ ⟨chiMap s k u.val, chiMap_mem_coordPosetSet u.mem⟩
  have hf_inj : Function.Injective f := fun u v huv ↦ CorePoset.ext <| by
    have hpt : chiMap s k u.val = chiMap s k v.val := congrArg CoordPoset.pt huv
    rcases mem_corePosetSet_iff.mp u.mem with huL | huR <;>
      rcases mem_corePosetSet_iff.mp v.mem with hvL | hvR
    · obtain ⟨ju, _, iu, hiu1, hiu2, hu_eq⟩ := mem_leftCoreSet_iff_le.mp huL
      obtain ⟨jv, _, iv, hiv1, hiv2, hv_eq⟩ := mem_leftCoreSet_iff_le.mp hvL
      rw [hu_eq, hv_eq, chiMap_of_left (by omega) hiu2, chiMap_of_left (by omega) hiv2,
        Prod.mk.injEq] at hpt
      obtain rfl : ju = jv := by exact_mod_cast hpt.2
      obtain rfl : iu = iv := Nat.cast_injective (by linarith [hpt.1] : (iu : ℚ) = iv)
      exact hu_eq.trans hv_eq.symm
    · have h1 := snd_nonneg_of_mem_leftCoordSet (chiMap_mem_leftCoordSet huL)
      rw [hpt] at h1; exact False.elim ((snd_neg_of_mem_rightCoordSet
        (chiMap_mem_rightCoordSet hvR)).not_ge h1)
    · have h1 := snd_neg_of_mem_rightCoordSet (chiMap_mem_rightCoordSet huR)
      rw [hpt] at h1; exact False.elim (h1.not_ge (snd_nonneg_of_mem_leftCoordSet
        (chiMap_mem_leftCoordSet hvL)))
    · obtain ⟨ju, _, iu, hiu1, hiu2, hu_eq⟩ := mem_rightCoreSet_iff_le.mp huR
      obtain ⟨jv, _, iv, hiv1, hiv2, hv_eq⟩ := mem_rightCoreSet_iff_le.mp hvR
      rw [hu_eq, hv_eq, chiMap_of_right (by omega) hiu2, chiMap_of_right (by omega) hiv2,
        Prod.mk.injEq] at hpt
      obtain rfl : ju = jv := by omega
      obtain rfl : iu = iv := Nat.cast_injective (by linarith [hpt.1] : (iu : ℚ) = iv)
      exact hu_eq.trans hv_eq.symm
  have hf_surj : Function.Surjective f := fun q ↦
    (mem_coordPosetSet_iff.mp q.mem).elim
      (fun hqL ↦ let ⟨j, hj, i, hi1, hi2, hq_eq⟩ := mem_leftCoordSet_iff_le.mp hqL
        ⟨⟨2 * i - 1 + 2 * s * j, mem_corePosetSet_iff.mpr
          (Or.inl (mem_leftCoreSet_iff_le.mpr ⟨j, hj, i, hi1, hi2, rfl⟩))⟩,
          CoordPoset.ext (by dsimp [f]; rw [chiMap_of_left (by omega) hi2, hq_eq])⟩)
      (fun hqR ↦ let ⟨j, hj, i, hi1, hi2, hq_eq⟩ := mem_rightCoordSet_iff_le.mp hqR
        ⟨⟨2 * i - 1 + 2 * s * j, mem_corePosetSet_iff.mpr
          (Or.inr (mem_rightCoreSet_iff_le.mpr ⟨j, hj, i, hi1, hi2, rfl⟩))⟩,
          CoordPoset.ext (by dsimp [f]; rw [chiMap_of_right (by omega) hi2, hq_eq])⟩)
  refine { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, map_rel_iff' := fun {u v} ↦ ?_ }
  change f u ≤ f v ↔ u ≤ v
  refine ⟨fun hcoord_le ↦ ?_, fun hcore_le ↦ ?_⟩
  · rw [coordPoset_le_iff] at hcoord_le
    have hgen : ∀ a b, Relation.ReflTransGen (CoordStep s k) a b →
        ∀ u' v', f u' = a → f v' = b → u' ≤ v' := fun a b hab ↦ by
      induction hab with
      | refl => intro u' v' hu' hv'; exact (hf_inj (hu'.trans hv'.symm)) ▸ le_rfl
      | @tail c d _ hcd ih =>
        intro u' v' hu' hv'; obtain ⟨w, rfl⟩ := hf_surj c
        have hwv : CoordStep s k (f w) (f v') := by rwa [hv']
        exact (ih u' w hu' rfl).trans (.single ((coreStep_iff_coordStep_chi hs hk w v').mpr hwv))
    exact hgen (f u) (f v) hcoord_le u v rfl rfl
  · rw [corePoset_le_iff] at hcore_le; induction hcore_le with
    | refl => exact le_rfl
    | @tail w z _ hwz ih => exact ih.trans (.single ((coreStep_iff_coordStep_chi hs hk w z).mp hwz))

/-- Point evaluation of `chiOrderIso`. -/
@[simp, grind =]
theorem chiOrderIso_pt {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (u : CorePoset s k) :
    (chiOrderIso s k hs hk u).pt = chiMap s k u.val := rfl

/-- Pushforward of a `LowerSet` along an order isomorphism `e : α ≃o β`. -/
def mapLowerSet {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) (I : LowerSet α) :
    LowerSet β := ⟨e.symm ⁻¹' (I : Set α), fun _ _ hab hb ↦ I.lower (e.symm.monotone hab) hb⟩

/-- Membership characterization for `mapLowerSet`. -/
@[simp, grind =]
theorem mem_mapLowerSet_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    (I : LowerSet α) (b : β) : b ∈ mapLowerSet e I ↔ e.symm b ∈ I := Iff.rfl

/-- `chiOrderIso` preserves niceness of order ideals in both directions. -/
theorem isNiceCoreIdeal_iff_mapLowerSet {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (I : LowerSet (CorePoset s k)) :
    IsNiceCoreIdeal I ↔ IsNiceCoordIdeal (mapLowerSet (chiOrderIso s k hs hk) I) := by
  let e := chiOrderIso s k hs hk
  rw [isNiceCoreIdeal_iff, isNiceCoordIdeal_iff]; constructor
  · intro hnice u' hu' v' hv' hu0 hv1 habs
    let u := e.symm u'; let v := e.symm v'
    have hu_pt : chiMap s k u.val = u'.pt :=
      (chiOrderIso_pt hs hk u).symm.trans (congrArg CoordPoset.pt (e.apply_symm_apply u'))
    have hv_pt : chiMap s k v.val = v'.pt :=
      (chiOrderIso_pt hs hk v).symm.trans (congrArg CoordPoset.pt (e.apply_symm_apply v'))
    rw [← hu_pt] at hu0 habs; rw [← hv_pt] at hv1 habs
    have huL : u.val ∈ leftCoreSet s k := (mem_corePosetSet_iff.mp u.mem).elim id fun h ↦ by
      have := snd_neg_of_mem_rightCoordSet (chiMap_mem_rightCoordSet h); omega
    have hvR : v.val ∈ rightCoreSet s k := (mem_corePosetSet_iff.mp v.mem).elim (fun h ↦ by
      have := snd_nonneg_of_mem_leftCoordSet (chiMap_mem_leftCoordSet h); omega) id
    obtain ⟨ju, _, iu, hiu1, hiu2, hu_eq⟩ := mem_leftCoreSet_iff_le.mp huL
    obtain ⟨jv, _, iv, hiv1, hiv2, hv_eq⟩ := mem_rightCoreSet_iff_le.mp hvR
    rw [hu_eq, chiMap_of_left (by omega) hiu2] at hu0 habs
    rw [hv_eq, chiMap_of_right (by omega) hiv2] at hv1 habs
    dsimp only at hu0 hv1 habs
    obtain rfl : ju = 0 := by omega
    obtain rfl : jv = 0 := by omega
    push_cast at habs; obtain ⟨_, _⟩ := abs_le.mp habs
    have : s + 1 ≤ iu + iv := by exact_mod_cast (show (s : ℚ) + 1 ≤ iu + iv by linarith)
    have : iu + iv ≤ s + 1 + k := by exact_mod_cast (show (iu : ℚ) + iv ≤ s + 1 + k by linarith)
    exact hnice u hu' v hv' ⟨iu + iv - (s + 1), by omega, by rw [hu_eq, hv_eq]; omega⟩
  · intro hnice u huI v hvI ⟨t, htk, hsum⟩
    have hj0L : ∀ w : CorePoset s k, w.val < 2 * s + 2 * k → w.val ∈ leftCoreSet s k →
        ∃ i, 1 ≤ i ∧ i ≤ s / 2 ∧ w.val = 2 * i - 1 + 2 * s * 0 := fun w hw hwL ↦ by
      obtain ⟨j, _, i, hi1, hi2, hw_eq⟩ := mem_leftCoreSet_iff_le.mp hwL
      rcases eq_or_ne j 0 with rfl | hj0; · exact ⟨i, by omega, hi2, hw_eq⟩
      have := Nat.mul_le_mul_right k (Nat.pos_of_ne_zero hj0)
      have := Nat.le_mul_of_pos_right (2 * s) (Nat.pos_of_ne_zero hj0); omega
    have hj0R : ∀ w : CorePoset s k, w.val < 2 * s + 2 * k → w.val ∈ rightCoreSet s k →
        ∃ i, (s + k + 1) / 2 + 1 ≤ i ∧ i ≤ s ∧ w.val = 2 * i - 1 + 2 * s * 0 := fun w hw hwR ↦ by
      obtain ⟨j, _, i, hi1, hi2, hw_eq⟩ := mem_rightCoreSet_iff_le.mp hwR
      rcases eq_or_ne j 0 with rfl | hj0; · exact ⟨i, by omega, hi2, hw_eq⟩
      have := Nat.mul_le_mul_right k (Nat.pos_of_ne_zero hj0)
      have := Nat.le_mul_of_pos_right (2 * s) (Nat.pos_of_ne_zero hj0); omega
    have hpair : ∀ x y : CorePoset s k, x ∈ I → y ∈ I → x.val + y.val = 2 * s + 2 * t →
        x.val ∈ leftCoreSet s k → y.val ∈ rightCoreSet s k → False := by
      intro x y hxI hyI hxy hxL hyR
      obtain ⟨ix, hix1, hix2, hx_eq⟩ := hj0L x (by have := y.pos; omega) hxL
      obtain ⟨iy, hiy1, hiy2, hy_eq⟩ := hj0R y (by have := x.pos; omega) hyR
      refine hnice (e x) (by simpa [e] using hxI) (e y) (by simpa [e] using hyI) ?_ ?_ ?_
      · rw [chiOrderIso_pt, hx_eq, chiMap_of_left hix1 hix2]; rfl
      · rw [chiOrderIso_pt, hy_eq, chiMap_of_right hiy1 hiy2]; rfl
      · rw [chiOrderIso_pt, chiOrderIso_pt, hx_eq, hy_eq,
          chiMap_of_left hix1 hix2, chiMap_of_right hiy1 hiy2]; dsimp only
        have : (ix : ℚ) + iy = s + 1 + t := by exact_mod_cast (show ix + iy = s + 1 + t by omega)
        have : (0 : ℚ) ≤ t := Nat.cast_nonneg t; have : (t : ℚ) ≤ k := Nat.cast_le.mpr htk
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases mem_corePosetSet_iff.mp u.mem with huL | huR <;>
      rcases mem_corePosetSet_iff.mp v.mem with hvL | hvR
    · obtain ⟨_, _, _, _⟩ := hj0L u (by have := v.pos; omega) huL
      obtain ⟨_, _, _, _⟩ := hj0L v (by have := u.pos; omega) hvL; omega
    · exact hpair u v huI hvI hsum huL hvR
    · exact hpair v u hvI huI (by omega) hvL huR
    · obtain ⟨_, _, _, _⟩ := hj0R u (by have := v.pos; omega) huR
      obtain ⟨_, _, _, _⟩ := hj0R v (by have := u.pos; omega) hvR; omega

/-- Canonical bijection between nice order ideals of `CorePoset s k` and nice order ideals of
`CoordPoset s k` ($J(P'(s, k))$) for $1 \le s$ and $1 \le k$. -/
noncomputable def niceCoreIdealEquivNiceCoordIdeal (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    NiceCoreIdeal s k ≃ NiceCoordIdeal s k where
  toFun I := ⟨mapLowerSet (chiOrderIso s k hs hk) I.1,
    (isNiceCoreIdeal_iff_mapLowerSet hs hk I.1).mp I.2⟩
  invFun J := ⟨mapLowerSet (chiOrderIso s k hs hk).symm J.1, by
    rw [isNiceCoreIdeal_iff_mapLowerSet hs hk]; convert J.2 using 1; ext p; simp⟩
  left_inv I := by apply Subtype.ext; ext u; simp
  right_inv J := by apply Subtype.ext; ext p; simp

/-- Membership characterization for `niceCoreIdealEquivNiceCoordIdeal`. -/
@[simp, grind =]
theorem mem_niceCoreIdealEquivNiceCoordIdeal_iff {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (I : NiceCoreIdeal s k) (u : CorePoset s k) :
    chiOrderIso s k hs hk u ∈ (niceCoreIdealEquivNiceCoordIdeal s k hs hk I).1 ↔ u ∈ I.1 := by
  simp [niceCoreIdealEquivNiceCoordIdeal]

/-- Composed bijection between `SelfConjugateCoreDiagram s k` and `NiceCoordIdeal s k`. -/
noncomputable def selfConjugateCoreDiagramEquivNiceCoordIdeal (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    SelfConjugateCoreDiagram s k ≃ NiceCoordIdeal s k :=
  (selfConjugateCoreDiagramEquivNiceCoreIdeal s k hs hk).trans
    (niceCoreIdealEquivNiceCoordIdeal s k hs hk)

/-- Composed bijection between `SelfConjugateCorePartition s k` and `NiceCoordIdeal s k`. -/
noncomputable def selfConjugateCorePartitionEquivNiceCoordIdeal (s k : ℕ)
    (hs : 1 ≤ s) (hk : 1 ≤ k) :
    SelfConjugateCorePartition s k ≃ NiceCoordIdeal s k :=
  (selfConjugateCorePartitionEquivNiceCoreIdeal s k hs hk).trans
    (niceCoreIdealEquivNiceCoordIdeal s k hs hk)

/-! ### Even-Width Shift Invariance $P'(2m, 2k) = P'(2m + 1, 2k)$ and Counterexample -/

/-- Even-width left coordinate identity $L'(2m, 2k) = L'(2m + 1, 2k)$. -/
theorem leftCoordSet_two_mul_eq_two_mul_add_one (m k : ℕ) :
    leftCoordSet (2 * m) (2 * k) = leftCoordSet (2 * m + 1) (2 * k) := by
  simp only [leftCoordSet_def, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]

/-- Even-width right coordinate identity $R'(2m, 2k) = R'(2m + 1, 2k)$. -/
theorem rightCoordSet_two_mul_eq_two_mul_add_one (m k : ℕ) :
    rightCoordSet (2 * m) (2 * k) = rightCoordSet (2 * m + 1) (2 * k) := by
  ext p; rw [mem_rightCoordSet_iff_le, mem_rightCoordSet_iff_le,
    show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega,
    show (2 * m + 2 * k + 1) / 2 = m + k by omega,
    show (2 * m + 1 + 2 * k + 1) / 2 = m + k + 1 by omega]
  exact ⟨fun ⟨j, hj, i, hi1, hi2, hp⟩ ↦
      ⟨j, hj, i + 1, by omega, by omega, by subst hp; push_cast; ring_nf⟩,
    fun ⟨j, hj, i', hi1, hi2, hp⟩ ↦ ⟨j, hj, i' - 1, by omega, by omega,
      by subst hp; rw [Nat.cast_sub (by omega : 1 ≤ i')]; push_cast; ring_nf⟩⟩

/-- Even-width coordinate poset set identity $P'(2m, 2k) = P'(2m + 1, 2k)$. -/
theorem coordPosetSet_two_mul_eq_two_mul_add_one (m k : ℕ) :
    coordPosetSet (2 * m) (2 * k) = coordPosetSet (2 * m + 1) (2 * k) := by
  rw [coordPosetSet_def, coordPosetSet_def, leftCoordSet_two_mul_eq_two_mul_add_one,
    rightCoordSet_two_mul_eq_two_mul_add_one]

/-- Odd-width right coordinate identity $R'(2m + 2, 2k + 1) = R'(2m + 1, 2k + 1)$. -/
theorem rightCoordSet_two_mul_add_two_odd (m k : ℕ) :
    rightCoordSet (2 * m + 2) (2 * k + 1) = rightCoordSet (2 * m + 1) (2 * k + 1) := by
  ext p; rw [mem_rightCoordSet_iff_le, mem_rightCoordSet_iff_le,
    show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
    show (2 * m + 2 + (2 * k + 1) + 1) / 2 = m + k + 2 by omega,
    show (2 * m + 1 + (2 * k + 1) + 1) / 2 = m + k + 1 by omega]
  refine ⟨fun ⟨j, _, i, hi1, hi2, hp⟩ ↦ ?_, fun ⟨j, hj, i', hi1, hi2, hp⟩ ↦ ?_⟩
  · subst hp; have := Nat.le_mul_of_pos_right j (by omega : 0 < 2 * k + 1)
    exact ⟨j, by omega, i - 1, by omega, by omega,
      by rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring_nf⟩
  · subst hp; exact ⟨j, by omega, i' + 1, by omega, by omega, by push_cast; ring_nf⟩

/-- Order isomorphism `CoordPoset (2 * m) (2 * k) ≃o CoordPoset (2 * m + 1) (2 * k)`. -/
def coordPosetEvenOrderIsoOdd (m k : ℕ) :
    CoordPoset (2 * m) (2 * k) ≃o CoordPoset (2 * m + 1) (2 * k) where
  toFun u := ⟨u.pt, coordPosetSet_two_mul_eq_two_mul_add_one m k ▸ u.mem⟩
  invFun v := ⟨v.pt, (coordPosetSet_two_mul_eq_two_mul_add_one m k).symm ▸ v.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    have hmap : ∀ {s₁ s₂ : ℕ} (f : CoordPoset s₁ (2 * k) → CoordPoset s₂ (2 * k)),
        (∀ x, (f x).pt = x.pt) → ∀ a b, a ≤ b → f a ≤ f b := fun f hpt a b hab ↦ by
      rw [coordPoset_le_iff] at hab ⊢
      induction hab with
      | refl => exact .refl
      | @tail c d _ hstep ih =>
        refine ih.trans (.single ?_)
        rw [coordStep_iff_snd, hpt, hpt]; exact coordStep_iff_snd.mp hstep
    intro u v
    let f : CoordPoset (2 * m) (2 * k) → CoordPoset (2 * m + 1) (2 * k) :=
      fun x ↦ ⟨x.pt, coordPosetSet_two_mul_eq_two_mul_add_one m k ▸ x.mem⟩
    let g : CoordPoset (2 * m + 1) (2 * k) → CoordPoset (2 * m) (2 * k) :=
      fun y ↦ ⟨y.pt, (coordPosetSet_two_mul_eq_two_mul_add_one m k).symm ▸ y.mem⟩
    change f u ≤ f v ↔ u ≤ v
    exact ⟨hmap g (fun _ ↦ rfl) (f u) (f v), hmap f (fun _ ↦ rfl) u v⟩

/-- Point preservation of `coordPosetEvenOrderIsoOdd`. -/
@[simp, grind =]
theorem coordPosetEvenOrderIsoOdd_pt (m k : ℕ) (u : CoordPoset (2 * m) (2 * k)) :
    (coordPosetEvenOrderIsoOdd m k u).pt = u.pt := rfl

/-- Bijection $J(P'(2m, 2k)) \simeq J(P'(2m + 1, 2k))$ between nice coordinate order ideals. -/
def niceCoordIdealEvenEquivOdd (m k : ℕ) :
    NiceCoordIdeal (2 * m) (2 * k) ≃ NiceCoordIdeal (2 * m + 1) (2 * k) where
  toFun I := ⟨mapLowerSet (coordPosetEvenOrderIsoOdd m k) I.1,
    isNiceCoordIdeal_iff.mpr fun u hu v hv hu0 hv1 ↦
      isNiceCoordIdeal_iff.mp I.2 ((coordPosetEvenOrderIsoOdd m k).symm u)
        (mem_mapLowerSet_iff _ _ _ |>.mp hu) ((coordPosetEvenOrderIsoOdd m k).symm v)
        (mem_mapLowerSet_iff _ _ _ |>.mp hv) hu0 hv1⟩
  invFun J := ⟨mapLowerSet (coordPosetEvenOrderIsoOdd m k).symm J.1,
    isNiceCoordIdeal_iff.mpr fun u hu v hv hu0 hv1 ↦
      isNiceCoordIdeal_iff.mp J.2 (coordPosetEvenOrderIsoOdd m k u)
        (mem_mapLowerSet_iff _ _ _ |>.mp hu) (coordPosetEvenOrderIsoOdd m k v)
        (mem_mapLowerSet_iff _ _ _ |>.mp hv) hu0 hv1⟩
  left_inv I := by apply Subtype.ext; ext u; simp
  right_inv J := by apply Subtype.ext; ext v; simp

/-- Membership characterization for `niceCoordIdealEvenEquivOdd`. -/
@[simp, grind =]
theorem mem_niceCoordIdealEvenEquivOdd_iff (m k : ℕ) (I : NiceCoordIdeal (2 * m) (2 * k))
    (u : CoordPoset (2 * m) (2 * k)) :
    coordPosetEvenOrderIsoOdd m k u ∈ (niceCoordIdealEvenEquivOdd m k I).1 ↔ u ∈ I.1 := by
  simp [niceCoordIdealEvenEquivOdd]

/-- Bijection between self-conjugate $(2m, \ldots, 2m + 2k)$-core and
$(2m + 1, \ldots, 2m + 2k + 1)$-core Young diagrams for $1 \le m$ and $1 \le k$. -/
noncomputable def selfConjugateCoreDiagramEvenEquivOdd (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    SelfConjugateCoreDiagram (2 * m) (2 * k) ≃ SelfConjugateCoreDiagram (2 * m + 1) (2 * k) :=
  (selfConjugateCoreDiagramEquivNiceCoordIdeal (2 * m) (2 * k) (by omega) (by omega)).trans <|
    (niceCoordIdealEvenEquivOdd m k).trans <|
      (selfConjugateCoreDiagramEquivNiceCoordIdeal (2 * m + 1) (2 * k) (by omega) (by omega)).symm

/-- Bijection between self-conjugate $(2m, \ldots, 2m + 2k)$-core and
$(2m + 1, \ldots, 2m + 2k + 1)$-core integer partitions for $1 \le m$ and $1 \le k$. -/
noncomputable def selfConjugateCorePartitionEvenEquivOdd (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    SelfConjugateCorePartition (2 * m) (2 * k) ≃ SelfConjugateCorePartition (2 * m + 1) (2 * k) :=
  (selfConjugateCorePartitionEquivDiagram (2 * m) (2 * k)).trans <|
    (selfConjugateCoreDiagramEvenEquivOdd m k hm hk).trans <|
      (selfConjugateCorePartitionEquivDiagram (2 * m + 1) (2 * k)).symm

/-- `NiceCoreIdeal 2 1` has cardinality $2$ ($\emptyset$ and $\{1\}$). -/
theorem card_niceCoreIdeal_two_one : Fintype.card (NiceCoreIdeal 2 1) = 2 := by
  rw [card_niceCoreIdeal_eq]; decide

/-- `NiceCoreIdeal 3 1` has cardinality $3$ ($\emptyset$, $\{1\}$, and $\{5\}$). -/
theorem card_niceCoreIdeal_three_one : Fintype.card (NiceCoreIdeal 3 1) = 3 := by
  rw [card_niceCoreIdeal_eq]; decide

/-- There are $2$ self-conjugate $(2, 3)$-core Young diagrams. -/
theorem natCard_selfConjugateCoreDiagram_two_one : Nat.card (SelfConjugateCoreDiagram 2 1) = 2 := by
  rw [Nat.card_congr (selfConjugateCoreDiagramEquivNiceCoreIdeal 2 1 (by decide) (by decide)),
    Nat.card_eq_fintype_card, card_niceCoreIdeal_two_one]

/-- There are $3$ self-conjugate $(3, 4)$-core Young diagrams. -/
theorem natCard_selfConjugateCoreDiagram_three_one :
    Nat.card (SelfConjugateCoreDiagram 3 1) = 3 := by
  rw [Nat.card_congr (selfConjugateCoreDiagramEquivNiceCoreIdeal 3 1 (by decide) (by decide)),
    Nat.card_eq_fintype_card, card_niceCoreIdeal_three_one]

/-- Counterexample at $m = 1, k = 1$ to the undoubled shift statement ($2$ vs $3$ cores). -/
theorem mainth2_as_stated_counterexample :
    Fintype.card (NiceCoreIdeal 2 1) = 2 ∧ Fintype.card (NiceCoreIdeal 3 1) = 3 ∧
      IsEmpty (SelfConjugateCoreDiagram 2 1 ≃ SelfConjugateCoreDiagram 3 1) ∧
      IsEmpty (SelfConjugateCorePartition 2 1 ≃ SelfConjugateCorePartition 3 1) := by
  refine ⟨card_niceCoreIdeal_two_one, card_niceCoreIdeal_three_one, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have h := Nat.card_congr e
    rw [natCard_selfConjugateCoreDiagram_two_one, natCard_selfConjugateCoreDiagram_three_one] at h
    omega
  · have h := Nat.card_congr ((selfConjugateCorePartitionEquivDiagram 2 1).symm.trans <|
        e.trans (selfConjugateCorePartitionEquivDiagram 3 1))
    rw [natCard_selfConjugateCoreDiagram_two_one, natCard_selfConjugateCoreDiagram_three_one] at h
    omega

/-! ### Self-Conjugate Partition $(5, 3, 3, 1, 1)$ Witness -/

/-- Witness for the self-conjugate partition $\lambda = (5, 3, 3, 1, 1)$ of $13$ with main diagonal
hook lengths $\{9, 3, 1\}$. -/
theorem exists_partition_five_three_three_one_one :
    ∃ p : Nat.Partition 13, p.parts = {5, 3, 3, 1, 1} ∧ p.IsSelfConjugate ∧
      (YoungDiagram.ofPartition p).mainDiagHooks = {9, 3, 1} ∧
      (List.range 5).map (YoungDiagram.ofPartition p).rowLen = [5, 3, 3, 1, 1] := by
  let p : Nat.Partition 13 := ⟨{5, 3, 3, 1, 1}, by intro a ha; simp at ha; omega, by decide⟩
  have hsort : p.parts.sort (· ≥ ·) = [5, 3, 3, 1, 1] := by
    change (([5, 3, 3, 1, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = [5, 3, 3, 1, 1]
    rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (by decide)
  have hrow : ∀ i, (YoungDiagram.ofPartition p).rowLen i = ([5, 3, 3, 1, 1] : List ℕ).getD i 0 :=
    fun i ↦ by rw [YoungDiagram.rowLen_ofPartition, hsort]
  have hsc : (YoungDiagram.ofPartition p).IsSelfConjugate := by
    rw [YoungDiagram.isSelfConjugate_iff, YoungDiagram.ext_iff, Finset.ext_iff]; intro ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
    dsimp only [Prod.swap]
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hrow i, hrow j]
    rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j <;> simp
  have hdur : (YoungDiagram.ofPartition p).durfee = 3 := by
    have h1 : ¬ (3 < (YoungDiagram.ofPartition p).durfee) := by
      rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen, hrow 3]; decide
    have h2 : 2 < (YoungDiagram.ofPartition p).durfee := by
      rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen, hrow 2]; decide
    omega
  have hmd : (YoungDiagram.ofPartition p).mainDiagHooks = {9, 3, 1} := by
    have hm : ∀ i < 3, (YoungDiagram.ofPartition p).mainDiagHook i =
        2 * (([5, 3, 3, 1, 1] : List ℕ).getD i 0 - i - 1) + 1 := fun i hi ↦ by
      have := hsc.mainDiagHook_add_two_mul_add_one (hdur ▸ hi); rw [hrow i] at this; omega
    rw [YoungDiagram.mainDiagHooks_def, hdur, show Finset.range 3 = {0, 1, 2} by decide,
      Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      hm 0 (by decide), hm 1 (by decide), hm 2 (by decide)]; decide
  exact ⟨p, rfl, Nat.Partition.isSelfConjugate_iff_ofPartition.mpr hsc, hmd,
    by simp [List.range_succ, hrow]⟩

end Papers.arxiv_1905_00570

end
