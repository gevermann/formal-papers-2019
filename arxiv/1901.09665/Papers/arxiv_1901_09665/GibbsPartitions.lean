module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Cerquetti, "Exact Good-Turing
   characterization of the two-parameter Poisson-Dirichlet superpopulation model",
   arXiv:1901.09665, https://arxiv.org/abs/1901.09665. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gibbs-Type Exchangeable Partitions, Generalized Stirling Numbers, and Poisson-Dirichlet Weights

This module formalizes under standard Lean axioms the combinatorial and algebraic theory of
Gibbs-type exchangeable partition probability functions (EPPFs), generalized Stirling numbers
$S_{n, k}^{-1, -\alpha}$ of parameters $(-1, -\alpha)$, falling factorial moments of block-size
multiplicity counts, and the two-parameter Poisson-Dirichlet $(\alpha, \theta)$ Gibbs weight
characterization used in Annalisa Cerquetti's `arXiv:1901.09665v1`.

## Main declarations

* `Papers.arxiv_1901_09665.ascStepFactorial`: step rising factorial
  $(x)_{k \uparrow \alpha} = \prod_{i=0}^{k-1} (x + i \alpha)$.
* `Papers.arxiv_1901_09665.genStirlingNegOne`: generalized Stirling number
  $S_{n, k}^{-1, -\alpha}$ defined by its triangular recurrence.
* `Papers.arxiv_1901_09665.eval_ascPochhammer_eq_sum_genStirlingNegOne`: Hsu–Shiue rising
  factorial basis expansion $(t)_n = \sum_{k=0}^n S_{n, k}^{-1, -\alpha} (t)_{k \uparrow \alpha}$.
* `Papers.arxiv_1901_09665.sum_finpartition_ascPochhammer_eq_genStirlingNegOne`: sum over
  $k$-block partitions `π : Finpartition S` of $\prod_{B \in \pi} (1 - \alpha)_{|B| - 1}$ equals
  $S_{|S|, k}^{-1, -\alpha}$.
* `Papers.arxiv_1901_09665.IsGibbsWeights`, `Papers.arxiv_1901_09665.gibbsEPPF`: Gnedin–Pitman
  Gibbs weight families $(\alpha, V)$ and the induced exchangeable partition probability function
  on `Finpartition S`, together with normalization (`sum_gibbsEPPF_eq_one`) and sequential
  old-species / new-species prediction rules (`gibbsOldSpeciesProb`, `gibbsNewSpeciesProb`).
* `Papers.arxiv_1901_09665.partitionBlockSizeCount`,
  `Papers.arxiv_1901_09665.sum_gibbsEPPF_mul_descFactorial_partitionBlockSizeCount`:
  block-size multiplicity count $C_{l, n}(\pi)$ and Cerquetti's formula for the $r$-th falling
  factorial moment $\mathbb{E}_{\alpha, V}[(C_{l, n})_{[r]}]$, specialized to $r = 1$
  (`sum_gibbsEPPF_mul_partitionBlockSizeCount`) and to the expected number of blocks
  (`sum_gibbsEPPF_mul_parts_card`), plus the Good–Turing combinatorial cancellation identity
  (`gibbsGoodTuringCombinatorialRatio`).
* `Papers.arxiv_1901_09665.pdGibbsWeight`, `Papers.arxiv_1901_09665.IsPDParameter`,
  `Papers.arxiv_1901_09665.eq_pdGibbsWeight_of_isGibbsWeights_mul_div`: two-parameter
  Poisson-Dirichlet $(\alpha, \theta)$ Gibbs weights, closed-form Stirling evaluation
  (`sum_pdGibbsWeight_mul_genStirlingNegOne`), and the Gnedin–Pitman product-form characterization
  of `PD(α, θ)` among Gibbs weight arrays.

## Source correspondence

* Section 1.1 (`main.tex`, lines 160–205):
  - Gibbs EPPF and backward recursion (Eqs. (10)–(11), lines 170–179): `IsGibbsWeights`,
    `gibbsEPPF`, `sum_gibbsEPPF_eq_one`, `gibbsOldSpeciesProb`, `gibbsNewSpeciesProb`,
    `gibbsEPPF_finpartitionInsertBlock_div`, `gibbsEPPF_finpartitionInsertSingleton_div`,
    `sum_gibbsOldSpeciesProb_add_new_eq_one`.
  - Falling factorial moment of $C_{l, n}$ (Eq. (12), line 184):
    `sum_gibbsEPPF_mul_descFactorial_partitionBlockSizeCount`.
  - Eq. (13) (line 191): `sum_gibbsEPPF_mul_partitionBlockSizeCount`.
  - Eq. (14) (line 202): `sum_gibbsEPPF_mul_parts_card`.
* Section 3 (`main.tex`, lines 265–308):
  - Eq. (19) combinatorial ratio step: `gibbsGoodTuringCombinatorialRatio`.
  - Eq. (21) (line 286) and product-form characterization (line 288):
    `pdGibbsWeight`, `IsPDParameter`, `IsPDParameter.isGibbsWeights`,
    `eq_pdGibbsWeight_of_isGibbsWeights_mul_div`, `isPDParameter_of_isGibbsWeights_mul_div`.
  - Eqs. (22)–(23) algebraic identities (lines 299–307):
    `sum_pdGibbsWeight_mul_genStirlingNegOne`, `gibbsOldSpeciesProb_pdGibbsWeight`,
    `sum_pdGibbsWeight_succ_div_eq`.
-/

public section

namespace Papers.arxiv_1901_09665

/-! ### 1. Step rising factorials and generalized Stirling numbers -/

/-- The step rising factorial $(x)_{k \uparrow \alpha} = \prod_{i=0}^{k-1} (x + i \alpha)$. -/
def ascStepFactorial (x α : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (x + (i : ℝ) * α)

@[grind =]
theorem ascStepFactorial_def (x α : ℝ) (k : ℕ) :
    ascStepFactorial x α k = ∏ i ∈ Finset.range k, (x + (i : ℝ) * α) := by
  rfl

@[simp, grind =]
theorem ascStepFactorial_zero (x α : ℝ) : ascStepFactorial x α 0 = 1 := by
  simp [ascStepFactorial]

@[simp, grind =]
theorem ascStepFactorial_succ (x α : ℝ) (k : ℕ) :
    ascStepFactorial x α (k + 1) = ascStepFactorial x α k * (x + (k : ℝ) * α) := by
  rw [ascStepFactorial, Finset.prod_range_succ, ascStepFactorial]

/-- At $k = 1$, the step rising factorial equals $x$. -/
theorem ascStepFactorial_one (x α : ℝ) : ascStepFactorial x α 1 = x := by
  simp

@[simp, grind =]
theorem ascStepFactorial_one_right (x : ℝ) (k : ℕ) :
    ascStepFactorial x 1 k = (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascStepFactorial_succ, ih, ascPochhammer_succ_eval, mul_one]

/-- For step $\alpha = 0$, the step rising factorial reduces to the ordinary power $x^k$. -/
theorem ascStepFactorial_zero_right (x : ℝ) (k : ℕ) :
    ascStepFactorial x 0 k = x ^ k := by
  simp [ascStepFactorial]

/-- Nonnegativity of $(x)_{k \uparrow \alpha}$ when all linear factors $x + i \alpha$ are
nonnegative. -/
theorem ascStepFactorial_nonneg {x α : ℝ} {k : ℕ}
    (h : ∀ i < k, 0 ≤ x + (i : ℝ) * α) : 0 ≤ ascStepFactorial x α k :=
  Finset.prod_nonneg fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- Strict positivity of $(x)_{k \uparrow \alpha}$ when all linear factors $x + i \alpha$ for
$i < k$ are strictly positive. -/
theorem ascStepFactorial_pos {x α : ℝ} {k : ℕ}
    (h : ∀ i < k, 0 < x + (i : ℝ) * α) : 0 < ascStepFactorial x α k :=
  Finset.prod_pos fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- Strict positivity of $(x)_{k \uparrow \alpha}$ when $0 < x$ and $0 \le \alpha$. -/
theorem ascStepFactorial_pos_of_nonneg {x α : ℝ} (hx : 0 < x) (hα : 0 ≤ α) (k : ℕ) :
    0 < ascStepFactorial x α k :=
  ascStepFactorial_pos fun i _ ↦ by
    have hi : 0 ≤ (i : ℝ) * α := mul_nonneg (Nat.cast_nonneg i) hα
    linarith

/-- Generalized Stirling number $S_{n, k}^{-1, -\alpha}$ of parameters $(-1, -\alpha)$, defined
by the triangular recurrence $S_{0, 0} = 1$, $S_{0, k+1} = S_{n+1, 0} = 0$, and
$S_{n+1, k+1} = S_{n, k} + (n - (k + 1)\alpha) S_{n, k+1}$. -/
def genStirlingNegOne (α : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      genStirlingNegOne α n k + ((n : ℝ) - (k + 1 : ℝ) * α) * genStirlingNegOne α n (k + 1)

@[simp, grind =]
theorem genStirlingNegOne_zero_zero (α : ℝ) : genStirlingNegOne α 0 0 = 1 := by
  rfl

@[simp, grind =]
theorem genStirlingNegOne_zero_succ (α : ℝ) (k : ℕ) :
    genStirlingNegOne α 0 (k + 1) = 0 := by
  rfl

@[simp, grind =]
theorem genStirlingNegOne_succ_zero (α : ℝ) (n : ℕ) :
    genStirlingNegOne α (n + 1) 0 = 0 := by
  rfl

@[simp, grind =]
theorem genStirlingNegOne_succ_succ (α : ℝ) (n k : ℕ) :
    genStirlingNegOne α (n + 1) (k + 1) =
      genStirlingNegOne α n k + ((n : ℝ) - (k + 1 : ℝ) * α) * genStirlingNegOne α n (k + 1) := by
  rfl

/-- Above the main diagonal ($n < k$), the generalized Stirling number $S_{n, k}^{-1, -\alpha}$
vanishes. -/
theorem genStirlingNegOne_eq_zero_of_lt {α : ℝ} {n k : ℕ} (h : n < k) :
    genStirlingNegOne α n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    simp
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    have hnk : n < k := Nat.lt_of_succ_lt_succ h
    rw [genStirlingNegOne_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk)]
    ring

/-- On the main diagonal, $S_{n, n}^{-1, -\alpha} = 1$. -/
theorem genStirlingNegOne_self (α : ℝ) (n : ℕ) : genStirlingNegOne α n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genStirlingNegOne_succ_succ, ih, genStirlingNegOne_eq_zero_of_lt (Nat.lt_succ_self n)]
    ring

/-- For $\alpha < 1$, all generalized Stirling numbers $S_{n, k}^{-1, -\alpha}$ are nonnegative. -/
theorem genStirlingNegOne_nonneg {α : ℝ} (hα : α < 1) (n k : ℕ) :
    0 ≤ genStirlingNegOne α n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n (k + 1) with hlt | hge
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
        · obtain rfl : n = k := by omega
          rw [genStirlingNegOne_self]
          exact zero_le_one
        · rw [genStirlingNegOne_eq_zero_of_lt hgt]
      · rw [genStirlingNegOne_succ_succ]
        have hk1 : (k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hcoef : 0 ≤ (n : ℝ) - (k + 1 : ℝ) * α := by nlinarith
        exact add_nonneg (ih k) (mul_nonneg hcoef (ih (k + 1)))

/-- For $\alpha < 1$ and $1 \le k \le n$, the generalized Stirling number
$S_{n, k}^{-1, -\alpha}$ is strictly positive. -/
theorem genStirlingNegOne_pos {α : ℝ} (hα : α < 1) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < genStirlingNegOne α n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hk
    rcases eq_or_lt_of_le hkn with heq | hlt
    · obtain rfl : k = n := by omega
      rw [genStirlingNegOne_self]
      exact zero_lt_one
    · have hle : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
      rw [genStirlingNegOne_succ_succ]
      have hk1 : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hle
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcoef : 0 < (n : ℝ) - ((k : ℝ) + 1) * α := by nlinarith
      cases k with
      | zero =>
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one.mpr hle
        simp only [genStirlingNegOne_succ_zero, zero_add]
        exact mul_pos hcoef (ih le_rfl hle)
      | succ k' =>
        have h1 : 0 < genStirlingNegOne α n (k' + 1) :=
          ih (Nat.succ_pos k') (Nat.le_of_succ_le hle)
        have h2 : 0 ≤ ((n : ℝ) - ((k' + 1 : ℕ) + 1 : ℝ) * α) *
            genStirlingNegOne α n (k' + 1 + 1) :=
          mul_nonneg hcoef.le (genStirlingNegOne_nonneg hα n (k' + 1 + 1))
        linarith

/-- Hsu–Shiue Pochhammer basis identity: the standard rising factorial $(t)_n$ expands in the
step rising factorial basis $(t)_{k \uparrow \alpha}$ with coefficients $S_{n, k}^{-1, -\alpha}$. -/
theorem eval_ascPochhammer_eq_sum_genStirlingNegOne (t α : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval t =
      ∑ k ∈ Finset.range (n + 1), genStirlingNegOne α n k * ascStepFactorial t α k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.sum_mul]
    have hstep : ∀ k : ℕ,
        genStirlingNegOne α n k * ascStepFactorial t α k * (t + (n : ℝ)) =
          genStirlingNegOne α n k * ascStepFactorial t α (k + 1) +
            ((n : ℝ) - (k : ℝ) * α) * genStirlingNegOne α n k * ascStepFactorial t α k := by
      intro k
      rw [ascStepFactorial_succ]
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [genStirlingNegOne_succ_zero, zero_mul, add_zero, genStirlingNegOne_succ_succ,
      add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
    have h0 : ((n : ℝ) - ((0 : ℕ) : ℝ) * α) * genStirlingNegOne α n 0 *
        ascStepFactorial t α 0 = 0 := by
      cases n <;> simp
    rw [h0, add_zero, genStirlingNegOne_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp only [Nat.cast_add, Nat.cast_one, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-! ### 2. Surgical constructions on `Finpartition` and Stirling partition sums -/

section FinpartitionOps

variable {β : Type*} [DecidableEq β]

private lemma sup_erase_parts {S B : Finset β} (π : Finpartition S) (hB : B ∈ π.parts) :
    (π.parts.erase B).sup id = S \ B := by
  ext x
  simp only [Finset.mem_sup, Finset.mem_erase, ne_eq, id_eq, Finset.mem_sdiff]
  refine ⟨fun ⟨C, ⟨hCB, hC⟩, hxC⟩ ↦
      ⟨π.subset hC hxC, Finset.disjoint_left.mp (π.disjoint hC hB hCB) hxC⟩, ?_⟩
  rintro ⟨hxS, hxB⟩
  obtain ⟨C, hC, hxC⟩ := π.exists_mem hxS
  exact ⟨C, ⟨fun h ↦ hxB (h ▸ hxC), hC⟩, hxC⟩

private def finpartitionErasePart {S : Finset β} (π : Finpartition S) {B : Finset β}
    (hB : B ∈ π.parts) : Finpartition (S \ B) :=
  π.ofSubset (Finset.erase_subset B π.parts) (sup_erase_parts π hB)

@[simp]
private lemma finpartitionErasePart_parts {S : Finset β} (π : Finpartition S) {B : Finset β}
    (hB : B ∈ π.parts) : (finpartitionErasePart π hB).parts = π.parts.erase B :=
  rfl

private lemma notMem_part_of_notMem {S C : Finset β} (π : Finpartition S) {a : β} (ha : a ∉ S)
    (hC : C ∈ π.parts) : a ∉ C :=
  fun haC ↦ ha (π.subset hC haC)

private lemma insert_notMem_parts_of_notMem {S : Finset β} (π : Finpartition S) {a : β}
    (ha : a ∉ S) (B : Finset β) : insert a B ∉ π.parts :=
  fun h ↦ notMem_part_of_notMem π ha h (Finset.mem_insert_self a B)

/-- Extends a finite partition `π` of `S` to `insert a S` (for `a ∉ S`) by adding the singleton
block `{a}`. -/
def finpartitionInsertSingleton {S : Finset β} (π : Finpartition S) {a : β} (ha : a ∉ S) :
    Finpartition (insert a S) :=
  π.extend (Finset.singleton_ne_empty a) (Finset.disjoint_singleton_right.mpr ha)
    (by ext x; simp)

@[simp, grind =]
theorem finpartitionInsertSingleton_parts {S : Finset β} (π : Finpartition S) {a : β}
    (ha : a ∉ S) : (finpartitionInsertSingleton π ha).parts = insert {a} π.parts := by
  rfl

theorem card_parts_finpartitionInsertSingleton {S : Finset β} (π : Finpartition S) {a : β}
    (ha : a ∉ S) : (finpartitionInsertSingleton π ha).parts.card = π.parts.card + 1 := by
  rw [finpartitionInsertSingleton_parts, Finset.card_insert_of_notMem]
  simpa using insert_notMem_parts_of_notMem π ha ∅

/-- Extends a finite partition `π` of `S` to `insert a S` (for `a ∉ S`) by adjoining `a` to an
existing block `B ∈ π.parts`. -/
def finpartitionInsertBlock {S : Finset β} (π : Finpartition S) {a : β} (ha : a ∉ S)
    {B : Finset β} (hB : B ∈ π.parts) : Finpartition (insert a S) :=
  (finpartitionErasePart π hB).extend (Finset.insert_ne_empty a B)
    (Finset.disjoint_insert_right.mpr
      ⟨fun h ↦ ha (Finset.sdiff_subset h), disjoint_sdiff_self_left⟩)
    (by
      have hsub := π.subset hB
      ext x
      change x ∈ (S \ B) ∪ insert a B ↔ x ∈ insert a S
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro (⟨hxS, _⟩ | rfl | hxB)
        · exact Or.inr hxS
        · exact Or.inl rfl
        · exact Or.inr (hsub hxB)
      · rintro (rfl | hxS)
        · exact Or.inr (Or.inl rfl)
        · exact if hxB : x ∈ B then Or.inr (Or.inr hxB) else Or.inl ⟨hxS, hxB⟩)

@[simp, grind =]
theorem finpartitionInsertBlock_parts {S : Finset β} (π : Finpartition S) {a : β} (ha : a ∉ S)
    {B : Finset β} (hB : B ∈ π.parts) :
    (finpartitionInsertBlock π ha hB).parts = insert (insert a B) (π.parts.erase B) := by
  rfl

theorem card_parts_finpartitionInsertBlock {S : Finset β} (π : Finpartition S) {a : β}
    (ha : a ∉ S) {B : Finset β} (hB : B ∈ π.parts) :
    (finpartitionInsertBlock π ha hB).parts.card = π.parts.card := by
  have hnot : insert a B ∉ π.parts.erase B :=
    fun h ↦ insert_notMem_parts_of_notMem π ha B (Finset.mem_of_mem_erase h)
  rw [finpartitionInsertBlock_parts, Finset.card_insert_of_notMem hnot,
    Finset.card_erase_add_one hB]

private lemma singleton_notMem_finpartitionInsertBlock {S : Finset β} (π : Finpartition S) {a : β}
    (ha : a ∉ S) {B : Finset β} (hB : B ∈ π.parts) :
    {a} ∉ (finpartitionInsertBlock π ha hB).parts := by
  rw [finpartitionInsertBlock_parts, Finset.mem_insert, Finset.mem_erase]
  push Not
  refine ⟨?_, fun _ hC ↦ insert_notMem_parts_of_notMem π ha ∅ (by simpa using hC)⟩
  intro heq
  obtain ⟨x, hxB⟩ := π.nonempty_of_mem_parts hB
  have hx_ins : x ∈ ({a} : Finset β) := heq ▸ Finset.mem_insert_of_mem hxB
  exact ha (Finset.mem_singleton.mp hx_ins ▸ π.subset hB hxB)

private lemma part_finpartitionInsertBlock {S : Finset β} (π : Finpartition S) {a : β}
    (ha : a ∉ S) {B : Finset β} (hB : B ∈ π.parts) :
    (finpartitionInsertBlock π ha hB).part a = insert a B :=
  Finpartition.part_eq_of_mem _
    (by simp [finpartitionInsertBlock_parts]) (Finset.mem_insert_self a B)

private def finpartitionRemoveSingleton {S : Finset β} {a : β} (ha : a ∉ S)
    (π : Finpartition (insert a S)) (hsingle : {a} ∈ π.parts) : Finpartition S :=
  (finpartitionErasePart π hsingle).copy (by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, fun h ↦ ha (h ▸ hx)⟩⟩)

@[simp]
private lemma finpartitionRemoveSingleton_parts {S : Finset β} {a : β} (ha : a ∉ S)
    (π : Finpartition (insert a S)) (hsingle : {a} ∈ π.parts) :
    (finpartitionRemoveSingleton ha π hsingle).parts = π.parts.erase {a} :=
  rfl

private def finpartitionShrinkPart {S : Finset β} {a : β} (ha : a ∉ S)
    (π : Finpartition (insert a S)) (hnot : {a} ∉ π.parts) : Finpartition S :=
  let hmem : a ∈ insert a S := Finset.mem_insert_self a S
  let hB : π.part a ∈ π.parts := π.part_mem.mpr hmem
  have haB : a ∈ π.part a := π.mem_part hmem
  have hne : (π.part a).erase a ≠ ∅ := fun hemp ↦ hnot <| by
    have hsub : π.part a ⊆ {a} := fun x hx ↦
      if hxa : x = a then Finset.mem_singleton.mpr hxa
      else absurd (hemp ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩) (Finset.notMem_empty x)
    exact (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr haB)) ▸ hB
  (finpartitionErasePart π hB).extend hne
    (disjoint_sdiff_self_left.mono_right (Finset.erase_subset a (π.part a)))
    (by
      have hsubB := π.subset hB
      ext x
      change x ∈ (insert a S \ π.part a) ∪ (π.part a).erase a ↔ x ∈ S
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, fun hxS ↦ if hxB : x ∈ π.part a then Or.inr ⟨fun h ↦ ha (h ▸ hxS), hxB⟩
          else Or.inl ⟨Or.inr hxS, hxB⟩⟩
      rintro (⟨hx_ins, hxB⟩ | ⟨hxa, hxB⟩)
      · exact hx_ins.resolve_left fun h ↦ hxB (h ▸ haB)
      · exact (Finset.mem_insert.mp (hsubB hxB)).resolve_left hxa)

@[simp]
private lemma finpartitionShrinkPart_parts {S : Finset β} {a : β} (ha : a ∉ S)
    (π : Finpartition (insert a S)) (hnot : {a} ∉ π.parts) :
    (finpartitionShrinkPart ha π hnot).parts =
      insert ((π.part a).erase a) (π.parts.erase (π.part a)) :=
  rfl

private lemma erase_part_notMem_erase_parts {S : Finset β} {a : β}
    (π : Finpartition (insert a S)) (hnot : {a} ∉ π.parts) :
    (π.part a).erase a ∉ π.parts.erase (π.part a) := by
  have hmem : a ∈ insert a S := Finset.mem_insert_self a S
  have hB : π.part a ∈ π.parts := π.part_mem.mpr hmem
  have haB : a ∈ π.part a := π.mem_part hmem
  intro h_in
  obtain ⟨hne_B, h_in_parts⟩ := Finset.mem_erase.mp h_in
  have hdisj : Disjoint ((π.part a).erase a) (π.part a) := π.disjoint h_in_parts hB hne_B
  have hsub : (π.part a).erase a ⊆ π.part a := Finset.erase_subset a (π.part a)
  have hemp : (π.part a).erase a = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Finset.disjoint_left.mp hdisj hx (hsub hx)
  apply hnot
  have hsub' : π.part a ⊆ {a} := fun x hx ↦
    if hxa : x = a then Finset.mem_singleton.mpr hxa
    else absurd (hemp ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩) (Finset.notMem_empty x)
  exact (Finset.Subset.antisymm hsub' (Finset.singleton_subset_iff.mpr haB)) ▸ hB

private lemma prod_parts_finpartitionInsertBlock (α : ℝ) {S : Finset β} (π : Finpartition S)
    {a : β} (ha : a ∉ S) {B : Finset β} (hB : B ∈ π.parts) :
    (∏ C ∈ (finpartitionInsertBlock π ha hB).parts,
        (ascPochhammer ℝ (C.card - 1)).eval (1 - α)) =
      ((B.card : ℝ) - α) *
        ∏ C ∈ π.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α) := by
  have hnot : insert a B ∉ π.parts.erase B :=
    fun h ↦ insert_notMem_parts_of_notMem π ha B (Finset.mem_of_mem_erase h)
  have haB : a ∉ B := notMem_part_of_notMem π ha hB
  have hBpos : 1 ≤ B.card := (π.nonempty_of_mem_parts hB).card_pos
  rw [finpartitionInsertBlock_parts, Finset.prod_insert hnot, Finset.card_insert_of_notMem haB,
    Nat.add_sub_cancel]
  have hcard : B.card = B.card - 1 + 1 := (Nat.sub_add_cancel hBpos).symm
  conv_lhs => rw [hcard, ascPochhammer_succ_eval]
  have hcast : 1 - α + ((B.card - 1 : ℕ) : ℝ) = (B.card : ℝ) - α := by
    rw [Nat.cast_sub hBpos, Nat.cast_one]; ring
  rw [hcast, ← Finset.mul_prod_erase π.parts _ hB]
  ring

private lemma prod_parts_finpartitionInsertSingleton (α : ℝ) {S : Finset β} (π : Finpartition S)
    {a : β} (ha : a ∉ S) :
    (∏ C ∈ (finpartitionInsertSingleton π ha).parts,
        (ascPochhammer ℝ (C.card - 1)).eval (1 - α)) =
      ∏ C ∈ π.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α) := by
  have hnot : ({a} : Finset β) ∉ π.parts := by
    simpa using insert_notMem_parts_of_notMem π ha ∅
  rw [finpartitionInsertSingleton_parts, Finset.prod_insert hnot, Finset.card_singleton,
    Nat.sub_self, ascPochhammer_zero, Polynomial.eval_one, one_mul]

/-- Partition sum representation of the generalized Stirling number $S_{|S|, k}^{-1, -\alpha}$:
summing $\prod_{B \in \pi} (1 - \alpha)_{|B| - 1}$ over all finite partitions of `S` with `k`
blocks yields `genStirlingNegOne α S.card k`. -/
theorem sum_finpartition_ascPochhammer_eq_genStirlingNegOne (α : ℝ) (S : Finset β) (k : ℕ) :
    (∑ π : Finpartition S with π.parts.card = k,
      ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α)) =
      genStirlingNegOne α S.card k := by
  induction S using Finset.cons_induction generalizing k with
  | empty =>
    rw [Finset.card_empty]
    have hempty_eq : ∀ π : Finpartition (∅ : Finset β), π = Finpartition.empty (Finset β) := by
      intro π
      ext C
      simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    cases k with
    | zero =>
      rw [genStirlingNegOne_zero_zero]
      have huniv :
          ({π : Finpartition (∅ : Finset β) | π.parts.card = 0} :
            Finset (Finpartition (∅ : Finset β))) = {Finpartition.empty _} := by
        ext π
        rw [hempty_eq π]
        simp
      rw [huniv, Finset.sum_singleton, Finpartition.empty_parts, Finset.prod_empty]
    | succ k =>
      rw [genStirlingNegOne_zero_succ]
      refine Finset.sum_eq_zero fun π hπ ↦ ?_
      simp only [Finset.mem_filter] at hπ
      rw [hempty_eq π, Finpartition.empty_parts, Finset.card_empty] at hπ
      exact absurd hπ.2 (Nat.zero_ne_add_one k)
  | cons a S ha ih =>
    rw [Finset.cons_eq_insert, Finset.card_insert_of_notMem ha]
    cases k with
    | zero =>
      rw [genStirlingNegOne_succ_zero]
      refine Finset.sum_eq_zero fun π hπ ↦ ?_
      simp only [Finset.mem_filter] at hπ
      exact absurd hπ.2 (π.parts_nonempty (Finset.insert_ne_empty a S)).card_pos.ne'
    | succ k =>
      rw [genStirlingNegOne_succ_succ, ← ih k, ← ih (k + 1)]
      let f : Finpartition (insert a S) → ℝ := fun π ↦
        ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α)
      let g : Finpartition S → ℝ := fun π ↦
        ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α)
      change (∑ π : Finpartition (insert a S) with π.parts.card = k + 1, f π) =
        (∑ π' : Finpartition S with π'.parts.card = k, g π') +
          ((S.card : ℝ) - (k + 1 : ℝ) * α) *
            ∑ π' : Finpartition S with π'.parts.card = k + 1, g π'
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := {π : Finpartition (insert a S) | π.parts.card = k + 1})
        (p := fun π ↦ ({a} : Finset β) ∈ π.parts)]
      congr 1
      · refine Finset.sum_bij'
          (fun π hπ ↦ finpartitionRemoveSingleton ha π (Finset.mem_filter.mp hπ).2)
          (fun π' _ ↦ finpartitionInsertSingleton π' ha) ?_ ?_ ?_ ?_ ?_
        · intro π hπ
          obtain ⟨hcard, hsingle⟩ := Finset.mem_filter.mp hπ
          have hcard' : π.parts.card = k + 1 := (Finset.mem_filter.mp hcard).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            finpartitionRemoveSingleton_parts]
          have := Finset.card_erase_add_one hsingle
          omega
        · intro π' hπ'
          have hcard' : π'.parts.card = k := (Finset.mem_filter.mp hπ').2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            card_parts_finpartitionInsertSingleton, hcard']
          simp [finpartitionInsertSingleton_parts]
        · intro π hπ
          ext C
          obtain ⟨_, hsingle⟩ := Finset.mem_filter.mp hπ
          simp [Finset.insert_erase hsingle]
        · intro π' _
          ext C
          have hnot : ({a} : Finset β) ∉ π'.parts := by
            simpa using insert_notMem_parts_of_notMem π' ha ∅
          simp [Finset.erase_insert hnot]
        · intro π hπ
          obtain ⟨_, hsingle⟩ := Finset.mem_filter.mp hπ
          have heq : finpartitionInsertSingleton
              (finpartitionRemoveSingleton ha π hsingle) ha = π := by
            ext C; simp [Finset.insert_erase hsingle]
          simpa [f, g, heq] using
            (prod_parts_finpartitionInsertSingleton α
              (finpartitionRemoveSingleton ha π hsingle) ha)
      · have hmul : ∀ π' ∈ ({π' : Finpartition S | π'.parts.card = k + 1} :
            Finset (Finpartition S)),
            ((S.card : ℝ) - (k + 1 : ℝ) * α) * g π' =
              ∑ B' ∈ π'.parts, ((B'.card : ℝ) - α) * g π' := by
          intro π' hπ'
          have hcard' : π'.parts.card = k + 1 := (Finset.mem_filter.mp hπ').2
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard']
          have hsum : (∑ B' ∈ π'.parts, (B'.card : ℝ)) = (S.card : ℝ) := by
            exact_mod_cast π'.sum_card_parts
          rw [hsum, Nat.cast_add, Nat.cast_one]
        rw [Finset.mul_sum, Finset.sum_congr rfl hmul, Finset.sum_sigma']
        refine Finset.sum_bij'
          (fun π hπ ↦
            ⟨finpartitionShrinkPart ha π (Finset.mem_filter.mp hπ).2,
              (π.part a).erase a⟩)
          (fun p hp ↦ finpartitionInsertBlock p.1 ha (Finset.mem_sigma.mp hp).2)
          ?_ ?_ ?_ ?_ ?_
        · intro π hπ
          obtain ⟨hcard0, hnot⟩ := Finset.mem_filter.mp hπ
          have hcard : π.parts.card = k + 1 := (Finset.mem_filter.mp hcard0).2
          have hB : π.part a ∈ π.parts := π.part_mem.mpr (Finset.mem_insert_self a S)
          have hnot_er := erase_part_notMem_erase_parts π hnot
          refine Finset.mem_sigma.mpr ⟨?_, by simp [finpartitionShrinkPart_parts]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, finpartitionShrinkPart_parts]
          rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_add_one hB, hcard]
        · intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
          have hcard' : p.1.parts.card = k + 1 := (Finset.mem_filter.mp hp1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            singleton_notMem_finpartitionInsertBlock p.1 ha hp2⟩
          rw [card_parts_finpartitionInsertBlock p.1 ha hp2, hcard']
        · intro π hπ
          obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hπ
          have hmem : a ∈ insert a S := Finset.mem_insert_self a S
          have hB : π.part a ∈ π.parts := π.part_mem.mpr hmem
          have haB : a ∈ π.part a := π.mem_part hmem
          have hnot_er := erase_part_notMem_erase_parts π hnot
          ext C
          simp only [finpartitionInsertBlock_parts, finpartitionShrinkPart_parts,
            Finset.insert_erase haB, Finset.erase_insert hnot_er, Finset.insert_erase hB]
        · intro p hp
          obtain ⟨_, hp2⟩ := Finset.mem_sigma.mp hp
          have haB' : a ∉ p.2 := notMem_part_of_notMem p.1 ha hp2
          have hnot_ins : insert a p.2 ∉ p.1.parts.erase p.2 :=
            fun h ↦ insert_notMem_parts_of_notMem p.1 ha p.2 (Finset.mem_of_mem_erase h)
          have hpart := part_finpartitionInsertBlock p.1 ha hp2
          ext C
          · simp only [finpartitionShrinkPart_parts, hpart, Finset.erase_insert haB',
              finpartitionInsertBlock_parts, Finset.erase_insert hnot_ins,
              Finset.insert_erase hp2]
          · simp [hpart, Finset.erase_insert haB']
        · intro π hπ
          obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hπ
          have hmem : a ∈ insert a S := Finset.mem_insert_self a S
          have hB : π.part a ∈ π.parts := π.part_mem.mpr hmem
          have haB : a ∈ π.part a := π.mem_part hmem
          have hnot_er := erase_part_notMem_erase_parts π hnot
          let π' := finpartitionShrinkPart ha π hnot
          have hB' : (π.part a).erase a ∈ π'.parts := by simp [π', finpartitionShrinkPart_parts]
          have heq : finpartitionInsertBlock π' ha hB' = π := by
            ext C
            simp only [π', finpartitionInsertBlock_parts, finpartitionShrinkPart_parts,
              Finset.insert_erase haB, Finset.erase_insert hnot_er, Finset.insert_erase hB]
          simpa [f, g, π', heq] using prod_parts_finpartitionInsertBlock α π' ha hB'

end FinpartitionOps

/-! ### 3. Gibbs weight arrays, Gibbs EPPF, normalization, and sequential prediction -/

/-- Predicate characterizing a Gnedin–Pitman Gibbs weight family $(\alpha, V)$:
$\alpha < 1$, $V_{1, 1} = 1$, $V_{n, k} \ge 0$ for $1 \le k \le n$, and the backward recursion
$V_{n, k} = (n - k \alpha) V_{n+1, k} + V_{n+1, k+1}$ holds for all $1 \le k \le n$. -/
def IsGibbsWeights (α : ℝ) (V : ℕ → ℕ → ℝ) : Prop :=
  α < 1 ∧ V 1 1 = 1 ∧
    (∀ n k, 1 ≤ k → k ≤ n → 0 ≤ V n k) ∧
    (∀ n k, 1 ≤ k → k ≤ n → V n k = ((n : ℝ) - (k : ℝ) * α) * V (n + 1) k + V (n + 1) (k + 1))

theorem isGibbsWeights_def (α : ℝ) (V : ℕ → ℕ → ℝ) :
    IsGibbsWeights α V ↔
      α < 1 ∧ V 1 1 = 1 ∧
        (∀ n k, 1 ≤ k → k ≤ n → 0 ≤ V n k) ∧
        (∀ n k, 1 ≤ k → k ≤ n →
          V n k = ((n : ℝ) - (k : ℝ) * α) * V (n + 1) k + V (n + 1) (k + 1)) := by
  rfl

@[grind =]
theorem isGibbsWeights_iff (α : ℝ) (V : ℕ → ℕ → ℝ) :
    IsGibbsWeights α V ↔
      α < 1 ∧ V 1 1 = 1 ∧
        (∀ n k, 1 ≤ k → k ≤ n → 0 ≤ V n k) ∧
        (∀ n k, 1 ≤ k → k ≤ n →
          V n k = ((n : ℝ) - (k : ℝ) * α) * V (n + 1) k + V (n + 1) (k + 1)) := by
  rfl

/-- Discount bound $\alpha < 1$ of a Gibbs weight family. -/
theorem IsGibbsWeights.lt_one {α : ℝ} {V : ℕ → ℕ → ℝ} (h : IsGibbsWeights α V) : α < 1 :=
  h.1

/-- Normalization $V_{1, 1} = 1$ of a Gibbs weight family. -/
theorem IsGibbsWeights.one_one {α : ℝ} {V : ℕ → ℕ → ℝ} (h : IsGibbsWeights α V) : V 1 1 = 1 :=
  h.2.1

/-- Nonnegativity $0 \le V_{n, k}$ for $1 \le k \le n$ of a Gibbs weight family. -/
theorem IsGibbsWeights.nonneg {α : ℝ} {V : ℕ → ℕ → ℝ} (h : IsGibbsWeights α V)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 ≤ V n k :=
  h.2.2.1 n k hk hkn

/-- Backward recursion $V_{n, k} = (n - k \alpha) V_{n+1, k} + V_{n+1, k+1}$ for $1 \le k \le n$. -/
theorem IsGibbsWeights.backward_rec {α : ℝ} {V : ℕ → ℕ → ℝ} (h : IsGibbsWeights α V)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    V n k = ((n : ℝ) - (k : ℝ) * α) * V (n + 1) k + V (n + 1) (k + 1) :=
  h.2.2.2 n k hk hkn

/-- The Gibbs exchangeable partition probability function (EPPF) assigned to a finite partition
`π : Finpartition S` by parameters $(\alpha, V)$:
$p_{\alpha, V}(\pi) = V_{|S|, |\pi|} \prod_{B \in \pi} (1 - \alpha)_{|B| - 1}$. -/
noncomputable def gibbsEPPF (α : ℝ) (V : ℕ → ℕ → ℝ) {β : Type*} [DecidableEq β]
    {S : Finset β} (π : Finpartition S) : ℝ :=
  V S.card π.parts.card * ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α)

@[grind =]
theorem gibbsEPPF_def (α : ℝ) (V : ℕ → ℕ → ℝ) {β : Type*} [DecidableEq β]
    {S : Finset β} (π : Finpartition S) :
    gibbsEPPF α V π =
      V S.card π.parts.card * ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α) := by
  rfl

/-- Under `IsGibbsWeights α V` on a nonempty finite set `S`, the Gibbs EPPF is nonnegative on
every partition `π : Finpartition S`. -/
theorem gibbsEPPF_nonneg {α : ℝ} {V : ℕ → ℕ → ℝ} (hV : IsGibbsWeights α V)
    {β : Type*} [DecidableEq β] {S : Finset β} (hS : S.Nonempty) (π : Finpartition S) :
    0 ≤ gibbsEPPF α V π := by
  have hparts : π.parts.Nonempty := π.parts_nonempty hS.ne_empty
  refine mul_nonneg (hV.nonneg hparts.card_pos π.card_parts_le_card) ?_
  exact Finset.prod_nonneg fun B _ ↦
    (ascPochhammer_pos (B.card - 1) (1 - α) (by linarith [hV.lt_one])).le

/-- For any two-indexed array `V`, summing `gibbsEPPF α V π` over all partitions `π` of `S`
evaluates to $\sum_{k=0}^{|S|} V_{|S|, k} S_{|S|, k}^{-1, -\alpha}$. -/
theorem sum_gibbsEPPF_eq_sum_gibbsWeights_mul_genStirlingNegOne
    (α : ℝ) (V : ℕ → ℕ → ℝ) {β : Type*} [DecidableEq β] (S : Finset β) :
    ∑ π : Finpartition S, gibbsEPPF α V π =
      ∑ k ∈ Finset.range (S.card + 1), V S.card k * genStirlingNegOne α S.card k := by
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Finpartition S)),
      π.parts.card ∈ Finset.range (S.card + 1) :=
    fun π _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le π.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr :
      ∑ π : Finpartition S with π.parts.card = k, gibbsEPPF α V π =
        ∑ π : Finpartition S with π.parts.card = k,
          V S.card k * ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α) := by
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [gibbsEPPF_def, (Finset.mem_filter.mp hπ).2]
  rw [hcongr, ← Finset.mul_sum, sum_finpartition_ascPochhammer_eq_genStirlingNegOne]

/-- Stirling normalization identity for Gibbs weights: for `IsGibbsWeights α V` and $1 \le n$,
$\sum_{k=0}^n V_{n, k} S_{n, k}^{-1, -\alpha} = 1$. -/
theorem sum_gibbsWeights_mul_genStirlingNegOne {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hV : IsGibbsWeights α V) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), V n k * genStirlingNegOne α n k = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  induction m with
  | zero => simp [Finset.sum_range_succ, hV.one_one]
  | succ m ih =>
    set N := m + 1
    rw [← ih (Nat.succ_pos m), Finset.sum_range_succ' _ (N + 1)]
    simp only [genStirlingNegOne_succ_zero, mul_zero, add_zero, genStirlingNegOne_succ_succ,
      mul_add, Finset.sum_add_distrib]
    have hshift :
        ∑ k ∈ Finset.range (N + 1),
            V (N + 1) (k + 1) * (((N : ℝ) - (k + 1 : ℝ) * α) * genStirlingNegOne α N (k + 1)) =
          ∑ k ∈ Finset.range (N + 1),
            (((N : ℝ) - (k : ℝ) * α) * V (N + 1) k) * genStirlingNegOne α N k := by
      rw [Finset.sum_range_succ _ N, Finset.sum_range_succ' _ N,
        genStirlingNegOne_eq_zero_of_lt (Nat.lt_succ_self N)]
      have hbot : genStirlingNegOne α N 0 = 0 := by simp [N]
      rw [hbot]
      simp only [mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.cast_add, Nat.cast_one]; ring
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    cases k with
    | zero => simp [N]
    | succ k =>
      have hrec := hV.backward_rec (Nat.succ_pos k) (Finset.mem_range_succ_iff.mp hk)
      calc
        V (N + 1) (k + 2) * genStirlingNegOne α N (k + 1) +
            ((N : ℝ) - ((k + 1 : ℕ) : ℝ) * α) * V (N + 1) (k + 1) *
              genStirlingNegOne α N (k + 1)
          = (((N : ℝ) - ((k + 1 : ℕ) : ℝ) * α) * V (N + 1) (k + 1) + V (N + 1) (k + 2)) *
              genStirlingNegOne α N (k + 1) := by ring
        _ = V N (k + 1) * genStirlingNegOne α N (k + 1) := by rw [← hrec]

/-- Normalization of the Gibbs EPPF: for `IsGibbsWeights α V` and any nonempty finite set `S`,
$\sum_{\pi \in \mathcal{P}(S)} p_{\alpha, V}(\pi) = 1$. -/
theorem sum_gibbsEPPF_eq_one {α : ℝ} {V : ℕ → ℕ → ℝ} (hV : IsGibbsWeights α V)
    {β : Type*} [DecidableEq β] {S : Finset β} (hS : S.Nonempty) :
    ∑ π : Finpartition S, gibbsEPPF α V π = 1 := by
  rw [sum_gibbsEPPF_eq_sum_gibbsWeights_mul_genStirlingNegOne]
  exact sum_gibbsWeights_mul_genStirlingNegOne hV hS.card_pos

/-- Sequential conditional probability $V_{n+1, k} (m - \alpha) / V_{n, k}$ of observing at step
$n + 1$ a previously sampled species currently of multiplicity $m$ among $k$ observed species. -/
noncomputable def gibbsOldSpeciesProb (α : ℝ) (V : ℕ → ℕ → ℝ) (n k m : ℕ) : ℝ :=
  V (n + 1) k * ((m : ℝ) - α) / V n k

@[grind =]
theorem gibbsOldSpeciesProb_def (α : ℝ) (V : ℕ → ℕ → ℝ) (n k m : ℕ) :
    gibbsOldSpeciesProb α V n k m = V (n + 1) k * ((m : ℝ) - α) / V n k := by
  rfl

/-- Sequential conditional probability $V_{n+1, k+1} / V_{n, k}$ of observing a new, previously
unseen species at step $n + 1$ given $k$ distinct species observed in a sample of size $n$. -/
noncomputable def gibbsNewSpeciesProb (V : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  V (n + 1) (k + 1) / V n k

@[grind =]
theorem gibbsNewSpeciesProb_def (V : ℕ → ℕ → ℝ) (n k : ℕ) :
    gibbsNewSpeciesProb V n k = V (n + 1) (k + 1) / V n k := by
  rfl

/-- Sequential EPPF ratio for joining an existing block `B ∈ π.parts`: adjoining `a ∉ S` to `B`
multiplies the Gibbs EPPF by `gibbsOldSpeciesProb α V S.card π.parts.card B.card`. -/
theorem gibbsEPPF_finpartitionInsertBlock_div {α : ℝ} (hα : α < 1) (V : ℕ → ℕ → ℝ)
    {β : Type*} [DecidableEq β] {S : Finset β} (π : Finpartition S)
    {a : β} (ha : a ∉ S) {B : Finset β} (hB : B ∈ π.parts)
    (hV_ne : V S.card π.parts.card ≠ 0) :
    gibbsEPPF α V (finpartitionInsertBlock π ha hB) / gibbsEPPF α V π =
      gibbsOldSpeciesProb α V S.card π.parts.card B.card := by
  have hprod_ne : (∏ C ∈ π.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α)) ≠ 0 :=
    (Finset.prod_pos fun C _ ↦ ascPochhammer_pos (C.card - 1) (1 - α) (by linarith)).ne'
  rw [gibbsEPPF_def, gibbsEPPF_def, Finset.card_insert_of_notMem ha,
    card_parts_finpartitionInsertBlock, prod_parts_finpartitionInsertBlock,
    gibbsOldSpeciesProb_def]
  field_simp [hV_ne, hprod_ne]

/-- Sequential EPPF ratio for opening a new singleton block `{a}`: adjoining `{a}` (`a ∉ S`)
multiplies the Gibbs EPPF by `gibbsNewSpeciesProb V S.card π.parts.card`. -/
theorem gibbsEPPF_finpartitionInsertSingleton_div {α : ℝ} (hα : α < 1) (V : ℕ → ℕ → ℝ)
    {β : Type*} [DecidableEq β] {S : Finset β} (π : Finpartition S)
    {a : β} (ha : a ∉ S) (hV_ne : V S.card π.parts.card ≠ 0) :
    gibbsEPPF α V (finpartitionInsertSingleton π ha) / gibbsEPPF α V π =
      gibbsNewSpeciesProb V S.card π.parts.card := by
  have hprod_ne : (∏ C ∈ π.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α)) ≠ 0 :=
    (Finset.prod_pos fun C _ ↦ ascPochhammer_pos (C.card - 1) (1 - α) (by linarith)).ne'
  rw [gibbsEPPF_def, gibbsEPPF_def, Finset.card_insert_of_notMem ha,
    card_parts_finpartitionInsertSingleton, prod_parts_finpartitionInsertSingleton,
    gibbsNewSpeciesProb_def]
  field_simp [hV_ne, hprod_ne]

/-- For a Gibbs weight family `IsGibbsWeights α V` and a partition `π` of a nonempty set `S` with
`V S.card π.parts.card ≠ 0`, the old-species probabilities across blocks `B ∈ π.parts` plus the
new-species probability sum to `1`. -/
theorem sum_gibbsOldSpeciesProb_add_new_eq_one {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hV : IsGibbsWeights α V) {β : Type*} [DecidableEq β] {S : Finset β} (hS : S.Nonempty)
    (π : Finpartition S) (hV_ne : V S.card π.parts.card ≠ 0) :
    (∑ B ∈ π.parts, gibbsOldSpeciesProb α V S.card π.parts.card B.card) +
      gibbsNewSpeciesProb V S.card π.parts.card = 1 := by
  have hk : 1 ≤ π.parts.card := (π.parts_nonempty hS.ne_empty).card_pos
  have hkn : π.parts.card ≤ S.card := π.card_parts_le_card
  simp_rw [gibbsOldSpeciesProb_def, gibbsNewSpeciesProb_def]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hsum : (∑ B ∈ π.parts, ((B.card : ℝ) - α)) = (S.card : ℝ) - (π.parts.card : ℝ) * α := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast π.sum_card_parts
  rw [hsum, ← add_div, div_eq_one_iff_eq hV_ne]
  linarith [hV.backward_rec hk hkn]

/-! ### 4. Falling factorial moments of block-size counts and Good–Turing ratio -/

/-- Number $C_{l, n}(\pi)$ of blocks of cardinality $l$ in a finite partition
`π : Finpartition S`. -/
def partitionBlockSizeCount {β : Type*} [DecidableEq β] {S : Finset β}
    (l : ℕ) (π : Finpartition S) : ℕ :=
  ({B ∈ π.parts | B.card = l}).card

@[grind =]
theorem partitionBlockSizeCount_def {β : Type*} [DecidableEq β] {S : Finset β}
    (l : ℕ) (π : Finpartition S) :
    partitionBlockSizeCount l π = ({B ∈ π.parts | B.card = l}).card := by
  rfl

/-- Summing block-size multiplicity counts $C_{l, n}(\pi)$ over $1 \le l \le |S|$ recovers the
total number of blocks $|\pi|$. -/
theorem sum_partitionBlockSizeCount_eq_parts_card {β : Type*} [DecidableEq β]
    {S : Finset β} (π : Finpartition S) :
    ∑ l ∈ Finset.Icc 1 S.card, partitionBlockSizeCount l π = π.parts.card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise fun B hB ↦
    Finset.mem_Icc.mpr ⟨(π.nonempty_of_mem_parts hB).card_pos,
      Finset.card_le_card (π.subset hB)⟩

section FactorialMoments

variable {β : Type*} [DecidableEq β]

private def extendByPowersetCard {S : Finset β} {l : ℕ} (hl : 1 ≤ l)
    (B₀ : {B : Finset β // B ∈ S.powersetCard l}) (π' : Finpartition (S \ B₀.1)) :
    Finpartition S :=
  have hmem := Finset.mem_powersetCard.mp B₀.2
  have hne : B₀.1 ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
  π'.extend hne disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hmem.1)

@[simp]
private lemma extendByPowersetCard_parts {S : Finset β} {l : ℕ} (hl : 1 ≤ l)
    (B₀ : {B : Finset β // B ∈ S.powersetCard l}) (π' : Finpartition (S \ B₀.1)) :
    (extendByPowersetCard hl B₀ π').parts = insert B₀.1 π'.parts :=
  rfl

private lemma notMem_parts_sdiff {S B₀ : Finset β} (hB₀ : B₀.Nonempty)
    (π' : Finpartition (S \ B₀)) : B₀ ∉ π'.parts := by
  intro h
  obtain ⟨x, hx⟩ := hB₀
  exact (Finset.mem_sdiff.mp (π'.subset h hx)).2 hx

private lemma partitionBlockSizeCount_extendByPowersetCard {S : Finset β} {l : ℕ} (hl : 1 ≤ l)
    (B₀ : {B : Finset β // B ∈ S.powersetCard l}) (π' : Finpartition (S \ B₀.1)) :
    partitionBlockSizeCount l (extendByPowersetCard hl B₀ π') =
      partitionBlockSizeCount l π' + 1 := by
  have hmem := Finset.mem_powersetCard.mp B₀.2
  have hne : B₀.1.Nonempty := Finset.card_pos.mp (by omega)
  have hnot : B₀.1 ∉ {B ∈ π'.parts | B.card = l} :=
    fun h ↦ notMem_parts_sdiff hne π' (Finset.mem_filter.mp h).1
  rw [partitionBlockSizeCount_def, extendByPowersetCard_parts, Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem hnot, ← partitionBlockSizeCount_def]
  · exact absurd hmem.2 hc

/-- Cerquetti's formula for the $r$-th falling factorial moment of $C_{l, n}$ under a Gibbs-type
EPPF: for $1 \le l$ and $r l \le |S|$,
$$\sum_{\pi} p_{\alpha, V}(\pi) (C_{l, |S|}(\pi))_{[r]}
  = \frac{|S|!\, [(1 - \alpha)_{l - 1}]^r}{(l!)^r (|S| - l r)!}
    \sum_{m = 0}^{|S| - r l} V_{|S|, m + r} S_{|S| - r l, m}^{-1, -\alpha}.$$ -/
theorem sum_gibbsEPPF_mul_descFactorial_partitionBlockSizeCount
    (α : ℝ) (V : ℕ → ℕ → ℝ) (S : Finset β) {l r : ℕ} (hl : 1 ≤ l) (hrl : r * l ≤ S.card) :
    ∑ π : Finpartition S,
        gibbsEPPF α V π * ((partitionBlockSizeCount l π).descFactorial r : ℝ) =
      ((S.card.factorial : ℝ) * ((ascPochhammer ℝ (l - 1)).eval (1 - α)) ^ r /
          (((l.factorial : ℝ) ^ r) * ((S.card - l * r).factorial : ℝ))) *
        ∑ m ∈ Finset.range (S.card - r * l + 1),
          V S.card (m + r) * genStirlingNegOne α (S.card - r * l) m := by
  induction r generalizing S V with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_zero, mul_zero, zero_mul,
      Nat.sub_zero, add_zero, one_mul]
    have hfac : (S.card.factorial : ℝ) ≠ 0 := by positivity
    rw [div_self hfac, one_mul, sum_gibbsEPPF_eq_sum_gibbsWeights_mul_genStirlingNegOne]
  | succ r ih =>
    have hln : l ≤ S.card := by nlinarith
    have hdesc : ∀ c : ℕ, (c.descFactorial (r + 1) : ℝ) =
        (c : ℝ) * ((c - 1).descFactorial r : ℝ) := by
      intro c
      cases c with
      | zero => simp
      | succ c => rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
    have hexpand : ∀ π : Finpartition S,
        gibbsEPPF α V π * ((partitionBlockSizeCount l π).descFactorial (r + 1) : ℝ) =
          ∑ B₀ ∈ {B ∈ π.parts | B.card = l},
            gibbsEPPF α V π * (((partitionBlockSizeCount l π - 1).descFactorial r) : ℝ) := by
      intro π
      rw [hdesc, Finset.sum_const, nsmul_eq_mul, ← partitionBlockSizeCount_def]; ring
    simp_rw [hexpand]
    rw [Finset.sum_sigma']
    let V' : ℕ → ℕ → ℝ := fun n' k' ↦ V (n' + l) (k' + 1)
    let P : ℝ := (ascPochhammer ℝ (l - 1)).eval (1 - α)
    have hbij :
        (∑ p ∈ (Finset.univ : Finset (Finpartition S)).sigma
            (fun π ↦ {B ∈ π.parts | B.card = l}),
            gibbsEPPF α V p.1 * (((partitionBlockSizeCount l p.1 - 1).descFactorial r) : ℝ)) =
          ∑ q ∈ (S.powersetCard l).attach.sigma
              (fun B₀ ↦ (Finset.univ : Finset (Finpartition (S \ B₀.1)))),
            P * (gibbsEPPF α V' q.2 *
              (((partitionBlockSizeCount l q.2).descFactorial r) : ℝ)) := by
      refine Finset.sum_bij'
        (fun p hp ↦
          let hfilt := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
          ⟨⟨p.2, Finset.mem_powersetCard.mpr ⟨p.1.subset hfilt.1, hfilt.2⟩⟩,
            finpartitionErasePart p.1 hfilt.1⟩)
        (fun q _ ↦ ⟨extendByPowersetCard hl q.1 q.2, q.1.1⟩)
        (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩)
        ?_ ?_ ?_ ?_
      · intro q _
        have hmem := Finset.mem_powersetCard.mp q.1.2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hmem.2⟩⟩
        simp [extendByPowersetCard_parts]
      · intro p hp
        let hfilt := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
        ext C
        · simp [extendByPowersetCard_parts, Finset.insert_erase hfilt.1]
        · rfl
      · intro q _
        have hne : q.1.1.Nonempty :=
          Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp q.1.2).2; omega)
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext C
        simp [extendByPowersetCard_parts, Finset.erase_insert (notMem_parts_sdiff hne q.2)]
      · intro p hp
        let hfilt := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
        let B₀ : {B : Finset β // B ∈ S.powersetCard l} :=
          ⟨p.2, Finset.mem_powersetCard.mpr ⟨p.1.subset hfilt.1, hfilt.2⟩⟩
        let π' : Finpartition (S \ B₀.1) := finpartitionErasePart p.1 hfilt.1
        have hext : extendByPowersetCard hl B₀ π' = p.1 := by
          ext C; simp [π', B₀, extendByPowersetCard_parts, Finset.insert_erase hfilt.1]
        have hcnt : partitionBlockSizeCount l p.1 - 1 = partitionBlockSizeCount l π' := by
          rw [← hext, partitionBlockSizeCount_extendByPowersetCard, Nat.add_sub_cancel]
        have hsdiff : (S \ p.2).card + l = S.card := by
          rw [Finset.card_sdiff_of_subset (p.1.subset hfilt.1), hfilt.2, Nat.sub_add_cancel hln]
        have hparts_card : p.1.parts.card = π'.parts.card + 1 :=
          (Finset.card_erase_add_one hfilt.1).symm
        have hprod :
            (∏ B ∈ p.1.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α)) =
              P * ∏ B ∈ π'.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α) := by
          simp only [π', P, finpartitionErasePart_parts, ← hfilt.2]
          exact (Finset.mul_prod_erase p.1.parts _ hfilt.1).symm
        rw [hcnt, gibbsEPPF_def, gibbsEPPF_def, hparts_card, hprod]
        simp only [V', B₀, hsdiff]; ring
    rw [hbij, Finset.sum_sigma]
    have hrl_add : r * l + l ≤ S.card := by simpa [Nat.succ_mul] using hrl
    have hinner : ∀ B₀ ∈ (S.powersetCard l).attach,
        (∑ π' : Finpartition (S \ B₀.1),
            P * (gibbsEPPF α V' π' *
              (((partitionBlockSizeCount l π').descFactorial r) : ℝ))) =
          P * (((S.card - l).factorial : ℝ) * P ^ r /
              (((l.factorial : ℝ) ^ r) * ((S.card - l * (r + 1)).factorial : ℝ)) *
            ∑ m ∈ Finset.range (S.card - (r + 1) * l + 1),
              V S.card (m + (r + 1)) * genStirlingNegOne α (S.card - (r + 1) * l) m) := by
      intro B₀ _
      have hmem := Finset.mem_powersetCard.mp B₀.2
      have hcard_sdiff : (S \ B₀.1).card = S.card - l := by
        rw [Finset.card_sdiff_of_subset hmem.1, hmem.2]
      have hrl' : r * l ≤ (S \ B₀.1).card := by
        rw [hcard_sdiff]; omega
      rw [← Finset.mul_sum, ih V' (S \ B₀.1) hrl', hcard_sdiff]
      have hsub1 : S.card - l - l * r = S.card - l * (r + 1) := by
        rw [Nat.sub_sub, Nat.mul_succ, add_comm]
      have hsub2 : S.card - l - r * l = S.card - (r + 1) * l := by
        rw [Nat.sub_sub, Nat.succ_mul, add_comm]
      rw [hsub1, hsub2]
      congr 2
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [V', Nat.sub_add_cancel hln, add_assoc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_attach,
      Finset.card_powersetCard, nsmul_eq_mul]
    have hchoose :
        (S.card.choose l : ℝ) * (l.factorial : ℝ) * ((S.card - l).factorial : ℝ) =
          (S.card.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
    have hlfac : (l.factorial : ℝ) ≠ 0 := by positivity
    have hremfac : ((S.card - l * (r + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hpowfac : (l.factorial : ℝ) ^ r ≠ 0 := pow_ne_zero r hlfac
    set sumS := ∑ m ∈ Finset.range (S.card - (r + 1) * l + 1),
      V S.card (m + (r + 1)) * genStirlingNegOne α (S.card - (r + 1) * l) m
    change (S.card.choose l : ℝ) *
        (P * (((S.card - l).factorial : ℝ) * P ^ r /
          (((l.factorial : ℝ) ^ r) * ((S.card - l * (r + 1)).factorial : ℝ)) * sumS)) =
      (S.card.factorial : ℝ) * P ^ (r + 1) /
        (((l.factorial : ℝ) ^ (r + 1)) * ((S.card - l * (r + 1)).factorial : ℝ)) * sumS
    rw [pow_succ, pow_succ]
    field_simp [hlfac, hremfac, hpowfac]
    calc
      (S.card.choose l : ℝ) * P * ((S.card - l).factorial : ℝ) * P ^ r * sumS * (l.factorial : ℝ)
        = ((S.card.choose l : ℝ) * (l.factorial : ℝ) * ((S.card - l).factorial : ℝ)) *
            (P ^ r * P) * sumS := by ring
      _ = (S.card.factorial : ℝ) * (P ^ r * P) * sumS := by rw [hchoose]
      _ = P * P ^ r * sumS * (S.card.factorial : ℝ) := by ring

end FactorialMoments

/-- Expected block-size count $\mathbb{E}_{\alpha, V}[C_{l, n}]$ ($r = 1$ moment): for
$1 \le l \le |S|$,
$$\sum_{\pi} p_{\alpha, V}(\pi)\, C_{l, |S|}(\pi)
  = \binom{|S|}{l} (1 - \alpha)_{l - 1}
    \sum_{m = 0}^{|S| - l} V_{|S|, m + 1} S_{|S| - l, m}^{-1, -\alpha}.$$ -/
theorem sum_gibbsEPPF_mul_partitionBlockSizeCount {β : Type*} [DecidableEq β]
    (α : ℝ) (V : ℕ → ℕ → ℝ) (S : Finset β) {l : ℕ} (hl : 1 ≤ l) (hln : l ≤ S.card) :
    ∑ π : Finpartition S, gibbsEPPF α V π * (partitionBlockSizeCount l π : ℝ) =
      (S.card.choose l : ℝ) * (ascPochhammer ℝ (l - 1)).eval (1 - α) *
        ∑ m ∈ Finset.range (S.card - l + 1),
          V S.card (m + 1) * genStirlingNegOne α (S.card - l) m := by
  have h1 := sum_gibbsEPPF_mul_descFactorial_partitionBlockSizeCount α V S hl (r := 1)
    (by simpa using hln)
  simp only [Nat.descFactorial_one, pow_one, mul_one, one_mul] at h1
  rw [h1]
  congr 1
  have hchoose :
      (S.card.choose l : ℝ) * (l.factorial : ℝ) * ((S.card - l).factorial : ℝ) =
        (S.card.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
  have hlfac : (l.factorial : ℝ) ≠ 0 := by positivity
  have hremfac : ((S.card - l).factorial : ℝ) ≠ 0 := by positivity
  rw [← hchoose]
  field_simp [hlfac, hremfac]

/-- Prior expected number of distinct species (blocks) $\mathbb{E}_{\alpha, V}[K_n]$ under a
Gibbs-type EPPF, obtained by summing $\mathbb{E}_{\alpha, V}[C_{l, n}]$ over $1 \le l \le |S|$. -/
theorem sum_gibbsEPPF_mul_parts_card {β : Type*} [DecidableEq β]
    (α : ℝ) (V : ℕ → ℕ → ℝ) (S : Finset β) :
    ∑ π : Finpartition S, gibbsEPPF α V π * (π.parts.card : ℝ) =
      ∑ l ∈ Finset.Icc 1 S.card,
        (S.card.choose l : ℝ) * (ascPochhammer ℝ (l - 1)).eval (1 - α) *
          ∑ m ∈ Finset.range (S.card - l + 1),
            V S.card (m + 1) * genStirlingNegOne α (S.card - l) m := by
  have hparts : ∀ π : Finpartition S,
      gibbsEPPF α V π * (π.parts.card : ℝ) =
        ∑ l ∈ Finset.Icc 1 S.card,
          gibbsEPPF α V π * (partitionBlockSizeCount l π : ℝ) := by
    intro π
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_partitionBlockSizeCount_eq_parts_card]
  simp_rw [hparts]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  exact sum_gibbsEPPF_mul_partitionBlockSizeCount α V S hl1 hln

/-- Combinatorial cancellation identity underlying the exact Good–Turing formula for Gibbs-type
superpopulations: for $1 \le l \le n$ and $\alpha < 1$, the ratio
$\frac{l + 1}{n + 1} \frac{\mathbb{E}_{\alpha, V}[C_{l+1, n+1}]}{\mathbb{E}_{\alpha, V}[C_{l, n}]}$
simplifies to $(l - \alpha)$ times the ratio of Stirling-weighted sums of $V_{n+1, \cdot}$ and
$V_{n, \cdot}$. -/
theorem gibbsGoodTuringCombinatorialRatio {α : ℝ} (hα : α < 1) (V : ℕ → ℕ → ℝ)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (hdenom : ∑ m ∈ Finset.range (n - l + 1),
      V n (m + 1) * genStirlingNegOne α (n - l) m ≠ 0) :
    ((l + 1 : ℝ) / (n + 1 : ℝ)) *
        (((n + 1).choose (l + 1) : ℝ) * (ascPochhammer ℝ l).eval (1 - α) *
          ∑ m ∈ Finset.range (n - l + 1),
            V (n + 1) (m + 1) * genStirlingNegOne α (n - l) m) /
        ((n.choose l : ℝ) * (ascPochhammer ℝ (l - 1)).eval (1 - α) *
          ∑ m ∈ Finset.range (n - l + 1),
            V n (m + 1) * genStirlingNegOne α (n - l) m) =
      ((l : ℝ) - α) *
        (∑ m ∈ Finset.range (n - l + 1),
          V (n + 1) (m + 1) * genStirlingNegOne α (n - l) m) /
        (∑ m ∈ Finset.range (n - l + 1),
          V n (m + 1) * genStirlingNegOne α (n - l) m) := by
  have hbinom_nat : (n + 1).choose (l + 1) * (l + 1) = (n + 1) * n.choose l :=
    (Nat.add_one_mul_choose_eq n l).symm
  have hbinom : ((l + 1 : ℝ) * ((n + 1).choose (l + 1) : ℝ)) =
      (n + 1 : ℝ) * (n.choose l : ℝ) := by
    rw [mul_comm]
    exact_mod_cast hbinom_nat
  have hpoch : (ascPochhammer ℝ l).eval (1 - α) =
      (ascPochhammer ℝ (l - 1)).eval (1 - α) * ((l : ℝ) - α) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, ascPochhammer_succ_eval]
    congr 1
    rw [Nat.cast_sub hl, Nat.cast_one]; ring
  have hchoose_pos : 0 < n.choose l := Nat.choose_pos hln
  have hchoose_ne : (n.choose l : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hpoch_ne : (ascPochhammer ℝ (l - 1)).eval (1 - α) ≠ 0 :=
    (ascPochhammer_pos (l - 1) (1 - α) (by linarith)).ne'
  set S_num := ∑ m ∈ Finset.range (n - l + 1),
    V (n + 1) (m + 1) * genStirlingNegOne α (n - l) m
  rw [hpoch]
  field_simp [hn1_ne, hchoose_ne, hpoch_ne, hdenom]
  calc
    (l + 1 : ℝ) * ((n + 1).choose (l + 1) : ℝ) * ((l : ℝ) - α) * S_num
      = ((n + 1 : ℝ) * (n.choose l : ℝ)) * ((l : ℝ) - α) * S_num := by rw [hbinom]
    _ = (n + 1 : ℝ) * ((l : ℝ) - α) * S_num * (n.choose l : ℝ) := by ring

/-! ### 5. Two-parameter Poisson-Dirichlet Gibbs weights and product-form characterization -/

/-- The Gibbs weight $V_{n, k} = (\theta + \alpha)_{k - 1 \uparrow \alpha} / (\theta + 1)_{n - 1}$
of the two-parameter Poisson-Dirichlet $(\alpha, \theta)$ model. -/
noncomputable def pdGibbsWeight (α θ : ℝ) (n k : ℕ) : ℝ :=
  ascStepFactorial (θ + α) α (k - 1) / (ascPochhammer ℝ (n - 1)).eval (θ + 1)

@[grind =]
theorem pdGibbsWeight_def (α θ : ℝ) (n k : ℕ) :
    pdGibbsWeight α θ n k =
      ascStepFactorial (θ + α) α (k - 1) / (ascPochhammer ℝ (n - 1)).eval (θ + 1) := by
  rfl

@[simp, grind =]
theorem pdGibbsWeight_one_one (α θ : ℝ) : pdGibbsWeight α θ 1 1 = 1 := by
  simp [pdGibbsWeight]

/-- Parameter domain of the two-parameter Poisson-Dirichlet $(\alpha, \theta)$ family:
either $0 \le \alpha < 1$ and $\theta > -\alpha$ (infinite-dimensional simplex), or
$\alpha < 0$ and $\theta = |\alpha| s$ for an integer $s \ge 1$ ($s$-dimensional symmetric
Dirichlet model). -/
def IsPDParameter (α θ : ℝ) : Prop :=
  (0 ≤ α ∧ α < 1 ∧ -α < θ) ∨ (α < 0 ∧ ∃ s : ℕ, 1 ≤ s ∧ θ = |α| * (s : ℝ))

theorem isPDParameter_def (α θ : ℝ) :
    IsPDParameter α θ ↔
      (0 ≤ α ∧ α < 1 ∧ -α < θ) ∨ (α < 0 ∧ ∃ s : ℕ, 1 ≤ s ∧ θ = |α| * (s : ℝ)) := by
  rfl

@[grind =]
theorem isPDParameter_iff (α θ : ℝ) :
    IsPDParameter α θ ↔
      (0 ≤ α ∧ α < 1 ∧ -α < θ) ∨ (α < 0 ∧ ∃ s : ℕ, 1 ≤ s ∧ θ = |α| * (s : ℝ)) := by
  rfl

/-- Every admissible Poisson-Dirichlet parameter pair satisfies $\alpha < 1$. -/
theorem IsPDParameter.lt_one {α θ : ℝ} (h : IsPDParameter α θ) : α < 1 := by
  rcases h with ⟨_, hα1, _⟩ | ⟨hα, _⟩ <;> linarith

/-- Every admissible Poisson-Dirichlet parameter pair satisfies $0 < \theta + 1$ (equivalently
$-1 < \theta$). -/
theorem IsPDParameter.theta_add_one_pos {α θ : ℝ} (h : IsPDParameter α θ) : 0 < θ + 1 := by
  rcases h with ⟨_, hα1, hθ⟩ | ⟨hα, s, hs, rfl⟩
  · linarith
  · have habs : 0 < |α| := abs_pos.mpr hα.ne
    have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith

/-- For `IsPDParameter α θ` and $m \in \mathbb{N}$, we have $0 < \theta + 1 + m$. -/
theorem IsPDParameter.theta_add_one_add_natCast_pos {α θ : ℝ} (h : IsPDParameter α θ) (m : ℕ) :
    0 < θ + 1 + (m : ℝ) := by
  have h1 := h.theta_add_one_pos
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- For `IsPDParameter α θ` and $1 \le m$, we have $0 < \theta + m$. -/
theorem IsPDParameter.theta_add_natCast_pos {α θ : ℝ} (h : IsPDParameter α θ)
    {m : ℕ} (hm : 1 ≤ m) : 0 < θ + (m : ℝ) := by
  have h1 := h.theta_add_one_pos
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- For `IsPDParameter α θ` and any $m \in \mathbb{N}$, the denominator Pochhammer value
$(\theta + 1)_m$ is strictly positive. -/
theorem IsPDParameter.eval_ascPochhammer_theta_add_one_pos {α θ : ℝ} (h : IsPDParameter α θ)
    (m : ℕ) : 0 < (ascPochhammer ℝ m).eval (θ + 1) :=
  ascPochhammer_pos m (θ + 1) h.theta_add_one_pos

/-- In the infinite-simplex regime $0 \le \alpha < 1$ and $-\alpha < \theta$, every weight
`pdGibbsWeight α θ n k` is strictly positive. -/
theorem pdGibbsWeight_pos_of_nonneg {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (n k : ℕ) : 0 < pdGibbsWeight α θ n k := by
  rw [pdGibbsWeight_def]
  exact div_pos (ascStepFactorial_pos_of_nonneg (by linarith) hα0 (k - 1))
    (ascPochhammer_pos (n - 1) (θ + 1) (by linarith))

/-- In the finite-simplex symmetric Dirichlet regime $\alpha < 0$ and $\theta = |\alpha| s$
with $1 \le k \le s$, `pdGibbsWeight α (|α| * s) n k` is strictly positive. -/
theorem pdGibbsWeight_pos_of_neg {α : ℝ} (hα : α < 0) {s k : ℕ} (hk : 1 ≤ k) (hks : k ≤ s)
    (n : ℕ) : 0 < pdGibbsWeight α (|α| * (s : ℝ)) n k := by
  rw [pdGibbsWeight_def]
  have habs : |α| = -α := abs_of_neg hα
  have hθ1 : 0 < |α| * (s : ℝ) + 1 := by
    have : 0 ≤ |α| * (s : ℝ) := by positivity
    linarith
  refine div_pos ?_ (ascPochhammer_pos (n - 1) (|α| * (s : ℝ) + 1) hθ1)
  refine ascStepFactorial_pos fun i hi ↦ ?_
  have hi_lt : i + 1 < s := by omega
  have hi_cast : (i : ℝ) + 1 < (s : ℝ) := by exact_mod_cast hi_lt
  rw [habs]
  nlinarith

/-- In the finite-simplex regime $\alpha < 0$ and $\theta = |\alpha| s$ with $1 \le s$,
`pdGibbsWeight α (|α| * s) n k` vanishes whenever the number of blocks exceeds $s$ ($s < k$). -/
theorem pdGibbsWeight_eq_zero_of_lt {α : ℝ} (hα : α < 0) {s k : ℕ} (hs : 1 ≤ s) (hsk : s < k)
    (n : ℕ) : pdGibbsWeight α (|α| * (s : ℝ)) n k = 0 := by
  rw [pdGibbsWeight_def, ascStepFactorial_def]
  have hmem : s - 1 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
  have hzero : |α| * (s : ℝ) + α + ((s - 1 : ℕ) : ℝ) * α = 0 := by
    rw [abs_of_neg hα, Nat.cast_sub hs, Nat.cast_one]; ring
  rw [Finset.prod_eq_zero hmem hzero, zero_div]

/-- Algebraic backward recursion for `pdGibbsWeight` whenever $1 \le k$, $1 \le n$, and
$\theta + n \ne 0$. -/
theorem pdGibbsWeight_backward_rec (α θ : ℝ) {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hθn : θ + (n : ℝ) ≠ 0) :
    pdGibbsWeight α θ n k =
      ((n : ℝ) - (k : ℝ) * α) * pdGibbsWeight α θ (n + 1) k +
        pdGibbsWeight α θ (n + 1) (k + 1) := by
  simp only [pdGibbsWeight_def, Nat.add_sub_cancel]
  have hpoch : (ascPochhammer ℝ n).eval (θ + 1) =
      (ascPochhammer ℝ (n - 1)).eval (θ + 1) * (θ + (n : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, ascPochhammer_succ_eval]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hstep : ascStepFactorial (θ + α) α k =
      ascStepFactorial (θ + α) α (k - 1) * (θ + (k : ℝ) * α) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, ascStepFactorial_succ]
    congr 1
    rw [Nat.cast_sub hk, Nat.cast_one]; ring
  rw [hpoch, hstep, ← mul_div_assoc, ← add_div]
  have hnum : ((n : ℝ) - (k : ℝ) * α) * ascStepFactorial (θ + α) α (k - 1) +
      ascStepFactorial (θ + α) α (k - 1) * (θ + (k : ℝ) * α) =
      ascStepFactorial (θ + α) α (k - 1) * (θ + (n : ℝ)) := by ring
  rw [hnum, mul_div_mul_right _ _ hθn]

/-- Every admissible Poisson-Dirichlet parameter pair `IsPDParameter α θ` defines a valid
Gnedin–Pitman Gibbs weight family `IsGibbsWeights α (pdGibbsWeight α θ)`. -/
theorem IsPDParameter.isGibbsWeights {α θ : ℝ} (h : IsPDParameter α θ) :
    IsGibbsWeights α (pdGibbsWeight α θ) := by
  refine ⟨h.lt_one, pdGibbsWeight_one_one α θ, ?_, ?_⟩
  · intro n k hk _
    rcases h with ⟨hα0, hα1, hθ⟩ | ⟨hα, s, hs, rfl⟩
    · exact (pdGibbsWeight_pos_of_nonneg hα0 hα1 hθ n k).le
    · rcases le_or_gt k s with hks | hsk
      · exact (pdGibbsWeight_pos_of_neg hα hk hks n).le
      · rw [pdGibbsWeight_eq_zero_of_lt hα hs hsk n]
  · intro n k hk hkn
    have hn : 1 ≤ n := le_trans hk hkn
    exact pdGibbsWeight_backward_rec α θ hk hn (h.theta_add_natCast_pos hn).ne'

/-- Closed-form evaluation of generalized Stirling sums against Poisson-Dirichlet Gibbs weights:
$\sum_{j=0}^m V_{n, j+1}^{\mathrm{PD}(\alpha, \theta)} S_{m, j}^{-1, -\alpha}
  = (\theta + \alpha)_m / (\theta + 1)_{n - 1}$. -/
theorem sum_pdGibbsWeight_mul_genStirlingNegOne (α θ : ℝ) (n m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), pdGibbsWeight α θ n (j + 1) * genStirlingNegOne α m j =
      (ascPochhammer ℝ m).eval (θ + α) / (ascPochhammer ℝ (n - 1)).eval (θ + 1) := by
  simp only [pdGibbsWeight_def, Nat.add_sub_cancel]
  have hmul : ∀ j : ℕ,
      (ascStepFactorial (θ + α) α j / (ascPochhammer ℝ (n - 1)).eval (θ + 1)) *
          genStirlingNegOne α m j =
        (genStirlingNegOne α m j * ascStepFactorial (θ + α) α j) /
          (ascPochhammer ℝ (n - 1)).eval (θ + 1) := fun _ ↦ by
    rw [div_mul_eq_mul_div, mul_comm]
  simp_rw [hmul]
  rw [← Finset.sum_div, ← eval_ascPochhammer_eq_sum_genStirlingNegOne]

/-- For Poisson-Dirichlet Gibbs weights with $1 \le n$, $-1 < \theta$, and non-vanishing weight
`pdGibbsWeight α θ n k ≠ 0`, the sequential old-species prediction probability depends only on
$n$ and the species multiplicity $l$ (and not on the block count $k$):
`gibbsOldSpeciesProb α (pdGibbsWeight α θ) n k l = (l - α) / (θ + n)`. -/
theorem gibbsOldSpeciesProb_pdGibbsWeight {α θ : ℝ} (hθ : -1 < θ)
    {n k : ℕ} (hn : 1 ≤ n) (l : ℕ) (hV_ne : pdGibbsWeight α θ n k ≠ 0) :
    gibbsOldSpeciesProb α (pdGibbsWeight α θ) n k l = ((l : ℝ) - α) / (θ + (n : ℝ)) := by
  have hden_n : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0 :=
    (ascPochhammer_pos (n - 1) (θ + 1) (by linarith)).ne'
  have hθn : θ + (n : ℝ) ≠ 0 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnum_ne : ascStepFactorial (θ + α) α (k - 1) ≠ 0 := by
    rw [pdGibbsWeight_def, div_ne_zero_iff] at hV_ne
    exact hV_ne.1
  have hpoch : (ascPochhammer ℝ n).eval (θ + 1) =
      (ascPochhammer ℝ (n - 1)).eval (θ + 1) * (θ + (n : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, ascPochhammer_succ_eval]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [gibbsOldSpeciesProb_def, pdGibbsWeight_def, pdGibbsWeight_def, Nat.add_sub_cancel, hpoch]
  field_simp [hden_n, hθn, hnum_ne]

/-- Ratio of consecutive-sample Stirling-weighted Poisson-Dirichlet sums: for $1 \le n$,
$-1 < \theta$, and $(\theta + \alpha)_m \ne 0$, the ratio equals $1 / (\theta + n)$. -/
theorem sum_pdGibbsWeight_succ_div_eq {α θ : ℝ} (hθ : -1 < θ)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (hpoch_ne : (ascPochhammer ℝ m).eval (θ + α) ≠ 0) :
    (∑ j ∈ Finset.range (m + 1), pdGibbsWeight α θ (n + 1) (j + 1) * genStirlingNegOne α m j) /
        (∑ j ∈ Finset.range (m + 1), pdGibbsWeight α θ n (j + 1) * genStirlingNegOne α m j) =
      1 / (θ + (n : ℝ)) := by
  have hden_n : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0 :=
    (ascPochhammer_pos (n - 1) (θ + 1) (by linarith)).ne'
  have hθn : θ + (n : ℝ) ≠ 0 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpoch : (ascPochhammer ℝ n).eval (θ + 1) =
      (ascPochhammer ℝ (n - 1)).eval (θ + 1) * (θ + (n : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, ascPochhammer_succ_eval]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [sum_pdGibbsWeight_mul_genStirlingNegOne, sum_pdGibbsWeight_mul_genStirlingNegOne,
    Nat.add_sub_cancel, hpoch]
  field_simp [hden_n, hθn, hpoch_ne]

/-- Gnedin–Pitman product-form characterization of Poisson-Dirichlet Gibbs weights:
if a Gibbs weight family `IsGibbsWeights α V` admits a product representation
$V_{n, k} = g(k) / h(n)$ for $1 \le k \le n$ with non-vanishing denominator $h(n) \ne 0$ for all
$n \ge 1$ (covering both infinite-simplex and finite-simplex regimes), then setting
$\theta := g(2) / g(1) - \alpha$ yields $-1 < \theta$ and
$V_{n, k} = \mathrm{pdGibbsWeight}\,\alpha\,\theta\,n\,k$ for all $1 \le k \le n$. -/
theorem eq_pdGibbsWeight_of_isGibbsWeights_mul_div {α : ℝ} {V : ℕ → ℕ → ℝ}
    {g h : ℕ → ℝ} (hV : IsGibbsWeights α V)
    (hprod : ∀ n k, 1 ≤ k → k ≤ n → V n k = g k / h n)
    (hh : ∀ n, 1 ≤ n → h n ≠ 0) :
    -1 < g 2 / g 1 - α ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α (g 2 / g 1 - α) n k := by
  set θ := g 2 / g 1 - α
  have hh1 : h 1 ≠ 0 := hh 1 le_rfl
  have hg1_eq_h1 : g 1 = h 1 :=
    (div_eq_one_iff_eq hh1).mp (by rw [← hprod 1 1 le_rfl le_rfl, hV.one_one])
  have hg1 : g 1 ≠ 0 := hg1_eq_h1 ▸ hh1
  have hh_rec : ∀ n, 1 ≤ n → h (n + 1) = h n * (θ + (n : ℝ)) := by
    intro n hn
    have hrec := hV.backward_rec le_rfl hn
    rw [hprod n 1 le_rfl hn, hprod (n + 1) 1 le_rfl (by omega),
      hprod (n + 1) 2 (by decide) (by omega)] at hrec
    have hhn : h n ≠ 0 := hh n hn
    have hhn1 : h (n + 1) ≠ 0 := hh (n + 1) (by omega)
    have hstep : g 1 * h (n + 1) = (((n : ℝ) - α) * g 1 + g 2) * h n := by
      field_simp [hhn, hhn1] at hrec
      simp only [Nat.cast_one, one_mul] at hrec
      linarith
    have hθ_mul : ((n : ℝ) - α) * g 1 + g 2 = g 1 * (θ + (n : ℝ)) := by
      simp only [θ]; field_simp [hg1]; ring
    rw [hθ_mul] at hstep
    exact mul_left_cancel₀ hg1 (by linarith)
  have hg_rec : ∀ k, 1 ≤ k → g (k + 1) = g k * (θ + (k : ℝ) * α) := by
    intro k hk
    have hrec := hV.backward_rec hk le_rfl
    rw [hprod k k hk le_rfl, hprod (k + 1) k hk (by omega),
      hprod (k + 1) (k + 1) (by omega) le_rfl] at hrec
    have hhk : h k ≠ 0 := hh k hk
    have hhk1 : h (k + 1) ≠ 0 := hh (k + 1) (by omega)
    have hstep : g k * h (k + 1) = (((k : ℝ) - (k : ℝ) * α) * g k + g (k + 1)) * h k := by
      field_simp [hhk, hhk1] at hrec; linarith
    rw [hh_rec k hk] at hstep
    have hcancel : g k * (θ + (k : ℝ)) = ((k : ℝ) - (k : ℝ) * α) * g k + g (k + 1) :=
      mul_right_cancel₀ hhk (by linarith)
    linarith
  have hh_closed : ∀ m : ℕ, h (m + 1) = h 1 * (ascPochhammer ℝ m).eval (θ + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hh_rec (m + 1) (Nat.succ_pos m), ih, ascPochhammer_succ_eval]
      simp only [Nat.cast_add, Nat.cast_one]; ring
  have hg_closed : ∀ m : ℕ, g (m + 1) = g 1 * ascStepFactorial (θ + α) α m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hg_rec (m + 1) (Nat.succ_pos m), ih, ascStepFactorial_succ]
      simp only [Nat.cast_add, Nat.cast_one]; ring
  have hθ_gt : -1 < θ := by
    have hV21_nonneg : 0 ≤ V 2 1 := hV.nonneg le_rfl (by decide)
    have hV21_eq : V 2 1 = 1 / (θ + 1) := by
      rw [hprod 2 1 le_rfl (by decide), hh_rec 1 le_rfl, Nat.cast_one, ← hg1_eq_h1]
      field_simp [hg1]
    have hV21_ne : V 2 1 ≠ 0 := by
      rw [hprod 2 1 le_rfl (by decide)]
      exact div_ne_zero hg1 (hh 2 (by decide))
    have hθ1_pos : 0 < θ + 1 :=
      one_div_pos.mp (hV21_eq ▸ lt_of_le_of_ne hV21_nonneg hV21_ne.symm)
    linarith
  refine ⟨hθ_gt, fun n k hk hkn ↦ ?_⟩
  have hn : 1 ≤ n := le_trans hk hkn
  rw [hprod n k hk hkn]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [hg_closed k', hh_closed n', ← hg1_eq_h1, pdGibbsWeight_def,
    Nat.add_sub_cancel, Nat.add_sub_cancel, mul_div_mul_left _ _ hg1]

/-- Strict non-vanishing Gnedin–Pitman product-form characterization: if `IsGibbsWeights α V`
satisfies $V_{n, k} = g(k) / h(n)$ for $1 \le k \le n$ with $g(k) \ne 0$ for all $k \ge 1$ and
$h(n) \ne 0$ for all $n \ge 1$, then $\theta := g(2) / g(1) - \alpha$ satisfies
$0 \le \alpha < 1$ and $-\alpha < \theta$ (hence `IsPDParameter α θ`), and
$V_{n, k} = \mathrm{pdGibbsWeight}\,\alpha\,\theta\,n\,k$ for all $1 \le k \le n$. -/
theorem isPDParameter_of_isGibbsWeights_mul_div {α : ℝ} {V : ℕ → ℕ → ℝ}
    {g h : ℕ → ℝ} (hV : IsGibbsWeights α V)
    (hprod : ∀ n k, 1 ≤ k → k ≤ n → V n k = g k / h n)
    (hg : ∀ k, 1 ≤ k → g k ≠ 0) (hh : ∀ n, 1 ≤ n → h n ≠ 0) :
    0 ≤ α ∧ α < 1 ∧ -α < g 2 / g 1 - α ∧
      IsPDParameter α (g 2 / g 1 - α) ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α (g 2 / g 1 - α) n k := by
  set θ := g 2 / g 1 - α
  obtain ⟨hθ1_lt, hV_eq⟩ := eq_pdGibbsWeight_of_isGibbsWeights_mul_div hV hprod hh
  have hθ1 : 0 < θ + 1 := by linarith
  have hpos_step : ∀ m : ℕ, 0 < ascStepFactorial (θ + α) α m := by
    intro m
    have hVm_nonneg : 0 ≤ V (m + 1) (m + 1) := hV.nonneg (Nat.succ_pos m) le_rfl
    have hVm_ne : V (m + 1) (m + 1) ≠ 0 := by
      rw [hprod (m + 1) (m + 1) (Nat.succ_pos m) le_rfl]
      exact div_ne_zero (hg (m + 1) (Nat.succ_pos m)) (hh (m + 1) (Nat.succ_pos m))
    have hVm_pos : 0 < V (m + 1) (m + 1) := lt_of_le_of_ne hVm_nonneg hVm_ne.symm
    rw [hV_eq (m + 1) (m + 1) (Nat.succ_pos m) le_rfl, pdGibbsWeight_def,
      Nat.add_sub_cancel] at hVm_pos
    exact (div_pos_iff_of_pos_right (ascPochhammer_pos m (θ + 1) hθ1)).mp hVm_pos
  have hlin_pos : ∀ m : ℕ, 0 < θ + α + (m : ℝ) * α := by
    intro m
    have hm1 := hpos_step (m + 1)
    rw [ascStepFactorial_succ] at hm1
    exact pos_of_mul_pos_right hm1 (hpos_step m).le
  have hθ_gt : -α < θ := by
    have h0 := hlin_pos 0
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    linarith
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα_neg
    obtain ⟨m, hm⟩ := exists_nat_gt ((θ + α) / (-α))
    have hlt : θ + α < (m : ℝ) * (-α) := (div_lt_iff₀ (neg_pos.mpr hα_neg)).mp hm
    linarith [hlin_pos m]
  exact ⟨hα_nonneg, hV.lt_one, hθ_gt, Or.inl ⟨hα_nonneg, hV.lt_one, hθ_gt⟩, hV_eq⟩

end Papers.arxiv_1901_09665
