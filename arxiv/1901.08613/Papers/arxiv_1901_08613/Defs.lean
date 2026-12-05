module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kean Fallon, Colin Giles, Hunter Rehm, Simon Wagner, Nathan Warnberg, "Rainbow numbers of [n] for
sum_{i=1}^{k-1} x_i = x_k", arXiv:1901.08613 (Australasian Journal of Combinatorics 77(1) (2020),
1-8), https://arxiv.org/abs/1901.08613. Original paper copyright (c) 2019-2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rainbow Numbers for Linear Equations and Exact Colorings

Core definitions and foundational properties for the formalization of Fallon, Giles, Rehm, Wagner,
and Warnberg, *Rainbow numbers of $[n]$ for $\sum_{i=1}^{k-1} x_i = x_k$* (arXiv:1901.08613;
*Australasian Journal of Combinatorics* 77(1) (2020), 1–8), Section 1 (`main.tex`).

## Main declarations

- `Papers.arxiv_1901_08613.LinearEq`, `Papers.arxiv_1901_08613.schurEq`: linear equations
  $\sum_{i=1}^k a_i x_i = b$ with nonzero integer coefficients and the generalized Schur equation
  $\sum_{i=1}^{k-1} x_i = x_k$.
- `Papers.arxiv_1901_08613.IsSolution`, `Papers.arxiv_1901_08613.HasSolution`:
  non-degenerate solutions in $[n] = \{1, \dots, n\}$, with the `Finset` subset characterization
  `Papers.arxiv_1901_08613.hasSolution_schurEq_iff` and
  `Papers.arxiv_1901_08613.hasSolution_schurEq_iff_finset`.
- `Papers.arxiv_1901_08613.IsExactColoring`, `Papers.arxiv_1901_08613.IsRainbowSolution`,
  `Papers.arxiv_1901_08613.HasRainbowSolution`, `Papers.arxiv_1901_08613.rainbowNumber`,
  `Papers.arxiv_1901_08613.IsExtremalColoring`: exact $r$-colorings of $[n]$ (with literal
  subtype-surjection equivalence), rainbow solutions (with set-cardinality characterization), the
  rainbow number $\mathrm{rb}([n], eq)$, and extremal colorings.
- `Papers.arxiv_1901_08613.le_rainbowNumber_of_exists_exact_not_hasRainbow`,
  `Papers.arxiv_1901_08613.rainbowNumber_le_of_forall_exact_hasRainbow`,
  `Papers.arxiv_1901_08613.rainbowNumber_eq_succ_of_not_hasSolution`: Observation 1.1
  and the no-solution threshold $\mathrm{rb}([n], eq) = n + 1$.
- `Papers.arxiv_1901_08613.firstOcc`, `Papers.arxiv_1901_08613.IsOrderedColoring`,
  `Papers.arxiv_1901_08613.existsUnique_perm_isOrderedColoring`,
  `Papers.arxiv_1901_08613.exists_perm_isOrderedColoring`: canonical color-ordering convention
  $s_0 < s_1 < \dots < s_{r-1}$ via color permutation.
- `Papers.arxiv_1901_08613.exampleOneTwoColoring`,
  `Papers.arxiv_1901_08613.rainbowNumber_schurEq_three_five`,
  `Papers.arxiv_1901_08613.exampleOneTwoCounterexample`: Example 1.2 showing
  $\mathrm{rb}([5], x_1 + x_2 = x_3) = 4$, plus a counterexample to the intermediate claim in
  Example 1.2 that every exact $4$-coloring of $[5]$ uses $4$ colors on $\{1,2,3,4\}$ or
  $\{2,3,4,5\}$.

## Source correspondence

- Section 1 (`main.tex`, lines 118–128): `LinearEq`, `schurEq`,
  `IsSolution`, `IsExactColoring`, `IsRainbowSolution`, `HasRainbowSolution`, `rainbowNumber`,
  `IsExtremalColoring`, `firstOcc`, `IsOrderedColoring`, `existsUnique_perm_isOrderedColoring`.
- Observation 1.1 (`main.tex`, lines 133–135):
  `le_rainbowNumber_of_exists_exact_not_hasRainbow`,
  `rainbowNumber_le_of_forall_exact_hasRainbow`.
- Example 1.2 (`main.tex`, lines 139–142): `exampleOneTwoColoring`,
  `rainbowNumber_schurEq_three_five`, `exampleOneTwoCounterexample`.

## Formalization notes

- Example 1.2 (`main.tex`, line 140) asserts that any exact $4$-coloring of $[5]$ must use $4$
  distinct colors on $\{1,2,3,4\}$ or $\{2,3,4,5\}$. The exact $4$-coloring
  `exampleOneTwoCounterexample` ($1 \mapsto 0$, $2, 3 \mapsto 1$, $4 \mapsto 2$, $5 \mapsto 3$)
  uses only $3$ colors on both $\{1,2,3,4\}$ and $\{2,3,4,5\}$; the conclusion
  $\mathrm{rb}([5], x_1+x_2=x_3) = 4$ remains true because at least one of $\{1,2,3\}$,
  $\{1,3,4\}$, $\{1,4,5\}$, $\{2,3,5\}$ is rainbow.
-/

@[expose] public section

namespace Papers.arxiv_1901_08613

/-! ### Linear equations and non-degenerate solutions -/

section Equations

/-- A linear equation $\sum_{i=1}^k a_i x_i = b$ on `k` variables with nonzero integer
coefficients. -/
@[ext]
structure LinearEq (k : ℕ) where
  /-- Coefficient of the `i`-th variable. -/
  coeff : Fin k → ℤ
  /-- Constant right-hand side. -/
  rhs : ℤ
  /-- Every coefficient is nonzero. -/
  coeff_ne_zero : ∀ i : Fin k, coeff i ≠ 0

/-- The generalized Schur equation $\sum_{i=1}^{k-1} x_i = x_k$, encoded as
$\sum_{i=0}^{k-2} x_i - x_{k-1} = 0$. -/
def schurEq (k : ℕ) : LinearEq k where
  coeff i := if i.1 + 1 < k then 1 else -1
  rhs := 0
  coeff_ne_zero i := by split_ifs <;> omega

@[simp, grind =]
theorem schurEq_coeff {k : ℕ} (i : Fin k) :
    (schurEq k).coeff i = if i.1 + 1 < k then 1 else -1 := rfl

@[simp, grind =]
theorem schurEq_rhs (k : ℕ) : (schurEq k).rhs = 0 := rfl

/-- A tuple `s : Fin k → ℕ` is a non-degenerate solution to `eq` in `[n] = {1, ..., n}` if all
coordinates lie in `Finset.Icc 1 n`, are pairwise distinct (`Function.Injective s`), and satisfy
`∑ i, eq.coeff i * (s i : ℤ) = eq.rhs`. -/
def IsSolution {k : ℕ} (eq : LinearEq k) (n : ℕ) (s : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, s i ∈ Finset.Icc 1 n) ∧ Function.Injective s ∧
    ∑ i : Fin k, eq.coeff i * (s i : ℤ) = eq.rhs

theorem isSolution_def {k : ℕ} (eq : LinearEq k) (n : ℕ) (s : Fin k → ℕ) :
    IsSolution eq n s ↔
      (∀ i : Fin k, s i ∈ Finset.Icc 1 n) ∧ Function.Injective s ∧
        ∑ i : Fin k, eq.coeff i * (s i : ℤ) = eq.rhs :=
  Iff.rfl

@[simp, grind =]
theorem isSolution_iff {k : ℕ} {eq : LinearEq k} {n : ℕ} {s : Fin k → ℕ} :
    IsSolution eq n s ↔
      (∀ i : Fin k, s i ∈ Finset.Icc 1 n) ∧ Function.Injective s ∧
        ∑ i : Fin k, eq.coeff i * (s i : ℤ) = eq.rhs :=
  Iff.rfl

theorem IsSolution.mono {k : ℕ} {eq : LinearEq k} {m n : ℕ} {s : Fin k → ℕ} (hmn : m ≤ n)
    (hs : IsSolution eq m s) : IsSolution eq n s :=
  ⟨fun i ↦ Finset.Icc_subset_Icc_right hmn (hs.1 i), hs.2⟩

theorem IsSolution.le_card {k : ℕ} {eq : LinearEq k} {n : ℕ} {s : Fin k → ℕ}
    (hs : IsSolution eq n s) : k ≤ n := by
  let f : Fin k → Finset.Icc 1 n := fun i ↦ ⟨s i, hs.1 i⟩
  have hf : Function.Injective f := fun _ _ h ↦ hs.2.1 (congrArg Subtype.val h)
  simpa using Fintype.card_le_of_injective f hf

/-- Existence of a non-degenerate solution to `eq` in `{1, ..., n}`. -/
def HasSolution {k : ℕ} (eq : LinearEq k) (n : ℕ) : Prop :=
  ∃ s : Fin k → ℕ, IsSolution eq n s

theorem hasSolution_def {k : ℕ} (eq : LinearEq k) (n : ℕ) :
    HasSolution eq n ↔ ∃ s : Fin k → ℕ, IsSolution eq n s :=
  Iff.rfl

@[simp, grind =]
theorem hasSolution_iff {k : ℕ} {eq : LinearEq k} {n : ℕ} :
    HasSolution eq n ↔ ∃ s : Fin k → ℕ, IsSolution eq n s :=
  Iff.rfl

theorem HasSolution.mono {k : ℕ} {eq : LinearEq k} {m n : ℕ} (hmn : m ≤ n)
    (h : HasSolution eq m) : HasSolution eq n :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.mono hmn⟩

theorem HasSolution.le {k : ℕ} {eq : LinearEq k} {n : ℕ} (h : HasSolution eq n) : k ≤ n :=
  let ⟨_, hs⟩ := h
  hs.le_card

private theorem sum_schurEq_cast_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) :
    (∑ i : Fin k, (schurEq k).coeff i * (s i : ℤ)) = 0 ↔
      ∑ i : Fin (k - 1), s ⟨i.1, by omega⟩ = s ⟨k - 1, by omega⟩ := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq.symm
  have hsum :
      ∑ i : Fin k, (schurEq k).coeff i * (s i : ℤ) =
        (∑ i : Fin (k - 1), (s ⟨i.1, by omega⟩ : ℤ)) - (s ⟨k - 1, by omega⟩ : ℤ) := by
    rw [← Equiv.sum_comp e (fun i ↦ (schurEq k).coeff i * (s i : ℤ)), Fin.sum_univ_castSucc]
    have hfront :
        ∑ i : Fin (k - 1), (schurEq k).coeff (e i.castSucc) * (s (e i.castSucc) : ℤ) =
          ∑ i : Fin (k - 1), (s ⟨i.1, by omega⟩ : ℤ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_val : (e i.castSucc).1 = i.1 := by simp [e, Fin.val_castSucc]
      have hi_lt : (e i.castSucc).1 + 1 < k := by rw [hi_val]; omega
      have hidx : e i.castSucc = ⟨i.1, by omega⟩ := Fin.ext hi_val
      rw [hidx, schurEq_coeff]
      split_ifs with h
      · exact one_mul _
      · exact absurd hi_lt (by rw [hi_val]; exact h)
    have hlast : (schurEq k).coeff (e (Fin.last (k - 1))) * (s (e (Fin.last (k - 1))) : ℤ) =
        -(s ⟨k - 1, by omega⟩ : ℤ) := by
      have hlast_val : (e (Fin.last (k - 1))).1 = k - 1 := by simp [e]
      have hlast_not : ¬((e (Fin.last (k - 1))).1 + 1 < k) := by rw [hlast_val]; omega
      have hidx : e (Fin.last (k - 1)) = ⟨k - 1, by omega⟩ := Fin.ext hlast_val
      rw [hidx, schurEq_coeff]
      split_ifs with h
      · exact absurd h (by simp; omega)
      · exact neg_one_mul _
    rw [hfront, hlast, sub_eq_add_neg]
  rw [hsum, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- Characterization of non-degenerate solutions to `schurEq k` for `1 ≤ k`. -/
theorem isSolution_schurEq_iff {k n : ℕ} (hk : 1 ≤ k) {s : Fin k → ℕ} :
    IsSolution (schurEq k) n s ↔
      (∀ i : Fin k, s i ∈ Finset.Icc 1 n) ∧ Function.Injective s ∧
        ∑ i : Fin (k - 1), s ⟨i.1, by omega⟩ = s ⟨k - 1, by omega⟩ := by
  simp only [isSolution_iff, schurEq_rhs]
  rw [sum_schurEq_cast_eq_zero_iff hk s]

/-- Explicit characterization of solutions to `schurEq 3`, i.e., `x₁ + x₂ = x₃`. -/
theorem isSolution_schurEq_three_iff {n : ℕ} {s : Fin 3 → ℕ} :
    IsSolution (schurEq 3) n s ↔
      (∀ i : Fin 3, s i ∈ Finset.Icc 1 n) ∧ Function.Injective s ∧ s 0 + s 1 = s 2 := by
  rw [isSolution_schurEq_iff (by omega), Fin.sum_univ_two]
  rfl

/-- Explicit characterization of solutions to `schurEq 4`, i.e., `x₁ + x₂ + x₃ = x₄`. -/
theorem isSolution_schurEq_four_iff {n : ℕ} {s : Fin 4 → ℕ} :
    IsSolution (schurEq 4) n s ↔
      (∀ i : Fin 4, s i ∈ Finset.Icc 1 n) ∧ Function.Injective s ∧
        s 0 + s 1 + s 2 = s 3 := by
  rw [isSolution_schurEq_iff (by omega), Fin.sum_univ_three]
  rfl

/-- For `k ≥ 3`, `schurEq k` admits a non-degenerate solution in `{1, ..., n}` iff
`k * (k - 1) / 2 ≤ n`. -/
theorem hasSolution_schurEq_iff {k n : ℕ} (hk : 3 ≤ k) :
    HasSolution (schurEq k) n ↔ k * (k - 1) / 2 ≤ n := by
  have hsum_range_tri : 2 * ∑ i : Fin (k - 1), (i.1 + 1) = k * (k - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ x + 1) (k - 1)]
    have hid : ∑ x ∈ Finset.range (k - 1), (x + 1) =
        (∑ x ∈ Finset.range (k - 1), x) + (k - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hid, mul_add, mul_comm 2 (∑ x ∈ Finset.range (k - 1), x), Finset.sum_range_id_mul_two]
    rcases k with _ | _ | p
    · omega
    · omega
    · simp only [Nat.add_sub_cancel]
      ring
  constructor
  · rintro ⟨s, hs⟩
    rw [isSolution_schurEq_iff (by omega)] at hs
    rcases hs with ⟨hIcc, hinj, hsum⟩
    let S : Finset ℕ := Finset.univ.image (fun i : Fin (k - 1) ↦ s ⟨i.1, by omega⟩)
    have hS_inj : Function.Injective (fun i : Fin (k - 1) ↦ s ⟨i.1, by omega⟩) :=
      fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val (hinj h))
    have hS_card : S.card = k - 1 := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
    have hS_pos : ∀ x ∈ S, 1 ≤ x := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_Icc.mp (hIcc _)).1
    let f := S.orderEmbOfFin hS_card
    have hf_ge_nat : ∀ m (hm : m < k - 1), m + 1 ≤ f ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact hS_pos _ (S.orderEmbOfFin_mem hS_card ⟨0, hm⟩)
      | succ m ih =>
        intro hm
        have hm' : m < k - 1 := by omega
        have hlt := f.strictMono (show (⟨m, hm'⟩ : Fin (k - 1)) < ⟨m + 1, hm⟩ from by
          simp [Fin.lt_def])
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm') hlt)
    have hsum_S : ∑ x ∈ S, x = ∑ i : Fin (k - 1), f i := by
      rw [← Finset.image_orderEmbOfFin_univ S hS_card, Finset.sum_image]
      intro _ _ _ _ h; exact f.injective h
    have hS_ge_range : ∑ i : Fin (k - 1), (i.1 + 1) ≤ ∑ x ∈ S, x := by
      rw [hsum_S]
      exact Finset.sum_le_sum fun i _ ↦ hf_ge_nat i.1 i.2
    have hsum_S_eq : ∑ x ∈ S, x = ∑ i : Fin (k - 1), s ⟨i.1, by omega⟩ :=
      Finset.sum_image fun _ _ _ _ h ↦ hS_inj h
    have hlast_le : s ⟨k - 1, by omega⟩ ≤ n := (Finset.mem_Icc.mp (hIcc _)).2
    have hbound : k * (k - 1) ≤ 2 * n := by
      calc k * (k - 1) = 2 * ∑ i : Fin (k - 1), (i.1 + 1) := hsum_range_tri.symm
        _ ≤ 2 * ∑ x ∈ S, x := Nat.mul_le_mul_left 2 hS_ge_range
        _ = 2 * ∑ i : Fin (k - 1), s ⟨i.1, by omega⟩ := by rw [hsum_S_eq]
        _ = 2 * s ⟨k - 1, by omega⟩ := by rw [hsum]
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hlast_le
    exact (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)).2 (by omega)
  · intro hn
    let s : Fin k → ℕ := fun i ↦ if i.1 + 1 < k then i.1 + 1 else k * (k - 1) / 2
    refine ⟨s, (isSolution_schurEq_iff (by omega)).2 ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩⟩
    · dsimp only [s]
      split_ifs with hlt
      · have hle : i.1 + 1 ≤ k - 1 := by omega
        have htri_le : k - 1 ≤ k * (k - 1) / 2 := by
          have : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by omega)
        exact Finset.mem_Icc.mpr ⟨by omega, le_trans hle (le_trans htri_le hn)⟩
      · have hpos : 1 ≤ k * (k - 1) / 2 := by
          have : 2 ≤ k * (k - 1) := by
            have := Nat.mul_le_mul (by omega : 2 ≤ k) (by omega : 1 ≤ k - 1)
            omega
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by omega)
        exact Finset.mem_Icc.mpr ⟨hpos, hn⟩
    · dsimp only [s] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · have hgt : k - 1 < k * (k - 1) / 2 := by
          have hmul : 3 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hk
          omega
        omega
      · have hgt : k - 1 < k * (k - 1) / 2 := by
          have hmul : 3 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hk
          omega
        omega
      · exact Fin.ext (by omega)
    · have hfront : ∑ i : Fin (k - 1), s ⟨i.1, by omega⟩ = ∑ i : Fin (k - 1), (i.1 + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.1 + 1 < k := by omega
        simp [s, hi]
      have hlast : s ⟨k - 1, by omega⟩ = k * (k - 1) / 2 := by
        have hnot : ¬((k - 1) + 1 < k) := by omega
        simp [s, hnot]
      rw [hfront, hlast]
      omega

/-- Equivalent unordered-set formulation of `HasSolution (schurEq k) n` for `3 ≤ k`:
there is a `k`-element subset `S ⊆ {1, ..., n}` whose maximum equals the sum of its remaining
elements. -/
theorem hasSolution_schurEq_iff_finset {k n : ℕ} (hk : 3 ≤ k) :
    HasSolution (schurEq k) n ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ S.card = k ∧
        ∃ hS : S.Nonempty, ∑ x ∈ S.erase (S.max' hS), x = S.max' hS := by
  constructor
  · rintro ⟨s, hs⟩
    rw [isSolution_schurEq_iff (by omega)] at hs
    rcases hs with ⟨hIcc, hinj, hsum⟩
    refine ⟨Finset.univ.image s, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hIcc i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · have hne : (Finset.univ.image s).Nonempty :=
        ⟨s ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      refine ⟨hne, ?_⟩
      have hmax : (Finset.univ.image s).max' hne = s ⟨k - 1, by omega⟩ := by
        apply le_antisymm
        · rw [Finset.max'_le_iff]
          intro y hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          by_cases hi : i.1 = k - 1
          · exact le_of_eq (congrArg s (Fin.ext hi))
          · have hi_lt : i.1 < k - 1 := by omega
            have hle_sum : s i ≤ ∑ j : Fin (k - 1), s ⟨j.1, by omega⟩ := by
              have hmem : (⟨i.1, hi_lt⟩ : Fin (k - 1)) ∈ Finset.univ := Finset.mem_univ _
              have hle := Finset.single_le_sum (f := fun j : Fin (k - 1) ↦ s ⟨j.1, by omega⟩)
                (fun _ _ ↦ Nat.zero_le _) hmem
              simpa using hle
            omega
        · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have herase : (Finset.univ.image s).erase (s ⟨k - 1, by omega⟩) =
          Finset.univ.image (fun j : Fin (k - 1) ↦ s ⟨j.1, by omega⟩) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne_y, i, rfl⟩
          have hi : i.1 ≠ k - 1 := fun h ↦ hne_y (congrArg s (Fin.ext h))
          exact ⟨⟨i.1, by omega⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          refine ⟨fun h ↦ ?_, ⟨j.1, by omega⟩, rfl⟩
          have hj := congrArg Fin.val (hinj h)
          have hj_lt : j.1 < k - 1 := j.isLt
          change j.1 = k - 1 at hj
          omega
      rw [hmax, herase, Finset.sum_image, hsum]
      intro a _ b _ h
      exact Fin.ext (by simpa using congrArg Fin.val (hinj h))
  · rintro ⟨S, hS_sub, hS_card, hS_ne, hS_sum⟩
    let E := S.erase (S.max' hS_ne)
    have hE_card : E.card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem S hS_ne), hS_card]
    let f := E.orderEmbOfFin hE_card
    let s : Fin k → ℕ := fun i ↦
      if hi : i.1 < k - 1 then f ⟨i.1, hi⟩ else S.max' hS_ne
    refine ⟨s, (isSolution_schurEq_iff (by omega)).2 ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩⟩
    · dsimp only [s]
      split_ifs with hi
      · exact hS_sub (Finset.mem_of_mem_erase (E.orderEmbOfFin_mem hE_card ⟨i.1, hi⟩))
      · exact hS_sub (Finset.max'_mem S hS_ne)
    · dsimp only [s] at hij
      split_ifs at hij with hi hj hj
      · have hfin : (⟨i.1, hi⟩ : Fin (k - 1)) = ⟨j.1, hj⟩ := f.injective hij
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      · have hmem := E.orderEmbOfFin_mem hE_card ⟨i.1, hi⟩
        rw [hij] at hmem
        exact False.elim ((Finset.notMem_erase _ S) hmem)
      · have hmem := E.orderEmbOfFin_mem hE_card ⟨j.1, hj⟩
        rw [← hij] at hmem
        exact False.elim ((Finset.notMem_erase _ S) hmem)
      · exact Fin.ext (by omega)
    · have hfront : ∑ i : Fin (k - 1), s ⟨i.1, by omega⟩ = ∑ i : Fin (k - 1), f i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [s, i.isLt]
      have hlast : s ⟨k - 1, by omega⟩ = S.max' hS_ne := by
        simp [s]
      rw [hfront, hlast, ← hS_sum]
      have himg : Finset.image (E.orderEmbOfFin hE_card) Finset.univ = S.erase (S.max' hS_ne) :=
        Finset.image_orderEmbOfFin_univ E hE_card
      conv_rhs => rw [← himg]
      rw [Finset.sum_image fun _ _ _ _ h ↦ (E.orderEmbOfFin hE_card).injective h]

end Equations

/-! ### Exact colorings, rainbow solutions, and rainbow numbers -/

section ColoringsAndRainbowNumber

/-- An exact `r`-coloring of `[n] = {1, ..., n}` with color palette `Fin r`: every color `j : Fin r`
is attained at some `x ∈ {1, ..., n}`. -/
def IsExactColoring (n r : ℕ) (c : ℕ → Fin r) : Prop :=
  ∀ j : Fin r, ∃ x ∈ Finset.Icc 1 n, c x = j

theorem isExactColoring_def (n r : ℕ) (c : ℕ → Fin r) :
    IsExactColoring n r c ↔ ∀ j : Fin r, ∃ x ∈ Finset.Icc 1 n, c x = j :=
  Iff.rfl

@[simp, grind =]
theorem isExactColoring_iff {n r : ℕ} {c : ℕ → Fin r} :
    IsExactColoring n r c ↔ ∀ j : Fin r, ∃ x ∈ Finset.Icc 1 n, c x = j :=
  Iff.rfl

theorem isExactColoring_iff_image_eq_univ {n r : ℕ} {c : ℕ → Fin r} :
    IsExactColoring n r c ↔ (Finset.Icc 1 n).image c = Finset.univ := by
  simp [isExactColoring_iff, Finset.ext_iff]

theorem isExactColoring_iff_surjective_subtype {n r : ℕ} {c : ℕ → Fin r} :
    IsExactColoring n r c ↔ Function.Surjective (fun x : Finset.Icc 1 n ↦ c x.1) := by
  simp only [isExactColoring_iff, Function.Surjective]
  constructor
  · intro h j
    obtain ⟨x, hx, rfl⟩ := h j
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro h j
    obtain ⟨⟨x, hx⟩, rfl⟩ := h j
    exact ⟨x, hx, rfl⟩

/-- `IsExactColoring n r c` yields `r ≤ n`. -/
theorem IsExactColoring.le {n r : ℕ} {c : ℕ → Fin r} (hc : IsExactColoring n r c) : r ≤ n := by
  have hcard : (Finset.univ : Finset (Fin r)).card ≤ (Finset.Icc 1 n).card := by
    rw [← isExactColoring_iff_image_eq_univ.mp hc]
    exact Finset.card_image_le
  simpa using hcard

/-- Post-composition with a bijection preserves exactness of a coloring. -/
theorem IsExactColoring.comp_equiv {n r : ℕ} {c : ℕ → Fin r} (e : Fin r ≃ Fin r)
    (hc : IsExactColoring n r c) : IsExactColoring n r (e ∘ c) := fun j ↦ by
  obtain ⟨x, hx, hxj⟩ := hc (e.symm j)
  exact ⟨x, hx, by simp [hxj]⟩

/-- For `1 ≤ r ≤ n`, there exists an exact `r`-coloring of `[n]`. -/
theorem exists_isExactColoring {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ c : ℕ → Fin r, IsExactColoring n r c := by
  refine ⟨fun x ↦ ⟨min (x - 1) (r - 1), by omega⟩, fun j ↦ ?_⟩
  refine ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
  simp only [Nat.add_sub_cancel]
  exact Nat.min_eq_left (by omega)

/-- Equivalence between surjective `[n] → [r]` colorings and exact `Fin r`-colorings. -/
theorem exists_surjective_Icc_iff_exists_isExactColoring {n r : ℕ} (hr : 1 ≤ r) :
    (∃ f : {x : ℕ // 1 ≤ x ∧ x ≤ n} → {y : ℕ // 1 ≤ y ∧ y ≤ r}, Function.Surjective f) ↔
      ∃ c : ℕ → Fin r, IsExactColoring n r c := by
  let e : Fin r ≃ {y : ℕ // 1 ≤ y ∧ y ≤ r} :=
    { toFun := fun j ↦ ⟨j.1 + 1, by omega, by omega⟩
      invFun := fun y ↦ ⟨y.1 - 1, by omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp; omega) }
  constructor
  · rintro ⟨f, hf⟩
    let c : ℕ → Fin r := fun x ↦
      if hx : 1 ≤ x ∧ x ≤ n then e.symm (f ⟨x, hx⟩) else ⟨0, hr⟩
    refine ⟨c, fun j ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, hfx⟩ := hf (e j)
    refine ⟨x, Finset.mem_Icc.mpr hx, ?_⟩
    simp [c, hx, hfx]
  · rintro ⟨c, hc⟩
    refine ⟨fun x ↦ e (c x.1), fun y ↦ ?_⟩
    obtain ⟨x, hx, hcx⟩ := hc (e.symm y)
    refine ⟨⟨x, Finset.mem_Icc.mp hx⟩, ?_⟩
    simp [hcx]

/-- A non-degenerate solution `s : Fin k → ℕ` to `eq` in `[n]` is *rainbow* under `c : ℕ → κ`
if `c ∘ s` is injective. -/
def IsRainbowSolution {k : ℕ} {κ : Type*} (eq : LinearEq k) (n : ℕ) (c : ℕ → κ)
    (s : Fin k → ℕ) : Prop :=
  IsSolution eq n s ∧ Function.Injective (c ∘ s)

theorem isRainbowSolution_def {k : ℕ} {κ : Type*} (eq : LinearEq k) (n : ℕ) (c : ℕ → κ)
    (s : Fin k → ℕ) :
    IsRainbowSolution eq n c s ↔ IsSolution eq n s ∧ Function.Injective (c ∘ s) :=
  Iff.rfl

@[simp, grind =]
theorem isRainbowSolution_iff {k : ℕ} {κ : Type*} {eq : LinearEq k} {n : ℕ} {c : ℕ → κ}
    {s : Fin k → ℕ} :
    IsRainbowSolution eq n c s ↔ IsSolution eq n s ∧ Function.Injective (c ∘ s) :=
  Iff.rfl

/-- Cardinality characterization `|{c(s₁), ..., c(s_k)}| = k` of a rainbow solution. -/
theorem isRainbowSolution_iff_card_image {k : ℕ} {κ : Type*} [DecidableEq κ]
    {eq : LinearEq k} {n : ℕ} {c : ℕ → κ} {s : Fin k → ℕ} :
    IsRainbowSolution eq n c s ↔
      IsSolution eq n s ∧ (Finset.univ.image (c ∘ s)).card = k := by
  rw [isRainbowSolution_iff, and_congr_right_iff]
  intro _
  constructor
  · intro hinj
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · intro hcard
    have hcard' : (Finset.univ.image (c ∘ s)).card = (Finset.univ : Finset (Fin k)).card := by
      simpa using hcard
    have hinjOn := Finset.injOn_of_card_image_eq hcard'
    exact fun i j hij ↦ hinjOn (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij

/-- Injectivity of `c ∘ s` automatically implies non-degeneracy (`Function.Injective s`). -/
theorem IsRainbowSolution.of_inj_color {k : ℕ} {κ : Type*} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → κ} {s : Fin k → ℕ} (hIcc : ∀ i, s i ∈ Finset.Icc 1 n)
    (hsum : ∑ i : Fin k, eq.coeff i * (s i : ℤ) = eq.rhs)
    (hcol : Function.Injective (c ∘ s)) :
    IsRainbowSolution eq n c s :=
  ⟨⟨hIcc, fun _ _ hij ↦ hcol (congrArg c hij), hsum⟩, hcol⟩

theorem IsRainbowSolution.mono {k : ℕ} {κ : Type*} {eq : LinearEq k} {m n : ℕ}
    {c : ℕ → κ} {s : Fin k → ℕ} (hmn : m ≤ n) (hs : IsRainbowSolution eq m c s) :
    IsRainbowSolution eq n c s :=
  ⟨hs.1.mono hmn, hs.2⟩

theorem IsRainbowSolution.of_comp {k : ℕ} {κ κ' : Type*} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → κ} (f : κ → κ') {s : Fin k → ℕ} (hs : IsRainbowSolution eq n (f ∘ c) s) :
    IsRainbowSolution eq n c s :=
  ⟨hs.1, fun _ _ hij ↦ hs.2 (congrArg f hij)⟩

theorem IsRainbowSolution.comp_injective {k : ℕ} {κ κ' : Type*} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → κ} {f : κ → κ'} (hf : Function.Injective f) {s : Fin k → ℕ}
    (hs : IsRainbowSolution eq n c s) :
    IsRainbowSolution eq n (f ∘ c) s :=
  ⟨hs.1, hf.comp hs.2⟩

theorem isRainbowSolution_comp_equiv_iff {k : ℕ} {κ κ' : Type*} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → κ} (e : κ ≃ κ') {s : Fin k → ℕ} :
    IsRainbowSolution eq n (e ∘ c) s ↔ IsRainbowSolution eq n c s :=
  ⟨fun h ↦ h.of_comp e, fun h ↦ h.comp_injective e.injective⟩

/-- `c` admits a rainbow solution to `eq` in `[n]`. -/
def HasRainbowSolution {k : ℕ} {κ : Type*} (eq : LinearEq k) (n : ℕ) (c : ℕ → κ) : Prop :=
  ∃ s : Fin k → ℕ, IsRainbowSolution eq n c s

theorem hasRainbowSolution_def {k : ℕ} {κ : Type*} (eq : LinearEq k) (n : ℕ) (c : ℕ → κ) :
    HasRainbowSolution eq n c ↔ ∃ s : Fin k → ℕ, IsRainbowSolution eq n c s :=
  Iff.rfl

@[simp, grind =]
theorem hasRainbowSolution_iff {k : ℕ} {κ : Type*} {eq : LinearEq k} {n : ℕ} {c : ℕ → κ} :
    HasRainbowSolution eq n c ↔ ∃ s : Fin k → ℕ, IsRainbowSolution eq n c s :=
  Iff.rfl

theorem HasRainbowSolution.mono {k : ℕ} {κ : Type*} {eq : LinearEq k} {m n : ℕ}
    {c : ℕ → κ} (hmn : m ≤ n) (h : HasRainbowSolution eq m c) :
    HasRainbowSolution eq n c :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.mono hmn⟩

theorem HasRainbowSolution.of_comp {k : ℕ} {κ κ' : Type*} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → κ} (f : κ → κ') (h : HasRainbowSolution eq n (f ∘ c)) :
    HasRainbowSolution eq n c :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.of_comp f⟩

theorem HasRainbowSolution.comp_injective {k : ℕ} {κ κ' : Type*} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → κ} {f : κ → κ'} (hf : Function.Injective f) (h : HasRainbowSolution eq n c) :
    HasRainbowSolution eq n (f ∘ c) :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.comp_injective hf⟩

theorem hasRainbowSolution_comp_equiv_iff {k : ℕ} {κ κ' : Type*} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → κ} (e : κ ≃ κ') :
    HasRainbowSolution eq n (e ∘ c) ↔ HasRainbowSolution eq n c :=
  ⟨fun h ↦ h.of_comp e, fun h ↦ h.comp_injective e.injective⟩

theorem HasRainbowSolution.hasSolution {k : ℕ} {κ : Type*} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → κ} (h : HasRainbowSolution eq n c) : HasSolution eq n :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.1⟩

theorem HasRainbowSolution.of_eqOn {k : ℕ} {κ : Type*} {eq : LinearEq k} {n : ℕ}
    {c₁ c₂ : ℕ → κ} (heq : Set.EqOn c₁ c₂ (Set.Icc 1 n))
    (h : HasRainbowSolution eq n c₁) : HasRainbowSolution eq n c₂ := by
  obtain ⟨s, hs_sol, hs_inj⟩ := h
  refine ⟨s, hs_sol, fun i j hij ↦ hs_inj ?_⟩
  have hi : s i ∈ Set.Icc 1 n := Finset.mem_Icc.mp (hs_sol.1 i)
  have hj : s j ∈ Set.Icc 1 n := Finset.mem_Icc.mp (hs_sol.1 j)
  dsimp only [Function.comp_apply] at hij ⊢
  rwa [heq hi, heq hj]

/-- Merging colors preserves absence of rainbow solutions: if an exact `r₂`-coloring avoids rainbow
solutions and `1 ≤ r₁ ≤ r₂`, then there is an exact `r₁`-coloring avoiding rainbow solutions. -/
theorem exists_isExactColoring_not_hasRainbow_of_le {k : ℕ} {eq : LinearEq k} {n r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hrr : r₁ ≤ r₂) {c : ℕ → Fin r₂}
    (hc : IsExactColoring n r₂ c) (hno : ¬ HasRainbowSolution eq n c) :
    ∃ c' : ℕ → Fin r₁, IsExactColoring n r₁ c' ∧ ¬ HasRainbowSolution eq n c' := by
  let f : Fin r₂ → Fin r₁ := fun j ↦ ⟨min j.1 (r₁ - 1), by omega⟩
  refine ⟨f ∘ c, fun i ↦ ?_, fun h ↦ hno (h.of_comp f)⟩
  obtain ⟨x, hx, hcx⟩ := hc ⟨i.1, by omega⟩
  refine ⟨x, hx, Fin.ext ?_⟩
  simp only [Function.comp_apply, f, hcx]
  exact Nat.min_eq_left (by omega)

/-- The rainbow number $\mathrm{rb}([n], eq)$: the smallest `r ≥ 1` such that every exact
`r`-coloring of `{1, ..., n}` admits a rainbow solution to `eq`. When no non-degenerate solutions
exist in `[n]`, no `1 ≤ r ≤ n` qualifies while `r = n + 1` qualifies vacuously, giving
`rainbowNumber eq n = n + 1`. -/
noncomputable def rainbowNumber {k : ℕ} (eq : LinearEq k) (n : ℕ) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∀ c : ℕ → Fin r, IsExactColoring n r c → HasRainbowSolution eq n c}

theorem rainbowNumber_def {k : ℕ} (eq : LinearEq k) (n : ℕ) :
    rainbowNumber eq n =
      sInf {r : ℕ | 1 ≤ r ∧ ∀ c : ℕ → Fin r, IsExactColoring n r c → HasRainbowSolution eq n c} :=
  rfl

private theorem mem_rainbowNumber_set_succ {k : ℕ} (eq : LinearEq k) (n : ℕ) :
    n + 1 ∈
      {r : ℕ | 1 ≤ r ∧ ∀ c : ℕ → Fin r, IsExactColoring n r c → HasRainbowSolution eq n c} := by
  refine ⟨Nat.succ_pos n, fun c hc ↦ ?_⟩
  have hle := hc.le
  omega

theorem one_le_rainbowNumber {k : ℕ} (eq : LinearEq k) (n : ℕ) : 1 ≤ rainbowNumber eq n := by
  rw [rainbowNumber_def]
  exact (Nat.sInf_mem ⟨n + 1, mem_rainbowNumber_set_succ eq n⟩).1

theorem rainbowNumber_le_succ {k : ℕ} (eq : LinearEq k) (n : ℕ) : rainbowNumber eq n ≤ n + 1 := by
  rw [rainbowNumber_def]
  exact Nat.sInf_le (mem_rainbowNumber_set_succ eq n)

/-- Every exact `(rainbowNumber eq n)`-coloring of `[n]` admits a rainbow solution. -/
theorem hasRainbowSolution_of_isExactColoring_rainbowNumber {k : ℕ} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → Fin (rainbowNumber eq n)} (hc : IsExactColoring n (rainbowNumber eq n) c) :
    HasRainbowSolution eq n c := by
  have hmem := Nat.sInf_mem ⟨n + 1, mem_rainbowNumber_set_succ eq n⟩
  rw [← rainbowNumber_def] at hmem
  exact hmem.2 c hc

/-- Every exact `r`-coloring of `[n]` with `rainbowNumber eq n ≤ r` admits a rainbow solution. -/
theorem hasRainbowSolution_of_rainbowNumber_le {k : ℕ} {eq : LinearEq k} {n r : ℕ}
    (hr : rainbowNumber eq n ≤ r) {c : ℕ → Fin r} (hc : IsExactColoring n r c) :
    HasRainbowSolution eq n c := by
  by_contra hno
  obtain ⟨c', hc', hno'⟩ :=
    exists_isExactColoring_not_hasRainbow_of_le (one_le_rainbowNumber eq n) hr hc hno
  exact hno' (hasRainbowSolution_of_isExactColoring_rainbowNumber hc')

/-- Lower bound criterion for the rainbow number: if `c` is an exact `(r - 1)`-coloring of `[n]`
that avoids rainbow solutions to `eq`, then `r ≤ rainbowNumber eq n`. -/
theorem le_rainbowNumber_of_exists_exact_not_hasRainbow {k : ℕ} {eq : LinearEq k} {n r : ℕ}
    {c : ℕ → Fin (r - 1)} (hc : IsExactColoring n (r - 1) c)
    (hno : ¬ HasRainbowSolution eq n c) :
    r ≤ rainbowNumber eq n := by
  by_contra hlt
  have hr_ge : 2 ≤ r := by
    by_cases h0 : r = 0
    · omega
    · by_cases h1 : r = 1
      · subst h1
        have := one_le_rainbowNumber eq n
        omega
      · omega
  have hrb_le : rainbowNumber eq n ≤ r - 1 := by omega
  exact hno (hasRainbowSolution_of_rainbowNumber_le hrb_le hc)

/-- Upper bound criterion for the rainbow number: if `1 ≤ r` and every exact `r`-coloring of
`[n]` admits a rainbow solution to `eq`, then `rainbowNumber eq n ≤ r`. -/
theorem rainbowNumber_le_of_forall_exact_hasRainbow {k : ℕ} {eq : LinearEq k} {n r : ℕ}
    (hr : 1 ≤ r) (h : ∀ c : ℕ → Fin r, IsExactColoring n r c → HasRainbowSolution eq n c) :
    rainbowNumber eq n ≤ r :=
  Nat.sInf_le ⟨hr, h⟩

theorem rainbowNumber_le_iff {k : ℕ} {eq : LinearEq k} {n r : ℕ} :
    rainbowNumber eq n ≤ r ↔
      1 ≤ r ∧ ∀ c : ℕ → Fin r, IsExactColoring n r c → HasRainbowSolution eq n c :=
  ⟨fun h ↦ ⟨le_trans (one_le_rainbowNumber eq n) h, fun _ hc ↦
    hasRainbowSolution_of_rainbowNumber_le h hc⟩,
   fun ⟨hr, h⟩ ↦ rainbowNumber_le_of_forall_exact_hasRainbow hr h⟩

theorem lt_rainbowNumber_iff {k : ℕ} {eq : LinearEq k} {n r : ℕ} (hr : 1 ≤ r) :
    r < rainbowNumber eq n ↔
      ∃ c : ℕ → Fin r, IsExactColoring n r c ∧ ¬ HasRainbowSolution eq n c := by
  rw [← not_le, rainbowNumber_le_iff]
  simp [hr]

/-- If `[n]` contains no non-degenerate solutions to `eq` (in particular if `k > n`), then
`rainbowNumber eq n = n + 1`. -/
theorem rainbowNumber_eq_succ_of_not_hasSolution {k : ℕ} (eq : LinearEq k) (n : ℕ)
    (hno : ¬ HasSolution eq n) : rainbowNumber eq n = n + 1 := by
  apply le_antisymm (rainbowNumber_le_succ eq n)
  by_contra hlt
  have hle : rainbowNumber eq n ≤ n := by omega
  obtain ⟨c, hc⟩ := exists_isExactColoring (one_le_rainbowNumber eq n) hle
  exact hno (hasRainbowSolution_of_isExactColoring_rainbowNumber hc).hasSolution

/-- An *extremal coloring* of `[n]` for `eq` is an exact `(rainbowNumber eq n - 1)`-coloring
that avoids rainbow solutions. -/
def IsExtremalColoring {k : ℕ} (eq : LinearEq k) (n : ℕ)
    (c : ℕ → Fin (rainbowNumber eq n - 1)) : Prop :=
  IsExactColoring n (rainbowNumber eq n - 1) c ∧ ¬ HasRainbowSolution eq n c

theorem isExtremalColoring_def {k : ℕ} (eq : LinearEq k) (n : ℕ)
    (c : ℕ → Fin (rainbowNumber eq n - 1)) :
    IsExtremalColoring eq n c ↔
      IsExactColoring n (rainbowNumber eq n - 1) c ∧ ¬ HasRainbowSolution eq n c :=
  Iff.rfl

@[simp, grind =]
theorem isExtremalColoring_iff {k : ℕ} {eq : LinearEq k} {n : ℕ}
    {c : ℕ → Fin (rainbowNumber eq n - 1)} :
    IsExtremalColoring eq n c ↔
      IsExactColoring n (rainbowNumber eq n - 1) c ∧ ¬ HasRainbowSolution eq n c :=
  Iff.rfl

/-- Whenever `2 ≤ rainbowNumber eq n`, there exists an extremal coloring of `[n]` for `eq`. -/
theorem exists_isExtremalColoring {k : ℕ} {eq : LinearEq k} {n : ℕ}
    (h2 : 2 ≤ rainbowNumber eq n) :
    ∃ c : ℕ → Fin (rainbowNumber eq n - 1), IsExtremalColoring eq n c := by
  have h1 : 1 ≤ rainbowNumber eq n - 1 := by omega
  have hlt : rainbowNumber eq n - 1 < rainbowNumber eq n := by omega
  exact (lt_rainbowNumber_iff h1).mp hlt

end ColoringsAndRainbowNumber

/-! ### Canonical color ordering convention ($s_0 < s_1 < \dots < s_{r-1}$) -/

section FirstOccurrence

/-- The smallest element `a ∈ {1, ..., n}` with `c a = i`. -/
noncomputable def firstOcc (n : ℕ) {r : ℕ} (c : ℕ → Fin r) (i : Fin r) : ℕ :=
  sInf {a : ℕ | a ∈ Finset.Icc 1 n ∧ c a = i}

theorem firstOcc_def (n : ℕ) {r : ℕ} (c : ℕ → Fin r) (i : Fin r) :
    firstOcc n c i = sInf {a : ℕ | a ∈ Finset.Icc 1 n ∧ c a = i} :=
  rfl

private theorem firstOcc_nonempty {n r : ℕ} {c : ℕ → Fin r} (hc : IsExactColoring n r c)
    (i : Fin r) :
    {a : ℕ | a ∈ Finset.Icc 1 n ∧ c a = i}.Nonempty :=
  hc i

theorem firstOcc_mem_Icc {n r : ℕ} {c : ℕ → Fin r} (hc : IsExactColoring n r c) (i : Fin r) :
    firstOcc n c i ∈ Finset.Icc 1 n := by
  rw [firstOcc_def]
  exact (Nat.sInf_mem (firstOcc_nonempty hc i)).1

theorem one_le_firstOcc {n r : ℕ} {c : ℕ → Fin r} (hc : IsExactColoring n r c) (i : Fin r) :
    1 ≤ firstOcc n c i :=
  (Finset.mem_Icc.mp (firstOcc_mem_Icc hc i)).1

theorem firstOcc_le_n {n r : ℕ} {c : ℕ → Fin r} (hc : IsExactColoring n r c) (i : Fin r) :
    firstOcc n c i ≤ n :=
  (Finset.mem_Icc.mp (firstOcc_mem_Icc hc i)).2

theorem apply_firstOcc {n r : ℕ} {c : ℕ → Fin r} (hc : IsExactColoring n r c) (i : Fin r) :
    c (firstOcc n c i) = i := by
  rw [firstOcc_def]
  exact (Nat.sInf_mem (firstOcc_nonempty hc i)).2

theorem firstOcc_le {n r a : ℕ} {c : ℕ → Fin r} (ha : a ∈ Finset.Icc 1 n) {i : Fin r}
    (hca : c a = i) :
    firstOcc n c i ≤ a :=
  Nat.sInf_le ⟨ha, hca⟩

theorem firstOcc_injective {n r : ℕ} {c : ℕ → Fin r} (hc : IsExactColoring n r c) :
    Function.Injective (firstOcc n c) := by
  intro i j hij
  have hi := apply_firstOcc hc i
  have hj := apply_firstOcc hc j
  rw [hij] at hi
  exact hi.symm.trans hj

@[simp]
theorem firstOcc_comp_perm {n r : ℕ} (c : ℕ → Fin r) (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    firstOcc n (σ ∘ c) j = firstOcc n c (σ.symm j) := by
  simp only [firstOcc_def]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  exact and_congr_right fun _ ↦ σ.eq_symm_apply.symm

/-- An exact `r`-coloring of `[n]` is *ordered* (`s₀ < s₁ < ... < s_{r-1}`) if the first
occurrences of colors strictly increase with the color index. -/
def IsOrderedColoring (n r : ℕ) (c : ℕ → Fin r) : Prop :=
  IsExactColoring n r c ∧ StrictMono (firstOcc n c)

theorem isOrderedColoring_def (n r : ℕ) (c : ℕ → Fin r) :
    IsOrderedColoring n r c ↔ IsExactColoring n r c ∧ StrictMono (firstOcc n c) :=
  Iff.rfl

@[simp, grind =]
theorem isOrderedColoring_iff {n r : ℕ} {c : ℕ → Fin r} :
    IsOrderedColoring n r c ↔ IsExactColoring n r c ∧ StrictMono (firstOcc n c) :=
  Iff.rfl

theorem IsOrderedColoring.firstOcc_zero {n r : ℕ} {c : ℕ → Fin r}
    (hc : IsOrderedColoring n r c) (hn : 1 ≤ n) (hr : 0 < r) :
    firstOcc n c ⟨0, hr⟩ = 1 := by
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hle : firstOcc n c (c 1) ≤ 1 := firstOcc_le h1_mem rfl
  have hge : 1 ≤ firstOcc n c (c 1) := one_le_firstOcc hc.1 (c 1)
  have h_eq : firstOcc n c (c 1) = 1 := le_antisymm hle hge
  by_cases h0 : c 1 = ⟨0, hr⟩
  · rwa [← h0]
  · have hlt : (⟨0, hr⟩ : Fin r) < c 1 :=
      lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) (Ne.symm h0)
    have hlt_occ := hc.2 hlt
    have h1_le := one_le_firstOcc hc.1 ⟨0, hr⟩
    omega

theorem IsOrderedColoring.apply_one {n r : ℕ} {c : ℕ → Fin r}
    (hc : IsOrderedColoring n r c) (hn : 1 ≤ n) (hr : 0 < r) :
    c 1 = ⟨0, hr⟩ := by
  have h := apply_firstOcc hc.1 ⟨0, hr⟩
  rwa [hc.firstOcc_zero hn hr] at h

theorem IsOrderedColoring.color_lt_of_lt_firstOcc {n r a : ℕ} {c : ℕ → Fin r}
    (hc : IsOrderedColoring n r c) (ha : a ∈ Finset.Icc 1 n) {i : Fin r}
    (hlt : a < firstOcc n c i) :
    c a < i := by
  by_contra hge
  have hle : i ≤ c a := not_lt.mp hge
  have hoccle : firstOcc n c i ≤ firstOcc n c (c a) := hc.2.monotone hle
  have hle_a : firstOcc n c (c a) ≤ a := firstOcc_le ha rfl
  omega

/-- Any exact `r`-coloring of `[n]` admits a unique color permutation `σ : Equiv.Perm (Fin r)`
making `σ ∘ c` an ordered coloring (`s₀ < s₁ < ... < s_{r-1}`). -/
theorem existsUnique_perm_isOrderedColoring {n r : ℕ} {c : ℕ → Fin r}
    (hc : IsExactColoring n r c) :
    ∃! σ : Equiv.Perm (Fin r), IsOrderedColoring n r (σ ∘ c) := by
  classical
  let S : Finset ℕ := Finset.univ.image (firstOcc n c)
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ (firstOcc_injective hc), Finset.card_fin]
  let isoOrd : Fin r ≃o S := S.orderIsoOfFin hS_card
  let eImg : Fin r ≃ S :=
    { toFun := fun i ↦ ⟨firstOcc n c i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      invFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
      left_inv := fun i ↦ by
        have hspec := Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem (firstOcc n c) (Finset.mem_univ i)))
        exact firstOcc_injective hc hspec.2
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
  let τ : Equiv.Perm (Fin r) := isoOrd.toEquiv.trans eImg.symm
  let σ : Equiv.Perm (Fin r) := τ.symm
  have h_occ : ∀ j : Fin r, firstOcc n (σ ∘ c) j = (isoOrd j : ℕ) := fun j ↦ by
    rw [firstOcc_comp_perm]
    have hτ : σ.symm j = τ j := rfl
    rw [hτ]
    change (eImg (eImg.symm (isoOrd j)) : ℕ) = (isoOrd j : ℕ)
    rw [eImg.apply_symm_apply]
  refine ⟨σ, ⟨hc.comp_equiv σ, fun i j hij ↦ ?_⟩, fun σ' hσ' ↦ ?_⟩
  · rw [h_occ i, h_occ j]
    exact isoOrd.strictMono hij
  · have hmem' : ∀ j : Fin r, firstOcc n (σ' ∘ c) j ∈ S := fun j ↦ by
      rw [firstOcc_comp_perm]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have huniq := Finset.orderEmbOfFin_unique hS_card hmem' hσ'.2
    have hsymm_fn : σ'.symm = σ.symm := Equiv.ext fun j ↦ by
      have hj_val : firstOcc n (σ' ∘ c) j = firstOcc n (σ ∘ c) j := by
        rw [h_occ j]
        exact congrFun huniq j
      rw [firstOcc_comp_perm, firstOcc_comp_perm] at hj_val
      exact firstOcc_injective hc hj_val
    rw [← σ'.symm_symm, hsymm_fn, σ.symm_symm]

/-- Every exact `r`-coloring of `[n]` can be relabeled by a color permutation to an ordered
coloring `s₀ < s₁ < ... < s_{r-1}`. -/
theorem exists_perm_isOrderedColoring {n r : ℕ} {c : ℕ → Fin r} (hc : IsExactColoring n r c) :
    ∃ σ : Equiv.Perm (Fin r), IsOrderedColoring n r (σ ∘ c) :=
  (existsUnique_perm_isOrderedColoring hc).exists

end FirstOccurrence

/-! ### Example 1.2 and non-vacuity witnesses -/

section Examples

/-- The explicit `3`-coloring of `[5]` assigning `1 ↦ 0, 2 ↦ 1, 3 ↦ 0, 4 ↦ 2, 5 ↦ 0` in `Fin 3`. -/
def exampleOneTwoColoring (x : ℕ) : Fin 3 :=
  if x = 2 then 1 else if x = 4 then 2 else 0

theorem exampleOneTwoColoring_def (x : ℕ) :
    exampleOneTwoColoring x = if x = 2 then 1 else if x = 4 then 2 else 0 :=
  rfl

/-- `exampleOneTwoColoring` is an exact `3`-coloring of `[5]`. -/
theorem exampleOneTwoColoring_isExact : IsExactColoring 5 3 exampleOneTwoColoring := by
  intro j
  fin_cases j
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩

/-- `exampleOneTwoColoring` avoids rainbow solutions to `x₁ + x₂ = x₃` in `[5]`. -/
theorem exampleOneTwoColoring_not_hasRainbow :
    ¬ HasRainbowSolution (schurEq 3) 5 exampleOneTwoColoring := by
  have hall : ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5, ∀ c ∈ Finset.Icc 1 5,
      a + b = c →
        exampleOneTwoColoring a = exampleOneTwoColoring b ∨
        exampleOneTwoColoring a = exampleOneTwoColoring c ∨
        exampleOneTwoColoring b = exampleOneTwoColoring c := by
    decide
  rintro ⟨s, hs_sol, hs_inj⟩
  rw [isSolution_schurEq_three_iff] at hs_sol
  rcases hs_sol with ⟨hIcc, _, hsum⟩
  rcases hall (s 0) (hIcc 0) (s 1) (hIcc 1) (s 2) (hIcc 2) hsum with h01 | h02 | h12
  · exact absurd (hs_inj h01) (by decide)
  · exact absurd (hs_inj h02) (by decide)
  · exact absurd (hs_inj h12) (by decide)

/-- Exact `4`-coloring of `[5]` (`1 ↦ 0, 2 ↦ 1, 3 ↦ 1, 4 ↦ 2, 5 ↦ 3`) attaining only `3` distinct
colors on both `{1, 2, 3, 4}` and `{2, 3, 4, 5}`. -/
def exampleOneTwoCounterexample (x : ℕ) : Fin 4 :=
  if x = 1 then 0 else if x ≤ 3 then 1 else if x = 4 then 2 else 3

theorem exampleOneTwoCounterexample_def (x : ℕ) :
    exampleOneTwoCounterexample x =
      if x = 1 then 0 else if x ≤ 3 then 1 else if x = 4 then 2 else 3 :=
  rfl

/-- `exampleOneTwoCounterexample` is an exact `4`-coloring of `[5]`. -/
theorem exampleOneTwoCounterexample_isExact :
    IsExactColoring 5 4 exampleOneTwoCounterexample := by
  intro j
  fin_cases j
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩

/-- `exampleOneTwoCounterexample` uses only `3` distinct colors on `{1, 2, 3, 4}` and
`{2, 3, 4, 5}`. -/
theorem exampleOneTwoCounterexample_cards_lt_four :
    ((Finset.Icc 1 4).image exampleOneTwoCounterexample).card = 3 ∧
      ((Finset.Icc 2 5).image exampleOneTwoCounterexample).card = 3 := by
  decide

private lemma rainbow_triple_of_all_ne {c : ℕ → Fin 4} {a b d : ℕ}
    (ha : a ∈ Finset.Icc 1 5) (hb : b ∈ Finset.Icc 1 5) (hd : d ∈ Finset.Icc 1 5)
    (hab : a + b = d) (hne_ab : a ≠ b) (hne_ad : a ≠ d) (hne_bd : b ≠ d)
    (hcab : c a ≠ c b) (hcad : c a ≠ c d) (hcbd : c b ≠ c d) :
    HasRainbowSolution (schurEq 3) 5 c := by
  let s : Fin 3 → ℕ := ![a, b, d]
  have hs_mem : ∀ i : Fin 3, s i ∈ Finset.Icc 1 5 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
  have hs_inj : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [s] at hij
    · rfl
    · exact absurd hij hne_ab
    · exact absurd hij hne_ad
    · exact absurd hij.symm hne_ab
    · rfl
    · exact absurd hij hne_bd
    · exact absurd hij.symm hne_ad
    · exact absurd hij.symm hne_bd
    · rfl
  refine ⟨s, (isSolution_schurEq_three_iff).2 ⟨hs_mem, hs_inj, hab⟩, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp [s] at hij
  · rfl
  · exact absurd hij hcab
  · exact absurd hij hcad
  · exact absurd hij.symm hcab
  · rfl
  · exact absurd hij hcbd
  · exact absurd hij.symm hcad
  · exact absurd hij.symm hcbd
  · rfl

private lemma card_image_Icc_five_le_three_of_two_eq {c : ℕ → Fin 4}
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ Finset.Icc 1 5) (hb₁ : b₁ ∈ Finset.Icc 1 5)
    (ha₂ : a₂ ∈ Finset.Icc 1 5) (hb₂ : b₂ ∈ Finset.Icc 1 5)
    (h1 : c a₁ = c b₁) (h2 : c a₂ = c b₂) (hne1 : a₁ ≠ b₁) (hne2 : a₂ ≠ b₂)
    (hdiff : ({a₁, b₁} : Finset ℕ) ≠ {a₂, b₂}) :
    ((Finset.Icc 1 5).image c).card ≤ 3 := by
  have hb₁_mem : b₁ ∈ (Finset.Icc 1 5).erase a₁ := Finset.mem_erase.mpr ⟨hne1.symm, hb₁⟩
  have hsub1 : (Finset.Icc 1 5).image c = ((Finset.Icc 1 5).erase a₁).image c := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx.2, hxy⟩⟩
    by_cases hxa : x = a₁
    · exact ⟨b₁, ⟨hne1.symm, hb₁⟩, by rw [← hxy, hxa, h1]⟩
    · exact ⟨x, ⟨hxa, hx⟩, hxy⟩
  have hex : ∃ u ∈ (Finset.Icc 1 5).erase a₁, ∃ v ∈ (Finset.Icc 1 5).erase a₁,
      u ≠ v ∧ c u = c v := by
    by_cases ha₂_eq : a₂ = a₁
    · have hb₂_ne : b₂ ≠ b₁ := by
        intro h
        apply hdiff
        rw [ha₂_eq, h]
      exact ⟨b₁, hb₁_mem, b₂, Finset.mem_erase.mpr ⟨by omega, hb₂⟩, hb₂_ne.symm,
        by rw [← h1, ← ha₂_eq, h2]⟩
    · by_cases hb₂_eq : b₂ = a₁
      · have ha₂_ne : a₂ ≠ b₁ := by
          intro h
          apply hdiff
          rw [h, hb₂_eq, Finset.pair_comm]
        exact ⟨b₁, hb₁_mem, a₂, Finset.mem_erase.mpr ⟨by omega, ha₂⟩, ha₂_ne.symm,
          by rw [← h1, ← hb₂_eq, h2]⟩
      · exact ⟨a₂, Finset.mem_erase.mpr ⟨ha₂_eq, ha₂⟩, b₂, Finset.mem_erase.mpr ⟨hb₂_eq, hb₂⟩,
          hne2, h2⟩
  obtain ⟨u, hu, v, hv, huv, hcuv⟩ := hex
  have hsub2 : ((Finset.Icc 1 5).erase a₁).image c =
      (((Finset.Icc 1 5).erase a₁).erase u).image c := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx.2, hxy⟩⟩
    by_cases hxu : x = u
    · exact ⟨v, ⟨huv.symm, Finset.mem_erase.mp hv⟩, by rw [← hxy, hxu, hcuv]⟩
    · exact ⟨x, ⟨hxu, hx⟩, hxy⟩
  rw [hsub1, hsub2]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem ha₁, Nat.card_Icc]

/-- For `x₁ + x₂ = x₃` on `[5]`, the rainbow number is `4`. -/
theorem rainbowNumber_schurEq_three_five : rainbowNumber (schurEq 3) 5 = 4 := by
  apply le_antisymm
  · refine rainbowNumber_le_of_forall_exact_hasRainbow (by decide) fun c hc ↦ ?_
    by_contra hno
    have hc_card : ((Finset.Icc 1 5).image c).card = 4 := by
      rw [isExactColoring_iff_image_eq_univ.mp hc, Finset.card_univ, Fintype.card_fin]
    have h123 : c 1 = c 2 ∨ c 1 = c 3 ∨ c 2 = c 3 := by
      by_contra h
      push Not at h
      exact hno (rainbow_triple_of_all_ne (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h.1 h.2.1 h.2.2)
    have h145 : c 1 = c 4 ∨ c 1 = c 5 ∨ c 4 = c 5 := by
      by_contra h
      push Not at h
      exact hno (rainbow_triple_of_all_ne (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h.1 h.2.1 h.2.2)
    have hle3 : ((Finset.Icc 1 5).image c).card ≤ 3 := by
      rcases h123 with h | h | h <;> rcases h145 with h' | h' | h'
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
      · exact card_image_Icc_five_le_three_of_two_eq (by decide) (by decide) (by decide) (by decide)
          h h' (by decide) (by decide) (by decide)
    omega
  · exact le_rainbowNumber_of_exists_exact_not_hasRainbow exampleOneTwoColoring_isExact
      exampleOneTwoColoring_not_hasRainbow

end Examples

end Papers.arxiv_1901_08613
