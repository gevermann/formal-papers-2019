module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinfa Cheng, "On the Definitions of
   Fractional Sum and Difference on Non-uniform Lattices", arXiv:1910.05130 (v1),
   https://arxiv.org/abs/1910.05130. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1910_05130.Lattices
public import Papers.arxiv_1910_05130.ModQGamma
public import Papers.arxiv_1910_05130.GenPower
public import Papers.arxiv_1910_05130.EulerBetaPochhammer
public import Papers.arxiv_1910_05130.EulerBeta

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional Nabla Sum, Abel Equations, and Riemann–Liouville & Caputo Differences

Iterated and fractional nabla sums, generalized Abel equations, and Riemann–Liouville and Caputo
fractional nabla differences on non-uniform lattices from Jinfa Cheng, *On the Definitions of
Fractional Sum and Difference on Non-uniform Lattices* (`arXiv:1910.05130v1`, Sections 2, 4, and
5).

## Main declarations

* `Papers.«arxiv-1910.05130».iterNablaSum`, `Papers.«arxiv-1910.05130».nablaFracSum`,
  `Papers.«arxiv-1910.05130».iterNablaSum_eq_nablaFracSum`,
  `Papers.«arxiv-1910.05130».iterNablaDiff_nablaFracSum_nat`,
  `Papers.«arxiv-1910.05130».nablaFracSum_comp_eq`: Iterated and fractional nabla sums, Cauchy
  repeated-sum formula, natural left-inverse identity, and functional semigroup law.
* `Papers.«arxiv-1910.05130».nablaCeilOrder`, `Papers.«arxiv-1910.05130».nablaRLDiff`,
  `Papers.«arxiv-1910.05130».nablaOp`, `Papers.«arxiv-1910.05130».abel_solution1`,
  `Papers.«arxiv-1910.05130».nablaRLDiffIntegral`,
  `Papers.«arxiv-1910.05130».nablaRLDiff_eq_nablaRLDiffIntegral`: Ceiling order, Riemann–Liouville
  fractional difference, unified two-sided operator `∇_γ^μ`, first Abel equation solution, and
  single-sum kernel representation for non-integer orders.
* `Papers.«arxiv-1910.05130».nablaCaputoDiff`,
  `Papers.«arxiv-1910.05130».nablaRLDiff_eq_sum_add_caputo`,
  `Papers.«arxiv-1910.05130».abel_solution2`: Caputo fractional nabla difference, summation-by-parts
  expansion of the Riemann–Liouville difference, and second Abel equation solution.

## Source correspondence

* `main.tex` (`arXiv:1910.05130v1`):
  - Section 2 (`\label{intsum}`, L648–677; Definition `\label{maindef1}`, L684–711):
    `iterNablaSum`, `nablaFracSum`, `iterNablaSum_eq_nablaFracSum`,
    `iterNablaDiff_nablaFracSum_nat`.
  - Section 4 (Theorem `\label{abelsol}`, L1054–1116; Definition `\label{maindef2}`, L1122–1134;
    Definition `\label{maindef3}`, L1158–1174): `nablaCeilOrder`, `nablaRLDiff`, `nablaOp`,
    `abel_solution1`, `nablaRLDiffIntegral`, `nablaRLDiff_eq_nablaRLDiffIntegral`,
    `nablaRLDiff_sub_eq_nablaRLDiffIntegral`.
  - Section 5 (Summation by parts L1181–1211 in `Lattices.nablaInt_sum_by_parts`; Theorem
    `\label{abelsol2}`, L1365–1379; Definition `\label{caputodef}`, L1385–1395):
    `nablaCaputoDiff`, `nablaRLDiff_eq_sum_add_caputo`, `abel_solution2`.

## Formalization notes

* `\label{abelsol}` (L1054–1065) and `\label{abelsol2}` (L1365–1379):
  (1) Prose in `\label{maindef2}`/`\label{caputodef}` calls `m` "the smallest integer exceeding
  `Re α`", whereas the displayed strip in L1041/L1058/L1119 is `m - 1 < Re α ≤ m` (and L1382 has a
  reversed typo `0 < m < Re α ≤ m - 1`); `nablaCeilOrder α = Int.toNat ⌈α.re⌉` implements the
  displayed half-open strip `m - 1 < Re α ≤ m` so integer orders `α = m` agree with `∇_γ^m`.
  (2) In L1101, the exponent `[x_{γ+m-1}(z) - x_{γ+m-1}(s-1)]^{(-m-1)}` is a sign typo for
  `{(m-1)}`.
  (3) When `α = m ∈ ℕ⁺` and `z ≤ a + m`, `\nabla_{γ+m}^0 f = f` inspects `f(z - j)` for `z - j ≤ a`
  outside `{a + 1, ..., z}`, where `\nabla_γ^{-m} g` vanishes; the theorems include the exact
  boundary condition `α ≠ m ∨ m ≤ n ∨ ∀ j < m - n, f (a - j) = 0` alongside non-pole guards.
-/

public section

namespace Papers.arxiv_1910_05130

open Finset

/-! ## Linearity and congruence helpers for `iterNablaDiff` -/

section IterNablaHelpers

/-- `L.iterNablaDiff γ m f z` depends only on the values `f (z - j)` for `j ≤ m`. -/
theorem iterNablaDiff_congr (L : NonuniformLattice) (γ : ℂ) (m : ℕ) {f g : ℂ → ℂ} {z : ℂ}
    (h : ∀ j ≤ m, f (z - j) = g (z - j)) :
    L.iterNablaDiff γ m f z = L.iterNablaDiff γ m g z := by
  induction m generalizing γ z with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
      have h0 : L.iterNablaDiff (γ + 1) m f z = L.iterNablaDiff (γ + 1) m g z :=
        ih (γ + 1) fun j hj ↦ h j (by omega)
      have h1 : L.iterNablaDiff (γ + 1) m f (z - 1) = L.iterNablaDiff (γ + 1) m g (z - 1) :=
        ih (γ + 1) fun j hj ↦ by
          simpa [show z - 1 - (j : ℂ) = z - ((j + 1 : ℕ) : ℂ) by push_cast; ring] using
            h (j + 1) (by omega)
      simp only [NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.nablaDiff_def,
        bwdDiff_def, h0, h1]

theorem iterNablaDiff_add (L : NonuniformLattice) (γ : ℂ) (m : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    L.iterNablaDiff γ m (fun w ↦ f w + g w) z =
      L.iterNablaDiff γ m f z + L.iterNablaDiff γ m g z := by
  induction m generalizing γ z with
  | zero => simp
  | succ m ih =>
      simp only [NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.nablaDiff_def,
        bwdDiff_def, ih (γ + 1)]
      ring

theorem iterNablaDiff_sub (L : NonuniformLattice) (γ : ℂ) (m : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    L.iterNablaDiff γ m (fun w ↦ f w - g w) z =
      L.iterNablaDiff γ m f z - L.iterNablaDiff γ m g z := by
  induction m generalizing γ z with
  | zero => simp
  | succ m ih =>
      simp only [NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.nablaDiff_def,
        bwdDiff_def, ih (γ + 1)]
      ring

theorem iterNablaDiff_const_mul (L : NonuniformLattice) (γ c : ℂ) (m : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    L.iterNablaDiff γ m (fun w ↦ c * f w) z = c * L.iterNablaDiff γ m f z := by
  induction m generalizing γ z with
  | zero => simp
  | succ m ih =>
      simp only [NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.nablaDiff_def,
        bwdDiff_def, ih (γ + 1)]
      ring

theorem iterNablaDiff_finset_sum {ι : Type*} (L : NonuniformLattice) (γ : ℂ) (m : ℕ)
    (S : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ) :
    L.iterNablaDiff γ m (fun w ↦ ∑ i ∈ S, F i w) z =
      ∑ i ∈ S, L.iterNablaDiff γ m (F i) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h0 : L.iterNablaDiff γ m (fun _ ↦ (0 : ℂ)) z = 0 := by
        simpa using iterNablaDiff_const_mul L γ 0 m (fun _ ↦ 0) z
      simpa using h0
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi, iterNablaDiff_add, ih]

end IterNablaHelpers

/-! ## Section 2: Iterated and fractional nabla sums -/

section FractionalSum

/-- Iterated integer nabla sum `y_k(z) = ∇_γ^{-k} f(z)` (`\ref{intsum}`, Section 2). -/
noncomputable def iterNablaSum (L : NonuniformLattice) (γ : ℂ) :
    ℕ → (ℂ → ℂ) → ℂ → ℂ → ℂ
  | 0 => fun f _ z ↦ f z
  | k + 1 => fun f a z ↦ nablaInt L (γ + k) (iterNablaSum L γ k f a) a z

@[simp]
theorem iterNablaSum_zero (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    iterNablaSum L γ 0 f a z = f z := by
  rw [iterNablaSum]

@[simp]
theorem iterNablaSum_succ (L : NonuniformLattice) (γ : ℂ) (k : ℕ) (f : ℂ → ℂ) (a z : ℂ) :
    iterNablaSum L γ (k + 1) f a z = nablaInt L (γ + k) (iterNablaSum L γ k f a) a z := by
  rw [iterNablaSum]

/-- Fractional nabla sum `∇_γ^{-α} f(z)` of order `α ∈ ℂ` (`\ref{maindef1}`, eq. `\ref{asum}`),
returning `f z` at `α = 0`. -/
noncomputable def nablaFracSum (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  if α = 0 then f z
  else (latticeGamma L α)⁻¹ *
    nablaInt L γ (fun t ↦ genPower L (γ + α - 1) z (t - 1) (α - 1) * f t) a z

theorem nablaFracSum_def (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaFracSum L γ α f a z =
      if α = 0 then f z
      else (latticeGamma L α)⁻¹ *
        nablaInt L γ (fun t ↦ genPower L (γ + α - 1) z (t - 1) (α - 1) * f t) a z := by
  rw [nablaFracSum]

@[simp]
theorem nablaFracSum_zero (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaFracSum L γ 0 f a z = f z := by
  simp [nablaFracSum]

theorem nablaFracSum_of_ne_zero (L : NonuniformLattice) (γ : ℂ) {α : ℂ} (hα : α ≠ 0)
    (f : ℂ → ℂ) (a z : ℂ) :
    nablaFracSum L γ α f a z =
      (latticeGamma L α)⁻¹ *
        nablaInt L γ (fun t ↦ genPower L (γ + α - 1) z (t - 1) (α - 1) * f t) a z := by
  simp [nablaFracSum, hα]

@[simp]
theorem nablaFracSum_one (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaFracSum L γ 1 f a z = nablaInt L γ f a z := by
  rw [nablaFracSum_of_ne_zero L γ one_ne_zero, latticeGamma_one, inv_one, one_mul]
  simp only [sub_self, genPower_zero, one_mul]

private lemma nablaInt_eq_zero_of_not_grid (L : NonuniformLattice) (γ : ℂ) (g : ℂ → ℂ) {a z : ℂ}
    (hz : ¬ ∃ n : ℕ, z = a + (n + 1 : ℕ)) :
    nablaInt L γ g a z = 0 := by
  rw [nablaInt_def, rangeInt_eq_sum, gridStep_add_left a z 1]
  have hstep : gridStep a z = 0 := by
    by_cases hex : ∃ m : ℕ, z = a + m
    · rcases hex with ⟨m, rfl⟩
      cases m with
      | zero => simp
      | succ m => exact absurd ⟨m, rfl⟩ hz
    · exact gridStep_eq_zero_of_not_exists hex
  simp [hstep]

@[simp]
theorem nablaFracSum_self (L : NonuniformLattice) (γ : ℂ) {α : ℂ} (hα : α ≠ 0)
    (f : ℂ → ℂ) (a : ℂ) :
    nablaFracSum L γ α f a a = 0 := by
  rw [nablaFracSum_of_ne_zero L γ hα, nablaInt_self, mul_zero]

theorem nablaFracSum_eq_zero_of_not_grid (L : NonuniformLattice) (γ : ℂ) {α : ℂ} (hα : α ≠ 0)
    (f : ℂ → ℂ) {a z : ℂ} (hz : ¬ ∃ n : ℕ, z = a + (n + 1 : ℕ)) :
    nablaFracSum L γ α f a z = 0 := by
  rw [nablaFracSum_of_ne_zero L γ hα, nablaInt_eq_zero_of_not_grid L γ _ hz, mul_zero]

private lemma not_eq_add_nat_add_one (a : ℂ) (k : ℕ) :
    ¬ ∃ n : ℕ, a - (k : ℂ) = a + ((n + 1 : ℕ) : ℂ) := by
  rintro ⟨n, hn⟩
  have hsum : (n : ℂ) + 1 + (k : ℂ) = 0 := by
    calc
      (n : ℂ) + 1 + (k : ℂ) = (a + ((n + 1 : ℕ) : ℂ)) - (a - (k : ℂ)) := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      _ = 0 := by rw [hn, sub_self]
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]

theorem nablaFracSum_sub_nat_eq_zero (L : NonuniformLattice) (γ : ℂ) {α : ℂ} (hα : α ≠ 0)
    (f : ℂ → ℂ) (a : ℂ) (k : ℕ) :
    nablaFracSum L γ α f a (a - k) = 0 :=
  nablaFracSum_eq_zero_of_not_grid L γ hα f (not_eq_add_nat_add_one a k)

theorem nablaFracSum_add (L : NonuniformLattice) (γ α : ℂ) (f g : ℂ → ℂ) (a z : ℂ) :
    nablaFracSum L γ α (fun t ↦ f t + g t) a z =
      nablaFracSum L γ α f a z + nablaFracSum L γ α g a z := by
  by_cases hα : α = 0
  · simp [hα]
  · simp only [nablaFracSum_of_ne_zero L γ hα, mul_add, nablaInt_add]

theorem nablaFracSum_sub (L : NonuniformLattice) (γ α : ℂ) (f g : ℂ → ℂ) (a z : ℂ) :
    nablaFracSum L γ α (fun t ↦ f t - g t) a z =
      nablaFracSum L γ α f a z - nablaFracSum L γ α g a z := by
  by_cases hα : α = 0
  · simp [hα]
  · simp only [nablaFracSum_of_ne_zero L γ hα, mul_sub, nablaInt_sub]

theorem nablaFracSum_const_mul (L : NonuniformLattice) (γ α c : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaFracSum L γ α (fun t ↦ c * f t) a z = c * nablaFracSum L γ α f a z := by
  by_cases hα : α = 0
  · simp [hα]
  · rw [nablaFracSum_of_ne_zero L γ hα, nablaFracSum_of_ne_zero L γ hα]
    have hrew : (fun t ↦ genPower L (γ + α - 1) z (t - 1) (α - 1) * (c * f t)) =
        fun t ↦ c * (genPower L (γ + α - 1) z (t - 1) (α - 1) * f t) := by
      funext t; ring
    rw [hrew, nablaInt_const_mul]
    ring

theorem nablaFracSum_congr_of_ne_zero (L : NonuniformLattice) (γ : ℂ) {α : ℂ} (hα : α ≠ 0)
    {f g : ℂ → ℂ} {a : ℂ} {n : ℕ} (h : ∀ k < n, f (a + 1 + k) = g (a + 1 + k)) :
    nablaFracSum L γ α f a (a + n) = nablaFracSum L γ α g a (a + n) := by
  rw [nablaFracSum_of_ne_zero L γ hα, nablaFracSum_of_ne_zero L γ hα]
  congr 1
  exact nablaInt_congr L γ fun k hk ↦ by rw [h k hk]

theorem nablaFracSum_congr (L : NonuniformLattice) (γ α : ℂ) {f g : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (h : ∀ k ≤ n, f (a + k) = g (a + k)) :
    nablaFracSum L γ α f a (a + n) = nablaFracSum L γ α g a (a + n) := by
  by_cases hα : α = 0
  · simpa [hα] using h n le_rfl
  · refine nablaFracSum_congr_of_ne_zero L γ hα fun k hk ↦ ?_
    simpa [show a + 1 + (k : ℂ) = a + ((k + 1 : ℕ) : ℂ) by push_cast; ring] using
      h (k + 1) (by omega)

/-- Triangular discrete Fubini swap on `range N`. -/
private lemma sum_triangular_swap (N : ℕ) (H : ℕ → ℕ → ℂ) :
    (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), H k j) =
      ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (N - j), H (j + m) j := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsplit :
          (∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1 - j), H (j + m) j) =
            (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (N - j), H (j + m) j) +
              ∑ j ∈ Finset.range (N + 1), H N j := by
        rw [Finset.sum_range_succ _ N, show N + 1 - N = 1 by omega, Finset.sum_range_one,
          add_zero, Finset.sum_range_succ _ N]
        have hstep :
            (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (N + 1 - j), H (j + m) j) =
              (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (N - j), H (j + m) j) +
                ∑ j ∈ Finset.range N, H N j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < N := Finset.mem_range.mp hj
          rw [show N + 1 - j = (N - j) + 1 by omega, Finset.sum_range_succ,
            show j + (N - j) = N by omega]
        rw [hstep]
        ring
      rw [Finset.sum_range_succ, ih, hsplit]

/-- Unconditional functional semigroup law for natural-number fractional sums. -/
theorem nablaFracSum_comp_nat (L : NonuniformLattice) (γ : ℂ) (p q : ℕ) (f : ℂ → ℂ) (a : ℂ) :
    nablaFracSum L (γ + p) (q : ℂ) (nablaFracSum L γ (p : ℂ) f a) a =
      nablaFracSum L γ ((p + q : ℕ) : ℂ) f a := by
  cases p with
  | zero =>
      funext z
      simp only [Nat.cast_zero, add_zero, zero_add]
      congr 1
      funext w
      exact nablaFracSum_zero L γ f a w
  | succ p =>
      cases q with
      | zero =>
          funext z
          simp only [Nat.cast_zero, nablaFracSum_zero, add_zero]
      | succ q =>
          funext z
          have hp0 : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
          have hq0 : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
          have hpq0 : ((p + 1 + (q + 1) : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by omega)
          by_cases hz : ∃ n : ℕ, z = a + (n + 1 : ℕ)
          · rcases hz with ⟨n, rfl⟩
            let N : ℕ := n + 1
            change nablaFracSum L (γ + (p + 1 : ℕ)) (q + 1 : ℕ)
                (nablaFracSum L γ (p + 1 : ℕ) f a) a (a + N) =
              nablaFracSum L γ (p + 1 + (q + 1) : ℕ) f a (a + N)
            rw [nablaFracSum_of_ne_zero L _ hq0, nablaFracSum_of_ne_zero L _ hpq0,
              nablaInt_add_nat, Finset.mul_sum]
            have houter : ∀ k ∈ Finset.range N,
                (latticeGamma L (q + 1 : ℕ))⁻¹ *
                  (genPower L (γ + (p + 1 : ℕ) + (q + 1 : ℕ) - 1) (a + N)
                      (a + 1 + k - 1) ((q + 1 : ℕ) - 1) *
                    nablaFracSum L γ (p + 1 : ℕ) f a (a + 1 + k) *
                    bwdDiff (L.shift (γ + (p + 1 : ℕ))) (a + 1 + k)) =
                  ∑ j ∈ Finset.range (k + 1),
                    ((genPower L ((γ + p) + (q + 1 : ℕ)) (a + N) (a + k) (q : ℂ) /
                        latticeGamma L (q + 1 : ℕ)) *
                      (genPower L (γ + p) (a + 1 + k) (a + j) (p : ℂ) /
                        latticeGamma L (p + 1 : ℕ)) *
                      bwdDiff (L.shift ((γ + p) + 1)) (a + 1 + k)) *
                      (f (a + 1 + j) * bwdDiff (L.shift γ) (a + 1 + j)) := by
              intro k _
              have hk1 : a + 1 + (k : ℂ) = a + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
              rw [hk1, nablaFracSum_of_ne_zero L γ hp0, nablaInt_add_nat, ← hk1,
                Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hsh1 : γ + ((p + 1 : ℕ) : ℂ) + ((q + 1 : ℕ) : ℂ) - 1 =
                  (γ + (p : ℂ)) + ((q + 1 : ℕ) : ℂ) := by push_cast; ring
              have hsh2 : γ + ((p + 1 : ℕ) : ℂ) - 1 = γ + (p : ℂ) := by push_cast; ring
              have hsh3 : γ + ((p + 1 : ℕ) : ℂ) = (γ + (p : ℂ)) + 1 := by push_cast; ring
              have hexp1 : ((q + 1 : ℕ) : ℂ) - 1 = (q : ℂ) := by push_cast; ring
              have hexp2 : ((p + 1 : ℕ) : ℂ) - 1 = (p : ℂ) := by push_cast; ring
              have ht1 : a + 1 + (k : ℂ) - 1 = a + (k : ℂ) := by ring
              have ht2 : a + 1 + (j : ℂ) - 1 = a + (j : ℂ) := by ring
              rw [hsh1, hsh2, hsh3, hexp1, hexp2, ht1, ht2]
              simp only [div_eq_mul_inv]
              ring
            rw [Finset.sum_congr rfl houter, sum_triangular_swap]
            rw [nablaInt_add_nat, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjN : j < N := Finset.mem_range.mp hj
            rw [← Finset.sum_mul]
            have hbeta := eulerBeta_nabla_shift_nat L (γ + p) (a + j) (N - j) p q
            rw [nablaInt_add_nat] at hbeta
            have hsum_eq :
                (∑ m ∈ Finset.range (N - j),
                  (genPower L ((γ + p) + (q + 1 : ℕ)) (a + N) (a + (j + m : ℕ)) (q : ℂ) /
                      latticeGamma L (q + 1 : ℕ)) *
                    (genPower L (γ + p) (a + 1 + (j + m : ℕ)) (a + j) (p : ℂ) /
                      latticeGamma L (p + 1 : ℕ)) *
                    bwdDiff (L.shift ((γ + p) + 1)) (a + 1 + (j + m : ℕ))) =
                genPower L ((γ + p) + (q + 1 : ℕ)) ((a + j) + (N - j : ℕ)) (a + j)
                    (p + q + 1 : ℕ) /
                  latticeGamma L (p + q + 2 : ℕ) := by
              rw [← hbeta]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have h1 : (a + (j : ℂ)) + ((N - j : ℕ) : ℂ) = a + (N : ℂ) := by
                rw [Nat.cast_sub (by omega)]; ring
              have h2 : (a + (j : ℂ)) + 1 + (m : ℂ) - 1 = a + ((j + m : ℕ) : ℂ) := by
                push_cast; ring
              have h3 : (a + (j : ℂ)) + 1 + (m : ℂ) = a + 1 + ((j + m : ℕ) : ℂ) := by
                push_cast; ring
              rw [h1, h2, h3]
            rw [hsum_eq]
            have hz1 : (a + (j : ℂ)) + ((N - j : ℕ) : ℂ) = a + (N : ℂ) := by
              rw [Nat.cast_sub (by omega)]; ring
            have hsh : (γ + (p : ℂ)) + ((q + 1 : ℕ) : ℂ) =
                γ + ((p + 1 + (q + 1) : ℕ) : ℂ) - 1 := by push_cast; ring
            have hexp : ((p + q + 1 : ℕ) : ℂ) = ((p + 1 + (q + 1) : ℕ) : ℂ) - 1 := by
              push_cast; ring
            have hgam : (p + q + 2 : ℕ) = p + 1 + (q + 1) := by omega
            have htj : a + 1 + (j : ℂ) - 1 = a + (j : ℂ) := by ring
            rw [hz1, hsh, hexp, hgam, htj]
            simp only [div_eq_mul_inv]
            ring
          · rw [nablaFracSum_eq_zero_of_not_grid L _ hq0 _ hz,
              nablaFracSum_eq_zero_of_not_grid L _ hpq0 _ hz]

/-- Cauchy formula for repeated nabla sums (`\ref{intsum}`, L648–653): the `k`-fold iterated nabla
sum equals `nablaFracSum L γ k f a`. -/
theorem iterNablaSum_eq_nablaFracSum (L : NonuniformLattice) (γ : ℂ) (k : ℕ)
    (f : ℂ → ℂ) (a : ℂ) :
    iterNablaSum L γ k f a = nablaFracSum L γ (k : ℂ) f a := by
  induction k with
  | zero =>
      funext z
      simp
  | succ k ih =>
      have h1 : iterNablaSum L γ (k + 1) f a =
          nablaFracSum L (γ + k) (1 : ℕ) (nablaFracSum L γ (k : ℂ) f a) a := by
        funext z
        rw [iterNablaSum_succ, ih, Nat.cast_one, nablaFracSum_one]
      have h2 := h1.trans (nablaFracSum_comp_nat L γ k 1 f a)
      simpa [Nat.cast_add, Nat.cast_one] using h2

/-- Functional semigroup law `∇_{γ+α}^{-β} ∇_γ^{-α} f = ∇_γ^{-(α+β)} f` as functions `ℂ → ℂ`
under sharp `latticeNonPole` guards. -/
theorem nablaFracSum_comp_eq (L : NonuniformLattice) (γ α β : ℂ) (f : ℂ → ℂ) (a : ℂ)
    (h : α = 0 ∨ β = 0 ∨
      (latticeNonPole L α ∧ latticeNonPole L β ∧ latticeNonPole L (α + β) ∧
        latticeNonPole L (2 * a + γ + 2 + latticeAsym L) ∧
        latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L) ∧
        latticeNonPole L (2 * a + γ + α + β + 1 + latticeAsym L))) :
    nablaFracSum L (γ + α) β (nablaFracSum L γ α f a) a = nablaFracSum L γ (α + β) f a := by
  rcases h with rfl | rfl | ⟨hα, hβ, hαβ, hu, huα, huαβ⟩
  · funext z
    simp only [add_zero, zero_add]
    congr 1
    funext w
    exact nablaFracSum_zero L γ f a w
  · funext z; simp only [nablaFracSum_zero, add_zero]
  · have hα0 : α ≠ 0 := fun h0 ↦ hα 0 (by simp [h0])
    have hβ0 : β ≠ 0 := fun h0 ↦ hβ 0 (by simp [h0])
    have hαβ0 : α + β ≠ 0 := fun h0 ↦ hαβ 0 (by simp [h0])
    funext z
    by_cases hz : ∃ n : ℕ, z = a + (n + 1 : ℕ)
    · rcases hz with ⟨n, rfl⟩
      let N : ℕ := n + 1
      change nablaFracSum L (γ + α) β (nablaFracSum L γ α f a) a (a + N) =
        nablaFracSum L γ (α + β) f a (a + N)
      rw [nablaFracSum_of_ne_zero L _ hβ0, nablaFracSum_of_ne_zero L _ hαβ0,
        nablaInt_add_nat, Finset.mul_sum]
      have houter : ∀ k ∈ Finset.range N,
          (latticeGamma L β)⁻¹ *
            (genPower L (γ + α + β - 1) (a + N) (a + 1 + k - 1) (β - 1) *
              nablaFracSum L γ α f a (a + 1 + k) *
              bwdDiff (L.shift (γ + α)) (a + 1 + k)) =
            ∑ j ∈ Finset.range (k + 1),
              ((genPower L ((γ + α - 1) + β) (a + N) (a + k) (β - 1) / latticeGamma L β) *
                (genPower L (γ + α - 1) (a + 1 + k) (a + j) (α - 1) / latticeGamma L α) *
                bwdDiff (L.shift ((γ + α - 1) + 1)) (a + 1 + k)) *
                (f (a + 1 + j) * bwdDiff (L.shift γ) (a + 1 + j)) := by
        intro k _
        have hk1 : a + 1 + (k : ℂ) = a + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hk1, nablaFracSum_of_ne_zero L γ hα0, nablaInt_add_nat, ← hk1,
          Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsh1 : γ + α + β - 1 = (γ + α - 1) + β := by ring
        have hsh2 : γ + α = (γ + α - 1) + 1 := by ring
        have ht1 : a + 1 + (k : ℂ) - 1 = a + (k : ℂ) := by ring
        have ht2 : a + 1 + (j : ℂ) - 1 = a + (j : ℂ) := by ring
        rw [hsh1, hsh2, ht1, ht2]
        simp only [div_eq_mul_inv]
        ring_nf
      rw [Finset.sum_congr rfl houter, sum_triangular_swap]
      rw [nablaInt_add_nat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.mp hj
      rw [← Finset.sum_mul]
      have hbeta := eulerBeta_nabla_shift L (γ + α - 1) (a + j) (α - 1) β (N - 1 - j)
        hβ (by simpa using hα) (by simpa [show α - 1 + β + 1 = α + β by ring] using hαβ)
        (by convert huα.shift_nat (2 * j) using 1; push_cast; ring)
        (by convert huαβ.shift_nat (2 * j) using 1; push_cast; ring)
        (by convert hu.shift_nat (2 * j) using 1; push_cast; ring)
      dsimp only at hbeta
      rw [nablaInt_add_nat] at hbeta
      have hlen : N - j = N - 1 - j + 1 := by omega
      have hsum_eq :
          (∑ m ∈ Finset.range (N - j),
            (genPower L ((γ + α - 1) + β) (a + N) (a + (j + m : ℕ)) (β - 1) / latticeGamma L β) *
              (genPower L (γ + α - 1) (a + 1 + (j + m : ℕ)) (a + j) (α - 1) / latticeGamma L α) *
              bwdDiff (L.shift ((γ + α - 1) + 1)) (a + 1 + (j + m : ℕ))) =
          genPower L ((γ + α - 1) + β) ((a + j) + (N - 1 - j + 1 : ℕ)) (a + j)
              ((α - 1) + β) /
            latticeGamma L ((α - 1) + β + 1) := by
        rw [← hbeta, hlen]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have h1 : (a + (j : ℂ)) + ((N - 1 - j + 1 : ℕ) : ℂ) = a + (N : ℂ) := by
          rw [← hlen, Nat.cast_sub (by omega)]; ring
        have h2 : (a + (j : ℂ)) + 1 + (m : ℂ) - 1 = a + ((j + m : ℕ) : ℂ) := by
          push_cast; ring
        have h3 : (a + (j : ℂ)) + 1 + (m : ℂ) = a + 1 + ((j + m : ℕ) : ℂ) := by
          push_cast; ring
        have h4 : (α - 1) + 1 = α := by ring
        rw [h1, h2, h3, h4]
      rw [hsum_eq]
      have hz1 : (a + (j : ℂ)) + ((N - 1 - j + 1 : ℕ) : ℂ) = a + (N : ℂ) := by
        rw [← hlen, Nat.cast_sub (by omega)]; ring
      have hsh : (γ + α - 1) + β = γ + (α + β) - 1 := by ring
      have hexp : (α - 1) + β = α + β - 1 := by ring
      have hgam : (α - 1) + β + 1 = α + β := by ring
      have htj : a + 1 + (j : ℂ) - 1 = a + (j : ℂ) := by ring
      rw [hz1, hsh, hgam, hexp, htj]
      simp only [div_eq_mul_inv]
      ring
    · rw [nablaFracSum_eq_zero_of_not_grid L _ hβ0 _ hz,
        nablaFracSum_eq_zero_of_not_grid L _ hαβ0 _ hz]

/-- One-step differentiation of a positive-integer nabla sum (`k ≥ 1`). -/
theorem nablaDiff_nablaFracSum_succ_nat (L : NonuniformLattice) (γ : ℂ) (k : ℕ)
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hstep : bwdDiff (L.shift (γ + (k + 1 : ℕ))) (a + (n + 1 : ℕ)) ≠ 0) :
    L.nablaDiff (γ + (k + 1 : ℕ)) (nablaFracSum L γ ((k + 2 : ℕ) : ℂ) f a) (a + (n + 1 : ℕ)) =
      nablaFracSum L γ ((k + 1 : ℕ) : ℂ) f a (a + (n + 1 : ℕ)) := by
  have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [NonuniformLattice.nablaDiff_def, bwdDiff_def,
    show a + ((n + 1 : ℕ) : ℂ) - 1 = a + (n : ℂ) by push_cast; ring,
    nablaFracSum_of_ne_zero L γ hk2, nablaFracSum_of_ne_zero L γ hk2,
    nablaFracSum_of_ne_zero L γ hk1, nablaInt_add_nat, nablaInt_add_nat, nablaInt_add_nat]
  have hdiag : genPower L (γ + (k + 2 : ℕ) - 1) (a + n) (a + 1 + n - 1)
      (((k + 2 : ℕ) : ℂ) - 1) = 0 := by
    rw [show a + 1 + (n : ℂ) - 1 = a + (n : ℂ) by ring,
      show ((k + 2 : ℕ) : ℂ) - 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, genPower_natCast]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
  have hext :
      (∑ j ∈ Finset.range n,
          genPower L (γ + (k + 2 : ℕ) - 1) (a + n) (a + 1 + j - 1) (((k + 2 : ℕ) : ℂ) - 1) *
            f (a + 1 + j) * bwdDiff (L.shift γ) (a + 1 + j)) =
      ∑ j ∈ Finset.range (n + 1),
          genPower L (γ + (k + 2 : ℕ) - 1) (a + n) (a + 1 + j - 1) (((k + 2 : ℕ) : ℂ) - 1) *
            f (a + 1 + j) * bwdDiff (L.shift γ) (a + 1 + j) := by
    rw [Finset.sum_range_succ, hdiag, zero_mul, zero_mul, add_zero]
  rw [hext, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      genPower L (γ + (k + 2 : ℕ) - 1) (a + (n + 1 : ℕ)) (a + 1 + j - 1)
          (((k + 2 : ℕ) : ℂ) - 1) * f (a + 1 + j) * bwdDiff (L.shift γ) (a + 1 + j) -
        genPower L (γ + (k + 2 : ℕ) - 1) (a + n) (a + 1 + j - 1)
          (((k + 2 : ℕ) : ℂ) - 1) * f (a + 1 + j) * bwdDiff (L.shift γ) (a + 1 + j) =
      latticeNum L ((k + 1 : ℕ) : ℂ) * bwdDiff (L.shift (γ + (k + 1 : ℕ))) (a + (n + 1 : ℕ)) *
        (genPower L (γ + (k + 1 : ℕ) - 1) (a + (n + 1 : ℕ)) (a + 1 + j - 1)
          (((k + 1 : ℕ) : ℂ) - 1) * f (a + 1 + j) * bwdDiff (L.shift γ) (a + 1 + j)) := by
    intro j _
    have hnd := nablaDiff_genPower_natCast L (γ + (k + 1 : ℕ) - 1)
      (a + (n + 1 : ℕ)) (a + 1 + j - 1) (k + 1) (by simpa [sub_add_cancel] using hstep)
    have hnd' : L.nablaDiff (γ + ((k + 1 : ℕ) : ℂ))
        (fun w ↦ genPower L (γ + ((k + 1 : ℕ) : ℂ)) w (a + 1 + j - 1) ((k + 1 : ℕ) : ℂ))
        (a + (n + 1 : ℕ)) =
        latticeNum L ((k + 1 : ℕ) : ℂ) *
          genPower L (γ + ((k + 1 : ℕ) : ℂ) - 1) (a + (n + 1 : ℕ)) (a + 1 + j - 1)
            (((k + 1 : ℕ) : ℂ) - 1) := by
      have hnd2 := congrArg Neg.neg hnd
      simp only [neg_mul, neg_neg, sub_add_cancel] at hnd2
      simpa only [Nat.cast_add, Nat.cast_one] using hnd2
    rw [NonuniformLattice.nablaDiff_def, bwdDiff_def,
      show a + ((n + 1 : ℕ) : ℂ) - 1 = a + (n : ℂ) by push_cast; ring,
      div_eq_iff hstep] at hnd'
    have hexp : ((k + 2 : ℕ) : ℂ) - 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    have hsh : γ + ((k + 2 : ℕ) : ℂ) - 1 = γ + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hexp, hsh, ← sub_mul, ← sub_mul, hnd']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgam : latticeGamma L ((k + 2 : ℕ) : ℂ) =
      latticeNum L ((k + 1 : ℕ) : ℂ) * latticeGamma L ((k + 1 : ℕ) : ℂ) := by
    rw [show ((k + 2 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
    exact latticeGamma_add_one (latticeNum_natCast_succ_ne_zero L k)
  have hnum : latticeNum L ((k + 1 : ℕ) : ℂ) ≠ 0 := latticeNum_natCast_succ_ne_zero L k
  have hg1 : latticeGamma L ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    rw [latticeGamma_natCast_add_one]
    exact latticeFactorial_ne_zero L k
  rw [hgam]
  field_simp [hstep, hnum, hg1]

/-- Natural-order left-inverse identity `∇_γ^m ∇_γ^{-m} f(z) = f(z)` (Section 2, eq. L674). -/
theorem iterNablaDiff_nablaFracSum_nat (L : NonuniformLattice) (γ : ℂ) (m : ℕ)
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hstep : ∀ k < m, ∀ r ≤ n, bwdDiff (L.shift (γ + k)) (a + (r + 1 : ℕ)) ≠ 0) :
    L.iterNablaDiff γ m (nablaFracSum L γ (m : ℂ) f a) (a + (n + 1 : ℕ)) =
      f (a + (n + 1 : ℕ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      cases m with
      | zero =>
          simp only [NonuniformLattice.iterNablaDiff_succ_left, zero_add]
          rw [show L.iterNablaDiff (γ + 1) 0 (nablaFracSum L γ ((0 + 1 : ℕ) : ℂ) f a) =
              nablaInt L γ f a from funext fun w ↦ by simp]
          exact nablaDiff_nablaInt L γ f a n (by simpa using hstep 0 (by omega) n le_rfl)
      | succ k =>
          rw [NonuniformLattice.iterNablaDiff_succ_right]
          have hcongr :
              L.iterNablaDiff γ (k + 1)
                (L.nablaDiff (γ + (k + 1 : ℕ)) (nablaFracSum L γ ((k + 2 : ℕ) : ℂ) f a))
                (a + (n + 1 : ℕ)) =
              L.iterNablaDiff γ (k + 1) (nablaFracSum L γ ((k + 1 : ℕ) : ℂ) f a)
                (a + (n + 1 : ℕ)) := by
            refine iterNablaDiff_congr L γ (k + 1) fun j hj ↦ ?_
            by_cases hjn : j ≤ n
            · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a + ((n - j + 1 : ℕ) : ℂ) := by
                push_cast; rw [Nat.cast_sub hjn]; ring
              rw [hz]
              exact nablaDiff_nablaFracSum_succ_nat L γ k f a (n - j)
                (hstep (k + 1) (by omega) (n - j) (by omega))
            · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
                push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
              have hz1 : a - ((j - (n + 1) : ℕ) : ℂ) - 1 =
                  a - ((j - (n + 1) + 1 : ℕ) : ℂ) := by push_cast; ring
              have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [hz, NonuniformLattice.nablaDiff_def, bwdDiff_def, hz1,
                nablaFracSum_sub_nat_eq_zero L γ hk2, nablaFracSum_sub_nat_eq_zero L γ hk2,
                nablaFracSum_sub_nat_eq_zero L γ hk1, sub_self, zero_div]
          rw [hcongr]
          exact ih fun j hj r hr ↦ hstep j (by omega) r hr

end FractionalSum

/-! ## Section 4: Ceiling order, Abel solution 1, and Riemann–Liouville difference -/

section RiemannLiouville

/-- Integer ceiling order `m = ⌈Re α⌉₊` for fractional nabla and central differences
(`m - 1 < Re α ≤ m` when `0 < Re α`). -/
noncomputable def nablaCeilOrder (α : ℂ) : ℕ :=
  Int.toNat ⌈α.re⌉

theorem nablaCeilOrder_def (α : ℂ) : nablaCeilOrder α = Int.toNat ⌈α.re⌉ := by
  rw [nablaCeilOrder]

@[simp]
theorem nablaCeilOrder_natCast (k : ℕ) : nablaCeilOrder (k : ℂ) = k := by
  simp [nablaCeilOrder]

theorem nablaCeilOrder_pos {α : ℂ} (hα : 0 < α.re) : 1 ≤ nablaCeilOrder α := by
  rw [nablaCeilOrder]
  have h1 : (1 : ℤ) ≤ ⌈α.re⌉ := Int.one_le_ceil_iff.mpr hα
  omega

theorem nablaCeilOrder_spec {α : ℂ} (hα : 0 < α.re) :
    (nablaCeilOrder α : ℝ) - 1 < α.re ∧ α.re ≤ nablaCeilOrder α := by
  rw [nablaCeilOrder]
  have h0 : 0 ≤ ⌈α.re⌉ := le_of_lt (Int.ceil_pos.mpr hα)
  have hcast : ((Int.toNat ⌈α.re⌉ : ℕ) : ℝ) = (⌈α.re⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcast]
  have hlt : ⌈α.re⌉ - 1 < ⌈α.re⌉ := by omega
  have h1' : (⌈α.re⌉ : ℝ) - 1 < α.re := by simpa using Int.lt_ceil.mp hlt
  exact ⟨h1', Int.le_ceil α.re⟩

theorem nablaCeilOrder_eq_iff {α : ℂ} {m : ℕ} (hm : 1 ≤ m) :
    nablaCeilOrder α = m ↔ (m : ℝ) - 1 < α.re ∧ α.re ≤ m := by
  rw [nablaCeilOrder]
  constructor
  · intro h
    have hpos : 0 < α.re := by
      by_contra hle
      have hle' : α.re ≤ 0 := not_lt.mp hle
      have hc : ⌈α.re⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using hle')
      have ht : Int.toNat ⌈α.re⌉ = 0 := Int.toNat_of_nonpos hc
      omega
    have hs := nablaCeilOrder_spec hpos
    rw [nablaCeilOrder, h] at hs
    exact hs
  · rintro ⟨h1, h2⟩
    have hceil : ⌈α.re⌉ = (m : ℤ) := Int.ceil_eq_iff.mpr ⟨by simpa using h1, by simpa using h2⟩
    rw [hceil, Int.toNat_natCast]

/-- Every complex `α` with `0 < α.re` either equals its ceiling order `nablaCeilOrder α` or is
not an integer. -/
theorem eq_natCast_or_not_int_of_re_pos {α : ℂ} (hα : 0 < α.re) :
    α = (nablaCeilOrder α : ℂ) ∨ ∀ r : ℤ, α ≠ r := by
  by_cases heq : α = (nablaCeilOrder α : ℂ)
  · exact Or.inl heq
  · refine Or.inr fun r hr ↦ heq ?_
    rcases nablaCeilOrder_spec hα with ⟨hlo, hhi⟩
    have hre : α.re = (r : ℝ) := by rw [hr, Complex.intCast_re]
    rw [hre] at hlo hhi
    have hlo' : ((nablaCeilOrder α : ℤ) : ℝ) - 1 < (r : ℝ) := by simpa using hlo
    have hhi' : (r : ℝ) ≤ ((nablaCeilOrder α : ℤ) : ℝ) := by simpa using hhi
    have h1 : (nablaCeilOrder α : ℤ) - 1 < r := by exact_mod_cast hlo'
    have h2 : r ≤ (nablaCeilOrder α : ℤ) := by exact_mod_cast hhi'
    have hrm : r = (nablaCeilOrder α : ℤ) := by omega
    rw [hr, hrm, Int.cast_natCast, nablaCeilOrder_natCast]

/-- Riemann–Liouville fractional nabla difference `∇_γ^α f(z) = ∇_γ^m ∇_{γ+α}^{-(m-α)} f(z)`
(`\ref{maindef2}`, eq. `\ref{adiff1}`). -/
noncomputable def nablaRLDiff (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  let m := nablaCeilOrder α
  L.iterNablaDiff γ m (nablaFracSum L (γ + α) ((m : ℂ) - α) f a) z

theorem nablaRLDiff_def (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaRLDiff L γ α f a z =
      L.iterNablaDiff γ (nablaCeilOrder α)
        (nablaFracSum L (γ + α) ((nablaCeilOrder α : ℂ) - α) f a) z := by
  rw [nablaRLDiff]

@[simp]
theorem nablaRLDiff_natCast (L : NonuniformLattice) (γ : ℂ) (k : ℕ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaRLDiff L γ (k : ℂ) f a z = L.iterNablaDiff γ k f z := by
  rw [nablaRLDiff_def, nablaCeilOrder_natCast, sub_self]
  exact iterNablaDiff_congr L γ k fun j _ ↦ nablaFracSum_zero L (γ + k) f a (z - j)

theorem nablaRLDiff_add (L : NonuniformLattice) (γ α : ℂ) (f g : ℂ → ℂ) (a z : ℂ) :
    nablaRLDiff L γ α (fun t ↦ f t + g t) a z =
      nablaRLDiff L γ α f a z + nablaRLDiff L γ α g a z := by
  rw [nablaRLDiff_def, nablaRLDiff_def, nablaRLDiff_def, ← iterNablaDiff_add]
  exact iterNablaDiff_congr L γ _ fun j _ ↦ nablaFracSum_add L _ _ f g a _

theorem nablaRLDiff_sub (L : NonuniformLattice) (γ α : ℂ) (f g : ℂ → ℂ) (a z : ℂ) :
    nablaRLDiff L γ α (fun t ↦ f t - g t) a z =
      nablaRLDiff L γ α f a z - nablaRLDiff L γ α g a z := by
  rw [nablaRLDiff_def, nablaRLDiff_def, nablaRLDiff_def, ← iterNablaDiff_sub]
  exact iterNablaDiff_congr L γ _ fun j _ ↦ nablaFracSum_sub L _ _ f g a _

theorem nablaRLDiff_const_mul (L : NonuniformLattice) (γ α c : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaRLDiff L γ α (fun t ↦ c * f t) a z = c * nablaRLDiff L γ α f a z := by
  rw [nablaRLDiff_def, nablaRLDiff_def, ← iterNablaDiff_const_mul]
  exact iterNablaDiff_congr L γ _ fun j _ ↦ nablaFracSum_const_mul L _ _ c f a _

/-- Unified two-sided nabla operator `∇_γ^μ`: equals `nablaRLDiff L γ μ f a z` for `0 < μ.re`
and `nablaFracSum L γ (-μ) f a z` for `μ.re ≤ 0`. -/
noncomputable def nablaOp (L : NonuniformLattice) (γ μ : ℂ) (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  if 0 < μ.re then nablaRLDiff L γ μ f a z else nablaFracSum L γ (-μ) f a z

theorem nablaOp_def (L : NonuniformLattice) (γ μ : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaOp L γ μ f a z =
      if 0 < μ.re then nablaRLDiff L γ μ f a z else nablaFracSum L γ (-μ) f a z := by
  rw [nablaOp]

theorem nablaOp_of_re_pos (L : NonuniformLattice) (γ : ℂ) {μ : ℂ} (hμ : 0 < μ.re)
    (f : ℂ → ℂ) (a z : ℂ) :
    nablaOp L γ μ f a z = nablaRLDiff L γ μ f a z := by
  simp [nablaOp, hμ]

theorem nablaOp_of_re_nonpos (L : NonuniformLattice) (γ : ℂ) {μ : ℂ} (hμ : μ.re ≤ 0)
    (f : ℂ → ℂ) (a z : ℂ) :
    nablaOp L γ μ f a z = nablaFracSum L γ (-μ) f a z := by
  have hn : ¬ 0 < μ.re := not_lt.mpr hμ
  simp [nablaOp, hn]

theorem nablaOp_neg_of_re_nonneg (L : NonuniformLattice) (γ : ℂ) {α : ℂ} (hα : 0 ≤ α.re)
    (f : ℂ → ℂ) (a z : ℂ) :
    nablaOp L γ (-α) f a z = nablaFracSum L γ α f a z := by
  rw [nablaOp_of_re_nonpos L γ (by simp; linarith), neg_neg]

@[simp]
theorem nablaOp_zero (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaOp L γ 0 f a z = f z := by
  simp [nablaOp]

@[simp]
theorem nablaOp_natCast (L : NonuniformLattice) (γ : ℂ) (k : ℕ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaOp L γ (k : ℂ) f a z = L.iterNablaDiff γ k f z := by
  cases k with
  | zero => simp
  | succ k =>
      rw [nablaOp_of_re_pos L γ (by
        simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re]
        positivity), nablaRLDiff_natCast]

/-- Solution 1 for the generalized Abel equation `∇_γ^{-α} g = f` on `{a + 1, ..., a + (n + 1)}`
(Theorem `\ref{abelsol}`, L1054–1116). -/
theorem abel_solution1 (L : NonuniformLattice) (γ α : ℂ) (f g : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hα_pole : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L ((nablaCeilOrder α : ℂ) - α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L))
    (hab : ∀ k ≤ n, nablaFracSum L γ α g a (a + (k + 1 : ℕ)) = f (a + (k + 1 : ℕ)))
    (hbdy : α ≠ (nablaCeilOrder α : ℂ) ∨ nablaCeilOrder α ≤ n ∨
      ∀ j < nablaCeilOrder α - n, f (a - j) = 0) :
    nablaRLDiff L γ α f a (a + (n + 1 : ℕ)) = g (a + (n + 1 : ℕ)) := by
  set m := nablaCeilOrder α
  have hm_pos : 1 ≤ m := nablaCeilOrder_pos hα
  have hstep : ∀ k < m, ∀ r ≤ n, bwdDiff (L.shift (γ + k)) (a + (r + 1 : ℕ)) ≠ 0 := by
    intro k _ r _
    rw [bwdDiff_shift_ne_zero_iff_latticeNum,
      show 2 * (a + ((r + 1 : ℕ) : ℂ)) + (γ + (k : ℂ)) - 1 + latticeAsym L =
        (2 * a + γ + 1 + latticeAsym L) + ((2 * r + k : ℕ) : ℂ) by push_cast; ring]
    exact hu (2 * r + k)
  rw [nablaRLDiff_def]
  have hcongr :
      L.iterNablaDiff γ m (nablaFracSum L (γ + α) ((m : ℂ) - α) f a) (a + (n + 1 : ℕ)) =
      L.iterNablaDiff γ m (nablaFracSum L (γ + α) ((m : ℂ) - α) (nablaFracSum L γ α g a) a)
        (a + (n + 1 : ℕ)) := by
    refine iterNablaDiff_congr L γ m fun j hj ↦ ?_
    by_cases hsub : (m : ℂ) - α = 0
    · have hαm : α = (m : ℂ) := (sub_eq_zero.mp hsub).symm
      rw [hsub, nablaFracSum_zero, nablaFracSum_zero]
      by_cases hjn : j ≤ n
      · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a + ((n - j + 1 : ℕ) : ℂ) := by
          push_cast; rw [Nat.cast_sub hjn]; ring
        rw [hz]
        exact (hab (n - j) (by omega)).symm
      · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
          push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
        rw [hz, nablaFracSum_sub_nat_eq_zero L γ (by
          rw [hαm]; exact Nat.cast_ne_zero.mpr (by omega))]
        rcases hbdy with hne | hmn | hf0
        · exact absurd hαm hne
        · omega
        · exact hf0 (j - (n + 1)) (by omega)
    · by_cases hjn : j ≤ n
      · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a + ((n - j + 1 : ℕ) : ℂ) := by
          push_cast; rw [Nat.cast_sub hjn]; ring
        rw [hz]
        refine nablaFracSum_congr_of_ne_zero L (γ + α) hsub fun r hr ↦ ?_
        simpa [show a + 1 + (r : ℂ) = a + ((r + 1 : ℕ) : ℂ) by push_cast; ring] using
          (hab r (by omega)).symm
      · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
          push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
        rw [hz, nablaFracSum_sub_nat_eq_zero L (γ + α) hsub,
          nablaFracSum_sub_nat_eq_zero L (γ + α) hsub]
  rw [hcongr]
  have hcomp :
      nablaFracSum L (γ + α) ((m : ℂ) - α) (nablaFracSum L γ α g a) a =
        nablaFracSum L γ (m : ℂ) g a := by
    have hsum : α + ((m : ℂ) - α) = (m : ℂ) := by ring
    have hce := nablaFracSum_comp_eq L γ α ((m : ℂ) - α) g a (by
      rcases hα_pole with hαm | hpole
      · exact Or.inr (Or.inl (by rw [hαm, sub_self]))
      · refine Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L hα, hpole, ?_, ?_, huα, ?_⟩)
        · rw [hsum, show (m : ℂ) = ((m - 1 + 1 : ℕ) : ℂ) by congr 1; omega]
          exact latticeNonPole_natCast_succ L (m - 1)
        · convert hu.shift_nat 1 using 1; push_cast; ring
        · convert hu.shift_nat m using 1; ring)
    rwa [hsum] at hce
  rw [hcomp]
  exact iterNablaDiff_nablaFracSum_nat L γ m g a n hstep

/-- Single-sum kernel expression for the Riemann–Liouville fractional difference (`\ref{maindef3}`,
eq. `\ref{adiff4}`): `(1 / [Γ(-α)]_L) ∫_{a+1}^z [x_{γ-1}(z) - x_{γ-1}(t-1)]^{(-α-1)} f(t)
d_∇ x_{γ+α}(t)`. -/
noncomputable def nablaRLDiffIntegral (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ)
    (a z : ℂ) : ℂ :=
  (latticeGamma L (-α))⁻¹ *
    nablaInt L (γ + α) (fun t ↦ genPower L (γ - 1) z (t - 1) (-α - 1) * f t) a z

theorem nablaRLDiffIntegral_def (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaRLDiffIntegral L γ α f a z =
      (latticeGamma L (-α))⁻¹ *
        nablaInt L (γ + α) (fun t ↦ genPower L (γ - 1) z (t - 1) (-α - 1) * f t) a z := by
  rw [nablaRLDiffIntegral]

/-- Helper kernel `I(γ₀, μ, w) = [Γ(μ)]_L⁻¹ ∫_{a+1}^w [x_{γ₀+μ-1}(w) - x_{γ₀+μ-1}(t-1)]^{(μ-1)}
f(t) d_∇ x_{γ₀}(t)` for non-integer `μ`. -/
private noncomputable def kernelInt (L : NonuniformLattice) (γ₀ μ : ℂ) (f : ℂ → ℂ)
    (a w : ℂ) : ℂ :=
  (latticeGamma L μ)⁻¹ *
    nablaInt L γ₀ (fun t ↦ genPower L (γ₀ + μ - 1) w (t - 1) (μ - 1) * f t) a w

private lemma genPower_self_sub_nat_of_not_int (L : NonuniformLattice) (ν a : ℂ) (r : ℕ) {μ : ℂ}
    (hμ : ∀ k : ℤ, μ ≠ k) :
    genPower L ν (a - r) a μ = 0 := by
  rw [genPower_of_not_int L ν (a - r) a hμ, show a - (r : ℂ) - a = -(r : ℂ) by ring,
    latticeGamma_neg_nat_eq_zero, zero_mul, div_zero]

private lemma nablaDiff_kernelInt_of_not_int (L : NonuniformLattice) (γ₀ μ : ℂ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hμ : ∀ k : ℤ, μ ≠ k)
    (hpole : latticeNonPole L μ)
    (hu : latticeNonPole L (2 * a + (γ₀ + μ) + 1 + latticeAsym L)) :
    L.nablaDiff (γ₀ + μ) (kernelInt L γ₀ (μ + 1) f a) (a + (n + 1 : ℕ)) =
      kernelInt L γ₀ μ f a (a + (n + 1 : ℕ)) := by
  have hstep : bwdDiff (L.shift (γ₀ + μ)) (a + (n + 1 : ℕ)) ≠ 0 := by
    rw [bwdDiff_shift_ne_zero_iff_latticeNum,
      show 2 * (a + ((n + 1 : ℕ) : ℂ)) + (γ₀ + μ) - 1 + latticeAsym L =
        (2 * a + (γ₀ + μ) + 1 + latticeAsym L) + ((2 * n : ℕ) : ℂ) by push_cast; ring]
    exact hu (2 * n)
  rw [NonuniformLattice.nablaDiff_def, bwdDiff_def,
    show a + ((n + 1 : ℕ) : ℂ) - 1 = a + (n : ℂ) by push_cast; ring,
    kernelInt, kernelInt, nablaInt_add_nat, nablaInt_add_nat]
  have hdiag : genPower L (γ₀ + (μ + 1) - 1) (a + n) (a + 1 + n - 1) ((μ + 1) - 1) = 0 := by
    simpa [show a + 1 + (n : ℂ) - 1 = a + (n : ℂ) by ring, add_sub_cancel_right] using
      genPower_self_sub_nat_of_not_int L (γ₀ + (μ + 1) - 1) (a + n) 0 hμ
  have hext :
      (∑ j ∈ Finset.range n,
          genPower L (γ₀ + (μ + 1) - 1) (a + n) (a + 1 + j - 1) ((μ + 1) - 1) *
            f (a + 1 + j) * bwdDiff (L.shift γ₀) (a + 1 + j)) =
      ∑ j ∈ Finset.range (n + 1),
          genPower L (γ₀ + (μ + 1) - 1) (a + n) (a + 1 + j - 1) ((μ + 1) - 1) *
            f (a + 1 + j) * bwdDiff (L.shift γ₀) (a + 1 + j) := by
    rw [Finset.sum_range_succ, hdiag, zero_mul, zero_mul, add_zero]
  rw [hext, ← mul_sub, ← Finset.sum_sub_distrib]
  have hnotneg : ∀ p : ℕ, μ - 1 ≠ -((p + 1 : ℕ) : ℂ) := fun p hp ↦
    hμ (-((p : ℤ))) (by push_cast at hp ⊢; linear_combination hp)
  have hterm : ∀ j ∈ Finset.range (n + 1),
      genPower L (γ₀ + (μ + 1) - 1) (a + (n + 1 : ℕ)) (a + 1 + j - 1) ((μ + 1) - 1) *
          f (a + 1 + j) * bwdDiff (L.shift γ₀) (a + 1 + j) -
        genPower L (γ₀ + (μ + 1) - 1) (a + n) (a + 1 + j - 1) ((μ + 1) - 1) *
          f (a + 1 + j) * bwdDiff (L.shift γ₀) (a + 1 + j) =
      latticeNum L μ * bwdDiff (L.shift (γ₀ + μ)) (a + (n + 1 : ℕ)) *
        (genPower L (γ₀ + μ - 1) (a + (n + 1 : ℕ)) (a + 1 + j - 1) (μ - 1) *
          f (a + 1 + j) * bwdDiff (L.shift γ₀) (a + 1 + j)) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnd := nablaDiff_genPower L (γ₀ + μ - 1) (a + (n + 1 : ℕ)) (a + 1 + j - 1) μ
      (by simpa [sub_add_cancel] using hstep)
      (Or.inr ⟨by
        rw [show (a + ((n + 1 : ℕ) : ℂ)) - (a + 1 + (j : ℂ) - 1) + (μ - 1) =
          μ + ((n - j : ℕ) : ℂ) by push_cast; rw [Nat.cast_sub hjn]; ring]
        exact hpole (n - j), by
        rw [show (a + ((n + 1 : ℕ) : ℂ)) + (a + 1 + (j : ℂ) - 1) + (γ₀ + μ - 1 + 1) +
          latticeAsym L = (2 * a + (γ₀ + μ) + 1 + latticeAsym L) + ((n + j : ℕ) : ℂ) by
          push_cast; ring]
        exact hu (n + j)⟩)
      (Or.inl hnotneg) (Or.inl hnotneg)
    have hnd' : L.nablaDiff (γ₀ + μ)
        (fun w ↦ genPower L (γ₀ + μ) w (a + 1 + j - 1) μ) (a + (n + 1 : ℕ)) =
        latticeNum L μ *
          genPower L (γ₀ + μ - 1) (a + (n + 1 : ℕ)) (a + 1 + j - 1) (μ - 1) := by
      have hnd2 := congrArg Neg.neg hnd
      simpa only [neg_mul, neg_neg, sub_add_cancel] using hnd2
    rw [NonuniformLattice.nablaDiff_def, bwdDiff_def,
      show a + ((n + 1 : ℕ) : ℂ) - 1 = a + (n : ℂ) by push_cast; ring,
      div_eq_iff hstep] at hnd'
    rw [show γ₀ + (μ + 1) - 1 = γ₀ + μ by ring, add_sub_cancel_right,
      ← sub_mul, ← sub_mul, hnd']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hnum : latticeNum L μ ≠ 0 := by simpa using hpole 0
  have hgam : latticeGamma L (μ + 1) = latticeNum L μ * latticeGamma L μ :=
    latticeGamma_add_one hnum
  have hgμ : latticeGamma L μ ≠ 0 := latticeGamma_ne_zero hpole
  rw [hgam]
  dsimp only [kernelInt]
  rw [nablaInt_add_nat]
  field_simp [hstep, hnum, hgμ]

private lemma iterNablaDiff_kernelInt_of_not_int (L : NonuniformLattice) (γ₀ μ₀ : ℂ) (m : ℕ)
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hμ : ∀ k : ℤ, μ₀ ≠ k)
    (hpole : latticeNonPole L μ₀)
    (hu : latticeNonPole L (2 * a + (γ₀ + μ₀) + 1 + latticeAsym L)) :
    L.iterNablaDiff (γ₀ + μ₀) m (kernelInt L γ₀ (μ₀ + m) f a) (a + (n + 1 : ℕ)) =
      kernelInt L γ₀ μ₀ f a (a + (n + 1 : ℕ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [NonuniformLattice.iterNablaDiff_succ_right]
      have hcongr :
          L.iterNablaDiff (γ₀ + μ₀) m
            (L.nablaDiff (γ₀ + μ₀ + m) (kernelInt L γ₀ (μ₀ + (m + 1 : ℕ)) f a))
            (a + (n + 1 : ℕ)) =
          L.iterNablaDiff (γ₀ + μ₀) m (kernelInt L γ₀ (μ₀ + m) f a) (a + (n + 1 : ℕ)) := by
        refine iterNablaDiff_congr L (γ₀ + μ₀) m fun j hj ↦ ?_
        by_cases hjn : j ≤ n
        · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a + ((n - j + 1 : ℕ) : ℂ) := by
            push_cast; rw [Nat.cast_sub hjn]; ring
          rw [hz, show μ₀ + ((m + 1 : ℕ) : ℂ) = (μ₀ + (m : ℂ)) + 1 by push_cast; ring,
            show γ₀ + μ₀ + (m : ℂ) = γ₀ + (μ₀ + (m : ℂ)) by ring]
          exact nablaDiff_kernelInt_of_not_int L γ₀ (μ₀ + m) f a (n - j)
            (fun r hr ↦ hμ (r - m) (by push_cast; linear_combination hr))
            (hpole.shift_nat m)
            (by convert hu.shift_nat m using 1; ring)
        · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
            push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
          have hz1 : a - ((j - (n + 1) : ℕ) : ℂ) - 1 =
              a - ((j - (n + 1) + 1 : ℕ) : ℂ) := by push_cast; ring
          have hnot1 := not_eq_add_nat_add_one a (j - (n + 1))
          have hnot2 := not_eq_add_nat_add_one a (j - (n + 1) + 1)
          rw [hz, NonuniformLattice.nablaDiff_def, bwdDiff_def, hz1]
          simp only [kernelInt, nablaInt_eq_zero_of_not_grid _ _ _ hnot1,
            nablaInt_eq_zero_of_not_grid _ _ _ hnot2, mul_zero, sub_self, zero_div]
      rw [hcongr]
      exact ih

/-- Equivalence between `nablaRLDiff` (`\ref{maindef2}`) and `nablaRLDiffIntegral`
(`\ref{maindef3}`, eq. `\ref{adiff4}`) when `α ∉ ℤ` and `0 < α.re`. -/
theorem nablaRLDiff_eq_nablaRLDiffIntegral (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (_hα : 0 < α.re) (hnotint : ∀ k : ℤ, α ≠ k)
    (hnegα : latticeNonPole L (-α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L)) :
    nablaRLDiff L γ α f a (a + (n + 1 : ℕ)) =
      nablaRLDiffIntegral L γ α f a (a + (n + 1 : ℕ)) := by
  set m := nablaCeilOrder α
  have hsub0 : (m : ℂ) - α ≠ 0 := fun h0 ↦ hnotint m (sub_eq_zero.mp h0).symm
  have hkern_m : nablaFracSum L (γ + α) ((m : ℂ) - α) f a =
      kernelInt L (γ + α) (-α + m) f a := by
    funext w
    rw [nablaFracSum_of_ne_zero L (γ + α) hsub0, kernelInt,
      show -α + (m : ℂ) = (m : ℂ) - α by ring]
  have hkern_0 : kernelInt L (γ + α) (-α) f a (a + (n + 1 : ℕ)) =
      nablaRLDiffIntegral L γ α f a (a + (n + 1 : ℕ)) := by
    rw [kernelInt, nablaRLDiffIntegral_def]
    congr 2
    funext t
    rw [show γ + α + -α - 1 = γ - 1 by ring]
  rw [nablaRLDiff_def, hkern_m, ← hkern_0]
  have hm_eq : nablaCeilOrder α = m := rfl
  have hsh : γ = (γ + α) + -α := by ring
  have hmain := iterNablaDiff_kernelInt_of_not_int L (γ + α) (-α) m f a n
    (fun k hk ↦ hnotint (-k) (by push_cast; linear_combination -hk))
    hnegα (by simpa [← hsh] using hu)
  rwa [← hsh, ← hm_eq] at hmain

/-- Shifted form `∇_{γ-α}^α f(z)` of Definition `\ref{maindef3}` (eq. `\ref{adiff3}`). -/
theorem nablaRLDiff_sub_eq_nablaRLDiffIntegral (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hα : 0 < α.re) (hnotint : ∀ k : ℤ, α ≠ k)
    (hnegα : latticeNonPole L (-α))
    (hu : latticeNonPole L (2 * a + γ - α + 1 + latticeAsym L)) :
    nablaRLDiff L (γ - α) α f a (a + (n + 1 : ℕ)) =
      (latticeGamma L (-α))⁻¹ *
        nablaInt L γ (fun t ↦ genPower L (γ - α - 1) (a + (n + 1 : ℕ)) (t - 1) (-α - 1) * f t)
          a (a + (n + 1 : ℕ)) := by
  have h := nablaRLDiff_eq_nablaRLDiffIntegral L (γ - α) α f a n hα hnotint hnegα
    (by convert hu using 1; ring)
  rw [h, nablaRLDiffIntegral_def, sub_add_cancel]

end RiemannLiouville

/-! ## Section 5: Caputo fractional difference and Solution 2 of the Abel equation -/

section Caputo

/-- Caputo fractional nabla difference `{}^C ∇_γ^α f(z) = ∇_{γ+α-m}^{-(m-α)} ∇_{γ+α-m}^m f(z)`
(`\ref{caputodef}`, L1385–1395). -/
noncomputable def nablaCaputoDiff (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  let m := nablaCeilOrder α
  nablaFracSum L (γ + α - m) ((m : ℂ) - α) (L.iterNablaDiff (γ + α - m) m f) a z

theorem nablaCaputoDiff_def (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaCaputoDiff L γ α f a z =
      nablaFracSum L (γ + α - (nablaCeilOrder α : ℂ)) ((nablaCeilOrder α : ℂ) - α)
        (L.iterNablaDiff (γ + α - (nablaCeilOrder α : ℂ)) (nablaCeilOrder α) f) a z := by
  rw [nablaCaputoDiff]

@[simp]
theorem nablaCaputoDiff_natCast (L : NonuniformLattice) (γ : ℂ) (k : ℕ) (f : ℂ → ℂ)
    (a z : ℂ) :
    nablaCaputoDiff L γ (k : ℂ) f a z = L.iterNablaDiff γ k f z := by
  rw [nablaCaputoDiff_def, nablaCeilOrder_natCast, sub_self, add_sub_cancel_right,
    nablaFracSum_zero]

theorem nablaCaputoDiff_add (L : NonuniformLattice) (γ α : ℂ) (f g : ℂ → ℂ) (a z : ℂ) :
    nablaCaputoDiff L γ α (fun t ↦ f t + g t) a z =
      nablaCaputoDiff L γ α f a z + nablaCaputoDiff L γ α g a z := by
  rw [nablaCaputoDiff_def, nablaCaputoDiff_def, nablaCaputoDiff_def, ← nablaFracSum_add]
  congr 1; funext w; exact iterNablaDiff_add L _ _ f g w

theorem nablaCaputoDiff_sub (L : NonuniformLattice) (γ α : ℂ) (f g : ℂ → ℂ) (a z : ℂ) :
    nablaCaputoDiff L γ α (fun t ↦ f t - g t) a z =
      nablaCaputoDiff L γ α f a z - nablaCaputoDiff L γ α g a z := by
  rw [nablaCaputoDiff_def, nablaCaputoDiff_def, nablaCaputoDiff_def, ← nablaFracSum_sub]
  congr 1; funext w; exact iterNablaDiff_sub L _ _ f g w

theorem nablaCaputoDiff_const_mul (L : NonuniformLattice) (γ α c : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaCaputoDiff L γ α (fun t ↦ c * f t) a z = c * nablaCaputoDiff L γ α f a z := by
  rw [nablaCaputoDiff_def, nablaCaputoDiff_def, ← nablaFracSum_const_mul]
  congr 1; funext w; exact iterNablaDiff_const_mul L _ c _ f w

/-- One-step summation-by-parts identity (`\ref{s3}`, L1328–1338) for non-integer `μ`. -/
private lemma kernelInt_sum_by_parts_step (L : NonuniformLattice) (γ α : ℂ) (m k : ℕ)
    (f : ℂ → ℂ) (a : ℂ) (r : ℕ)
    (hnotint : ∀ j : ℤ, α ≠ j)
    (hnegα : latticeNonPole L (-α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (hstep_next : ∀ s_idx ≤ r,
      bwdDiff (L.shift (γ + α - ((k + 1 : ℕ) : ℂ))) (a + (s_idx + 1 : ℕ)) ≠ 0) :
    let μ := (m : ℂ) - α + k
    let hk := L.iterNablaDiff (γ + α - k) k f
    kernelInt L (γ + α - k) μ hk a (a + (r + 1 : ℕ)) =
      hk a * genPower L (γ + m - 1) (a + (r + 1 : ℕ)) a μ / latticeGamma L (μ + 1) +
        kernelInt L (γ + α - ((k + 1 : ℕ) : ℂ)) (μ + 1)
          (L.iterNablaDiff (γ + α - ((k + 1 : ℕ) : ℂ)) (k + 1) f) a (a + (r + 1 : ℕ)) := by
  intro μ hk
  set z := a + ((r + 1 : ℕ) : ℂ)
  have hμ_notint : ∀ j : ℤ, μ ≠ j := fun j hj ↦
    hnotint (m + k - j) (by dsimp [μ] at hj; push_cast; linear_combination -hj)
  have hμ_pole : latticeNonPole L μ := by
    convert hnegα.shift_nat (m + k) using 1; dsimp [μ]; push_cast; ring
  have hnum_μ : latticeNum L μ ≠ 0 := by simpa using hμ_pole 0
  have hg_μ : latticeGamma L μ ≠ 0 := latticeGamma_ne_zero hμ_pole
  have hgam_μ1 : latticeGamma L (μ + 1) = latticeNum L μ * latticeGamma L μ :=
    latticeGamma_add_one hnum_μ
  let G : ℂ → ℂ := fun w ↦ -genPower L (γ + m - 1) z w μ / latticeGamma L (μ + 1)
  have hbwd_G : ∀ s_idx < r + 1,
      (latticeGamma L μ)⁻¹ *
        (genPower L ((γ + α - k) + μ - 1) z (a + 1 + s_idx - 1) (μ - 1) * hk (a + 1 + s_idx) *
          bwdDiff (L.shift (γ + α - k)) (a + 1 + s_idx)) =
      hk (a + 1 + s_idx) * bwdDiff G (a + 1 + s_idx) := by
    intro s_idx hs_lt
    have hs_le : s_idx ≤ r := Nat.lt_succ_iff.mp hs_lt
    set t := a + 1 + (s_idx : ℂ)
    have hnotneg : ∀ p : ℕ, μ - 1 ≠ -((p + 1 : ℕ) : ℂ) := fun p hp ↦
      hμ_notint (-((p : ℤ))) (by push_cast at hp ⊢; linear_combination hp)
    have hsh_ν : (γ + m - 1) - μ + 1 = γ + α - k := by dsimp [μ]; ring
    by_cases hst : bwdDiff (L.shift (γ + α - k)) t = 0
    · rw [bwdDiff_shift_eq_latticeScale_mul, mul_eq_zero,
        or_iff_right (latticeScale_ne_zero L)] at hst
      have hm1 := genPower_mul_left L (γ + m - 1) z t (μ - 1)
        (Or.inr (by
          rw [show z + t + (γ + m - 1) + latticeAsym L =
            (2 * a + γ + 1 + latticeAsym L) + ((r + s_idx + m : ℕ) : ℂ) by
            dsimp [z, t]; push_cast; ring]
          exact hu (r + s_idx + m)))
        (Or.inl hnotneg)
      have hm2 := genPower_mul_right L (γ + m - 1) z (t - 1) (μ - 1)
        (Or.inr (by
          rw [show z - (t - 1) + (μ - 1) = μ + ((r - s_idx : ℕ) : ℂ) by
            dsimp [z, t]; push_cast; rw [Nat.cast_sub hs_le]; ring]
          exact hμ_pole (r - s_idx)))
        (Or.inl hnotneg)
      rw [sub_add_cancel] at hm1 hm2
      have hdiff0 : L.shift (γ + m - 1) (t - 1 - (μ - 1)) - L.shift (γ + m - 1) t = 0 := by
        rw [latticeDiff_factor, show t - 1 - (μ - 1) + t + (γ + m - 1) + latticeAsym L =
          2 * t + (γ + α - k) - 1 + latticeAsym L by dsimp [μ]; ring, hst, mul_zero]
      have hg_eq : genPower L (γ + m - 1) z t μ = genPower L (γ + m - 1) z (t - 1) μ := by
        calc genPower L (γ + m - 1) z t μ
            = (L.shift (γ + m - 1) z - L.shift (γ + m - 1) t) *
                genPower L (γ + m - 1) z (t - 1) (μ - 1) := hm1.symm
          _ = (L.shift (γ + m - 1) z - L.shift (γ + m - 1) (t - 1 - (μ - 1))) *
                genPower L (γ + m - 1) z (t - 1) (μ - 1) := by
                rw [sub_eq_zero.mp hdiff0]
          _ = genPower L (γ + m - 1) z (t - 1) μ := by rw [← hm2]; ring
      have hbG0 : bwdDiff G t = 0 := by simp [bwdDiff_def, G, hg_eq]
      rw [bwdDiff_shift_eq_latticeScale_mul, hst, mul_zero, mul_zero, mul_zero, hbG0, mul_zero]
    · have hnd := nablaDiff_genPower_right L (γ + m - 1) z t μ
        (by rwa [hsh_ν])
        (Or.inr (by
          rw [show z + t + (γ + m - 1) + latticeAsym L =
            (2 * a + γ + 1 + latticeAsym L) + ((r + s_idx + m : ℕ) : ℂ) by
            dsimp [z, t]; push_cast; ring]
          exact hu (r + s_idx + m)))
        (Or.inr (by
          rw [show z - (t - 1) + (μ - 1) = μ + ((r - s_idx : ℕ) : ℂ) by
            dsimp [z, t]; push_cast; rw [Nat.cast_sub hs_le]; ring]
          exact hμ_pole (r - s_idx)))
        (Or.inl hnotneg) (Or.inl hnotneg)
      rw [hsh_ν, NonuniformLattice.nablaDiff_def, div_eq_iff hst] at hnd
      have hbG : bwdDiff G t = -(bwdDiff (fun w ↦ genPower L (γ + m - 1) z w μ) t) /
          latticeGamma L (μ + 1) := by
        simp only [bwdDiff_def, G]; ring
      rw [hbG, hnd, hgam_μ1, show (γ + α - (k : ℂ)) + μ - 1 = γ + (m : ℂ) - 1 by dsimp [μ]; ring]
      field_simp [hnum_μ, hg_μ]
  rw [kernelInt, nablaInt_add_nat, Finset.mul_sum, Finset.sum_congr rfl fun s hs ↦ hbwd_G s
    (Finset.mem_range.mp hs), bwdDiff_sum_by_parts G hk a (r + 1)]
  have hGz : G z = 0 := by
    dsimp [G]
    have h0 := genPower_self_sub_nat_of_not_int L (γ + m - 1) z 0 hμ_notint
    rw [Nat.cast_zero, sub_zero] at h0
    rw [h0, neg_zero, zero_div]
  have hGa : -G a * hk a =
      hk a * genPower L (γ + m - 1) z a μ / latticeGamma L (μ + 1) := by
    dsimp [G]; ring
  rw [show a + ((r + 1 : ℕ) : ℂ) = z by rfl, hGz, zero_mul, zero_sub, ← neg_mul, hGa,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  rw [kernelInt, nablaInt_add_nat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s_idx hs ↦ ?_
  have hs_le : s_idx ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hst := hstep_next s_idx hs_le
  have ht_eq : a + 1 + (s_idx : ℂ) = a + ((s_idx + 1 : ℕ) : ℂ) := by push_cast; ring
  have hiter : L.iterNablaDiff (γ + α - ((k + 1 : ℕ) : ℂ)) (k + 1) f (a + 1 + s_idx) =
      bwdDiff hk (a + 1 + s_idx) /
        bwdDiff (L.shift (γ + α - ((k + 1 : ℕ) : ℂ))) (a + 1 + s_idx) := by
    rw [NonuniformLattice.iterNablaDiff_succ_left,
      show γ + α - ((k + 1 : ℕ) : ℂ) + 1 = γ + α - (k : ℂ) by push_cast; ring,
      NonuniformLattice.nablaDiff_def]
  rw [hiter, show (γ + α - ((k + 1 : ℕ) : ℂ)) + (μ + 1) - 1 = γ + (m : ℂ) - 1 by
    dsimp [μ]; push_cast; ring, add_sub_cancel_right]
  dsimp [G]
  rw [ht_eq] at *
  field_simp [hst]

/-- Iterated differentiation of a generalized-power boundary term
`w ↦ [x_{γ+m-1}(w) - x_{γ+m-1}(a)]^{(μ+m)} / [Γ(μ+m+1)]_L` for non-integer `μ`. -/
private lemma iterNablaDiff_genPower_div_of_not_int (L : NonuniformLattice) (γ μ a : ℂ)
    (m n : ℕ)
    (hμ : ∀ j : ℤ, μ ≠ j)
    (hpole : latticeNonPole L (μ + 1))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L)) :
    L.iterNablaDiff γ m
      (fun w ↦ genPower L (γ + m - 1) w a (μ + m) / latticeGamma L (μ + m + 1))
      (a + (n + 1 : ℕ)) =
      genPower L (γ - 1) (a + (n + 1 : ℕ)) a μ / latticeGamma L (μ + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [NonuniformLattice.iterNablaDiff_succ_right]
      have hcongr :
          L.iterNablaDiff γ m
            (L.nablaDiff (γ + m) (fun w ↦
              genPower L (γ + (m + 1 : ℕ) - 1) w a (μ + (m + 1 : ℕ)) /
                latticeGamma L (μ + (m + 1 : ℕ) + 1))) (a + (n + 1 : ℕ)) =
          L.iterNablaDiff γ m
            (fun w ↦ genPower L (γ + m - 1) w a (μ + m) / latticeGamma L (μ + m + 1))
            (a + (n + 1 : ℕ)) := by
        refine iterNablaDiff_congr L γ m fun j hj ↦ ?_
        have hμ1 : ∀ r : ℤ, μ + (m + 1 : ℕ) ≠ r := fun r hr ↦
          hμ (r - ((m + 1 : ℕ) : ℤ)) (by push_cast at hr ⊢; linear_combination hr)
        have hμ0 : ∀ r : ℤ, μ + m ≠ r := fun r hr ↦
          hμ (r - m) (by push_cast; linear_combination hr)
        by_cases hjn : j ≤ n
        · set r := n - j
          have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a + ((r + 1 : ℕ) : ℂ) := by
            dsimp [r]; push_cast; rw [Nat.cast_sub hjn]; ring
          have hstep : bwdDiff (L.shift (γ + m)) (a + (r + 1 : ℕ)) ≠ 0 := by
            rw [bwdDiff_shift_ne_zero_iff_latticeNum,
              show 2 * (a + ((r + 1 : ℕ) : ℂ)) + (γ + (m : ℂ)) - 1 + latticeAsym L =
                (2 * a + γ + 1 + latticeAsym L) + ((2 * r + m : ℕ) : ℂ) by push_cast; ring]
            exact hu (2 * r + m)
          have hnotneg : ∀ p : ℕ, (μ + (m + 1 : ℕ)) - 1 ≠ -((p + 1 : ℕ) : ℂ) := fun p hp ↦
            hμ1 (-((p : ℤ))) (by push_cast at hp ⊢; linear_combination hp)
          have hnd := nablaDiff_genPower L (γ + m - 1) (a + (r + 1 : ℕ)) a
            (μ + (m + 1 : ℕ)) (by simpa [sub_add_cancel] using hstep)
            (Or.inr ⟨by
              rw [show (a + ((r + 1 : ℕ) : ℂ)) - a + (μ + ((m + 1 : ℕ) : ℂ) - 1) =
                (μ + 1) + ((r + m : ℕ) : ℂ) by push_cast; ring]
              exact hpole (r + m), by
              rw [show (a + ((r + 1 : ℕ) : ℂ)) + a + (γ + (m : ℂ) - 1 + 1) + latticeAsym L =
                (2 * a + γ + 1 + latticeAsym L) + ((r + m : ℕ) : ℂ) by push_cast; ring]
              exact hu (r + m)⟩)
            (Or.inl hnotneg) (Or.inl hnotneg)
          have hnd' : L.nablaDiff (γ + m)
              (fun w ↦ genPower L (γ + m) w a (μ + (m + 1 : ℕ))) (a + (r + 1 : ℕ)) =
              latticeNum L (μ + (m + 1 : ℕ)) *
                genPower L (γ + m - 1) (a + (r + 1 : ℕ)) a (μ + (m + 1 : ℕ) - 1) := by
            have hnd2 := congrArg Neg.neg hnd
            have h_lhs : γ + (m : ℂ) - 1 + 1 = γ + (m : ℂ) := by ring
            simpa only [neg_mul, neg_neg, h_lhs] using hnd2
          rw [NonuniformLattice.nablaDiff_def, div_eq_iff hstep] at hnd'
          have hnum : latticeNum L (μ + (m + 1 : ℕ)) ≠ 0 := by
            simpa [show (μ + 1) + (m : ℂ) = μ + ((m + 1 : ℕ) : ℂ) by push_cast; ring] using
              hpole m
          have hgam : latticeGamma L (μ + (m + 1 : ℕ) + 1) =
              latticeNum L (μ + (m + 1 : ℕ)) * latticeGamma L (μ + m + 1) := by
            rw [show μ + ((m + 1 : ℕ) : ℂ) = μ + (m : ℂ) + 1 by push_cast; ring]
            exact latticeGamma_add_one (by
              simpa [show μ + (m : ℂ) + 1 = (μ + 1) + (m : ℂ) by ring] using hpole m)
          have hg_den : latticeGamma L (μ + m + 1) ≠ 0 :=
            latticeGamma_ne_zero (by convert hpole.shift_nat m using 1; ring)
          rw [hz, NonuniformLattice.nablaDiff_def, bwdDiff_def,
            show γ + ((m + 1 : ℕ) : ℂ) - 1 = γ + (m : ℂ) by push_cast; ring,
            show (genPower L (γ + (m : ℂ)) (a + ((r + 1 : ℕ) : ℂ)) a (μ + ((m + 1 : ℕ) : ℂ)) /
                latticeGamma L (μ + ((m + 1 : ℕ) : ℂ) + 1) -
              genPower L (γ + (m : ℂ)) (a + ((r + 1 : ℕ) : ℂ) - 1) a (μ + ((m + 1 : ℕ) : ℂ)) /
                latticeGamma L (μ + ((m + 1 : ℕ) : ℂ) + 1)) =
              bwdDiff (fun w ↦ genPower L (γ + (m : ℂ)) w a (μ + ((m + 1 : ℕ) : ℂ)))
                (a + ((r + 1 : ℕ) : ℂ)) /
                latticeGamma L (μ + ((m + 1 : ℕ) : ℂ) + 1) by
              rw [bwdDiff_def]; ring,
            hnd', hgam, show μ + ((m + 1 : ℕ) : ℂ) - 1 = μ + (m : ℂ) by push_cast; ring]
          field_simp [hstep, hnum, hg_den]
        · have hz : a + ((n + 1 : ℕ) : ℂ) - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
            push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
          have hz1 : a - ((j - (n + 1) : ℕ) : ℂ) - 1 =
              a - ((j - (n + 1) + 1 : ℕ) : ℂ) := by push_cast; ring
          rw [hz, NonuniformLattice.nablaDiff_def, bwdDiff_def, hz1,
            genPower_self_sub_nat_of_not_int L _ a _ hμ1,
            genPower_self_sub_nat_of_not_int L _ a _ hμ1,
            genPower_self_sub_nat_of_not_int L _ a _ hμ0]
          simp
      rw [hcongr]
      exact ih

/-- Summation-by-parts decomposition of `nablaRLDiff` into boundary polynomial terms plus
`nablaCaputoDiff` (Section 5, L1353–1360). -/
theorem nablaRLDiff_eq_sum_add_caputo (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hnegα : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L (-α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α - (nablaCeilOrder α : ℂ) + 1 + latticeAsym L)) :
    let m := nablaCeilOrder α
    let z := a + (n + 1 : ℕ)
    nablaRLDiff L γ α f a z =
      (∑ k ∈ Finset.range m,
        L.iterNablaDiff (γ + α - k) k f a *
          genPower L (γ - 1) z a (-α + k) / latticeGamma L (-α + k + 1)) +
        nablaCaputoDiff L γ α f a z := by
  intro m z
  rcases eq_natCast_or_not_int_of_re_pos hα with hαm | hnotint
  · rw [hαm, nablaRLDiff_natCast, nablaCaputoDiff_natCast]
    have hsum0 :
        (∑ k ∈ Finset.range m,
          L.iterNablaDiff (γ + (m : ℂ) - k) k f a *
            genPower L (γ - 1) z a (-(m : ℂ) + k) / latticeGamma L (-(m : ℂ) + k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have harg : -(m : ℂ) + (k : ℂ) + 1 = -((m - 1 - k : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [harg, latticeGamma_neg_nat_eq_zero, div_zero]
    change L.iterNablaDiff γ m f z =
      (∑ k ∈ Finset.range m,
        L.iterNablaDiff (γ + (m : ℂ) - k) k f a *
          genPower L (γ - 1) z a (-(m : ℂ) + k) / latticeGamma L (-(m : ℂ) + k + 1)) +
        L.iterNablaDiff γ m f z
    rw [hsum0, zero_add]
  · have hpole_negα : latticeNonPole L (-α) := hnegα.resolve_left (fun h ↦ hnotint m h)
    have hstep_α : ∀ k ≤ m, ∀ s_idx : ℕ,
        bwdDiff (L.shift (γ + α - k)) (a + (s_idx + 1 : ℕ)) ≠ 0 := by
      intro k hk s_idx
      rw [bwdDiff_shift_ne_zero_iff_latticeNum,
        show 2 * (a + ((s_idx + 1 : ℕ) : ℂ)) + (γ + α - (k : ℂ)) - 1 + latticeAsym L =
          (2 * a + γ + α - (m : ℂ) + 1 + latticeAsym L) + ((2 * s_idx + (m - k) : ℕ) : ℂ) by
          push_cast; rw [Nat.cast_sub hk]; ring]
      exact huα (2 * s_idx + (m - k))
    have hind : ∀ p ≤ m, ∀ j ≤ m,
        kernelInt L (γ + α) ((m : ℂ) - α) f a (z - j) =
          (∑ k ∈ Finset.range p,
            L.iterNablaDiff (γ + α - k) k f a *
              (genPower L (γ + m - 1) (z - j) a ((m : ℂ) - α + k) /
                latticeGamma L ((m : ℂ) - α + k + 1))) +
            kernelInt L (γ + α - p) ((m : ℂ) - α + p)
              (L.iterNablaDiff (γ + α - p) p f) a (z - j) := by
      intro p hp
      induction p with
      | zero =>
          intro j _
          simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, add_zero,
            zero_add]
          rfl
      | succ p ih =>
          intro j hj
          rw [ih (by omega) j hj, Finset.sum_range_succ, add_assoc]
          congr 1
          by_cases hjn : j ≤ n
          · have hz_eq : z - (j : ℂ) = a + ((n - j + 1 : ℕ) : ℂ) := by
              dsimp [z]; push_cast; rw [Nat.cast_sub hjn]; ring
            rw [hz_eq]
            have hsp := kernelInt_sum_by_parts_step L γ α m p f a (n - j) hnotint hpole_negα hu
              (fun s_idx _ ↦ hstep_α (p + 1) hp s_idx)
            simpa [mul_div_assoc, Nat.cast_add, Nat.cast_one, add_assoc] using hsp
          · have hz_eq : z - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
              dsimp [z]; push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
            have hnot := not_eq_add_nat_add_one a (j - (n + 1))
            have hμp : ∀ r : ℤ, (m : ℂ) - α + p ≠ r := fun r hr ↦
              hnotint (m + p - r) (by push_cast; linear_combination -hr)
            rw [hz_eq, kernelInt, nablaInt_eq_zero_of_not_grid _ _ _ hnot,
              kernelInt, nablaInt_eq_zero_of_not_grid _ _ _ hnot,
              genPower_self_sub_nat_of_not_int L _ a _ hμp]
            simp
    have hsub0 : (m : ℂ) - α ≠ 0 := fun h0 ↦ hnotint m (sub_eq_zero.mp h0).symm
    have hf_kern : nablaFracSum L (γ + α) ((m : ℂ) - α) f a =
        kernelInt L (γ + α) ((m : ℂ) - α) f a := by
      funext w
      rw [nablaFracSum_of_ne_zero L (γ + α) hsub0, kernelInt]
    rw [nablaRLDiff_def, show nablaCeilOrder α = m by rfl, hf_kern]
    let rhsFn : ℂ → ℂ := fun w ↦
      (∑ k ∈ Finset.range m,
        L.iterNablaDiff (γ + α - k) k f a *
          (genPower L (γ + m - 1) w a ((m : ℂ) - α + k) /
            latticeGamma L ((m : ℂ) - α + k + 1))) +
        kernelInt L (γ + α - m) ((m : ℂ) - α + m)
          (L.iterNablaDiff (γ + α - m) m f) a w
    have hind_fn : ∀ j ≤ m,
        kernelInt L (γ + α) ((m : ℂ) - α) f a (z - j) = rhsFn (z - j) :=
      fun j hj ↦ hind m le_rfl j hj
    have hcongr := iterNablaDiff_congr L γ m (z := z) hind_fn
    rw [hcongr]
    dsimp only [rhsFn]
    rw [iterNablaDiff_add, iterNablaDiff_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [iterNablaDiff_const_mul]
      have hμk : ∀ r : ℤ, -α + k ≠ r := fun r hr ↦
        hnotint (k - r) (by push_cast; linear_combination -hr)
      have hpole_k : latticeNonPole L ((-α + k) + 1) := by
        convert hpole_negα.shift_nat (k + 1) using 1; push_cast; ring
      have heq_fn : (fun w ↦ genPower L (γ + m - 1) w a ((m : ℂ) - α + k) /
            latticeGamma L ((m : ℂ) - α + k + 1)) =
          (fun w ↦ genPower L (γ + m - 1) w a ((-α + k) + m) /
            latticeGamma L ((-α + k) + m + 1)) := by
        funext w
        rw [show (m : ℂ) - α + (k : ℂ) = (-α + (k : ℂ)) + (m : ℂ) by ring]
      rw [heq_fn, iterNablaDiff_genPower_div_of_not_int L γ (-α + k) a m n hμk hpole_k hu,
        mul_div_assoc]
    · have hsh : γ = (γ + α - m) + ((m : ℂ) - α) := by ring
      have hμm : ∀ r : ℤ, (m : ℂ) - α ≠ r := fun r hr ↦
        hnotint (m - r) (by push_cast; linear_combination -hr)
      have hpole_m : latticeNonPole L ((m : ℂ) - α) := by
        convert hpole_negα.shift_nat m using 1; ring
      have hcap := iterNablaDiff_kernelInt_of_not_int L (γ + α - m) ((m : ℂ) - α) m
        (L.iterNablaDiff (γ + α - m) m f) a n hμm hpole_m (by simpa [← hsh] using hu)
      have hsh1 : (γ + α - (m : ℂ)) + ((m : ℂ) - α) = γ := by ring
      have hsh2 : ((m : ℂ) - α) + (m : ℂ) = (m : ℂ) - α + (m : ℂ) := rfl
      rw [hsh1, hsh2] at hcap
      rw [hcap, kernelInt, ← nablaFracSum_of_ne_zero L (γ + α - m) hsub0, ← nablaCaputoDiff_def]

/-- Solution 2 for the generalized Abel equation `∇_γ^{-α} g = f` on `{a + 1, ..., a + (n + 1)}`
(Theorem `\ref{abelsol2}`, eq. `\ref{c1}`, L1365–1379). -/
theorem abel_solution2 (L : NonuniformLattice) (γ α : ℂ) (f g : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hnegα : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L (-α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα_low : latticeNonPole L (2 * a + γ + α - (nablaCeilOrder α : ℂ) + 1 + latticeAsym L))
    (hab : ∀ k ≤ n, nablaFracSum L γ α g a (a + (k + 1 : ℕ)) = f (a + (k + 1 : ℕ)))
    (hbdy : α ≠ (nablaCeilOrder α : ℂ) ∨ nablaCeilOrder α ≤ n ∨
      ∀ j < nablaCeilOrder α - n, f (a - j) = 0) :
    let m := nablaCeilOrder α
    let z := a + (n + 1 : ℕ)
    g z =
      (∑ k ∈ Finset.range m,
        L.iterNablaDiff (γ + α - k) k f a *
          genPower L (γ - 1) z a (-α + k) / latticeGamma L (-α + k + 1)) +
        nablaCaputoDiff L γ α f a z := by
  intro m z
  have hα_pole : α = (m : ℂ) ∨ latticeNonPole L ((m : ℂ) - α) := by
    rcases hnegα with hm | hp
    · exact Or.inl hm
    · refine Or.inr ?_
      convert hp.shift_nat m using 1; ring
  have huα : latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L) := by
    convert huα_low.shift_nat m using 1; ring
  have hsol1 := abel_solution1 L γ α f g a n hα hα_pole hu huα hab hbdy
  rw [← hsol1]
  exact nablaRLDiff_eq_sum_add_caputo L γ α f a n hα hnegα hu huα_low

end Caputo

end Papers.arxiv_1910_05130
