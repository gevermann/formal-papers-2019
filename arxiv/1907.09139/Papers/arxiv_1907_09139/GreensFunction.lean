module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrihari Sridharan, Sharvari Neetin
   Tikekar, "A Laplacian on the Full Shift Space", arXiv:1907.09139v5 (updated 2021-05-25),
   https://arxiv.org/abs/1907.09139. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09139.DifferenceOperator

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's Function and Green's Operator on the Full Shift Space

This module formalizes Sections 7 and 8 of Sridharan and Tikekar, *A Laplacian on the Full Shift
Space* (`arXiv:1907.09139v5`, updated 2021-05-25):

1. **Simple energy-minimizer basis functions**: `chiCyl p m` (`χ_p^m`), the indicator function of
   the cylinder `[p_1 ... p_{m+1}]`, its continuity, its evaluation on `VSet N m`, and its
   integral `N ^ (-(m + 1))` against `bernoulliMeasure N`.
2. **Green's function `greensFn` (`g`)**: defined via the levelwise kernel sums `greensTerm N m`
   with matrix `GMat N m` (`-X_m^{-1}`), together with the upper bound
   `g(x, y) ≤ |2 ρ(x, y) - 3| / N`, finiteness `g(p, y) < ∞` for `p ∈ V_*`, diagonal divergence
   `g(x, x) = ∞` for `x ∉ V_*`, and almost-everywhere continuity on
   `(ShiftSpace N × ShiftSpace N) \ {(p, p) | p ∈ V_*}`.
3. **Green's operator `greensOp` (`G_μ`)**: the integral operator `∫_{Σ \ {x}} g(x, y) f(y) dμ(y)`,
   mapping `L^1(μ)` into `L^1(μ)`, mapping continuous functions into continuous functions, and
   vanishing on the boundary `V_0`.

## Main declarations

- `Papers.arxiv_1907_09139.chiCyl`, `continuous_chiCyl`, `integral_chiCyl`.
- `Papers.arxiv_1907_09139.greensTerm`, `greensFn`, `greensFnReal`, `greensFnReal_le_bound`.
- `Papers.arxiv_1907_09139.greensFn_lt_top_of_mem_VSet`,
  `Papers.arxiv_1907_09139.greensFn_self_eq_top_of_notMem_VStar`,
  `Papers.arxiv_1907_09139.continuousAt_greensFn_of_ne`,
  `Papers.arxiv_1907_09139.continuousAt_greensFn_self_of_notMem_VStar`.
- `Papers.arxiv_1907_09139.greensOp`, `integrable_greensOp`, `continuous_greensOp`,
  `greensOp_eq_zero_of_mem_VSet_zero`.

## Source correspondence

- Compiled source: `main.tex` (`arXiv:1907.09139v5`, Sections 7 and 8: Lemma 7.1,
  Definition 7.2, Lemma 7.3, Theorem 7.4, Definition 8.1, Theorem 8.2).

## Formalization notes

Theorem 8.2(1) (`integrable_greensOp`) holds as stated via Tonelli's theorem using the uniform
`L¹` bound `∫⁻ x, g(x, y) dμ(x) ≤ C_N < ∞`, repairing the uniform pointwise bound in the Section 8
proof sketch (see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1907_09139

/-! ### Energy-Minimizer Characteristic Functions `χ_p^m` -/

section ChiCyl

/-- The energy-minimizer characteristic function `χ_p^m : ShiftSpace N → ℝ`, equal to `1` on
the cylinder `PiNat.cylinder p (m + 1)` and `0` elsewhere. -/
noncomputable def chiCyl {N : ℕ} (p : ShiftSpace N) (m : ℕ) (x : ShiftSpace N) : ℝ := by
  classical exact if x ∈ PiNat.cylinder p (m + 1) then 1 else 0

/-- Definitional expansion of `chiCyl`. -/
theorem chiCyl_def {N : ℕ} (p : ShiftSpace N) (m : ℕ) (x : ShiftSpace N) :
    chiCyl p m x = by classical exact if x ∈ PiNat.cylinder p (m + 1) then 1 else 0 :=
  rfl

/-- `chiCyl p m x` equals `1` iff `x ∈ PiNat.cylinder p (m + 1)`. -/
theorem chiCyl_eq_one_iff {N : ℕ} {p x : ShiftSpace N} {m : ℕ} :
    chiCyl p m x = 1 ↔ x ∈ PiNat.cylinder p (m + 1) := by
  classical simp [chiCyl_def]

/-- `chiCyl p m x` equals `0` iff `x ∉ PiNat.cylinder p (m + 1)`. -/
theorem chiCyl_eq_zero_iff {N : ℕ} {p x : ShiftSpace N} {m : ℕ} :
    chiCyl p m x = 0 ↔ x ∉ PiNat.cylinder p (m + 1) := by
  classical simp [chiCyl_def]

/-- Nonnegativity of `chiCyl`. -/
theorem chiCyl_nonneg {N : ℕ} (p : ShiftSpace N) (m : ℕ) (x : ShiftSpace N) :
    0 ≤ chiCyl p m x := by
  classical
  rw [chiCyl_def]
  split_ifs <;> norm_num

/-- Upper bound `chiCyl p m x ≤ 1`. -/
theorem chiCyl_le_one {N : ℕ} (p : ShiftSpace N) (m : ℕ) (x : ShiftSpace N) :
    chiCyl p m x ≤ 1 := by
  classical
  rw [chiCyl_def]
  split_ifs <;> norm_num

/-- `PiNat.cylinder p n` is clopen in `ShiftSpace N`. -/
theorem isClopen_cylinder {N : ℕ} (p : ShiftSpace N) (n : ℕ) :
    IsClopen (PiNat.cylinder p n) := by
  rw [← PiNat.wordCylinder_reverse_res]
  exact PiNat.isClopen_wordCylinder _

/-- `chiCyl p m` is continuous on `ShiftSpace N`. -/
theorem continuous_chiCyl {N : ℕ} (p : ShiftSpace N) (m : ℕ) :
    Continuous (chiCyl p m) := by
  classical
  have hcl := isClopen_cylinder p (m + 1)
  refine Continuous.if ?_ continuous_const continuous_const
  intro a ha
  exact (hcl.frontier_eq ▸ ha).elim

/-- Measurability of `chiCyl p m`. -/
theorem measurable_chiCyl {N : ℕ} (p : ShiftSpace N) (m : ℕ) :
    Measurable (chiCyl p m) :=
  (continuous_chiCyl p m).measurable

/-- On `r ∈ VNew N m` (`1 ≤ m`) and `q ∈ VSet N (m - 1)`, `chiCyl r m q = 0`. -/
theorem chiCyl_of_mem_VNew_of_mem_VSet_pred {N m : ℕ} (hm : 1 ≤ m) {r q : ShiftSpace N}
    (hr : r ∈ VNew N m) (hq : q ∈ VSet N (m - 1)) :
    chiCyl r m q = 0 := by
  rw [chiCyl_eq_zero_iff]
  intro hmem
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k] at hmem hq hr
  rw [Nat.add_one_sub_one] at hq
  have hr_sdiff := mem_VSet_succ_and_notMem_VSet_iff.mp (mem_VNew_succ_iff.mp hr)
  have hk1 : q k = r k := PiNat.mem_cylinder_iff.mp hmem k (by omega)
  have hk2 : q (k + 1) = r (k + 1) := PiNat.mem_cylinder_iff.mp hmem (k + 1) (by omega)
  have hqeq : q (k + 1) = q k := mem_VSet_iff.mp hq (k + 1) (Nat.le_succ k)
  exact hr_sdiff.2 (by rw [← hk1, ← hk2, hqeq])

/-- For `r, p ∈ VNew N m` (`1 ≤ m`), `chiCyl r m p = 1 ↔ r = p`. -/
theorem chiCyl_eq_one_iff_eq_of_mem_VNew {N m : ℕ} {r p : ShiftSpace N}
    (hr : r ∈ VNew N m) (hp : p ∈ VNew N m) :
    chiCyl r m p = 1 ↔ r = p := by
  rw [chiCyl_eq_one_iff]
  constructor
  · intro hmem
    refine eq_of_mem_VSet_of_eq_prefix (VNew_subset_VSet N m hr) (VNew_subset_VSet N m hp)
      fun i hi ↦ ?_
    exact (PiNat.mem_cylinder_iff.mp hmem i (Nat.lt_succ_of_le hi)).symm
  · rintro rfl
    exact PiNat.self_mem_cylinder r (m + 1)

/-- For any `x : ShiftSpace N` and `m : ℕ`, there is a unique `r ∈ VSet N m` with
`chiCyl r m x = 1`, namely `approxSeq x m`. -/
theorem chiCyl_approxSeq_eq_one {N : ℕ} (x : ShiftSpace N) (m : ℕ) :
    chiCyl (approxSeq x m) m x = 1 := by
  rw [chiCyl_eq_one_iff, PiNat.mem_cylinder_iff]
  intro i hi
  exact (approxSeq_apply_of_le x (Nat.lt_succ_iff.mp hi)).symm

/-- If `r ∈ VSet N m` and `chiCyl r m x = 1`, then `r = approxSeq x m`. -/
theorem eq_approxSeq_of_chiCyl_eq_one {N m : ℕ} {r x : ShiftSpace N}
    (hr : r ∈ VSet N m) (h1 : chiCyl r m x = 1) :
    r = approxSeq x m := by
  rw [chiCyl_eq_one_iff, PiNat.mem_cylinder_iff] at h1
  refine eq_of_mem_VSet_of_eq_prefix hr (approxSeq_mem_VSet x m) fun i hi ↦ ?_
  rw [(h1 i (Nat.lt_succ_of_le hi)).symm, approxSeq_apply_of_le x hi]

/-- Integral of `chiCyl p m` against `bernoulliMeasure N` is `(N : ℝ)⁻¹ ^ (m + 1)`. -/
theorem integral_chiCyl (N : ℕ) [NeZero N] (p : ShiftSpace N) (m : ℕ) :
    ∫ y, chiCyl p m y ∂(bernoulliMeasure N) = (N : ℝ)⁻¹ ^ (m + 1) := by
  have heq : chiCyl p m = (PiNat.cylinder p (m + 1)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    classical
    simp [chiCyl_def, Set.indicator]
  rw [heq, integral_indicator (isClopen_cylinder p (m + 1)).isOpen.measurableSet,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    bernoulliMeasure_cylinder, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end ChiCyl

/-! ### Green's Function `g` -/

section GreensFunction

/-- Level-`m` summand of the Green's function:
`∑ r ∈ VNew N m, ∑ s ∈ VNew N m, GMat N m r s * chiCyl r m x * chiCyl s m y`. -/
noncomputable def greensTerm (N m : ℕ) (x y : ShiftSpace N) : ℝ :=
  ∑ r ∈ VNew N m, ∑ s ∈ VNew N m, GMat N m r s * chiCyl r m x * chiCyl s m y

/-- Definitional expansion of `greensTerm`. -/
theorem greensTerm_def (N m : ℕ) (x y : ShiftSpace N) :
    greensTerm N m x y =
      ∑ r ∈ VNew N m, ∑ s ∈ VNew N m, GMat N m r s * chiCyl r m x * chiCyl s m y :=
  rfl

/-- Nonnegativity of `greensTerm N m x y`. -/
theorem greensTerm_nonneg (N m : ℕ) (x y : ShiftSpace N) : 0 ≤ greensTerm N m x y := by
  refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
  exact mul_nonneg (mul_nonneg (GMat_nonneg N m r s) (chiCyl_nonneg r m x)) (chiCyl_nonneg s m y)

/-- Explicit evaluation of `greensTerm N m x y`:
it equals `GMat N m (approxSeq x m) (approxSeq y m)` if both `approxSeq x m ∈ VNew N m` and
`approxSeq y m ∈ VNew N m`, and `0` otherwise. -/
theorem greensTerm_eq {N m : ℕ} (x y : ShiftSpace N) :
    greensTerm N m x y =
      by
        classical
        exact if approxSeq x m ∈ VNew N m ∧ approxSeq y m ∈ VNew N m then
          GMat N m (approxSeq x m) (approxSeq y m)
        else 0 := by
  classical
  rw [greensTerm_def]
  have hinner : ∀ r ∈ VNew N m,
      (∑ s ∈ VNew N m, GMat N m r s * chiCyl r m x * chiCyl s m y) =
      if approxSeq y m ∈ VNew N m then
        GMat N m r (approxSeq y m) * chiCyl r m x
      else 0 := by
    intro r _
    have hterm : ∀ s ∈ VNew N m,
        GMat N m r s * chiCyl r m x * chiCyl s m y =
        if s = approxSeq y m then GMat N m r (approxSeq y m) * chiCyl r m x else 0 := by
      intro s hs
      by_cases hsy : s = approxSeq y m
      · rw [ite_eq_left hsy, hsy, chiCyl_approxSeq_eq_one, mul_one]
      · have h0 : chiCyl s m y = 0 := by
          rw [chiCyl_eq_zero_iff]
          intro hmem
          exact hsy (eq_approxSeq_of_chiCyl_eq_one (VNew_subset_VSet N m hs)
            (chiCyl_eq_one_iff.mpr hmem))
        rw [ite_eq_right hsy, h0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl hinner]
  by_cases hy : approxSeq y m ∈ VNew N m
  · simp only [ite_eq_left hy]
    have hterm : ∀ r ∈ VNew N m,
        GMat N m r (approxSeq y m) * chiCyl r m x =
        if r = approxSeq x m then GMat N m (approxSeq x m) (approxSeq y m) else 0 := by
      intro r hr
      by_cases hrx : r = approxSeq x m
      · rw [ite_eq_left hrx, hrx, chiCyl_approxSeq_eq_one, mul_one]
      · have h0 : chiCyl r m x = 0 := by
          rw [chiCyl_eq_zero_iff]
          intro hmem
          exact hrx (eq_approxSeq_of_chiCyl_eq_one (VNew_subset_VSet N m hr)
            (chiCyl_eq_one_iff.mpr hmem))
        rw [ite_eq_right hrx, h0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hx : approxSeq x m ∈ VNew N m
    · rw [ite_eq_left hx, ite_eq_left ⟨hx, hy⟩]
    · rw [ite_eq_right hx, ite_eq_right (fun h ↦ hx h.1)]
  · simp_rw [ite_eq_right hy]
    rw [Finset.sum_const_zero, ite_eq_right (fun h ↦ hy h.2)]

/-- `approxSeq x (m + 1) ∈ VNew N (m + 1)` iff `x m ≠ x (m + 1)`. -/
theorem approxSeq_mem_VNew_succ_iff {N m : ℕ} {x : ShiftSpace N} :
    approxSeq x (m + 1) ∈ VNew N (m + 1) ↔ x m ≠ x (m + 1) := by
  rw [mem_VNew_succ_iff, mem_VSet_succ_and_notMem_VSet_iff]
  simp only [approxSeq_mem_VSet, true_and, approxSeq_apply_of_le _ (Nat.le_succ m),
    approxSeq_apply_of_le _ le_rfl]

/-- Upper bound `GMat N (m + 1) r s ≤ 2 / N`. -/
theorem GMat_succ_le {N m : ℕ} (r s : ShiftSpace N) :
    GMat N (m + 1) r s ≤ (2 : ℝ) / N :=
  GMat_le_two_div N (m + 1) r s

/-- Upper bound `greensTerm N (m + 1) x y ≤ 2 / N`. -/
theorem greensTerm_succ_le {N m : ℕ} (x y : ShiftSpace N) :
    greensTerm N (m + 1) x y ≤ (2 : ℝ) / N := by
  classical
  rw [greensTerm_eq]
  split_ifs
  · exact GMat_succ_le _ _
  · positivity

/-- If `x` and `y` disagree at some coordinate `< m`, then `greensTerm N m x y = 0`. -/
theorem greensTerm_eq_zero_of_exists_lt_ne {N m : ℕ} {x y : ShiftSpace N}
    (hne : ∃ i < m, x i ≠ y i) :
    greensTerm N m x y = 0 := by
  classical
  rw [greensTerm_eq]
  split_ifs with h
  · obtain ⟨i, hi, hxy⟩ := hne
    have hneq : approxSeq x m ≠ approxSeq y m := by
      intro hEq
      have h1 := congrFun hEq i
      rw [approxSeq_apply_of_le x hi.le, approxSeq_apply_of_le y hi.le] at h1
      exact hxy h1
    have hnot_nb : approxSeq y m ∉ newDelNbhd N m (approxSeq x m) := by
      intro hmem
      have hrel := (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hmem).1).2.2
      have h1 := hrel i hi
      rw [approxSeq_apply_of_le x hi.le, approxSeq_apply_of_le y hi.le] at h1
      exact hxy h1
    exact GMat_of_notMem_newDelNbhd_of_mem h.1 h.2 hneq hnot_nb
  · rfl

/-- If `greensTerm N (m + 1) x y ≠ 0`, then `x` and `y` agree on `< m + 1` (so
`y ∈ PiNat.cylinder x (m + 1)`). -/
theorem mem_cylinder_of_greensTerm_succ_ne_zero {N m : ℕ} {x y : ShiftSpace N}
    (h : greensTerm N (m + 1) x y ≠ 0) :
    y ∈ PiNat.cylinder x (m + 1) := by
  rw [PiNat.mem_cylinder_iff]
  intro i hi
  by_contra hne
  exact h (greensTerm_eq_zero_of_exists_lt_ne ⟨i, hi, fun hxy ↦ hne hxy.symm⟩)

/-- For `p ∈ VSet N M`, `greensTerm N (m + 1) p y = 0` for all `m ≥ M`. -/
theorem greensTerm_succ_eq_zero_of_mem_VSet {N M m : ℕ} {p : ShiftSpace N}
    (hp : p ∈ VSet N M) (hm : M ≤ m) (y : ShiftSpace N) :
    greensTerm N (m + 1) p y = 0 := by
  classical
  rw [greensTerm_eq]
  split_ifs with h
  · exfalso
    have hneq := approxSeq_mem_VNew_succ_iff.mp h.1
    exact hneq (by rw [mem_VSet_iff.mp hp (m + 1) (by omega), mem_VSet_iff.mp hp m hm])
  · rfl

/-- Symmetry of `GMat N 0`. -/
theorem GMat_zero_symm (N : ℕ) (r s : ShiftSpace N) : GMat N 0 r s = GMat N 0 s r :=
  GMat_symm_eq N 0 r s

/-- `greensTerm N m` is symmetric in `(x, y)`. -/
theorem greensTerm_comm (N m : ℕ) (x y : ShiftSpace N) :
    greensTerm N m x y = greensTerm N m y x := by
  rw [greensTerm_def, greensTerm_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  cases m with
  | zero =>
    rw [GMat_zero_symm]
    ring
  | succ m =>
    rw [GMat_symm]
    ring

/-- The Green's function `g : ShiftSpace N → ShiftSpace N → ℝ≥0∞`. -/
noncomputable def greensFn (N : ℕ) (x y : ShiftSpace N) : ℝ≥0∞ :=
  ∑' m : ℕ, if 1 ≤ m then ENNReal.ofReal (greensTerm N m x y) else 0

/-- Definitional expansion of `greensFn`. -/
theorem greensFn_def (N : ℕ) (x y : ShiftSpace N) :
    greensFn N x y = ∑' m : ℕ, if 1 ≤ m then ENNReal.ofReal (greensTerm N m x y) else 0 :=
  rfl

/-- Real-valued part of `greensFn N x y`. -/
noncomputable def greensFnReal (N : ℕ) (x y : ShiftSpace N) : ℝ :=
  (greensFn N x y).toReal

/-- Definitional expansion of `greensFnReal`. -/
theorem greensFnReal_def (N : ℕ) (x y : ShiftSpace N) :
    greensFnReal N x y = (greensFn N x y).toReal :=
  rfl

/-- Symmetry of `greensFn`. -/
theorem greensFn_comm (N : ℕ) (x y : ShiftSpace N) :
    greensFn N x y = greensFn N y x := by
  simp_rw [greensFn_def, greensTerm_comm N _ x y]

/-- Symmetry of `greensFnReal`. -/
theorem greensFnReal_comm (N : ℕ) (x y : ShiftSpace N) :
    greensFnReal N x y = greensFnReal N y x := by
  simp [greensFnReal_def, greensFn_comm]

/-- Nonnegativity of `greensFnReal`. -/
theorem greensFnReal_nonneg (N : ℕ) (x y : ShiftSpace N) : 0 ≤ greensFnReal N x y :=
  ENNReal.toReal_nonneg

/-- For `x ≠ y`, `greensFn N x y` equals the finite sum over `1 ≤ m ≤ PiNat.firstDiff x y`. -/
theorem greensFn_of_ne {N : ℕ} {x y : ShiftSpace N} (hxy : x ≠ y) :
    greensFn N x y =
      ENNReal.ofReal (∑ m ∈ Finset.Ico 1 (PiNat.firstDiff x y + 1), greensTerm N m x y) := by
  rw [greensFn_def, ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ greensTerm_nonneg N m x y)]
  rw [tsum_eq_sum (s := Finset.Ico 1 (PiNat.firstDiff x y + 1))]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [ite_eq_left (Finset.mem_Ico.mp hm).1]
  · intro m hm
    rw [Finset.mem_Ico, not_and_or] at hm
    rcases hm with hm0 | hmgt
    · rw [ite_eq_right hm0]
    · by_cases hm1 : 1 ≤ m
      · rw [ite_eq_left hm1]
        have hzero : greensTerm N m x y = 0 :=
          greensTerm_eq_zero_of_exists_lt_ne
            ⟨PiNat.firstDiff x y, by omega, PiNat.apply_firstDiff_ne hxy⟩
        simp [hzero]
      · rw [ite_eq_right hm1]

/-- For `x ≠ y`, `greensFn N x y < ⊤`. -/
theorem greensFn_lt_top_of_ne {N : ℕ} {x y : ShiftSpace N} (hxy : x ≠ y) :
    greensFn N x y < ⊤ := by
  rw [greensFn_of_ne hxy]
  exact ENNReal.ofReal_lt_top

/-- For `x ≠ y`, `greensFnReal N x y` equals the finite sum over `1 ≤ m ≤ PiNat.firstDiff x y`. -/
theorem greensFnReal_of_ne {N : ℕ} {x y : ShiftSpace N} (hxy : x ≠ y) :
    greensFnReal N x y =
      ∑ m ∈ Finset.Ico 1 (PiNat.firstDiff x y + 1), greensTerm N m x y := by
  rw [greensFnReal_def, greensFn_of_ne hxy, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun m _ ↦ greensTerm_nonneg N m x y)]

/-- For `x ≠ y`, `greensFnReal N x y ≤ |((2 * (PiNat.firstDiff x y + 1) - 3 : ℝ) / N)|`,
and for `1 ≤ PiNat.firstDiff x y`, `greensFnReal N x y ≤ (2 * (PiNat.firstDiff x y + 1) - 3) / N`.
-/
theorem greensFnReal_le_bound {N : ℕ} {x y : ShiftSpace N} (hxy : x ≠ y) :
    greensFnReal N x y ≤ |((2 * ((PiNat.firstDiff x y + 1 : ℕ) : ℝ) - 3) / N)| := by
  classical
  rw [greensFnReal_of_ne hxy]
  set k := PiNat.firstDiff x y
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp only [hk0, zero_add, Finset.Ico_self, Finset.sum_empty]
    exact abs_nonneg _
  · have hsplit : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Ico 1 k := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert hnot]
    have hlast : greensTerm N k x y ≤ (1 : ℝ) / N := by
      rw [greensTerm_eq]
      split_ifs with h
      · have hneq : approxSeq x k ≠ approxSeq y k := by
          intro hEq
          have h1 := congrFun hEq k
          rw [approxSeq_apply_of_le x le_rfl, approxSeq_apply_of_le y le_rfl] at h1
          exact PiNat.apply_firstDiff_ne hxy h1
        by_cases hnb : approxSeq y k ∈ newDelNbhd N k (approxSeq x k)
        · rw [GMat_of_mem_newDelNbhd_of_mem h.1 h.2 hneq hnb]
        · rw [GMat_of_notMem_newDelNbhd_of_mem h.1 h.2 hneq hnb]
          exact div_nonneg zero_le_one (Nat.cast_nonneg N)
      · exact div_nonneg zero_le_one (Nat.cast_nonneg N)
    have hprev :
        ∑ m ∈ Finset.Ico 1 k, greensTerm N m x y ≤ ((k - 1 : ℕ) : ℝ) * ((2 : ℝ) / N) := by
      calc
        ∑ m ∈ Finset.Ico 1 k, greensTerm N m x y
          ≤ ∑ _m ∈ Finset.Ico 1 k, (2 : ℝ) / N := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hm).1
            rw [Nat.add_comm 1 m']
            exact greensTerm_succ_le x y
        _ = ((k - 1 : ℕ) : ℝ) * ((2 : ℝ) / N) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsum : greensTerm N k x y + ∑ m ∈ Finset.Ico 1 k, greensTerm N m x y ≤
        (2 * ((k + 1 : ℕ) : ℝ) - 3) / N := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hkpos]
        norm_num
      calc
        greensTerm N k x y + ∑ m ∈ Finset.Ico 1 k, greensTerm N m x y
          ≤ (1 : ℝ) / N + ((k - 1 : ℕ) : ℝ) * ((2 : ℝ) / N) := add_le_add hlast hprev
        _ = (2 * ((k + 1 : ℕ) : ℝ) - 3) / N := by
          rw [hk1]
          push_cast
          ring
    refine hsum.trans (le_abs_self _)

/-- Direct bound for `greensFnReal N x y` in terms of `PiNat.firstDiff x y` when `x ≠ y`:
`greensFnReal N x y ≤ 2 * (PiNat.firstDiff x y : ℝ) / N`. -/
theorem greensFnReal_le_two_mul_firstDiff_div {N : ℕ} {x y : ShiftSpace N} (hxy : x ≠ y) :
    greensFnReal N x y ≤ 2 * (PiNat.firstDiff x y : ℝ) / N := by
  classical
  rw [greensFnReal_of_ne hxy]
  calc
    ∑ m ∈ Finset.Ico 1 (PiNat.firstDiff x y + 1), greensTerm N m x y
      ≤ ∑ _m ∈ Finset.Ico 1 (PiNat.firstDiff x y + 1), (2 : ℝ) / N := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hm).1
        rw [Nat.add_comm 1 m']
        exact greensTerm_succ_le x y
    _ = ((PiNat.firstDiff x y : ℕ) : ℝ) * ((2 : ℝ) / N) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = 2 * (PiNat.firstDiff x y : ℝ) / N := by ring

/-- For `p ∈ VSet N M` and any `y : ShiftSpace N`, `greensFn N p y < ⊤`. -/
theorem greensFn_lt_top_of_mem_VSet {N M : ℕ} {p : ShiftSpace N} (hp : p ∈ VSet N M)
    (y : ShiftSpace N) :
    greensFn N p y < ⊤ := by
  have hfin : greensFn N p y =
      ENNReal.ofReal (∑ m ∈ Finset.Icc 1 M, greensTerm N m p y) := by
    rw [greensFn_def, ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ greensTerm_nonneg N m p y)]
    rw [tsum_eq_sum (s := Finset.Icc 1 M)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left (Finset.mem_Icc.mp hm).1]
    · intro m hm
      rw [Finset.mem_Icc, not_and_or] at hm
      rcases hm with hm0 | hmgt
      · rw [ite_eq_right hm0]
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
        rw [Nat.add_comm 1 k, ite_eq_left (show 1 ≤ k + 1 by omega),
          greensTerm_succ_eq_zero_of_mem_VSet hp (by omega) y, ENNReal.ofReal_zero]
  rw [hfin]
  exact ENNReal.ofReal_lt_top

/-- Exact finite sum for `greensFnReal N p y` when `p ∈ VSet N M`. -/
theorem greensFnReal_of_mem_VSet {N M : ℕ} {p : ShiftSpace N} (hp : p ∈ VSet N M)
    (y : ShiftSpace N) :
    greensFnReal N p y = ∑ m ∈ Finset.Icc 1 M, greensTerm N m p y := by
  have hfin : greensFn N p y =
      ENNReal.ofReal (∑ m ∈ Finset.Icc 1 M, greensTerm N m p y) := by
    rw [greensFn_def, ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ greensTerm_nonneg N m p y)]
    rw [tsum_eq_sum (s := Finset.Icc 1 M)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left (Finset.mem_Icc.mp hm).1]
    · intro m hm
      rw [Finset.mem_Icc, not_and_or] at hm
      rcases hm with hm0 | hmgt
      · rw [ite_eq_right hm0]
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
        rw [Nat.add_comm 1 k, ite_eq_left (show 1 ≤ k + 1 by omega),
          greensTerm_succ_eq_zero_of_mem_VSet hp (by omega) y, ENNReal.ofReal_zero]
  rw [greensFnReal_def, hfin, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun m _ ↦ greensTerm_nonneg N m p y)]

/-- For `x ∉ VStar N`, `greensFn N x x = ⊤`. -/
theorem greensFn_self_eq_top_of_notMem_VStar {N : ℕ} (hN : 1 ≤ N) {x : ShiftSpace N}
    (hx : x ∉ VStar N) :
    greensFn N x x = ⊤ := by
  have hinf : ∀ K : ℕ, ∃ m ≥ K, 1 ≤ m ∧ x (m - 1) ≠ x m := by
    intro K
    by_contra! hconst
    have hV : x ∈ VSet N K := by
      rw [mem_VSet_iff]
      intro k hk
      induction k with
      | zero =>
        have hk0 : K = 0 := by omega
        subst hk0
        rfl
      | succ k ih =>
        rcases eq_or_lt_of_le hk with hEq | hgt
        · rw [← hEq]
        · have hk_ge : K ≤ k := Nat.lt_succ_iff.mp hgt
          rw [← hconst (k + 1) (by omega) (Nat.succ_pos k), Nat.add_one_sub_one, ih hk_ge]
    exact hx (mem_VStar_iff.mpr ⟨K, hV⟩)
  have hlb : ∀ K : ℕ, (K : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) / N) ≤ greensFn N x x := by
    intro K
    have hex : ∀ n : ℕ, ∃ S : Finset ℕ, S.card = n ∧
        ∀ m ∈ S, 1 ≤ m ∧ x (m - 1) ≠ x m := by
      intro n
      induction n with
      | zero => exact ⟨∅, rfl, fun m hm ↦ absurd hm (Finset.notMem_empty m)⟩
      | succ n ih =>
        obtain ⟨S, hcard, hprop⟩ := ih
        set M := S.sup id + 1
        obtain ⟨m, hmM, hm1, hmne⟩ := hinf M
        have hm_not : m ∉ S := by
          intro hmS
          have := Finset.le_sup (f := id) hmS
          change m ≤ S.sup id at this
          omega
        refine ⟨insert m S, by rw [Finset.card_insert_of_notMem hm_not, hcard], fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · exact ⟨hm1, hmne⟩
        · exact hprop r hrS
    obtain ⟨S, hcard, hprop⟩ := hex K
    calc
      (K : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) / N)
        = ∑ _m ∈ S, ENNReal.ofReal ((2 : ℝ) / N) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ m ∈ S, if 1 ≤ m then ENNReal.ofReal (greensTerm N m x x) else 0 := by
          classical
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rcases hprop m hm with ⟨hm1, hmne⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
          rw [Nat.add_comm 1 k] at hmne ⊢
          rw [ite_eq_left (show 1 ≤ k + 1 by omega), Nat.add_one_sub_one] at *
          have hmem : approxSeq x (k + 1) ∈ VNew N (k + 1) :=
            approxSeq_mem_VNew_succ_iff.mpr hmne
          have hg_eq : greensTerm N (k + 1) x x = (2 : ℝ) / N := by
            rw [greensTerm_eq, ite_eq_left ⟨hmem, hmem⟩]
            exact GMat_diag hmem
          rw [hg_eq]
      _ ≤ greensFn N x x := sum_le_tsum S
  have hpos : 0 < ENNReal.ofReal ((2 : ℝ) / N) := ENNReal.ofReal_pos.mpr (by positivity)
  rw [eq_top_iff]
  refine ENNReal.le_of_forall_pos_le_add fun ε _ ↦ ?_
  by_contra! hlt
  have htop : greensFn N x x ≠ ⊤ := ne_top_of_lt hlt.1
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal ((2 : ℝ) / N)) hpos.ne' htop
  exact (lt_of_le_of_lt (hlb K) hK).not_ge le_rfl

/-- Helper: finite sums of continuous real-valued functions are continuous. -/
private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hadd : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; rw [Finset.sum_insert hi]
    rw [hadd]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `greensTerm N m` is continuous on `ShiftSpace N × ShiftSpace N`. -/
theorem continuous_greensTerm (N m : ℕ) :
    Continuous (fun p : ShiftSpace N × ShiftSpace N ↦ greensTerm N m p.1 p.2) := by
  simp only [greensTerm]
  refine continuous_finset_sum' (VNew N m) fun r _ ↦
    continuous_finset_sum' (VNew N m) fun s _ ↦ ?_
  exact ((continuous_const.mul ((continuous_chiCyl r m).comp continuous_fst)).mul
    ((continuous_chiCyl s m).comp continuous_snd))

/-- Measurability of `greensFn N` on `ShiftSpace N × ShiftSpace N`. -/
theorem measurable_greensFn (N : ℕ) :
    Measurable (fun p : ShiftSpace N × ShiftSpace N ↦ greensFn N p.1 p.2) := by
  simp only [greensFn]
  refine Measurable.tsum fun m ↦ ?_
  by_cases hm : 1 ≤ m
  · simp_rw [ite_eq_left hm]
    exact (continuous_greensTerm N m).measurable.ennreal_ofReal
  · simp_rw [ite_eq_right hm]
    exact measurable_const

/-- Measurability of `greensFnReal N` on `ShiftSpace N × ShiftSpace N`. -/
theorem measurable_greensFnReal (N : ℕ) :
    Measurable (fun p : ShiftSpace N × ShiftSpace N ↦ greensFnReal N p.1 p.2) :=
  (measurable_greensFn N).ennreal_toReal

/-- Local constancy of `greensTerm N m` on cylinders of length `m + 1`. -/
theorem greensTerm_eq_of_mem_cylinder {N m : ℕ} {x x' y y' : ShiftSpace N}
    (hx : x' ∈ PiNat.cylinder x (m + 1)) (hy : y' ∈ PiNat.cylinder y (m + 1)) :
    greensTerm N m x' y' = greensTerm N m x y := by
  simp only [greensTerm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hcx : chiCyl r m x' = chiCyl r m x := by
    classical
    simp only [chiCyl_def]
    congr 1
    exact propext ⟨fun h i hi ↦ (PiNat.mem_cylinder_iff.mp hx i hi).symm.trans
      (PiNat.mem_cylinder_iff.mp h i hi),
      fun h i hi ↦ (PiNat.mem_cylinder_iff.mp hx i hi).trans
      (PiNat.mem_cylinder_iff.mp h i hi)⟩
  have hcy : chiCyl s m y' = chiCyl s m y := by
    classical
    simp only [chiCyl_def]
    congr 1
    exact propext ⟨fun h i hi ↦ (PiNat.mem_cylinder_iff.mp hy i hi).symm.trans
      (PiNat.mem_cylinder_iff.mp h i hi),
      fun h i hi ↦ (PiNat.mem_cylinder_iff.mp hy i hi).trans
      (PiNat.mem_cylinder_iff.mp h i hi)⟩
  rw [hcx, hcy]

/-- `greensFn N` is locally constant (hence continuous) at any `(x, y)` with `x ≠ y`. -/
theorem continuousAt_greensFn_of_ne {N : ℕ} {x y : ShiftSpace N} (hxy : x ≠ y) :
    ContinuousAt (fun p : ShiftSpace N × ShiftSpace N ↦ greensFn N p.1 p.2) (x, y) := by
  set k := PiNat.firstDiff x y
  have hk_ne : x k ≠ y k := PiNat.apply_firstDiff_ne hxy
  have hopen : IsOpen (PiNat.cylinder x (k + 1) ×ˢ PiNat.cylinder y (k + 1)) :=
    (isClopen_cylinder x (k + 1)).isOpen.prod (isClopen_cylinder y (k + 1)).isOpen
  have hmem : (x, y) ∈ PiNat.cylinder x (k + 1) ×ˢ PiNat.cylinder y (k + 1) :=
    ⟨PiNat.self_mem_cylinder x _, PiNat.self_mem_cylinder y _⟩
  refine ContinuousAt.congr (f := fun _ ↦ greensFn N x y) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hmem] with p hp
  rcases hp with ⟨hx', hy'⟩
  have hp_ne : p.1 ≠ p.2 := by
    intro hEq
    have h1 := PiNat.mem_cylinder_iff.mp hx' k (Nat.lt_succ_self k)
    have h2 := PiNat.mem_cylinder_iff.mp hy' k (Nat.lt_succ_self k)
    exact hk_ne (h1.symm.trans ((congrFun hEq k).trans h2))
  have hfd : PiNat.firstDiff p.1 p.2 = k := by
    apply le_antisymm
    · by_contra! hgt
      have h1 := PiNat.mem_cylinder_iff.mp hx' k (Nat.lt_succ_self k)
      have h2 := PiNat.mem_cylinder_iff.mp hy' k (Nat.lt_succ_self k)
      exact hk_ne (h1.symm.trans ((PiNat.apply_eq_of_lt_firstDiff hgt).trans h2))
    · rw [← PiNat.mem_cylinder_iff_le_firstDiff hp_ne]
      intro i hi
      have h1 := PiNat.mem_cylinder_iff.mp hx' i (Nat.lt_succ_of_lt hi)
      have h2 := PiNat.mem_cylinder_iff.mp hy' i (Nat.lt_succ_of_lt hi)
      exact h1.trans ((PiNat.apply_eq_of_lt_firstDiff hi).trans h2.symm)
  rw [greensFn_of_ne hxy, greensFn_of_ne hp_ne, hfd]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m + 1 ≤ k + 1 := by
    have := (Finset.mem_Ico.mp hm).2
    omega
  exact (greensTerm_eq_of_mem_cylinder (PiNat.cylinder_anti x hm_le hx')
    (PiNat.cylinder_anti y hm_le hy')).symm

/-- `greensFn N` is continuous at `(x, x)` for any `x ∉ VStar N`. -/
theorem continuousAt_greensFn_self_of_notMem_VStar {N : ℕ} (hN : 1 ≤ N) {x : ShiftSpace N}
    (hx : x ∉ VStar N) :
    ContinuousAt (fun p : ShiftSpace N × ShiftSpace N ↦ greensFn N p.1 p.2) (x, x) := by
  classical
  rw [ContinuousAt, greensFn_self_eq_top_of_notMem_VStar hN hx, ENNReal.tendsto_nhds_top_iff_nnreal]
  intro B
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpos : (0 : ℝ) < (2 : ℝ) / N := div_pos (by norm_num) hNpos
  obtain ⟨K, hK⟩ := exists_nat_gt ((B : ℝ) / ((2 : ℝ) / N))
  have hinf : ∀ M : ℕ, ∃ m ≥ M, 1 ≤ m ∧ x (m - 1) ≠ x m := by
    intro M
    by_contra! hconst
    have hV : x ∈ VSet N M := by
      rw [mem_VSet_iff]
      intro k hk
      induction k with
      | zero =>
        have hk0 : M = 0 := by omega
        subst hk0
        rfl
      | succ k ih =>
        rcases eq_or_lt_of_le hk with hEq | hgt
        · rw [← hEq]
        · rw [← hconst (k + 1) (by omega) (Nat.succ_pos k), Nat.add_one_sub_one,
            ih (Nat.lt_succ_iff.mp hgt)]
    exact hx (mem_VStar_iff.mpr ⟨M, hV⟩)
  have hex : ∀ n : ℕ, ∃ S : Finset ℕ, S.card = n ∧
      ∀ m ∈ S, 1 ≤ m ∧ x (m - 1) ≠ x m := by
    intro n
    induction n with
    | zero => exact ⟨∅, rfl, fun m hm ↦ absurd hm (Finset.notMem_empty m)⟩
    | succ n ih =>
      obtain ⟨S, hcard, hprop⟩ := ih
      obtain ⟨m, hmM, hm1, hmne⟩ := hinf (S.sup id + 1)
      have hm_not : m ∉ S := by
        intro hmS
        have := Finset.le_sup (f := id) hmS
        change m ≤ S.sup id at this
        omega
      refine ⟨insert m S, by rw [Finset.card_insert_of_notMem hm_not, hcard], fun r hr ↦ ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact ⟨hm1, hmne⟩
      · exact hprop r hrS
  obtain ⟨S, hcard, hprop⟩ := hex K
  set M := S.sup id + 1
  have hopen : IsOpen (PiNat.cylinder x (M + 1) ×ˢ PiNat.cylinder x (M + 1)) :=
    (isClopen_cylinder x (M + 1)).isOpen.prod (isClopen_cylinder x (M + 1)).isOpen
  have hmem : (x, x) ∈ PiNat.cylinder x (M + 1) ×ˢ PiNat.cylinder x (M + 1) :=
    ⟨PiNat.self_mem_cylinder x _, PiNat.self_mem_cylinder x _⟩
  filter_upwards [hopen.mem_nhds hmem] with p hp
  rcases hp with ⟨hp1, hp2⟩
  have hsum_le : ∑ m ∈ S, ENNReal.ofReal ((2 : ℝ) / N) ≤ greensFn N p.1 p.2 := by
    refine le_trans ?_ (sum_le_tsum S)
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rcases hprop m hm with ⟨hm1, hmne⟩
    have hmM : m + 1 ≤ M + 1 := by
      have := Finset.le_sup (f := id) hm
      change m ≤ S.sup id at this
      omega
    have hterm_eq : greensTerm N m p.1 p.2 = greensTerm N m x x :=
      greensTerm_eq_of_mem_cylinder (PiNat.cylinder_anti x hmM hp1) (PiNat.cylinder_anti x hmM hp2)
    rw [ite_eq_left hm1, hterm_eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
    rw [Nat.add_comm 1 k, Nat.add_one_sub_one] at hmne
    have hmem_v : approxSeq x (k + 1) ∈ VNew N (k + 1) :=
      approxSeq_mem_VNew_succ_iff.mpr hmne
    have hg_eq : greensTerm N (k + 1) x x = (2 : ℝ) / N := by
      rw [greensTerm_eq, ite_eq_left ⟨hmem_v, hmem_v⟩]
      exact GMat_diag hmem_v
    rw [Nat.add_comm 1 k, hg_eq]
  have hKmul : (B : ℝ) < (K : ℝ) * ((2 : ℝ) / N) := (div_lt_iff₀ hpos).mp hK
  have hB : (B : ℝ≥0∞) < ∑ _m ∈ S, ENNReal.ofReal ((2 : ℝ) / N) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg K),
      show ((B : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) from by simp,
      ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt B.2 hKmul)]
    exact hKmul
  exact hB.trans_le hsum_le

/-- `greensFn N` is `(bernoulliMeasure N).prod (bernoulliMeasure N)`-a.e. continuous on
`ShiftSpace N × ShiftSpace N`. -/
theorem ae_continuousAt_greensFn {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ p ∂((bernoulliMeasure N).prod (bernoulliMeasure N)),
      ContinuousAt (fun q : ShiftSpace N × ShiftSpace N ↦ greensFn N q.1 q.2) p := by
  have : NeZero N := ⟨by omega⟩
  have hno : NullSingletonClass ((bernoulliMeasure N).prod (bernoulliMeasure N)) := by
    refine ⟨fun ⟨x, y⟩ ↦ ?_⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, bernoulliMeasure_singleton hN x,
      zero_mul]
  have hD : ((bernoulliMeasure N).prod (bernoulliMeasure N))
      ((fun p : ShiftSpace N ↦ (p, p)) '' VStar N) = 0 :=
    Set.Countable.measure_zero ((countable_VStar N).image _)
      ((bernoulliMeasure N).prod (bernoulliMeasure N))
  have hae : ∀ᵐ p ∂((bernoulliMeasure N).prod (bernoulliMeasure N)),
      p ∉ (fun p : ShiftSpace N ↦ (p, p)) '' VStar N := by
    rw [ae_iff, show {a : ShiftSpace N × ShiftSpace N |
        ¬ a ∉ (fun p : ShiftSpace N ↦ (p, p)) '' VStar N} =
      (fun p : ShiftSpace N ↦ (p, p)) '' VStar N from by ext; simp]
    exact hD
  filter_upwards [hae] with p hp
  rcases p with ⟨x, y⟩
  rcases eq_or_ne x y with rfl | hne
  · apply continuousAt_greensFn_self_of_notMem_VStar (by omega)
    intro hx
    exact hp ⟨x, hx, rfl⟩
  · exact continuousAt_greensFn_of_ne hne

end GreensFunction

/-! ### Green's Operator `G_μ` -/

section GreensOperator

/-- The Green's operator `(G_μ f)(x) = ∫_{Σ \ {x}} g(x, y) f(y) dμ(y)`. -/
noncomputable def greensOp (N : ℕ) (f : ShiftSpace N → ℝ) (x : ShiftSpace N) : ℝ :=
  ∫ y in ({x}ᶜ : Set (ShiftSpace N)), greensFnReal N x y * f y ∂(bernoulliMeasure N)

/-- Definitional expansion of `greensOp`. -/
theorem greensOp_def (N : ℕ) (f : ShiftSpace N → ℝ) (x : ShiftSpace N) :
    greensOp N f x =
      ∫ y in ({x}ᶜ : Set (ShiftSpace N)), greensFnReal N x y * f y ∂(bernoulliMeasure N) :=
  rfl

/-- Because `bernoulliMeasure N` has no atoms (`2 ≤ N`), `greensOp N f x` equals the integral
over the whole space `ShiftSpace N`. -/
theorem greensOp_eq_integral {N : ℕ} (hN : 2 ≤ N) (f : ShiftSpace N → ℝ) (x : ShiftSpace N) :
    greensOp N f x = ∫ y, greensFnReal N x y * f y ∂(bernoulliMeasure N) := by
  have : NeZero N := ⟨by omega⟩
  have h0 : (bernoulliMeasure N) {x} = 0 := bernoulliMeasure_singleton hN x
  have h1 : ∀ᵐ y ∂(bernoulliMeasure N), y ≠ x := by
    rw [ae_iff, show {a : ShiftSpace N | ¬ a ≠ x} = {x} from by ext; simp]
    exact h0
  have hcompl : ({x}ᶜ : Set (ShiftSpace N)) =ᵐ[bernoulliMeasure N]
      (Set.univ : Set (ShiftSpace N)) := by
    filter_upwards [h1] with y hy
    exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ hy⟩
  rw [greensOp, setIntegral_congr_set hcompl, setIntegral_univ]

/-- Measurability of `y ↦ greensFn N x y` for fixed `x`. -/
theorem measurable_greensFn_left {N : ℕ} (x : ShiftSpace N) :
    Measurable (fun y ↦ greensFn N x y) := by
  simp only [greensFn]
  refine Measurable.tsum fun m ↦ ?_
  by_cases hm : 1 ≤ m
  · simp_rw [ite_eq_left hm]
    exact ((continuous_greensTerm N m).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  · simp_rw [ite_eq_right hm]
    exact measurable_const

/-- Measurability of `y ↦ greensFnReal N x y` for fixed `x`. -/
theorem measurable_greensFnReal_left {N : ℕ} (x : ShiftSpace N) :
    Measurable (fun y ↦ greensFnReal N x y) :=
  (measurable_greensFn_left x).ennreal_toReal

/-- Integral of `greensTerm N (m + 1) x y` over `y` against `bernoulliMeasure N` is bounded by
`2 / N ^ (m + 2)` (since `greensTerm N (m + 1) x y ≤ 2 / N` and vanishes outside
`PiNat.cylinder x (m + 1)`). -/
theorem lintegral_greensTerm_succ_le {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (x : ShiftSpace N) :
    ∫⁻ y, ENNReal.ofReal (greensTerm N (m + 1) x y) ∂(bernoulliMeasure N) ≤
      ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹ ^ (m + 1) := by
  have : NeZero N := ⟨by omega⟩
  have hle : ∀ y, ENNReal.ofReal (greensTerm N (m + 1) x y) ≤
      (PiNat.cylinder x (m + 1)).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) / N)) y := by
    intro y
    by_cases hy : y ∈ PiNat.cylinder x (m + 1)
    · rw [Set.indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (greensTerm_succ_le x y)
    · rw [Set.indicator_of_notMem hy]
      have h0 : greensTerm N (m + 1) x y = 0 := by
        by_contra hne
        exact hy (mem_cylinder_of_greensTerm_succ_ne_zero hne)
      rw [h0, ENNReal.ofReal_zero]
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_indicator (isClopen_cylinder x (m + 1)).isOpen.measurableSet, setLIntegral_const,
    bernoulliMeasure_cylinder]

/-- Uniform `L¹` bound on the Green's kernel: for `2 ≤ N` and any `x : ShiftSpace N`,
`∫⁻ y, greensFn N x y ∂(bernoulliMeasure N) ≤ ENNReal.ofReal (2 / (N * (N - 1)))` (so finite). -/
theorem lintegral_greensFn_le {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) :
    ∫⁻ y, greensFn N x y ∂(bernoulliMeasure N) ≤
      ENNReal.ofReal ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) := by
  have : NeZero N := ⟨by omega⟩
  have hmeas : ∀ m : ℕ,
      Measurable (fun y ↦ if 1 ≤ m then ENNReal.ofReal (greensTerm N m x y) else 0) := by
    intro m
    by_cases hm : 1 ≤ m
    · simp_rw [ite_eq_left hm]
      exact ((continuous_greensTerm N m).comp
        (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    · simp_rw [ite_eq_right hm]
      exact measurable_const
  simp_rw [greensFn]
  rw [lintegral_tsum (fun m ↦ (hmeas m).aemeasurable)]
  have hshift :
      (∑' m : ℕ, ∫⁻ y, (if 1 ≤ m then ENNReal.ofReal (greensTerm N m x y) else 0)
        ∂(bernoulliMeasure N)) =
      ∑' m : ℕ, ∫⁻ y, ENNReal.ofReal (greensTerm N (m + 1) x y) ∂(bernoulliMeasure N) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp
  rw [hshift]
  have hbound :
      (∑' m : ℕ, ∫⁻ y, ENNReal.ofReal (greensTerm N (m + 1) x y) ∂(bernoulliMeasure N)) ≤
      ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹ ^ (m + 1) :=
    tsum_le_tsum fun m ↦ lintegral_greensTerm_succ_le hN m x
  refine hbound.trans_eq ?_
  have hgeo :
      (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹ ^ (m + 1)) =
      ENNReal.ofReal ((2 : ℝ) / N) * ((N : ℝ≥0∞)⁻¹ * ∑' m : ℕ, (N : ℝ≥0∞)⁻¹ ^ m) := by
    have h1 : ∀ m : ℕ,
        ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹ ^ (m + 1) =
        (ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹) * (N : ℝ≥0∞)⁻¹ ^ m := by
      intro m
      rw [pow_add, pow_one, mul_assoc, mul_comm ((N : ℝ≥0∞)⁻¹ ^ m) (N : ℝ≥0∞)⁻¹]
    rw [tsum_congr h1, ENNReal.tsum_mul_left, mul_assoc]
  rw [hgeo, ENNReal.tsum_geometric]
  have hNpos : (0 : ℝ) < N := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hInv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  have hInvPos : (0 : ℝ) < 1 - (N : ℝ)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    linarith
  have hSub : (1 : ℝ≥0∞) - ENNReal.ofReal ((N : ℝ)⁻¹) = ENNReal.ofReal (1 - (N : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  rw [hInv, hSub, ← ENNReal.ofReal_inv_of_pos hInvPos,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1ne : (N : ℝ) - 1 ≠ 0 := hN1.ne'
  rw [show (1 : ℝ) - (N : ℝ)⁻¹ = ((N : ℝ) - 1) / N by field_simp [hNne], inv_div]
  field_simp [hNne, hN1ne]

/-- Uniform `L¹` integrability of `greensFnReal N x` for any `x` (`2 ≤ N`). -/
theorem integrable_greensFnReal {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) :
    Integrable (fun y ↦ greensFnReal N x y) (bernoulliMeasure N) := by
  refine ⟨(measurable_greensFnReal_left x).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : (∫⁻ y, ‖greensFnReal N x y‖ₑ ∂(bernoulliMeasure N)) ≤
      ∫⁻ y, greensFn N x y ∂(bernoulliMeasure N) := by
    refine lintegral_mono fun y ↦ ?_
    rw [Real.eNorm_of_nonneg (greensFnReal_nonneg N x y), greensFnReal]
    exact ENNReal.ofReal_toReal_le
  exact hle.trans_lt ((lintegral_greensFn_le hN x).trans_lt ENNReal.ofReal_lt_top)

/-- Exact bound on `∫ y, greensFnReal N x y ∂(bernoulliMeasure N)`:
at most `2 / (N * (N - 1))`. -/
theorem integral_greensFnReal_le {N : ℕ} (hN : 2 ≤ N) (x : ShiftSpace N) :
    ∫ y, greensFnReal N x y ∂(bernoulliMeasure N) ≤
      (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hle : (∫⁻ y, ENNReal.ofReal (greensFnReal N x y) ∂(bernoulliMeasure N)) ≤
      ENNReal.ofReal ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) := by
    refine (lintegral_mono fun y ↦ ?_).trans (lintegral_greensFn_le hN x)
    exact ENNReal.ofReal_toReal_le
  have hint := integrable_greensFnReal hN x
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y ↦ greensFnReal_nonneg N x y)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- `L¹` integrability of `greensOp N f` for `f ∈ L¹(μ)`: by Tonelli's theorem using
`∫⁻ x, greensFn N x y dμ(x) ≤ C_N`, `x ↦ greensOp N f x` is integrable on `ShiftSpace N` with
`‖greensOp N f‖_{L¹} ≤ (2 / (N * (N - 1))) * ‖f‖_{L¹}`. -/
theorem integrable_greensOp {N : ℕ} (hN : 2 ≤ N) {f : ShiftSpace N → ℝ}
    (hf : Integrable f (bernoulliMeasure N)) :
    Integrable (greensOp N f) (bernoulliMeasure N) := by
  have : NeZero N := ⟨by omega⟩
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hmeas_prod :
      AEStronglyMeasurable (fun p : ShiftSpace N × ShiftSpace N ↦ greensFnReal N p.1 p.2 * f p.2)
        ((bernoulliMeasure N).prod (bernoulliMeasure N)) :=
    ((measurable_greensFnReal N).aestronglyMeasurable).mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hfin_prod :
      Integrable (fun p : ShiftSpace N × ShiftSpace N ↦ greensFnReal N p.1 p.2 * f p.2)
        ((bernoulliMeasure N).prod (bernoulliMeasure N)) := by
    rw [integrable_prod_iff' hmeas_prod]
    constructor
    · refine ae_of_all _ fun y ↦ ?_
      exact (integrable_greensFnReal hN y).congr (ae_of_all _ fun x ↦ by
        rw [greensFnReal_comm]) |>.mul_const (f y)
    · have hlin : ∀ y : ShiftSpace N,
          ∫ x, ‖greensFnReal N x y * f y‖ ∂(bernoulliMeasure N) ≤
            ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) * ‖f y‖ := by
        intro y
        simp_rw [norm_mul, Real.norm_of_nonneg (greensFnReal_nonneg N _ y),
          integral_mul_const]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f y))
        simp_rw [greensFnReal_comm N _ y]
        exact integral_greensFnReal_le hN y
      refine (hf.norm.const_mul ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)))).mono' ?_ ?_
      · exact (hmeas_prod.norm.prod_swap).integral_prod_right'
      · refine ae_of_all _ fun y ↦ ?_
        rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
        exact hlin y
  have heq : greensOp N f =ᵐ[bernoulliMeasure N]
      fun x ↦ ∫ y, greensFnReal N x y * f y ∂(bernoulliMeasure N) :=
    ae_of_all _ fun x ↦ greensOp_eq_integral hN f x
  exact hfin_prod.integral_prod_left.congr heq.symm

/-- Tail of `greensFn N` starting at level `M + 1`. -/
noncomputable def greensFnTail (N M : ℕ) (x y : ShiftSpace N) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (greensTerm N (M + 1 + k) x y)

/-- Definitional expansion of `greensFnTail`. -/
theorem greensFnTail_def (N M : ℕ) (x y : ShiftSpace N) :
    greensFnTail N M x y = ∑' k : ℕ, ENNReal.ofReal (greensTerm N (M + 1 + k) x y) :=
  rfl

/-- Splitting `greensFn N x y` into the finite sum up to level `M` and `greensFnTail N M x y`. -/
theorem greensFn_eq_sum_add_tail (N M : ℕ) (x y : ShiftSpace N) :
    greensFn N x y =
      ENNReal.ofReal (∑ m ∈ Finset.Icc 1 M, greensTerm N m x y) + greensFnTail N M x y := by
  have htsum_split : ∀ (g : ℕ → ℝ≥0∞) (n : ℕ),
      ∑' m : ℕ, g m = (∑ m ∈ Finset.range n, g m) + ∑' k : ℕ, g (k + n) := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, add_assoc]
      congr 1
      rw [tsum_eq_zero_add' CompleteLattice.summable, zero_add]
      congr 1
      exact tsum_congr fun k ↦ congr_arg g (by omega)
  rw [greensFn, htsum_split _ (M + 1)]
  congr 1
  · rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ greensTerm_nonneg N m x y)]
    have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0 : 0 ∉ Finset.Icc 1 M := by simp
    rw [hrange, Finset.sum_insert h0, ite_eq_right (show ¬ (1 ≤ 0) by omega), zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [ite_eq_left (Finset.mem_Icc.mp hm).1]
  · refine tsum_congr fun k ↦ ?_
    rw [ite_eq_left (by omega), Nat.add_comm k (M + 1)]

/-- `greensFnTail N M x y` is measurable in `y`. -/
theorem measurable_greensFnTail_left (N M : ℕ) (x : ShiftSpace N) :
    Measurable (fun y ↦ greensFnTail N M x y) :=
  Measurable.tsum fun k ↦
    ((continuous_greensTerm N (M + 1 + k)).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal

/-- `L¹` bound on `greensFnTail N M x`:
`∫⁻ y, greensFnTail N M x y ∂μ ≤ ENNReal.ofReal (2 / (N ^ (M + 1) * (N - 1)))`. -/
theorem lintegral_greensFnTail_le {N : ℕ} (hN : 2 ≤ N) (M : ℕ) (x : ShiftSpace N) :
    ∫⁻ y, greensFnTail N M x y ∂(bernoulliMeasure N) ≤
      ENNReal.ofReal ((2 : ℝ) / ((N : ℝ) ^ (M + 1) * ((N : ℝ) - 1))) := by
  have : NeZero N := ⟨by omega⟩
  have hmeas : ∀ k : ℕ, Measurable (fun y ↦ ENNReal.ofReal (greensTerm N (M + 1 + k) x y)) :=
    fun k ↦
      ((continuous_greensTerm N (M + 1 + k)).comp
        (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  simp_rw [greensFnTail]
  rw [lintegral_tsum (fun k ↦ (hmeas k).aemeasurable)]
  have hbound :
      (∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (greensTerm N (M + 1 + k) x y) ∂(bernoulliMeasure N)) ≤
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹ ^ (M + k + 1) := by
    refine tsum_le_tsum fun k ↦ ?_
    rw [show M + 1 + k = (M + k) + 1 by omega, show M + k + 1 = (M + k) + 1 by omega]
    exact lintegral_greensTerm_succ_le hN (M + k) x
  refine hbound.trans_eq ?_
  have hgeo :
      (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹ ^ (M + k + 1)) =
      ENNReal.ofReal ((2 : ℝ) / N) *
        ((N : ℝ≥0∞)⁻¹ ^ (M + 1) * ∑' k : ℕ, (N : ℝ≥0∞)⁻¹ ^ k) := by
    have h1 : ∀ k : ℕ,
        ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹ ^ (M + k + 1) =
        (ENNReal.ofReal ((2 : ℝ) / N) * (N : ℝ≥0∞)⁻¹ ^ (M + 1)) * (N : ℝ≥0∞)⁻¹ ^ k := by
      intro k
      rw [show M + k + 1 = (M + 1) + k by omega, pow_add, mul_assoc]
    rw [tsum_congr h1, ENNReal.tsum_mul_left, mul_assoc]
  rw [hgeo, ENNReal.tsum_geometric]
  have hNpos : (0 : ℝ) < N := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hInv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  have hInvPos : (0 : ℝ) < 1 - (N : ℝ)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    linarith
  have hSub : (1 : ℝ≥0∞) - ENNReal.ofReal ((N : ℝ)⁻¹) = ENNReal.ofReal (1 - (N : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  rw [hInv, hSub, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_inv_of_pos hInvPos,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1ne : (N : ℝ) - 1 ≠ 0 := hN1.ne'
  rw [show (1 : ℝ) - (N : ℝ)⁻¹ = ((N : ℝ) - 1) / N by field_simp [hNne],
    inv_div, inv_pow]
  field_simp [hNne, hN1ne]

/-- `L¹` integral bound on `(greensFnTail N M x y).toReal`. -/
theorem integral_greensFnTail_toReal_le {N : ℕ} (hN : 2 ≤ N) (M : ℕ) (x : ShiftSpace N) :
    ∫ y, (greensFnTail N M x y).toReal ∂(bernoulliMeasure N) ≤
      (2 : ℝ) / ((N : ℝ) ^ (M + 1) * ((N : ℝ) - 1)) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hle : (∫⁻ y, ENNReal.ofReal (greensFnTail N M x y).toReal ∂(bernoulliMeasure N)) ≤
      ENNReal.ofReal ((2 : ℝ) / ((N : ℝ) ^ (M + 1) * ((N : ℝ) - 1))) := by
    refine (lintegral_mono fun y ↦ ENNReal.ofReal_toReal_le).trans
      (lintegral_greensFnTail_le hN M x)
  have hint : Integrable (fun y ↦ (greensFnTail N M x y).toReal) (bernoulliMeasure N) := by
    refine ⟨(measurable_greensFnTail_left N M x).ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : (∫⁻ y, ‖(greensFnTail N M x y).toReal‖ₑ ∂(bernoulliMeasure N)) ≤
        ∫⁻ y, greensFnTail N M x y ∂(bernoulliMeasure N) := by
      refine lintegral_mono fun y ↦ ?_
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    exact h1.trans_lt ((lintegral_greensFnTail_le hN M x).trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Continuity of `greensOp N f` for continuous `f : ShiftSpace N → ℝ`. -/
theorem continuous_greensOp {N : ℕ} (hN : 2 ≤ N) {f : ShiftSpace N → ℝ} (hf : Continuous f) :
    Continuous (greensOp N f) := by
  have : NeZero N := ⟨by omega⟩
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ShiftSpace N, ‖f y‖ ≤ C := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf.continuousOn
    exact ⟨max C 0, le_max_right C 0, fun y ↦ (hC y (Set.mem_univ y)).trans (le_max_left C 0)⟩
  obtain ⟨C, hC0, hC⟩ := hbdd
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Filter.Tendsto
      (fun M : ℕ ↦ 2 * C * ((2 : ℝ) / ((N : ℝ) ^ (M + 1) * ((N : ℝ) - 1))) + ε / 2)
      Filter.atTop (nhds (ε / 2)) := by
    have hpow : Filter.Tendsto (fun M : ℕ ↦ ((N : ℝ)⁻¹) ^ (M + 1)) Filter.atTop (nhds 0) := by
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_).comp
        (Filter.tendsto_add_atTop_nat 1)
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hN)
    have hform :
        (fun M : ℕ ↦ 2 * C * ((2 : ℝ) / ((N : ℝ) ^ (M + 1) * ((N : ℝ) - 1))) + ε / 2) =
        fun M ↦ (2 * C * (2 / ((N : ℝ) - 1))) * ((N : ℝ)⁻¹) ^ (M + 1) + ε / 2 := by
      ext M
      rw [inv_pow, div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
      ring
    rw [hform]
    simpa using (tendsto_const_nhds.mul hpow).add_const (ε / 2)
  have hlt_eps : ∀ᶠ M : ℕ in Filter.atTop,
      2 * C * ((2 : ℝ) / ((N : ℝ) ^ (M + 1) * ((N : ℝ) - 1))) < ε := by
    have := (Metric.tendsto_nhds.mp htail_lim) (ε / 2) (half_pos hε)
    filter_upwards [this] with M hM
    rw [Real.dist_eq, add_sub_cancel_right, abs_of_nonneg (by positivity)] at hM
    linarith
  obtain ⟨M, hM⟩ := hlt_eps.exists
  have hopen : IsOpen (PiNat.cylinder x (M + 1)) := (isClopen_cylinder x (M + 1)).isOpen
  filter_upwards [hopen.mem_nhds (PiNat.self_mem_cylinder x (M + 1))] with x' hx'
  rw [Real.dist_eq, greensOp_eq_integral hN f x', greensOp_eq_integral hN f x]
  have hint_x' : Integrable (fun y ↦ greensFnReal N x' y * f y) (bernoulliMeasure N) := by
    simpa only [mul_comm] using
      (integrable_greensFnReal hN x').bdd_mul hf.aestronglyMeasurable (ae_of_all _ hC)
  have hint_x : Integrable (fun y ↦ greensFnReal N x y * f y) (bernoulliMeasure N) := by
    simpa only [mul_comm] using
      (integrable_greensFnReal hN x).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hC)
  rw [← integral_sub hint_x' hint_x]
  have hae_ne : ∀ᵐ y ∂(bernoulliMeasure N), y ≠ x ∧ y ≠ x' := by
    have hx0 : (bernoulliMeasure N) {x} = 0 := bernoulliMeasure_singleton hN x
    have hx'0 : (bernoulliMeasure N) {x'} = 0 := bernoulliMeasure_singleton hN x'
    have h1 : ∀ᵐ y ∂(bernoulliMeasure N), y ≠ x := by
      rw [ae_iff, show {a : ShiftSpace N | ¬ a ≠ x} = {x} from by ext; simp]; exact hx0
    have h2 : ∀ᵐ y ∂(bernoulliMeasure N), y ≠ x' := by
      rw [ae_iff, show {a : ShiftSpace N | ¬ a ≠ x'} = {x'} from by ext; simp]; exact hx'0
    exact h1.and h2
  have hae_bound :
      (fun y ↦ ‖greensFnReal N x' y * f y - greensFnReal N x y * f y‖) ≤ᵐ[bernoulliMeasure N]
        fun y ↦ C * ((greensFnTail N M x' y).toReal + (greensFnTail N M x y).toReal) := by
    filter_upwards [hae_ne] with y hy
    have hfin_x : greensFn N x y ≠ ⊤ := (greensFn_lt_top_of_ne hy.1.symm).ne
    have hfin_x' : greensFn N x' y ≠ ⊤ := (greensFn_lt_top_of_ne hy.2.symm).ne
    rw [greensFn_eq_sum_add_tail N M x y] at hfin_x
    rw [greensFn_eq_sum_add_tail N M x' y] at hfin_x'
    have htail_x : greensFnTail N M x y ≠ ⊤ := (ENNReal.add_ne_top.mp hfin_x).2
    have htail_x' : greensFnTail N M x' y ≠ ⊤ := (ENNReal.add_ne_top.mp hfin_x').2
    have hsum_eq :
        ∑ m ∈ Finset.Icc 1 M, greensTerm N m x' y = ∑ m ∈ Finset.Icc 1 M, greensTerm N m x y := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m + 1 ≤ M + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hm).2
      exact greensTerm_eq_of_mem_cylinder (PiNat.cylinder_anti x hm_le hx')
        (PiNat.self_mem_cylinder y (m + 1))
    have hx_real : greensFnReal N x y =
        (∑ m ∈ Finset.Icc 1 M, greensTerm N m x y) + (greensFnTail N M x y).toReal := by
      rw [greensFnReal, greensFn_eq_sum_add_tail N M x y,
        ENNReal.toReal_add ENNReal.ofReal_ne_top htail_x,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦ greensTerm_nonneg N m x y)]
    have hx'_real : greensFnReal N x' y =
        (∑ m ∈ Finset.Icc 1 M, greensTerm N m x' y) + (greensFnTail N M x' y).toReal := by
      rw [greensFnReal, greensFn_eq_sum_add_tail N M x' y,
        ENNReal.toReal_add ENNReal.ofReal_ne_top htail_x',
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦ greensTerm_nonneg N m x' y)]
    have hsub : greensFnReal N x' y - greensFnReal N x y =
        (greensFnTail N M x' y).toReal - (greensFnTail N M x y).toReal := by
      rw [hx'_real, hx_real, hsum_eq]; ring
    rw [show greensFnReal N x' y * f y - greensFnReal N x y * f y =
        (greensFnReal N x' y - greensFnReal N x y) * f y from by ring, hsub, Real.norm_eq_abs,
      abs_mul]
    have habs_diff : |(greensFnTail N M x' y).toReal - (greensFnTail N M x y).toReal| ≤
        (greensFnTail N M x' y).toReal + (greensFnTail N M x y).toReal :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
    exact mul_le_mul habs_diff (by simpa [Real.norm_eq_abs] using hC y) (abs_nonneg _)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) |>.trans_eq (mul_comm _ _)
  have hint_tail : ∀ z : ShiftSpace N,
      Integrable (fun y ↦ (greensFnTail N M z y).toReal) (bernoulliMeasure N) := by
    intro z
    refine ⟨(measurable_greensFnTail_left N M z).ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : (∫⁻ y, ‖(greensFnTail N M z y).toReal‖ₑ ∂(bernoulliMeasure N)) ≤
        ∫⁻ y, greensFnTail N M z y ∂(bernoulliMeasure N) := by
      refine lintegral_mono fun y ↦ ?_
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    exact h1.trans_lt ((lintegral_greensFnTail_le hN M z).trans_lt ENNReal.ofReal_lt_top)
  have hint_rhs : Integrable
      (fun y ↦ C * ((greensFnTail N M x' y).toReal + (greensFnTail N M x y).toReal))
      (bernoulliMeasure N) :=
    ((hint_tail x').add (hint_tail x)).const_mul C
  have hnorm_le :
      ‖∫ y, greensFnReal N x' y * f y - greensFnReal N x y * f y ∂(bernoulliMeasure N)‖ ≤
        ∫ y, C * ((greensFnTail N M x' y).toReal + (greensFnTail N M x y).toReal)
          ∂(bernoulliMeasure N) :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hint_x'.sub hint_x).norm hint_rhs hae_bound)
  have hrhs_le :
      ∫ y, C * ((greensFnTail N M x' y).toReal + (greensFnTail N M x y).toReal)
        ∂(bernoulliMeasure N) ≤
      2 * C * ((2 : ℝ) / ((N : ℝ) ^ (M + 1) * ((N : ℝ) - 1))) := by
    rw [integral_const_mul, integral_add (hint_tail x') (hint_tail x)]
    have h1 := integral_greensFnTail_toReal_le hN M x'
    have h2 := integral_greensFnTail_toReal_le hN M x
    nlinarith
  rw [Real.norm_eq_abs] at hnorm_le
  exact (hnorm_le.trans hrhs_le).trans_lt hM

/-- For `p ∈ VSet N 0`, `greensOp N f p = 0` (since `greensTerm N m p y = 0` for all `m ≥ 1`). -/
theorem greensOp_eq_zero_of_mem_VSet_zero {N : ℕ} (hN : 2 ≤ N) (f : ShiftSpace N → ℝ)
    {p : ShiftSpace N} (hp : p ∈ VSet N 0) :
    greensOp N f p = 0 := by
  rw [greensOp_eq_integral hN f p]
  have hzero : ∀ y, greensFnReal N p y = 0 := by
    intro y
    rw [greensFnReal_of_mem_VSet hp y]
    simp
  simp [hzero]

end GreensOperator

end Papers.arxiv_1907_09139
