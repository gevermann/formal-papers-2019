/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1909_07079.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FinCases

/-!
# Convergence Comparison: DPCD vs. Signed Gradient Method (Lemma 1)

Formalization of Lemma 1 and the accompanying two-dimensional illustration (Figure 1) from
Xiong et al. (*Fast Large-Scale Discrete Optimization Based on Principal Coordinate Descent*,
`arXiv:1909.07079v3`).

For the separable quadratic objective
`f(x) = (1 / 2) ∑ i, (x_i + β_i)^2` with `0 < β_i < 1` and `β = min_i β_i`:
1. The Signed Gradient Method (SGM) generates a 2-periodic divergent sequence `x, -x, x, -x, ...`
   from every initial point `x ∈ {-1, 1}^n` (`sgmIter_sepQuad_divergent`).
2. With `α₁ = α₂ = 1` and `0 < ε < β` (`L₁ = L₂ = 1 + ε`), DPCD converges to the unique global
   minimizer `(-1, ..., -1)` in a single update step (`dpcdIter_sepQuad_converges`).
3. Explicit `Fin 2` witness instantiation (`sepQuad_fin2_example`).

## Main declarations

- `Papers.arxiv_1909_07079.sepQuadObj`: separable quadratic objective
  `f(x) = (1 / 2) ∑ i, (x_i + β_i)^2`.
- `Papers.arxiv_1909_07079.hasGradientAt_sepQuadObj`,
  `Papers.arxiv_1909_07079.gradient_sepQuadObj`: exact gradient `∇_i f(x) = x_i + β_i` and
  `1`-Lipschitz gradient property.
- `Papers.arxiv_1909_07079.sgmStep_sepQuadObj`, `Papers.arxiv_1909_07079.sgmIter_sepQuad_even`,
  `Papers.arxiv_1909_07079.sgmIter_sepQuad_odd`,
  `Papers.arxiv_1909_07079.sgmIter_sepQuad_divergent`.
- `Papers.arxiv_1909_07079.dpcdStep_sepQuadObj`,
  `Papers.arxiv_1909_07079.dpcdIter_sepQuad_converges`,
  `Papers.arxiv_1909_07079.lemma1_sgm_vs_dpcd`,
  `Papers.arxiv_1909_07079.allNegOnes_isMinOn_sepQuadObj`.
- `Papers.arxiv_1909_07079.sepQuad_fin2_example`.

## Source correspondence

Corresponds to `nips_DPCD.tex` (`arXiv:1909.07079v3`):
- Section 3.3 (Lemma 1, Figure 1): `sepQuadObj`, `sgmIter_sepQuad_divergent`,
  `dpcdIter_sepQuad_converges`, `sepQuad_fin2_example`.

## Formalization Notes

Lemma 1 assumes `0 < β_i < 1`, under which `β = min_i β_i` requires `n > 0` (or an inhabited
index type) for the minimum over indices to be defined and positive; the theorem statements make
`0 < n` explicit (matching the paper's standing convention in Sections 1 and 3 that `n` is a
positive integer code length).
-/

public section

noncomputable section

open Finset Function
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_1909_07079

section LemmaExample

variable {n : ℕ}

/-- Separable quadratic objective from Lemma 1:
`f(x) = (1 / 2) * ∑ i : Fin n, (x i + β i) ^ 2`. -/
@[expose] def sepQuadObj (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (x i + β i) ^ 2

/-- Definitional unfolding of `sepQuadObj`. -/
theorem sepQuadObj_def (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sepQuadObj β x = (1 / 2 : ℝ) * ∑ i : Fin n, (x i + β i) ^ 2 := rfl

private lemma hasFDerivAt_coord (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- Exact Fréchet derivative of `sepQuadObj β` at `x`, represented via gradient `x + β`. -/
theorem hasGradientAt_sepQuadObj (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (sepQuadObj β) (x + WithLp.toLp 2 β) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g : EuclideanSpace ℝ (Fin n) := x + WithLp.toLp 2 β
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (v i + β i) ^ 2)
        ((x i + β i) • (EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
    intro i
    have hi : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ v i + β i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (hasFDerivAt_coord i x).add_const (β i)
    have hsq := ((hi.pow 2).const_mul (1 / 2 : ℝ))
    convert hsq using 1
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hterm i
  have hfun : (∑ i : Fin n, fun v : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (v i + β i) ^ 2) =
      sepQuadObj β := by
    ext v
    simp [sepQuadObj, Finset.mul_sum]
  rw [hfun] at hsum
  have hdual : (∑ i : Fin n, (x i + β i) • (EuclideanSpace.proj (𝕜 := ℝ) i)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (x i + β i) * v i = v i * (x i + β i)
    exact mul_comm _ _
  rwa [hdual] at hsum

/-- Exact gradient formula `∇ (sepQuadObj β) x = x + β`. -/
@[simp]
theorem gradient_sepQuadObj (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (sepQuadObj β) x = x + WithLp.toLp 2 β :=
  (hasGradientAt_sepQuadObj β x).gradient

/-- The gradient of `sepQuadObj β` is globally `1`-Lipschitz:
`‖∇ f(y) - ∇ f(z)‖ = ‖y - z‖`. -/
theorem norm_gradient_sepQuadObj_sub (β : Fin n → ℝ)
    (y z : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (sepQuadObj β) y - ∇ (sepQuadObj β) z‖ = ‖y - z‖ := by
  rw [gradient_sepQuadObj, gradient_sepQuadObj]
  congr 1
  abel

/-- Every coordinate `i` satisfies `sgn(∇_i f(x)) = x_i` when `0 < β_i < 1` and `x ∈ {-1, 1}^n`. -/
theorem sgmStep_sepQuadObj {β : Fin n → ℝ} (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binaryCube n) :
    sgmStep (sepQuadObj β) x = -x := by
  ext i
  change -(binarySign ((∇ (sepQuadObj β) x) i)) = -(x i)
  rw [gradient_sepQuadObj]
  have hval : (x + WithLp.toLp 2 β) i = x i + β i := rfl
  rw [hval]
  congr 1
  rcases mem_binaryCube_iff.mp hx i with h1 | hm1
  · rw [h1, binarySign_of_nonneg (by linarith [hβ_pos i])]
  · rw [hm1, binarySign_of_neg (by linarith [hβ_lt i])]

/-- Even SGM iterates on `sepQuadObj β` stay at `x₀`. -/
theorem sgmIter_sepQuad_even {β : Fin n → ℝ} (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ binaryCube n) (m : ℕ) :
    sgmIter (sepQuadObj β) x₀ (2 * m) = x₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ, sgmIter_succ, sgmIter_succ, ih]
      rw [sgmStep_sepQuadObj hβ_pos hβ_lt hx₀,
        sgmStep_sepQuadObj hβ_pos hβ_lt (neg_mem_binaryCube hx₀), neg_neg]

/-- Odd SGM iterates on `sepQuadObj β` stay at `-x₀`. -/
theorem sgmIter_sepQuad_odd {β : Fin n → ℝ} (hβ_pos : ∀ i, 0 < β i) (hβ_lt : ∀ i, β i < 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ binaryCube n) (m : ℕ) :
    sgmIter (sepQuadObj β) x₀ (2 * m + 1) = -x₀ := by
  rw [sgmIter_succ, sgmIter_sepQuad_even hβ_pos hβ_lt hx₀ m,
    sgmStep_sepQuadObj hβ_pos hβ_lt hx₀]

/-- **Lemma 1 (1)**: When `n > 0` and `0 < β_i < 1` for all `i`, starting from any
`x₀ ∈ {-1, 1}^n`, SGM alternates between `x₀` and `-x₀` (`x^{k+1} = -x^k ≠ x^k`) and never
converges. -/
theorem sgmIter_sepQuad_divergent (hn : 0 < n) {β : Fin n → ℝ} (hβ_pos : ∀ i, 0 < β i)
    (hβ_lt : ∀ i, β i < 1) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ binaryCube n) :
    (∀ k, sgmIter (sepQuadObj β) x₀ (k + 1) = -sgmIter (sepQuadObj β) x₀ k) ∧
      (∀ k, sgmIter (sepQuadObj β) x₀ (k + 1) ≠ sgmIter (sepQuadObj β) x₀ k) ∧
      ¬ ∃ y : EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (sgmIter (sepQuadObj β) x₀) Filter.atTop (nhds y) := by
  have hstep : ∀ k, sgmIter (sepQuadObj β) x₀ (k + 1) = -sgmIter (sepQuadObj β) x₀ k := by
    intro k
    rw [sgmIter_succ]
    exact sgmStep_sepQuadObj hβ_pos hβ_lt (sgmIter_mem_binaryCube (sepQuadObj β) hx₀ k)
  have hne : ∀ x ∈ binaryCube n, -x ≠ x := by
    intro x hx heq
    let i0 : Fin n := ⟨0, hn⟩
    have hi : (-x) i0 = x i0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) heq
    rcases mem_binaryCube_iff.mp hx i0 with h | h <;>
      · change -(x i0) = x i0 at hi
        rw [h] at hi
        norm_num at hi
  refine ⟨hstep, fun k ↦ ?_, ?_⟩
  · rw [hstep k]
    exact hne _ (sgmIter_mem_binaryCube (sepQuadObj β) hx₀ k)
  · rintro ⟨y, hy⟩
    have heven : Filter.Tendsto (fun m ↦ sgmIter (sepQuadObj β) x₀ (2 * m))
        Filter.atTop (nhds y) :=
      hy.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    have hodd : Filter.Tendsto (fun m ↦ sgmIter (sepQuadObj β) x₀ (2 * m + 1))
        Filter.atTop (nhds y) :=
      hy.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    have heven' : Filter.Tendsto (fun _ : ℕ ↦ x₀) Filter.atTop (nhds y) := by
      simpa only [sgmIter_sepQuad_even hβ_pos hβ_lt hx₀] using heven
    have hodd' : Filter.Tendsto (fun _ : ℕ ↦ -x₀) Filter.atTop (nhds y) := by
      simpa only [sgmIter_sepQuad_odd hβ_pos hβ_lt hx₀] using hodd
    have hx_eq : x₀ = y := tendsto_const_nhds_iff.mp heven'
    have hnx_eq : -x₀ = y := tendsto_const_nhds_iff.mp hodd'
    exact hne x₀ hx₀ (hnx_eq.trans hx_eq.symm)

/-- Under the hypotheses of Lemma 1 (`0 < β_i`, `0 < ε < β = min_i β_i`, `α₁ = α₂ = 1`,
`L₁ = L₂ = 1 + ε`), the positive principal set is `{i | x_i = 1}` and the negative principal set
is empty, so one unconstrained DPCD step maps every `x ∈ {-1, 1}^n` directly to `(-1, ..., -1)`. -/
theorem dpcdStep_sepQuadObj {β : Fin n → ℝ} (hβ_pos : ∀ i, 0 < β i)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ∀ i, ε < β i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binaryCube n) :
    dpcdStep (sepQuadObj β) none (1 + ε) (1 + ε) 1 1 x = allNegOnes n := by
  have hpos : posPrincipalSet (sepQuadObj β) (1 + ε) 1 x = Finset.univ.filter fun i ↦ x i = 1 := by
    ext i
    simp only [mem_posPrincipalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      gradient_sepQuadObj, one_mul]
    have hval : (x + WithLp.toLp 2 β) i = x i + β i := rfl
    rw [hval]
    constructor
    · rintro ⟨_, hx1⟩; exact hx1
    · intro hx1; exact ⟨by rw [hx1]; linarith [hε_lt i], hx1⟩
  have hneg : negPrincipalSet (sepQuadObj β) (1 + ε) 1 x = ∅ := by
    ext i
    simp only [mem_negPrincipalSet, Finset.notMem_empty, iff_false, not_and,
      gradient_sepQuadObj, one_mul]
    intro hlt hx_m1
    have hval : (x + WithLp.toLp 2 β) i = x i + β i := rfl
    rw [hval, hx_m1] at hlt
    linarith [hβ_pos i, hε_pos]
  ext i
  rw [dpcdStep_apply]
  change (if i ∈ posPrincipalSet (sepQuadObj β) (1 + ε) 1 x ∪
      negPrincipalSet (sepQuadObj β) (1 + ε) 1 x then -x i else x i) = -1
  simp only [hpos, hneg, Finset.union_empty, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases mem_binaryCube_iff.mp hx i with h1 | hm1
  · simp [h1]
  · simp [hm1]
    norm_num

/-- The point `(-1, ..., -1)` is the unique global minimizer of `sepQuadObj β` on `{-1, 1}^n`
whenever `0 < β_i` for all `i`. -/
theorem allNegOnes_isMinOn_sepQuadObj {β : Fin n → ℝ} (hβ_pos : ∀ i, 0 < β i) :
    IsMinOn (sepQuadObj β) (binaryCube n) (allNegOnes n) ∧
      ∀ x ∈ binaryCube n, sepQuadObj β x ≤ sepQuadObj β (allNegOnes n) → x = allNegOnes n := by
  have hcoord : ∀ i (v : ℝ), v = 1 ∨ v = -1 → (-1 + β i) ^ 2 ≤ (v + β i) ^ 2 := by
    intro i v hv
    rcases hv with rfl | rfl
    · nlinarith [hβ_pos i]
    · exact le_rfl
  constructor
  · intro x hx
    rw [Set.mem_ofPred_eq]
    simp only [sepQuadObj, allNegOnes_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
    exact hcoord i (x i) (mem_binaryCube_iff.mp hx i)
  · intro x hx hle
    simp only [sepQuadObj, allNegOnes_apply] at hle
    have hsum_le : ∑ i : Fin n, (x i + β i) ^ 2 ≤ ∑ i : Fin n, (-1 + β i) ^ 2 := by linarith
    ext i
    rw [allNegOnes_apply]
    rcases mem_binaryCube_iff.mp hx i with h1 | hm1
    · exfalso
      have hstrict : (-1 + β i) ^ 2 < (x i + β i) ^ 2 := by
        rw [h1]; nlinarith [hβ_pos i]
      have hsum_lt : ∑ j : Fin n, (-1 + β j) ^ 2 < ∑ j : Fin n, (x j + β j) ^ 2 :=
        Finset.sum_lt_sum (fun j _ ↦ hcoord j (x j) (mem_binaryCube_iff.mp hx j))
          ⟨i, Finset.mem_univ i, hstrict⟩
      linarith
    · exact hm1

/-- **Lemma 1 (2)**: With `α₁ = α₂ = 1`, `L₁ = L₂ = 1 + ε`, and `0 < ε < min_i β_i`
(`0 < β_i`), DPCD converges to the global minimizer `(-1, ..., -1)` in a single update step
(`k ≥ 1`) from every initial point `x₀ ∈ {-1, 1}^n`. -/
theorem dpcdIter_sepQuad_converges (hn : 0 < n) {β : Fin n → ℝ} (hβ_pos : ∀ i, 0 < β i)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < (Finset.univ : Finset (Fin n)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) β)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ binaryCube n) :
    ∀ k ≥ 1, dpcdIter (sepQuadObj β) none (1 + ε) (1 + ε) 1 1 x₀ k = allNegOnes n ∧
      IsMinOn (sepQuadObj β) (binaryCube n)
        (dpcdIter (sepQuadObj β) none (1 + ε) (1 + ε) 1 1 x₀ k) := by
  have hε_i : ∀ i : Fin n, ε < β i := fun i ↦
    lt_of_lt_of_le hε_lt (Finset.inf'_le β (Finset.mem_univ i))
  have hmin := (allNegOnes_isMinOn_sepQuadObj hβ_pos).1
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
      simp only [zero_add, dpcdIter_zero, dpcdIter_succ]
      rw [dpcdStep_sepQuadObj hβ_pos hε_pos hε_i hx₀]
      exact ⟨rfl, hmin⟩
  | succ m ih =>
      rw [dpcdIter_succ, (ih (Nat.le_add_left 1 m)).1]
      rw [dpcdStep_sepQuadObj hβ_pos hε_pos hε_i (allNegOnes_mem_binaryCube n)]
      exact ⟨rfl, hmin⟩

/-- **Lemma 1** (combined statement): When `n > 0` and `0 < β_i < 1`,
for every initial point `x₀ ∈ {-1, 1}^n`: (1) SGM diverges by oscillating between `x₀` and `-x₀`,
and (2) with `α₁ = α₂ = 1`, `L₁ = L₂ = 1 + ε` and `0 < ε < min_i β_i`, DPCD converges to the
global minimizer in one step. -/
theorem lemma1_sgm_vs_dpcd (hn : 0 < n) {β : Fin n → ℝ} (hβ_pos : ∀ i, 0 < β i)
    (hβ_lt : ∀ i, β i < 1) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < (Finset.univ : Finset (Fin n)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) β)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ binaryCube n) :
    ((∀ k, sgmIter (sepQuadObj β) x₀ (k + 1) = -sgmIter (sepQuadObj β) x₀ k) ∧
      (∀ k, sgmIter (sepQuadObj β) x₀ (k + 1) ≠ sgmIter (sepQuadObj β) x₀ k) ∧
      ¬ ∃ y : EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (sgmIter (sepQuadObj β) x₀) Filter.atTop (nhds y)) ∧
      (∀ k ≥ 1, dpcdIter (sepQuadObj β) none (1 + ε) (1 + ε) 1 1 x₀ k = allNegOnes n ∧
        IsMinOn (sepQuadObj β) (binaryCube n)
          (dpcdIter (sepQuadObj β) none (1 + ε) (1 + ε) 1 1 x₀ k)) :=
  ⟨sgmIter_sepQuad_divergent hn hβ_pos hβ_lt hx₀,
    dpcdIter_sepQuad_converges hn hβ_pos hε_pos hε_lt hx₀⟩

/-- Concrete 2-dimensional witness (`n = 2`, `β = (1/2, 1/2)`, `ε = 1/4`, `x₀ = (1, -1)`):
DPCD reaches `(-1, -1)` in 1 step while SGM oscillates forever between `(1, -1)` and `(-1, 1)`. -/
theorem sepQuad_fin2_example :
    let β : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    dpcdIter (sepQuadObj β) none (5 / 4) (5 / 4) 1 1 x₀ 1 = allNegOnes 2 ∧
      sgmIter (sepQuadObj β) x₀ 1 = WithLp.toLp 2 ![-1, 1] ∧
      sgmIter (sepQuadObj β) x₀ 2 = x₀ := by
  intro β x₀
  have hβ_pos : ∀ i : Fin 2, 0 < β i := fun _ ↦ by norm_num [β]
  have hβ_lt : ∀ i : Fin 2, β i < 1 := fun _ ↦ by norm_num [β]
  have hx₀ : x₀ ∈ binaryCube 2 := by
    intro i
    fin_cases i <;> simp [x₀]
  have hε_lt : (1 / 4 : ℝ) < (Finset.univ : Finset (Fin 2)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨0⟩) β := by
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    norm_num [β]
  have hdpcd := dpcdIter_sepQuad_converges (n := 2) (by norm_num) hβ_pos
    (by norm_num : (0 : ℝ) < 1 / 4) hε_lt hx₀ 1 le_rfl
  norm_num at hdpcd
  refine ⟨hdpcd.1, ?_, ?_⟩
  · rw [sgmIter_succ, sgmIter_zero, sgmStep_sepQuadObj hβ_pos hβ_lt hx₀]
    ext i
    fin_cases i <;> simp [x₀]
  · simpa using sgmIter_sepQuad_even hβ_pos hβ_lt hx₀ 1

end LemmaExample

end Papers.arxiv_1909_07079
