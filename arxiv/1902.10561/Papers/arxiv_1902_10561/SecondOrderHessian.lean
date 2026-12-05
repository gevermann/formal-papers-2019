module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Roy, Geetanjali Panda, "Expansion
   of Generalized Hukuhara Differentiable Interval Valued Function", arXiv:1902.10561,
   https://arxiv.org/abs/1902.10561. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_10561.Preliminaries
public import Papers.arxiv_1902_10561.MultivariateCalculus
public import PaperLib.Analysis.IntervalCalculus.Multivariate
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Partial gH-Derivatives, Interval Hessian, and Example 1

This module formalizes Proposition 1 (`main.tex`, lines 480–493), the interval Hessian matrix,
and Example 1 (`main.tex`, lines 479–516) of Priyanka Roy and Geetanjali Panda, *"Expansion of
Generalized Hukuhara Differentiable Interval Valued Function"*, `arXiv:1902.10561`.

## Main declarations

* `HasIntervalSecondPartialDerivAt`, `intervalSecondPartial`, `intervalHessian`: second-order
  partial gH-derivatives $\frac{\partial^2 \hat{f}}{\partial x_j \partial x_i}$ and interval
  Hessian matrix $\nabla^2 \hat{f}(x)$.
* `prop1_part1`, `prop1_part1_eq`, `prop1_part2_counterexample`,
  `prop1_part2_repaired_direct`, `prop1_part2_repaired_same_sign`,
  `prop1_part2_repaired_opposite_sign`: endpoint characterizations of second-order partial
  gH-derivatives (Proposition 1).
* `example1Func`, `example1Func_quadrant_I`, `example1Func_quadrant_II`,
  `example1Func_quadrant_III`, `example1Func_quadrant_IV`,
  `example1Func_mu_monotonic_third_quadrant`, `example1Func_hessian_at_neg_one`: explicit
  quadrant formulas and Hessian at $(-1, -1)$ for $\hat{f}(x_1, x_2) = [1, 2] x_1^3 e^{[1, 2] x_2}$.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`):
  * Proposition 1 (`main.tex`, lines 480–493) -> `HasIntervalSecondPartialDerivAt`,
    `intervalSecondPartial`, `prop1_part1`, `prop1_part2_counterexample`,
    `prop1_part2_repaired_direct`, `prop1_part2_repaired_same_sign`,
    `prop1_part2_repaired_opposite_sign`
  * Example 1 -> `intervalHessian`, `example1Func`, `example1Func_quadrant_I`–`IV`,
    `example1Func_mu_monotonic_third_quadrant`, `example1Func_hessian_at_neg_one`

## Formalization Notes

* Proposition 1(2) (`main.tex`, lines 486–490) omits the $\mu$-monotonicity orientation of
  $\hat{f}$ with respect to $x_i$, reversing the endpoint interval when $\hat{f}$ is
  $\mu$-decreasing with respect to $x_i$; see `prop1_part2_counterexample` and
  `prop1_part2_repaired_same_sign` / `prop1_part2_repaired_opposite_sign`.
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

/-- Second-order partial gH-derivative predicate:
$\frac{\partial^2 \hat{f}(x)}{\partial x_j \partial x_i} = \hat{g}$, i.e., the $j$-th partial
gH-derivative of $y \mapsto \frac{\partial \hat{f}(y)}{\partial x_i}$ at $x$ equals $\hat{g}$. -/
def HasIntervalSecondPartialDerivAt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (g : NonemptyInterval ℝ) (j i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasIntervalPartialDerivAt (fun y ↦ intervalPartialDeriv F i y) g j x

/-- Definitional expansion of `HasIntervalSecondPartialDerivAt`. -/
theorem hasIntervalSecondPartialDerivAt_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (g : NonemptyInterval ℝ) (j i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasIntervalSecondPartialDerivAt F g j i x ↔
      HasIntervalPartialDerivAt (fun y ↦ intervalPartialDeriv F i y) g j x := Iff.rfl

/-- The second-order partial gH-derivative
$\frac{\partial^2 \hat{f}(x)}{\partial x_j \partial x_i}$. -/
@[expose] noncomputable def intervalSecondPartial {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (j i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : NonemptyInterval ℝ :=
  intervalPartialDeriv (fun y ↦ intervalPartialDeriv F i y) j x

/-- Definitional expansion of `intervalSecondPartial`. -/
theorem intervalSecondPartial_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (j i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    intervalSecondPartial F j i x =
      intervalPartialDeriv (fun y ↦ intervalPartialDeriv F i y) j x := rfl

/-- The interval Hessian matrix $\nabla^2 \hat{f}(x)$ (line 498), whose $(i, j)$ entry is
$\frac{\partial^2 \hat{f}(x)}{\partial x_i \partial x_j}$. -/
@[expose] noncomputable def intervalHessian {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ) :=
  Matrix.of fun i j ↦ intervalSecondPartial F i j x

/-- Component evaluation of `intervalHessian`. -/
@[simp]
theorem intervalHessian_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    intervalHessian F x i j = intervalSecondPartial F i j x := rfl

/-- **Proposition 1(1) (`main.tex`, lines 482–485)**. -/
theorem prop1_part1 {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {i j : Fin n} {x : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ∈ 𝓝 x) {d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℝ} {d2₁ d2₂ : ℝ}
    (hd₁ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).fst) (d₁ y) 0)
    (hd₂ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).snd) (d₂ y) 0)
    (hdd₁ : HasDerivAt (fun t : ℝ ↦ d₁ (coordShift x j t)) d2₁ 0)
    (hdd₂ : HasDerivAt (fun t : ℝ ↦ d₂ (coordShift x j t)) d2₂ 0) :
    HasIntervalSecondPartialDerivAt F (unordered d2₁ d2₂) j i x := by
  have hbase : HasMarkovDerivAt (fun t : ℝ ↦ unordered (d₁ (coordShift x j t))
      (d₂ (coordShift x j t))) (unordered d2₁ d2₂) 0 :=
    HasMarkovDerivAt.of_unordered_endpoints hdd₁ hdd₂
  have hcont : Continuous (fun t : ℝ ↦ coordShift x j t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_U : ∀ᶠ t : ℝ in 𝓝 0, coordShift x j t ∈ U :=
    (hcont.tendsto' 0 x (coordShift_zero x j)) hU
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [hev_U] with t ht
  exact (thm3_1_part1_eq (hd₁ _ ht) (hd₂ _ ht)).symm

/-- Value form of **Proposition 1(1)**. -/
theorem prop1_part1_eq {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {i j : Fin n} {x : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ∈ 𝓝 x) {d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℝ} {d2₁ d2₂ : ℝ}
    (hd₁ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).fst) (d₁ y) 0)
    (hd₂ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).snd) (d₂ y) 0)
    (hdd₁ : HasDerivAt (fun t : ℝ ↦ d₁ (coordShift x j t)) d2₁ 0)
    (hdd₂ : HasDerivAt (fun t : ℝ ↦ d₂ (coordShift x j t)) d2₂ 0) :
    intervalSecondPartial F j i x = unordered d2₁ d2₂ :=
  (prop1_part1 hU hd₁ hd₂ hdd₁ hdd₂).intervalPartialDeriv

/-- **Counterexample to Proposition 1(2) (`main.tex`, lines 486–490)**: for
$\hat{f}(x) = [-x_0^2, 0]$ on $\mathbb{R}^1$ at $x = -1$, $\frac{\partial \hat{f}}{\partial x_0}$
is $\mu$-decreasing with respect to $x_0$ on $\{y \mid y_0 < 0\} \in \mathcal{N}(-1)$ and
$\frac{\partial^2 \hat{f}(-1)}{\partial x_0^2} = [-2, 0]$ exists, yet
$\frac{\partial^2 \underline{f}(-1)}{\partial x_0^2} = -2 < 0 =
\frac{\partial^2 \overline{f}(-1)}{\partial x_0^2}$, so the paper's $\mu$-decreasing formula
$\left[\frac{\partial^2 \overline{f}}{\partial x_0^2},
\frac{\partial^2 \underline{f}}{\partial x_0^2}\right] = [0, -2]$ is inverted. -/
theorem prop1_part2_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ) (g : NonemptyInterval ℝ)
      (x : EuclideanSpace ℝ (Fin 1)) (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (d1_fst d1_snd : EuclideanSpace ℝ (Fin 1) → ℝ) (d2_fst d2_snd : ℝ),
      Ω ∈ 𝓝 x ∧
      (∀ y ∈ Ω, IntervalPartialDifferentiableAt F 0 y) ∧
      (∀ y ∈ Ω, HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).fst) (d1_fst y) 0) ∧
      (∀ y ∈ Ω, HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).snd) (d1_snd y) 0) ∧
      HasDerivAt (fun t : ℝ ↦ d1_fst (coordShift x 0 t)) d2_fst 0 ∧
      HasDerivAt (fun t : ℝ ↦ d1_snd (coordShift x 0 t)) d2_snd 0 ∧
      HasIntervalSecondPartialDerivAt F g 0 0 x ∧
      IsCompMuDecreasingOn (fun y ↦ intervalPartialDeriv F 0 y) 0 Ω ∧
      d2_fst < d2_snd ∧ g.fst ≠ d2_snd ∧ g.snd ≠ d2_fst := by
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ ⟨(-(y 0 ^ 2), 0), by nlinarith [sq_nonneg (y 0)]⟩
  let x : EuclideanSpace ℝ (Fin 1) := !₂[(-1 : ℝ)]
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 < 0}
  let d1_fst : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -2 * y 0
  let d1_snd : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  have hΩ_open : IsOpen Ω := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    continuous_const
  have hxΩ : x ∈ Ω := by simp [Ω, x]
  have h1_all : ∀ y : EuclideanSpace ℝ (Fin 1),
      HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).fst) (d1_fst y) 0 := by
    intro y
    have hd := (((hasDerivAt_id (0 : ℝ)).const_add (y 0)).fun_pow 2).fun_neg
    simpa [F, d1_fst, coordShift_def] using hd.congr_deriv (by norm_num)
  have h2_all : ∀ y : EuclideanSpace ℝ (Fin 1),
      HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).snd) (d1_snd y) 0 :=
    fun _ ↦ hasDerivAt_const 0 0
  have hp_diff : ∀ y ∈ Ω, IntervalPartialDifferentiableAt F 0 y :=
    fun y _ ↦ ⟨_, thm3_1_part1 (h1_all y) (h2_all y)⟩
  have hp_all : ∀ y : EuclideanSpace ℝ (Fin 1),
      intervalPartialDeriv F 0 y = unordered (d1_fst y) (d1_snd y) :=
    fun y ↦ thm3_1_part1_eq (h1_all y) (h2_all y)
  have hp_Ω : ∀ (y : EuclideanSpace ℝ (Fin 1)) (hy : y ∈ Ω), intervalPartialDeriv F 0 y =
      ⟨(0, -2 * y 0), by have hy0 : y 0 < 0 := hy; linarith⟩ := by
    intro y hy
    rw [hp_all y]
    have hy0 : y 0 < 0 := hy
    exact unordered_of_ge (by dsimp [d1_fst, d1_snd]; linarith)
  have hdec : IsCompMuDecreasingOn (fun y ↦ intervalPartialDeriv F 0 y) 0 Ω := by
    rw [isCompMuDecreasingOn_iff]
    intro y h hy hyh hh
    rw [hp_Ω y hy, hp_Ω _ hyh]
    simp only [intervalSpread_def, coordShift_apply_same]
    linarith
  have hd2_1 : HasDerivAt (fun t : ℝ ↦ d1_fst (coordShift x 0 t)) (-2) 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul (-2)
    simpa [d1_fst, coordShift_def, x] using hd.congr_deriv (by norm_num)
  have hd2_2 : HasDerivAt (fun t : ℝ ↦ d1_snd (coordShift x 0 t)) 0 0 := hasDerivAt_const 0 0
  let g : NonemptyInterval ℝ := ⟨(-2, 0), by norm_num⟩
  have h2nd : HasIntervalSecondPartialDerivAt F g 0 0 x := by
    have hu := HasMarkovDerivAt.of_unordered_endpoints hd2_1 hd2_2
    have hcongr : (fun t : ℝ ↦ intervalPartialDeriv F 0 (coordShift x 0 t)) =
        fun t : ℝ ↦ unordered (d1_fst (coordShift x 0 t)) (d1_snd (coordShift x 0 t)) :=
      funext fun t ↦ hp_all _
    have hg_eq : unordered (-2 : ℝ) 0 = g := unordered_of_le (by norm_num)
    rw [hasIntervalSecondPartialDerivAt_def, hasIntervalPartialDerivAt_def,
      hasMarkovLineDerivAt_def]
    change HasMarkovDerivAt (fun t : ℝ ↦ intervalPartialDeriv F 0 (coordShift x 0 t)) g 0
    rw [hcongr, ← hg_eq]; exact hu
  exact ⟨F, g, x, Ω, d1_fst, d1_snd, -2, 0, hΩ_open.mem_nhds hxΩ, hp_diff,
    fun y _ ↦ h1_all y, fun y _ ↦ h2_all y, hd2_1, hd2_2, h2nd, hdec,
    by norm_num, by norm_num [g], by norm_num [g]⟩

/-- **Repaired Proposition 1(2) (direct form)**: applying Theorem 3.1(2)(b) to
$\frac{\partial \hat{f}}{\partial x_i}$ gives the exact ordered endpoints of
$\frac{\partial^2 \hat{f}(x)}{\partial x_j \partial x_i}$ in terms of
$\left(\frac{\partial \hat{f}}{\partial x_i}\right)_{\mathrm{fst}}$ and
$\left(\frac{\partial \hat{f}}{\partial x_i}\right)_{\mathrm{snd}}$. -/
theorem prop1_part2_repaired_direct {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : NonemptyInterval ℝ} {i j : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ∈ 𝓝 x)
    (hg : HasIntervalSecondPartialDerivAt F g j i x) :
    (IsCompMuIncreasingOn (fun y ↦ intervalPartialDeriv F i y) j Ω →
      HasDerivAt (fun t : ℝ ↦ (intervalPartialDeriv F i (coordShift x j t)).fst) g.fst 0 ∧
      HasDerivAt (fun t : ℝ ↦ (intervalPartialDeriv F i (coordShift x j t)).snd) g.snd 0) ∧
    (IsCompMuDecreasingOn (fun y ↦ intervalPartialDeriv F i y) j Ω →
      HasDerivAt (fun t : ℝ ↦ (intervalPartialDeriv F i (coordShift x j t)).fst) g.snd 0 ∧
      HasDerivAt (fun t : ℝ ↦ (intervalPartialDeriv F i (coordShift x j t)).snd) g.fst 0) :=
  ⟨fun hinc ↦ thm3_1_part2b_increasing hΩ hg hinc,
   fun hdec ↦ thm3_1_part2b_decreasing hΩ hg hdec⟩

private lemma intervalPartialDeriv_eq_of_muInc {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {i : Fin n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hF_inc : IsCompMuIncreasingOn F i U)
    {d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd₁ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).fst) (d₁ y) 0)
    (hd₂ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).snd) (d₂ y) 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) (hyU : U ∈ 𝓝 y) :
    (intervalPartialDeriv F i y).fst = d₁ y ∧ (intervalPartialDeriv F i y).snd = d₂ y := by
  have hp := thm3_1_part1 (hd₁ y hy) (hd₂ y hy)
  obtain ⟨he1, he2⟩ := thm3_1_part2b_increasing hyU hp hF_inc
  exact ⟨by rw [hp.intervalPartialDeriv, ← (hd₁ y hy).unique he1],
    by rw [hp.intervalPartialDeriv, ← (hd₂ y hy).unique he2]⟩

private lemma intervalPartialDeriv_eq_of_muDec {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {i : Fin n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hF_dec : IsCompMuDecreasingOn F i U)
    {d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd₁ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).fst) (d₁ y) 0)
    (hd₂ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).snd) (d₂ y) 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) (hyU : U ∈ 𝓝 y) :
    (intervalPartialDeriv F i y).fst = d₂ y ∧ (intervalPartialDeriv F i y).snd = d₁ y := by
  have hp := thm3_1_part1 (hd₁ y hy) (hd₂ y hy)
  obtain ⟨he1, he2⟩ := thm3_1_part2b_decreasing hyU hp hF_dec
  exact ⟨by rw [hp.intervalPartialDeriv, ← (hd₂ y hy).unique he2],
    by rw [hp.intervalPartialDeriv, ← (hd₁ y hy).unique he1]⟩

/-- **Repaired Proposition 1(2) (same $\mu$-monotonicity orientation)**: when $\hat{f}$ is
$\mu$-increasing wrt $x_i$ and $\frac{\partial \hat{f}}{\partial x_i}$ is $\mu$-increasing wrt
$x_j$ (or both are $\mu$-decreasing) on an open neighborhood $U$ of $x$,
$\frac{\partial^2 \hat{f}(x)}{\partial x_j \partial x_i} =
\left[\frac{\partial^2 \underline{f}(x)}{\partial x_j \partial x_i},
\frac{\partial^2 \overline{f}(x)}{\partial x_j \partial x_i}\right]$. -/
theorem prop1_part2_repaired_same_sign {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : NonemptyInterval ℝ} {i j : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hxU : x ∈ U)
    {d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd₁ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).fst) (d₁ y) 0)
    (hd₂ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).snd) (d₂ y) 0)
    (hg : HasIntervalSecondPartialDerivAt F g j i x)
    (hsame : (IsCompMuIncreasingOn F i U ∧
        IsCompMuIncreasingOn (fun y ↦ intervalPartialDeriv F i y) j U) ∨
      (IsCompMuDecreasingOn F i U ∧
        IsCompMuDecreasingOn (fun y ↦ intervalPartialDeriv F i y) j U)) :
    HasDerivAt (fun t : ℝ ↦ d₁ (coordShift x j t)) g.fst 0 ∧
      HasDerivAt (fun t : ℝ ↦ d₂ (coordShift x j t)) g.snd 0 := by
  have hU : U ∈ 𝓝 x := hU_open.mem_nhds hxU
  have hcont : Continuous (fun t : ℝ ↦ coordShift x j t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_U : ∀ᶠ t : ℝ in 𝓝 0, coordShift x j t ∈ U :=
    (hcont.tendsto' 0 x (coordShift_zero x j)) hU
  rcases hsame with ⟨hF_inc, hG_inc⟩ | ⟨hF_dec, hG_dec⟩
  · obtain ⟨hdG1, hdG2⟩ := thm3_1_part2b_increasing hU hg hG_inc
    have hev_eq : ∀ᶠ t : ℝ in 𝓝 0,
        (intervalPartialDeriv F i (coordShift x j t)).fst = d₁ (coordShift x j t) ∧
        (intervalPartialDeriv F i (coordShift x j t)).snd = d₂ (coordShift x j t) := by
      filter_upwards [hev_U] with t ht
      exact intervalPartialDeriv_eq_of_muInc hF_inc hd₁ hd₂ ht (hU_open.mem_nhds ht)
    exact ⟨hdG1.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.1.symm),
      hdG2.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.2.symm)⟩
  · obtain ⟨hdG1, hdG2⟩ := thm3_1_part2b_decreasing hU hg hG_dec
    have hev_eq : ∀ᶠ t : ℝ in 𝓝 0,
        (intervalPartialDeriv F i (coordShift x j t)).fst = d₂ (coordShift x j t) ∧
        (intervalPartialDeriv F i (coordShift x j t)).snd = d₁ (coordShift x j t) := by
      filter_upwards [hev_U] with t ht
      exact intervalPartialDeriv_eq_of_muDec hF_dec hd₁ hd₂ ht (hU_open.mem_nhds ht)
    exact ⟨hdG2.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.2.symm),
      hdG1.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.1.symm)⟩

/-- **Repaired Proposition 1(2) (opposite $\mu$-monotonicity orientation)**: when $\hat{f}$ and
$\frac{\partial \hat{f}}{\partial x_i}$ have opposite $\mu$-monotonicity orientations on an open
neighborhood $U$ of $x$,
$\frac{\partial^2 \hat{f}(x)}{\partial x_j \partial x_i} =
\left[\frac{\partial^2 \overline{f}(x)}{\partial x_j \partial x_i},
\frac{\partial^2 \underline{f}(x)}{\partial x_j \partial x_i}\right]$. -/
theorem prop1_part2_repaired_opposite_sign {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : NonemptyInterval ℝ} {i j : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hxU : x ∈ U)
    {d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd₁ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).fst) (d₁ y) 0)
    (hd₂ : ∀ y ∈ U, HasDerivAt (fun t : ℝ ↦ (F (coordShift y i t)).snd) (d₂ y) 0)
    (hg : HasIntervalSecondPartialDerivAt F g j i x)
    (hopp : (IsCompMuIncreasingOn F i U ∧
        IsCompMuDecreasingOn (fun y ↦ intervalPartialDeriv F i y) j U) ∨
      (IsCompMuDecreasingOn F i U ∧
        IsCompMuIncreasingOn (fun y ↦ intervalPartialDeriv F i y) j U)) :
    HasDerivAt (fun t : ℝ ↦ d₂ (coordShift x j t)) g.fst 0 ∧
      HasDerivAt (fun t : ℝ ↦ d₁ (coordShift x j t)) g.snd 0 := by
  have hU : U ∈ 𝓝 x := hU_open.mem_nhds hxU
  have hcont : Continuous (fun t : ℝ ↦ coordShift x j t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_U : ∀ᶠ t : ℝ in 𝓝 0, coordShift x j t ∈ U :=
    (hcont.tendsto' 0 x (coordShift_zero x j)) hU
  rcases hopp with ⟨hF_inc, hG_dec⟩ | ⟨hF_dec, hG_inc⟩
  · obtain ⟨hdG1, hdG2⟩ := thm3_1_part2b_decreasing hU hg hG_dec
    have hev_eq : ∀ᶠ t : ℝ in 𝓝 0,
        (intervalPartialDeriv F i (coordShift x j t)).fst = d₁ (coordShift x j t) ∧
        (intervalPartialDeriv F i (coordShift x j t)).snd = d₂ (coordShift x j t) := by
      filter_upwards [hev_U] with t ht
      exact intervalPartialDeriv_eq_of_muInc hF_inc hd₁ hd₂ ht (hU_open.mem_nhds ht)
    exact ⟨hdG2.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.2.symm),
      hdG1.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.1.symm)⟩
  · obtain ⟨hdG1, hdG2⟩ := thm3_1_part2b_increasing hU hg hG_inc
    have hev_eq : ∀ᶠ t : ℝ in 𝓝 0,
        (intervalPartialDeriv F i (coordShift x j t)).fst = d₂ (coordShift x j t) ∧
        (intervalPartialDeriv F i (coordShift x j t)).snd = d₁ (coordShift x j t) := by
      filter_upwards [hev_U] with t ht
      exact intervalPartialDeriv_eq_of_muDec hF_dec hd₁ hd₂ ht (hU_open.mem_nhds ht)
    exact ⟨hdG1.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.1.symm),
      hdG2.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.2.symm)⟩

/-! ### Example 1: Quadrant expansion and Hessian at $(-1, -1)$ -/

/-- **Example 1 (`main.tex`, line 500)**:
$\hat{f}(x_1, x_2) = [1, 2] x_1^3 e^{[1, 2] x_2}$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def example1Func (x : EuclideanSpace ℝ (Fin 2)) : NonemptyInterval ℝ :=
  ((x 0 ^ 3) • (⟨(1, 2), by norm_num⟩ : NonemptyInterval ℝ)) *
    intervalExp (⟨(1, 2), by norm_num⟩ : NonemptyInterval ℝ) (x 1)

/-- Definitional expansion of `example1Func`. -/
theorem example1Func_def (x : EuclideanSpace ℝ (Fin 2)) :
    example1Func x =
      ((x 0 ^ 3) • (⟨(1, 2), by norm_num⟩ : NonemptyInterval ℝ)) *
        intervalExp (⟨(1, 2), by norm_num⟩ : NonemptyInterval ℝ) (x 1) := rfl

private lemma mul_of_nonneg_right_endpoints {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂)
    (hb0 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    (⟨(a₁, a₂), ha⟩ : NonemptyInterval ℝ) * ⟨(b₁, b₂), hb⟩ =
      ⟨(min (a₁ * b₁) (a₁ * b₂), max (a₂ * b₁) (a₂ * b₂)),
        le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_right ha hb0)
          (le_max_left _ _))⟩ := by
  ext
  · simp only [fst_mul_eq]
    rw [min_eq_left (min_le_min (mul_le_mul_of_nonneg_right ha hb0)
      (mul_le_mul_of_nonneg_right ha (hb0.trans hb)))]
  · simp only [snd_mul_eq]
    rw [max_eq_right (max_le_max (mul_le_mul_of_nonneg_right ha hb0)
      (mul_le_mul_of_nonneg_right ha (hb0.trans hb)))]

theorem two_exp_neg_two_ge_exp_neg_one :
    -2 * Real.exp (-1) ≤ -4 * Real.exp (-2) := by
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have he_gt : 2 < Real.exp 1 := by nlinarith
  have hrel : Real.exp (-1) = Real.exp 1 * Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-2)]

/-- **Example 1, Quadrant I ($x_1 \ge 0, x_2 \ge 0$, line 502)**:
$\hat{f}(x_1, x_2) = [x_1^3 e^{x_2}, 2 x_1^3 e^{2 x_2}]$. -/
theorem example1Func_quadrant_I {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    example1Func x =
      ⟨(x 0 ^ 3 * Real.exp (x 1), 2 * x 0 ^ 3 * Real.exp (2 * x 1)), by
        have h3 : 0 ≤ x 0 ^ 3 := pow_nonneg hx0 3
        have hexp : Real.exp (x 1) ≤ Real.exp (2 * x 1) := Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (x 1)]⟩ := by
  have hx3 : 0 ≤ x 0 ^ 3 := pow_nonneg hx0 3
  have hexp : Real.exp (x 1) ≤ Real.exp (2 * x 1) := Real.exp_le_exp.mpr (by linarith)
  rw [example1Func_def, smul_of_nonneg hx3, intervalExp_of_nonneg _ hx1]
  rw [mul_of_nonneg_right_endpoints (by linarith) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num) hx1))]
  ext
  · change min (x 0 ^ 3 * 1 * Real.exp (x 1 * 1)) (x 0 ^ 3 * 1 * Real.exp (x 1 * 2)) = _
    simp only [mul_one]
    rw [show x 1 * 2 = 2 * x 1 by ring, min_eq_left (mul_le_mul_of_nonneg_left hexp hx3)]
  · change max (x 0 ^ 3 * 2 * Real.exp (x 1 * 1)) (x 0 ^ 3 * 2 * Real.exp (x 1 * 2)) = _
    simp only [mul_one]
    rw [show x 1 * 2 = 2 * x 1 by ring, max_eq_right (mul_le_mul_of_nonneg_left hexp (by linarith))]
    ring

/-- **Example 1, Quadrant II ($x_1 \le 0, x_2 \ge 0$, line 503)**:
$\hat{f}(x_1, x_2) = [2 x_1^3 e^{2 x_2}, x_1^3 e^{x_2}]$. -/
theorem example1Func_quadrant_II {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≤ 0) (hx1 : 0 ≤ x 1) :
    example1Func x =
      ⟨(2 * x 0 ^ 3 * Real.exp (2 * x 1), x 0 ^ 3 * Real.exp (x 1)), by
        have h3 : x 0 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx0
        have hexp : Real.exp (x 1) ≤ Real.exp (2 * x 1) := Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (x 1)]⟩ := by
  have hx3 : x 0 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx0
  have hexp : Real.exp (x 1) ≤ Real.exp (2 * x 1) := Real.exp_le_exp.mpr (by linarith)
  rw [example1Func_def, smul_of_nonpos hx3, intervalExp_of_nonneg _ hx1]
  rw [mul_of_nonneg_right_endpoints (by linarith) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num) hx1))]
  ext
  · change min (x 0 ^ 3 * 2 * Real.exp (x 1 * 1)) (x 0 ^ 3 * 2 * Real.exp (x 1 * 2)) = _
    simp only [mul_one]
    rw [show x 1 * 2 = 2 * x 1 by ring, min_eq_right (mul_le_mul_of_nonpos_left hexp (by linarith))]
    ring
  · change max (x 0 ^ 3 * 1 * Real.exp (x 1 * 1)) (x 0 ^ 3 * 1 * Real.exp (x 1 * 2)) = _
    simp only [mul_one]
    rw [show x 1 * 2 = 2 * x 1 by ring, max_eq_left (mul_le_mul_of_nonpos_left hexp hx3)]

/-- **Example 1, Quadrant III ($x_1 \le 0, x_2 \le 0$, line 504)**:
$\hat{f}(x_1, x_2) = [2 x_1^3 e^{x_2}, x_1^3 e^{2 x_2}]$. -/
theorem example1Func_quadrant_III {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≤ 0) (hx1 : x 1 ≤ 0) :
    example1Func x =
      ⟨(2 * x 0 ^ 3 * Real.exp (x 1), x 0 ^ 3 * Real.exp (2 * x 1)), by
        have h3 : x 0 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx0
        have hexp : Real.exp (2 * x 1) ≤ Real.exp (x 1) := Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (2 * x 1)]⟩ := by
  have hx3 : x 0 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx0
  have hexp : Real.exp (2 * x 1) ≤ Real.exp (x 1) := Real.exp_le_exp.mpr (by linarith)
  rw [example1Func_def, smul_of_nonpos hx3, intervalExp_of_nonpos _ hx1]
  rw [mul_of_nonneg_right_endpoints (by linarith) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by norm_num) hx1))]
  ext
  · change min (x 0 ^ 3 * 2 * Real.exp (x 1 * 2)) (x 0 ^ 3 * 2 * Real.exp (x 1 * 1)) = _
    simp only [mul_one]
    rw [show x 1 * 2 = 2 * x 1 by ring, min_eq_right (mul_le_mul_of_nonpos_left hexp (by linarith))]
    ring
  · change max (x 0 ^ 3 * 1 * Real.exp (x 1 * 2)) (x 0 ^ 3 * 1 * Real.exp (x 1 * 1)) = _
    simp only [mul_one]
    rw [show x 1 * 2 = 2 * x 1 by ring, max_eq_left (mul_le_mul_of_nonpos_left hexp hx3)]

/-- **Example 1, Quadrant IV ($x_1 \ge 0, x_2 \le 0$, line 505)**:
$\hat{f}(x_1, x_2) = [x_1^3 e^{2 x_2}, 2 x_1^3 e^{x_2}]$. -/
theorem example1Func_quadrant_IV {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : x 1 ≤ 0) :
    example1Func x =
      ⟨(x 0 ^ 3 * Real.exp (2 * x 1), 2 * x 0 ^ 3 * Real.exp (x 1)), by
        have h3 : 0 ≤ x 0 ^ 3 := pow_nonneg hx0 3
        have hexp : Real.exp (2 * x 1) ≤ Real.exp (x 1) := Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (2 * x 1)]⟩ := by
  have hx3 : 0 ≤ x 0 ^ 3 := pow_nonneg hx0 3
  have hexp : Real.exp (2 * x 1) ≤ Real.exp (x 1) := Real.exp_le_exp.mpr (by linarith)
  rw [example1Func_def, smul_of_nonneg hx3, intervalExp_of_nonpos _ hx1]
  rw [mul_of_nonneg_right_endpoints (by linarith) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by norm_num) hx1))]
  ext
  · change min (x 0 ^ 3 * 1 * Real.exp (x 1 * 2)) (x 0 ^ 3 * 1 * Real.exp (x 1 * 1)) = _
    simp only [mul_one]
    rw [show x 1 * 2 = 2 * x 1 by ring, min_eq_left (mul_le_mul_of_nonneg_left hexp hx3)]
  · change max (x 0 ^ 3 * 2 * Real.exp (x 1 * 2)) (x 0 ^ 3 * 2 * Real.exp (x 1 * 1)) = _
    simp only [mul_one]
    rw [show x 1 * 2 = 2 * x 1 by ring, max_eq_right (mul_le_mul_of_nonneg_left hexp (by linarith))]
    ring

/-- **Example 1 ($\mu$-monotonicity on $x_1 \le 0, x_2 \le 0$, line 507)**:
$\hat{f}$ is $\mu$-decreasing with respect to $x_1$ and $\mu$-increasing with respect to $x_2$. -/
theorem example1Func_mu_monotonic_third_quadrant :
    IsCompMuDecreasingOn example1Func 0 {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0} ∧
    IsCompMuIncreasingOn example1Func 1 {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0} := by
  rw [isCompMuDecreasingOn_iff, isCompMuIncreasingOn_iff]
  refine ⟨fun x h hx hyh hh ↦ ?_, fun x h hx hyh hh ↦ ?_⟩
  · rw [example1Func_quadrant_III hx.1 hx.2, example1Func_quadrant_III hyh.1 hyh.2]
    simp only [intervalSpread_def, coordShift_apply_same,
      coordShift_apply_of_ne x (by decide : (1 : Fin 2) ≠ 0)]
    have hx0 : x 0 ≤ 0 := hx.1
    have hx1 : x 1 ≤ 0 := hx.2
    have hxh0 : x 0 + h ≤ 0 := by simpa [coordShift_apply_same] using hyh.1
    have hexp : Real.exp (2 * x 1) ≤ Real.exp (x 1) := Real.exp_le_exp.mpr (by linarith)
    have hcube : x 0 ^ 3 ≤ (x 0 + h) ^ 3 := by
      have hneg : (-(x 0 + h)) ^ 3 ≤ (-x 0) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    nlinarith [Real.exp_pos (x 1), hexp, hcube]
  · rw [example1Func_quadrant_III hx.1 hx.2, example1Func_quadrant_III hyh.1 hyh.2]
    simp only [intervalSpread_def, coordShift_apply_same,
      coordShift_apply_of_ne x (by decide : (0 : Fin 2) ≠ 1)]
    have hx0 : x 0 ≤ 0 := hx.1
    have hx1 : x 1 ≤ 0 := hx.2
    have hxh1 : x 1 + h ≤ 0 := by simpa [coordShift_apply_same] using hyh.2
    have h3 : x 0 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx0
    have hdiff : 2 * Real.exp (x 1) - Real.exp (2 * x 1) ≤
        2 * Real.exp (x 1 + h) - Real.exp (2 * (x 1 + h)) := by
      have h1 : Real.exp (x 1 + h) = Real.exp (x 1) * Real.exp h := Real.exp_add _ _
      have h2 : Real.exp (2 * (x 1 + h)) = Real.exp (2 * x 1) * (Real.exp h * Real.exp h) := by
        rw [show 2 * (x 1 + h) = 2 * x 1 + (h + h) by ring, Real.exp_add, Real.exp_add]
      have h2e : Real.exp (2 * x 1) = Real.exp (x 1) * Real.exp (x 1) := by
        rw [two_mul, Real.exp_add]
      have hex_le : Real.exp (x 1) ≤ 1 := Real.exp_le_one_iff.mpr hx1
      have hexh_le : Real.exp (x 1 + h) ≤ 1 := Real.exp_le_one_iff.mpr hxh1
      have heh : 1 ≤ Real.exp h := Real.one_le_exp hh.le
      rw [h1, h2]
      have hfac : (2 * (Real.exp (x 1) * Real.exp h) -
          Real.exp (2 * x 1) * (Real.exp h * Real.exp h)) -
          (2 * Real.exp (x 1) - Real.exp (2 * x 1)) =
          (Real.exp h - 1) * Real.exp (x 1) * (2 - Real.exp (x 1 + h) - Real.exp (x 1)) := by
        rw [h1, h2e]; ring
      have hpos_prod : 0 ≤ (Real.exp h - 1) * Real.exp (x 1) *
          (2 - Real.exp (x 1 + h) - Real.exp (x 1)) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr heh) (Real.exp_pos _).le) (by linarith)
      linarith
    nlinarith

/-- **Example 1, Hessian at $(-1, -1)$ (lines 511–515)**:
$\nabla^2 \hat{f}(-1, -1) = \begin{pmatrix} [-12 e^{-1}, -6 e^{-2}] & [6 e^{-2}, 6 e^{-1}] \\
[6 e^{-2}, 6 e^{-1}] & [-2 e^{-1}, -4 e^{-2}] \end{pmatrix}$. -/
theorem example1Func_hessian_at_neg_one :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), -1]
    intervalHessian example1Func x₀ 0 0 =
      ⟨(-12 * Real.exp (-1), -6 * Real.exp (-2)), by
        have h : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
        linarith [Real.exp_pos (-2)]⟩ ∧
    intervalHessian example1Func x₀ 0 1 =
      ⟨(6 * Real.exp (-2), 6 * Real.exp (-1)), by
        have h : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
        linarith⟩ ∧
    intervalHessian example1Func x₀ 1 0 =
      ⟨(6 * Real.exp (-2), 6 * Real.exp (-1)), by
        have h : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
        linarith⟩ ∧
    intervalHessian example1Func x₀ 1 1 =
      ⟨(-2 * Real.exp (-1), -4 * Real.exp (-2)), two_exp_neg_two_ge_exp_neg_one⟩ := by
  intro x₀
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 < 0 ∧ y 1 < 0}
  have hU_open : IsOpen U :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)
  have hU_nhds : U ∈ 𝓝 x₀ := hU_open.mem_nhds (by simp [U, x₀])
  have hp0 : ∀ y ∈ U, intervalPartialDeriv example1Func 0 y =
      unordered (6 * y 0 ^ 2 * Real.exp (y 1)) (3 * y 0 ^ 2 * Real.exp (2 * y 1)) := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ ↦ (example1Func (coordShift y 0 t)).fst)
        (6 * y 0 ^ 2 * Real.exp (y 1)) 0 := by
      have hev : ∀ᶠ t : ℝ in 𝓝 0,
          (example1Func (coordShift y 0 t)).fst = 2 * (y 0 + t) ^ 3 * Real.exp (y 1) := by
        have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 0 + t < 0 :=
          ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _))
            (Iio_mem_nhds hy.1)
        filter_upwards [hlt] with t ht
        rw [example1Func_quadrant_III (by simp [ht.le]) (by simp [hy.2.le])]
        simp
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * (y 0 + t) ^ 3 * Real.exp (y 1))
          (6 * y 0 ^ 2 * Real.exp (y 1)) 0 := by
        have hcube := (((hasDerivAt_id (0 : ℝ)).const_add (y 0)).pow 3).const_mul (2 : ℝ)
        simpa using (hcube.mul_const (Real.exp (y 1))).congr_deriv (by norm_num; ring)
      exact hd.congr_of_eventuallyEq hev
    have h2 : HasDerivAt (fun t : ℝ ↦ (example1Func (coordShift y 0 t)).snd)
        (3 * y 0 ^ 2 * Real.exp (2 * y 1)) 0 := by
      have hev : ∀ᶠ t : ℝ in 𝓝 0,
          (example1Func (coordShift y 0 t)).snd = (y 0 + t) ^ 3 * Real.exp (2 * y 1) := by
        have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 0 + t < 0 :=
          ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _))
            (Iio_mem_nhds hy.1)
        filter_upwards [hlt] with t ht
        rw [example1Func_quadrant_III (by simp [ht.le]) (by simp [hy.2.le])]
        simp
      have hd : HasDerivAt (fun t : ℝ ↦ (y 0 + t) ^ 3 * Real.exp (2 * y 1))
          (3 * y 0 ^ 2 * Real.exp (2 * y 1)) 0 := by
        have hcube := ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).pow 3
        simpa using (hcube.mul_const (Real.exp (2 * y 1))).congr_deriv (by norm_num)
      exact hd.congr_of_eventuallyEq hev
    exact thm3_1_part1_eq h1 h2
  have hp1 : ∀ y ∈ U, intervalPartialDeriv example1Func 1 y =
      unordered (2 * y 0 ^ 3 * Real.exp (y 1)) (2 * y 0 ^ 3 * Real.exp (2 * y 1)) := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ ↦ (example1Func (coordShift y 1 t)).fst)
        (2 * y 0 ^ 3 * Real.exp (y 1)) 0 := by
      have hev : ∀ᶠ t : ℝ in 𝓝 0,
          (example1Func (coordShift y 1 t)).fst = 2 * y 0 ^ 3 * Real.exp (y 1 + t) := by
        have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 1 + t < 0 :=
          ((continuous_const.add continuous_id).tendsto' 0 (y 1) (add_zero _))
            (Iio_mem_nhds hy.2)
        filter_upwards [hlt] with t ht
        rw [example1Func_quadrant_III (by simp [hy.1.le]) (by simp [ht.le])]
        simp
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * y 0 ^ 3 * Real.exp (y 1 + t))
          (2 * y 0 ^ 3 * Real.exp (y 1)) 0 := by
        have hexp := ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).exp
        simpa using hexp.const_mul (2 * y 0 ^ 3)
      exact hd.congr_of_eventuallyEq hev
    have h2 : HasDerivAt (fun t : ℝ ↦ (example1Func (coordShift y 1 t)).snd)
        (2 * y 0 ^ 3 * Real.exp (2 * y 1)) 0 := by
      have hev : ∀ᶠ t : ℝ in 𝓝 0,
          (example1Func (coordShift y 1 t)).snd = y 0 ^ 3 * Real.exp (2 * (y 1 + t)) := by
        have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 1 + t < 0 :=
          ((continuous_const.add continuous_id).tendsto' 0 (y 1) (add_zero _))
            (Iio_mem_nhds hy.2)
        filter_upwards [hlt] with t ht
        rw [example1Func_quadrant_III (by simp [hy.1.le]) (by simp [ht.le])]
        simp
      have hd : HasDerivAt (fun t : ℝ ↦ y 0 ^ 3 * Real.exp (2 * (y 1 + t)))
          (2 * y 0 ^ 3 * Real.exp (2 * y 1)) 0 := by
        have hexp := (((hasDerivAt_id (0 : ℝ)).const_add (y 1)).const_mul (2 : ℝ)).exp
        simpa using (hexp.const_mul (y 0 ^ 3)).congr_deriv (by norm_num; ring)
      exact hd.congr_of_eventuallyEq hev
    exact thm3_1_part1_eq h1 h2
  have hcont0 : Continuous (fun t : ℝ ↦ coordShift x₀ 0 t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont1 : Continuous (fun t : ℝ ↦ coordShift x₀ 1 t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev0 : ∀ᶠ t : ℝ in 𝓝 0, coordShift x₀ 0 t ∈ U :=
    (hcont0.tendsto' 0 x₀ (coordShift_zero x₀ 0)) hU_nhds
  have hev1 : ∀ᶠ t : ℝ in 𝓝 0, coordShift x₀ 1 t ∈ U :=
    (hcont1.tendsto' 0 x₀ (coordShift_zero x₀ 1)) hU_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd1 : HasDerivAt (fun t : ℝ ↦ 6 * (coordShift x₀ 0 t) 0 ^ 2 *
        Real.exp ((coordShift x₀ 0 t) 1)) (-12 * Real.exp (-1)) 0 := by
      have hsq := (((hasDerivAt_id (0 : ℝ)).const_add (x₀ 0)).pow 2).const_mul (6 : ℝ)
      simpa [coordShift_def, x₀] using (hsq.mul_const (Real.exp (-1))).congr_deriv (by
        simp [x₀]; ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 3 * (coordShift x₀ 0 t) 0 ^ 2 *
        Real.exp (2 * (coordShift x₀ 0 t) 1)) (-6 * Real.exp (-2)) 0 := by
      have hsq := (((hasDerivAt_id (0 : ℝ)).const_add (x₀ 0)).pow 2).const_mul (3 : ℝ)
      simpa [coordShift_def, x₀] using
        (hsq.mul_const (Real.exp (-2))).congr_deriv (by simp [x₀]; ring)
    have hm : HasMarkovDerivAt (fun t : ℝ ↦ intervalPartialDeriv example1Func 0 (coordShift x₀ 0 t))
        (unordered (-12 * Real.exp (-1)) (-6 * Real.exp (-2))) 0 :=
      (HasMarkovDerivAt.of_unordered_endpoints hd1 hd2).congr_of_eventuallyEq
        (hev0.mono fun t ht ↦ (hp0 _ ht).symm)
    have hp_val : intervalPartialDeriv (fun y ↦ intervalPartialDeriv example1Func 0 y) 0 x₀ =
        unordered (-12 * Real.exp (-1)) (-6 * Real.exp (-2)) := by
      change markovDeriv (fun t : ℝ ↦ intervalPartialDeriv example1Func 0 (x₀ +
        t • EuclideanSpace.single 0 1)) 0 = _
      simpa [coordShift_def] using hm.markovDeriv
    rw [intervalHessian_apply, intervalSecondPartial_def, hp_val]
    exact unordered_of_le (by
      have h : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos (-2)])
  · have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * (coordShift x₀ 0 t) 0 ^ 3 *
        Real.exp ((coordShift x₀ 0 t) 1)) (6 * Real.exp (-1)) 0 := by
      have hcube := (((hasDerivAt_id (0 : ℝ)).const_add (x₀ 0)).pow 3).const_mul (2 : ℝ)
      simpa [coordShift_def, x₀] using (hcube.mul_const (Real.exp (-1))).congr_deriv (by
        simp [x₀]; norm_num)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (coordShift x₀ 0 t) 0 ^ 3 *
        Real.exp (2 * (coordShift x₀ 0 t) 1)) (6 * Real.exp (-2)) 0 := by
      have hcube := (((hasDerivAt_id (0 : ℝ)).const_add (x₀ 0)).pow 3).const_mul (2 : ℝ)
      simpa [coordShift_def, x₀] using
        (hcube.mul_const (Real.exp (-2))).congr_deriv (by simp [x₀]; norm_num)
    have hm : HasMarkovDerivAt (fun t : ℝ ↦ intervalPartialDeriv example1Func 1 (coordShift x₀ 0 t))
        (unordered (6 * Real.exp (-1)) (6 * Real.exp (-2))) 0 :=
      (HasMarkovDerivAt.of_unordered_endpoints hd1 hd2).congr_of_eventuallyEq
        (hev0.mono fun t ht ↦ (hp1 _ ht).symm)
    have hp_val : intervalPartialDeriv (fun y ↦ intervalPartialDeriv example1Func 1 y) 0 x₀ =
        unordered (6 * Real.exp (-1)) (6 * Real.exp (-2)) := by
      change markovDeriv (fun t : ℝ ↦ intervalPartialDeriv example1Func 1 (x₀ +
        t • EuclideanSpace.single 0 1)) 0 = _
      simpa [coordShift_def] using hm.markovDeriv
    rw [intervalHessian_apply, intervalSecondPartial_def, hp_val]
    exact unordered_of_ge (by
      have h : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
      linarith)
  · have hd1 : HasDerivAt (fun t : ℝ ↦ 6 * (coordShift x₀ 1 t) 0 ^ 2 *
        Real.exp ((coordShift x₀ 1 t) 1)) (6 * Real.exp (-1)) 0 := by
      have hexp := ((hasDerivAt_id (0 : ℝ)).const_add (x₀ 1)).exp
      simpa [coordShift_def, x₀] using (hexp.const_mul (6 : ℝ)).congr_deriv (by simp [x₀])
    have hd2 : HasDerivAt (fun t : ℝ ↦ 3 * (coordShift x₀ 1 t) 0 ^ 2 *
        Real.exp (2 * (coordShift x₀ 1 t) 1)) (6 * Real.exp (-2)) 0 := by
      have hexp := (((hasDerivAt_id (0 : ℝ)).const_add (x₀ 1)).const_mul (2 : ℝ)).exp
      simpa [coordShift_def, x₀] using (hexp.const_mul (3 : ℝ)).congr_deriv (by
        simp [x₀]; ring)
    have hm : HasMarkovDerivAt (fun t : ℝ ↦ intervalPartialDeriv example1Func 0 (coordShift x₀ 1 t))
        (unordered (6 * Real.exp (-1)) (6 * Real.exp (-2))) 0 :=
      (HasMarkovDerivAt.of_unordered_endpoints hd1 hd2).congr_of_eventuallyEq
        (hev1.mono fun t ht ↦ (hp0 _ ht).symm)
    have hp_val : intervalPartialDeriv (fun y ↦ intervalPartialDeriv example1Func 0 y) 1 x₀ =
        unordered (6 * Real.exp (-1)) (6 * Real.exp (-2)) := by
      change markovDeriv (fun t : ℝ ↦ intervalPartialDeriv example1Func 0 (x₀ +
        t • EuclideanSpace.single 1 1)) 0 = _
      simpa [coordShift_def] using hm.markovDeriv
    rw [intervalHessian_apply, intervalSecondPartial_def, hp_val]
    exact unordered_of_ge (by
      have h : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
      linarith)
  · have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * (coordShift x₀ 1 t) 0 ^ 3 *
        Real.exp ((coordShift x₀ 1 t) 1)) (-2 * Real.exp (-1)) 0 := by
      have hexp := ((hasDerivAt_id (0 : ℝ)).const_add (x₀ 1)).exp
      simpa [coordShift_def, x₀] using
        (hexp.const_mul (2 * (-1 : ℝ) ^ 3)).congr_deriv (by simp [x₀]; ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (coordShift x₀ 1 t) 0 ^ 3 *
        Real.exp (2 * (coordShift x₀ 1 t) 1)) (-4 * Real.exp (-2)) 0 := by
      have hexp := (((hasDerivAt_id (0 : ℝ)).const_add (x₀ 1)).const_mul (2 : ℝ)).exp
      simpa [coordShift_def, x₀] using
        (hexp.const_mul (2 * (-1 : ℝ) ^ 3)).congr_deriv (by simp [x₀]; ring)
    have hm : HasMarkovDerivAt (fun t : ℝ ↦ intervalPartialDeriv example1Func 1 (coordShift x₀ 1 t))
        (unordered (-2 * Real.exp (-1)) (-4 * Real.exp (-2))) 0 :=
      (HasMarkovDerivAt.of_unordered_endpoints hd1 hd2).congr_of_eventuallyEq
        (hev1.mono fun t ht ↦ (hp1 _ ht).symm)
    have hp_val : intervalPartialDeriv (fun y ↦ intervalPartialDeriv example1Func 1 y) 1 x₀ =
        unordered (-2 * Real.exp (-1)) (-4 * Real.exp (-2)) := by
      change markovDeriv (fun t : ℝ ↦ intervalPartialDeriv example1Func 1 (x₀ +
        t • EuclideanSpace.single 1 1)) 0 = _
      simpa [coordShift_def] using hm.markovDeriv
    rw [intervalHessian_apply, intervalSecondPartial_def, hp_val]
    exact unordered_of_le two_exp_neg_two_ge_exp_neg_one

end Papers.arxiv_1902_10561
