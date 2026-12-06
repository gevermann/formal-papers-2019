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

public import PaperLib.Analysis.IntervalCalculus.Basic
public import PaperLib.Analysis.IntervalCalculus.MarkovDeriv
public import PaperLib.Analysis.IntervalCalculus.Multivariate
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Interval Arithmetic, gH-Difference, and $\mu$-Monotonicity

This module formalizes Section 2 and the foundational definitions and examples of Section 3 of
Priyanka Roy and Geetanjali Panda, *"Expansion of Generalized Hukuhara Differentiable Interval
Valued Function"*, `arXiv:1902.10561` (`main.tex`, lines 161–265), built on Mathlib's
`NonemptyInterval ℝ` and `PaperLib.Analysis.IntervalCalculus`.

## Main declarations

* `intervalSpread`: the spread $\mu(\hat{a}) = \overline{a} - \underline{a}$ of a compact real
  interval (`NonemptyInterval.length`).
* `markovSub_eq_iff`: characterization of the generalized Hukuhara difference
  $\hat{a} \ominus_{gH} \hat{b} = \hat{c} \iff \hat{a} = \hat{b} \oplus \hat{c} \lor
  \hat{a} \oplus (-1)\hat{c} = \hat{b}$ (Eq. (1), `main.tex:174-176`).
* `intervalVecDot`, `matrixTransposeMulIntervalVec`: real vector dot product $p^T \hat{q}$ and
  matrix transpose product $A^T \hat{q}$ with interval vectors (Section 2, items 2–3,
  `main.tex:184-187`).
* `intervalExp`: the interval exponential
  $e^{\hat{a} x} = [e^{x\underline{a}} \vee e^{x\overline{a}}]$ in Examples 1–3.
* `IsMuIncreasing1D`, `IsMuDecreasing1D`, `IsMuMonotonic1D`: single-variable $\mu$-monotonicity
  (Definition 3, `main.tex:216-219`), preservation under $\ominus_{gH}$, and the quadratic
  non-monotonic example $\hat{f}(x) = [1, 3]x^2$.
* `coordShift`, `IsCompMuIncreasingOn`, `IsCompMuDecreasingOn`, `IsCompMuMonotonicOn`,
  `IsStrictCompMuIncreasingOn`, `IsStrictCompMuDecreasingOn`, `IsNonMuMonotonicAt`:
  componentwise $\mu$-monotonicity in $\mathbb{R}^n$ (Definition 4, `main.tex:227-243`) and its
  first-partial-derivative criteria.
* `note1_partial_exists_endpoints_not_diff`: Note 1 counterexample (`main.tex:251-265`) showing that
  existence of $\partial \hat{f}(0, 0) / \partial x_1$ does not imply existence of endpoint partial
  derivatives.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`):
  * Eq. (1) (`main.tex:174-176`) -> `markovSub_eq_iff`
  * Section 2 items 1–3 (`main.tex:179-188`) -> `NonemptyInterval.instSMulReal`,
    `intervalVecDot`, `matrixTransposeMulIntervalVec`
  * Definition 1 (`main.tex:196-199`) -> `NonemptyInterval.HasMarkovDerivAt`,
    `NonemptyInterval.markovDeriv`
  * Definition 2 (`main.tex:200-203`) -> `NonemptyInterval.HasIntervalPartialDerivAt`,
    `NonemptyInterval.intervalPartialDeriv`
  * Definition 3 (`main.tex:216-219`) -> `IsMuIncreasing1D`, `IsMuDecreasing1D`,
    `IsMuMonotonic1D`, `IsMuIncreasing1D.zero_markovSub`, `not_isMuMonotonic1D_quad`
  * Definition 4 (`main.tex:227-243`) -> `coordShift`, `IsCompMuIncreasingOn`,
    `IsCompMuDecreasingOn`, `IsCompMuMonotonicOn`, `IsStrictCompMuIncreasingOn`,
    `IsStrictCompMuDecreasingOn`, `IsNonMuMonotonicAt`,
    `isCompMuIncreasingOn_of_partialDeriv_nonneg`, `isCompMuDecreasingOn_of_partialDeriv_nonpos`
  * Note 1 (`main.tex:251-265`) -> `note1_partial_exists_endpoints_not_diff`

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Sections 3–4.
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

/-! ### Section 2: Spread, gH-difference, and interval vector/matrix products -/

/-- The spread $\mu(\hat{a}) = \overline{a} - \underline{a}$ of a compact real interval. -/
@[expose] def intervalSpread (a : NonemptyInterval ℝ) : ℝ :=
  a.length

/-- Definitional expansion of `intervalSpread`. -/
theorem intervalSpread_def (a : NonemptyInterval ℝ) :
    intervalSpread a = a.snd - a.fst := rfl

@[simp]
theorem intervalSpread_nonneg (a : NonemptyInterval ℝ) :
    0 ≤ intervalSpread a :=
  a.length_nonneg

@[simp]
theorem intervalSpread_pure (x : ℝ) :
    intervalSpread (pure x) = 0 :=
  NonemptyInterval.length_pure x

@[simp]
theorem intervalSpread_zero :
    intervalSpread 0 = 0 :=
  NonemptyInterval.length_zero

@[simp]
theorem intervalSpread_neg (a : NonemptyInterval ℝ) :
    intervalSpread (-a) = intervalSpread a := by
  simp only [intervalSpread_def, fst_neg, snd_neg]
  ring

@[simp]
theorem intervalSpread_unordered (a b : ℝ) :
    intervalSpread (unordered a b) = |b - a| := by
  rcases le_total a b with h | h
  · simp [intervalSpread_def, h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [intervalSpread_def, fst_unordered, snd_unordered, min_eq_right h, max_eq_left h,
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring

@[simp]
theorem intervalSpread_smul (c : ℝ) (a : NonemptyInterval ℝ) :
    intervalSpread (c • a) = |c| * intervalSpread a := by
  rcases le_total 0 c with hc | hc
  · simp [intervalSpread_def, smul_of_nonneg hc, abs_of_nonneg hc, mul_sub]
  · rw [intervalSpread_def, smul_of_nonpos hc, abs_of_nonpos hc]
    change c * a.fst - c * a.snd = -c * (a.snd - a.fst)
    ring

@[simp]
theorem intervalSpread_add (a b : NonemptyInterval ℝ) :
    intervalSpread (a + b) = intervalSpread a + intervalSpread b := by
  simp only [intervalSpread_def, fst_add, snd_add]
  ring

/-- **Equation (1)**: for compact real intervals $\hat{a}, \hat{b}, \hat{c}$,
`markovSub a b = c ↔ a = b + c ∨ a + (-1 : ℝ) • c = b`. -/
theorem markovSub_eq_iff (a b c : NonemptyInterval ℝ) :
    markovSub a b = c ↔ a = b + c ∨ a + (-1 : ℝ) • c = b := by
  have hc : unordered c.fst c.snd = c := by
    ext <;> simp [c.fst_le_snd]
  rw [markovSub_def, ← hc, unordered_eq_iff, hc, NonemptyInterval.neg_one_smul]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      ext
      · change a.fst = b.fst + c.fst; linarith
      · change a.snd = b.snd + c.snd; linarith
    · right
      ext
      · change a.fst + -c.snd = b.fst; linarith
      · change a.snd + -c.fst = b.snd; linarith
  · rintro (rfl | rfl)
    · left
      exact ⟨by simp, by simp⟩
    · right
      exact ⟨by simp, by simp⟩

/-- Inner product $p^T \hat{q} = \sum_{i=1}^n p_i \hat{q}_i$ of a real vector `p : Fin n → ℝ`
and an interval vector `q : Fin n → NonemptyInterval ℝ` (Section 2, item 2). -/
@[expose] def intervalVecDot {n : ℕ} (p : Fin n → ℝ) (q : Fin n → NonemptyInterval ℝ) :
    NonemptyInterval ℝ :=
  ∑ i : Fin n, p i • q i

/-- Definitional expansion of `intervalVecDot`. -/
theorem intervalVecDot_def {n : ℕ} (p : Fin n → ℝ) (q : Fin n → NonemptyInterval ℝ) :
    intervalVecDot p q = ∑ i : Fin n, p i • q i := rfl

@[simp]
theorem intervalVecDot_zero_left {n : ℕ} (q : Fin n → NonemptyInterval ℝ) :
    intervalVecDot 0 q = 0 := by
  simp [intervalVecDot_def]

@[simp]
theorem intervalVecDot_zero_right {n : ℕ} (p : Fin n → ℝ) :
    intervalVecDot p 0 = 0 := by
  simp [intervalVecDot_def]

/-- Product $A^T \hat{q}$ of the transpose of a real $n \times m$ matrix `A` with an interval
vector `q : Fin n → NonemptyInterval ℝ` (Section 2, item 3). -/
@[expose] def matrixTransposeMulIntervalVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (q : Fin n → NonemptyInterval ℝ) : Fin m → NonemptyInterval ℝ :=
  fun j ↦ ∑ i : Fin n, A i j • q i

/-- Component evaluation of `matrixTransposeMulIntervalVec`. -/
@[simp]
theorem matrixTransposeMulIntervalVec_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (q : Fin n → NonemptyInterval ℝ) (j : Fin m) :
    matrixTransposeMulIntervalVec A q j = ∑ i : Fin n, A i j • q i := rfl

/-- The interval exponential $e^{\hat{a} x} = [e^{x \underline{a}} \vee e^{x \overline{a}}]$
for $\hat{a} \in I(\mathbb{R})$ and $x \in \mathbb{R}$. -/
@[expose] noncomputable def intervalExp (a : NonemptyInterval ℝ) (x : ℝ) : NonemptyInterval ℝ :=
  unordered (Real.exp (x * a.fst)) (Real.exp (x * a.snd))

/-- Definitional expansion of `intervalExp`. -/
theorem intervalExp_def (a : NonemptyInterval ℝ) (x : ℝ) :
    intervalExp a x = unordered (Real.exp (x * a.fst)) (Real.exp (x * a.snd)) := rfl

theorem intervalExp_of_nonneg (a : NonemptyInterval ℝ) {x : ℝ} (hx : 0 ≤ x) :
    intervalExp a x =
      ⟨(Real.exp (x * a.fst), Real.exp (x * a.snd)),
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left a.fst_le_snd hx)⟩ :=
  unordered_of_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left a.fst_le_snd hx))

theorem intervalExp_of_nonpos (a : NonemptyInterval ℝ) {x : ℝ} (hx : x ≤ 0) :
    intervalExp a x =
      ⟨(Real.exp (x * a.snd), Real.exp (x * a.fst)),
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left a.fst_le_snd hx)⟩ :=
  unordered_of_ge (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left a.fst_le_snd hx))

/-- `intervalExp a` is Markov differentiable at every `x : ℝ`. -/
theorem hasMarkovDerivAt_intervalExp (a : NonemptyInterval ℝ) (x : ℝ) :
    HasMarkovDerivAt (intervalExp a)
      (unordered (a.fst * Real.exp (x * a.fst)) (a.snd * Real.exp (x * a.snd))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * a.fst)) (a.fst * Real.exp (x * a.fst)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).mul_const a.fst).exp
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * a.snd)) (a.snd * Real.exp (x * a.snd)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).mul_const a.snd).exp
  exact HasMarkovDerivAt.of_unordered_endpoints h1 h2

/-! ### Section 2 & 3: Single-variable and componentwise $\mu$-monotonicity -/

/-- **Definition 3 (`main.tex:216-219`, $\mu$-increasing)**:
$\hat{f} : \mathbb{R} \to I(\mathbb{R})$ is $\mu$-increasing on $\Omega \subseteq \mathbb{R}$ if
$x_1 < x_2$ in $\Omega$ implies $\mu(\hat{f}(x_1)) \le \mu(\hat{f}(x_2))$. -/
def IsMuIncreasing1D (f : ℝ → NonemptyInterval ℝ) (Ω : Set ℝ) : Prop :=
  ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ Ω → x₂ ∈ Ω → x₁ < x₂ → intervalSpread (f x₁) ≤ intervalSpread (f x₂)

/-- **Definition 3 (`main.tex:216-219`, $\mu$-decreasing)**:
$\hat{f} : \mathbb{R} \to I(\mathbb{R})$ is $\mu$-decreasing on $\Omega \subseteq \mathbb{R}$ if
$x_1 < x_2$ in $\Omega$ implies $\mu(\hat{f}(x_2)) \le \mu(\hat{f}(x_1))$. -/
def IsMuDecreasing1D (f : ℝ → NonemptyInterval ℝ) (Ω : Set ℝ) : Prop :=
  ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ Ω → x₂ ∈ Ω → x₁ < x₂ → intervalSpread (f x₂) ≤ intervalSpread (f x₁)

/-- **Definition 3 (`main.tex:216-219`, $\mu$-monotonic)**: $\hat{f}$ is $\mu$-monotonic
on $\Omega$ if it is either $\mu$-increasing or $\mu$-decreasing on $\Omega$. -/
def IsMuMonotonic1D (f : ℝ → NonemptyInterval ℝ) (Ω : Set ℝ) : Prop :=
  IsMuIncreasing1D f Ω ∨ IsMuDecreasing1D f Ω

/-- If $\hat{f}$ is $\mu$-increasing on $\Omega$, then
$\ominus_{gH} \hat{f} = \hat{0} \ominus_{gH} \hat{f}$ is also $\mu$-increasing on $\Omega$
(Section 2, line 220). -/
theorem IsMuIncreasing1D.zero_markovSub {f : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ}
    (hf : IsMuIncreasing1D f Ω) :
    IsMuIncreasing1D (fun x ↦ markovSub 0 (f x)) Ω := by
  intro x₁ x₂ hx₁ hx₂ hlt
  simpa only [zero_markovSub_eq_neg, intervalSpread_neg] using hf hx₁ hx₂ hlt

/-- Example (Section 2, line 221): $\hat{f}(x) = [1, 3] x^2$ is neither $\mu$-increasing nor
$\mu$-decreasing on $\mathbb{R}$. -/
theorem not_isMuMonotonic1D_quad :
    ¬ IsMuMonotonic1D
      (fun x : ℝ ↦ (x ^ 2) • (⟨(1, 3), by norm_num⟩ : NonemptyInterval ℝ)) univ := by
  let a : NonemptyInterval ℝ := ⟨(1, 3), by norm_num⟩
  let f : ℝ → NonemptyInterval ℝ := fun x ↦ (x ^ 2) • a
  have hsp : ∀ x : ℝ, intervalSpread (f x) = 2 * x ^ 2 := by
    intro x
    have ha : intervalSpread a = 2 := by norm_num [intervalSpread_def, a]
    simp [f, intervalSpread_smul, abs_of_nonneg (sq_nonneg x), ha]
    ring
  rintro (hinc | hdec)
  · have h := hinc (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ)) (by norm_num)
    rw [hsp, hsp] at h
    norm_num at h
  · have h := hdec (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (by norm_num)
    rw [hsp, hsp] at h
    norm_num at h

/-- Coordinate perturbation $(x : i h_i) = (x_1, \dots, x_i + h_i, \dots, x_n)$ on
`EuclideanSpace ℝ (Fin n)` (Section 3, line 226). -/
@[expose] noncomputable def coordShift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x + h • EuclideanSpace.single i 1

/-- Definitional expansion of `coordShift`. -/
theorem coordShift_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : ℝ) :
    coordShift x i h = x + h • EuclideanSpace.single i 1 := rfl

@[simp]
theorem coordShift_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordShift x i 0 = x := by
  simp [coordShift_def]

@[simp]
theorem coordShift_apply_same {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : ℝ) :
    coordShift x i h i = x i + h := by
  simp [coordShift_def]

@[simp]
theorem coordShift_apply_of_ne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (hij : j ≠ i)
    (h : ℝ) :
    coordShift x i h j = x j := by
  simp [coordShift_def, hij]

/-- **Definition 4 (`main.tex:227-243`, componentwise $\mu$-increasing)**: $\hat{f}$ is
$\mu$-increasing in $\Omega$ with respect to the $i$-th component if
$\mu_{\hat{f}}(x) \le \mu_{\hat{f}}(x : i h_i)$ whenever $0 < h_i$ and $x, (x : i h_i) \in \Omega$.
-/
def IsCompMuIncreasingOn {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃h : ℝ⦄,
    x ∈ Ω → coordShift x i h ∈ Ω → 0 < h →
      intervalSpread (F x) ≤ intervalSpread (F (coordShift x i h))

/-- **Definition 4 (`main.tex:227-243`, componentwise $\mu$-decreasing)**: $\hat{f}$ is
$\mu$-decreasing in $\Omega$ with respect to the $i$-th component if
$\mu_{\hat{f}}(x : i h_i) \le \mu_{\hat{f}}(x)$ whenever $0 < h_i$ and $x, (x : i h_i) \in \Omega$.
-/
def IsCompMuDecreasingOn {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃h : ℝ⦄,
    x ∈ Ω → coordShift x i h ∈ Ω → 0 < h →
      intervalSpread (F (coordShift x i h)) ≤ intervalSpread (F x)

/-- **Definition 4 (`main.tex:227-243`, componentwise $\mu$-monotonic)**: $\hat{f}$ is
$\mu$-monotonic in $\Omega$ with respect to $x_i$ if it is either $\mu$-increasing or
$\mu$-decreasing with respect to the $i$-th component. -/
def IsCompMuMonotonicOn {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompMuIncreasingOn F i Ω ∨ IsCompMuDecreasingOn F i Ω

/-- **Definition 4 (`main.tex:227-243`, strictly componentwise $\mu$-increasing)**. -/
def IsStrictCompMuIncreasingOn {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃h : ℝ⦄,
    x ∈ Ω → coordShift x i h ∈ Ω → 0 < h →
      intervalSpread (F x) < intervalSpread (F (coordShift x i h))

/-- **Definition 4 (`main.tex:227-243`, strictly componentwise $\mu$-decreasing)**. -/
def IsStrictCompMuDecreasingOn {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃h : ℝ⦄,
    x ∈ Ω → coordShift x i h ∈ Ω → 0 < h →
      intervalSpread (F (coordShift x i h)) < intervalSpread (F x)

/-- **Definition 4 (`main.tex:227-243`, non-$\mu$-monotonic at $x$ wrt $i$-th component)**: in a
neighborhood of $x$, $\hat{f}$ switches between $\mu$-increasing on one side of $x_i$ and
$\mu$-decreasing on the other side. -/
def IsNonMuMonotonicAt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ((∀ᶠ h in 𝓝[<] (0 : ℝ), intervalSpread (F (coordShift x i h)) ≤ intervalSpread (F x)) ∧
   (∀ᶠ h in 𝓝[>] (0 : ℝ), intervalSpread (F (coordShift x i h)) ≤ intervalSpread (F x))) ∨
  ((∀ᶠ h in 𝓝[<] (0 : ℝ), intervalSpread (F x) ≤ intervalSpread (F (coordShift x i h))) ∧
   (∀ᶠ h in 𝓝[>] (0 : ℝ), intervalSpread (F x) ≤ intervalSpread (F (coordShift x i h))))

/-- Equivalence characterizing `IsMuIncreasing1D`. -/
theorem isMuIncreasing1D_iff (f : ℝ → NonemptyInterval ℝ) (Ω : Set ℝ) :
    IsMuIncreasing1D f Ω ↔
      ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ Ω → x₂ ∈ Ω → x₁ < x₂ →
        intervalSpread (f x₁) ≤ intervalSpread (f x₂) := Iff.rfl

/-- Equivalence characterizing `IsMuDecreasing1D`. -/
theorem isMuDecreasing1D_iff (f : ℝ → NonemptyInterval ℝ) (Ω : Set ℝ) :
    IsMuDecreasing1D f Ω ↔
      ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ Ω → x₂ ∈ Ω → x₁ < x₂ →
        intervalSpread (f x₂) ≤ intervalSpread (f x₁) := Iff.rfl

/-- Equivalence characterizing `IsMuMonotonic1D`. -/
theorem isMuMonotonic1D_iff (f : ℝ → NonemptyInterval ℝ) (Ω : Set ℝ) :
    IsMuMonotonic1D f Ω ↔ IsMuIncreasing1D f Ω ∨ IsMuDecreasing1D f Ω := Iff.rfl

/-- Equivalence characterizing `IsCompMuIncreasingOn`. -/
theorem isCompMuIncreasingOn_iff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompMuIncreasingOn F i Ω ↔
      ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃h : ℝ⦄,
        x ∈ Ω → coordShift x i h ∈ Ω → 0 < h →
          intervalSpread (F x) ≤ intervalSpread (F (coordShift x i h)) := Iff.rfl

/-- Equivalence characterizing `IsCompMuDecreasingOn`. -/
theorem isCompMuDecreasingOn_iff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompMuDecreasingOn F i Ω ↔
      ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃h : ℝ⦄,
        x ∈ Ω → coordShift x i h ∈ Ω → 0 < h →
          intervalSpread (F (coordShift x i h)) ≤ intervalSpread (F x) := Iff.rfl

/-- Equivalence characterizing `IsCompMuMonotonicOn`. -/
theorem isCompMuMonotonicOn_iff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompMuMonotonicOn F i Ω ↔
      IsCompMuIncreasingOn F i Ω ∨ IsCompMuDecreasingOn F i Ω := Iff.rfl

/-- Equivalence characterizing `IsStrictCompMuIncreasingOn`. -/
theorem isStrictCompMuIncreasingOn_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsStrictCompMuIncreasingOn F i Ω ↔
      ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃h : ℝ⦄,
        x ∈ Ω → coordShift x i h ∈ Ω → 0 < h →
          intervalSpread (F x) < intervalSpread (F (coordShift x i h)) := Iff.rfl

/-- Equivalence characterizing `IsStrictCompMuDecreasingOn`. -/
theorem isStrictCompMuDecreasingOn_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsStrictCompMuDecreasingOn F i Ω ↔
      ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃h : ℝ⦄,
        x ∈ Ω → coordShift x i h ∈ Ω → 0 < h →
          intervalSpread (F (coordShift x i h)) < intervalSpread (F x) := Iff.rfl

/-- Equivalence characterizing `IsNonMuMonotonicAt`. -/
theorem isNonMuMonotonicAt_iff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    IsNonMuMonotonicAt F i x ↔
      ((∀ᶠ h in 𝓝[<] (0 : ℝ), intervalSpread (F (coordShift x i h)) ≤ intervalSpread (F x)) ∧
       (∀ᶠ h in 𝓝[>] (0 : ℝ), intervalSpread (F (coordShift x i h)) ≤ intervalSpread (F x))) ∨
      ((∀ᶠ h in 𝓝[<] (0 : ℝ), intervalSpread (F x) ≤ intervalSpread (F (coordShift x i h))) ∧
       (∀ᶠ h in 𝓝[>] (0 : ℝ), intervalSpread (F x) ≤ intervalSpread (F (coordShift x i h)))) :=
  Iff.rfl

private lemma coordShift_mem_of_convex {n : ℕ} {i : Fin n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ Ω) {x : EuclideanSpace ℝ (Fin n)} {h : ℝ}
    (hx : x ∈ Ω) (hxh : coordShift x i h ∈ Ω) (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    coordShift x i t ∈ Ω := by
  have hcomb : coordShift x i t = (1 - t / h) • x + (t / h) • coordShift x i h := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [coordShift_apply_same, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hhne : h ≠ 0 := hh.ne'
      field_simp
      ring
    · simp only [coordShift_apply_of_ne _ hji, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [hcomb]
  refine hconv hx hxh (sub_nonneg.mpr ((div_le_one hh).mpr ht.2)) (div_nonneg ht.1 hh.le) ?_
  ring

private lemma hasDerivAt_coordShift_comp {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ φ (coordShift (coordShift x i t) i s)) 0) :
    HasDerivAt (fun r : ℝ ↦ φ (coordShift x i r))
      (deriv (fun s : ℝ ↦ φ (coordShift (coordShift x i t) i s)) 0) t := by
  have hshift : ∀ s : ℝ, φ (coordShift x i (t + s)) = φ (coordShift (coordShift x i t) i s) := by
    intro s
    simp only [coordShift_def, add_smul, add_assoc]
  have hd0 := hdiff.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := hd0.tendsto_slope
  have hmap : 𝓝[≠] t = Filter.map (fun s : ℝ ↦ t + s) (𝓝[≠] 0) := by simp
  rw [hmap, Filter.tendsto_map'_iff]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (_ : s ≠ 0)
  simp only [Function.comp_def, slope_def_field, add_sub_cancel_left, sub_zero, hshift,
    coordShift_zero]

/-- First-partial-derivative criterion for componentwise $\mu$-increasingness on convex sets
(Section 3, line 244). -/
theorem isCompMuIncreasingOn_of_partialDeriv_nonneg {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {i : Fin n} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ Ω)
    (hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ (fun t : ℝ ↦ intervalSpread (F (coordShift y i t))) 0)
    (hnonneg : ∀ y ∈ Ω, 0 ≤ deriv (fun t : ℝ ↦ intervalSpread (F (coordShift y i t))) 0) :
    IsCompMuIncreasingOn F i Ω := by
  intro x h hx hxh hh
  let g : ℝ → ℝ := fun t ↦ intervalSpread (F (coordShift x i t))
  let g' : ℝ → ℝ :=
    fun t ↦ deriv (fun s : ℝ ↦ intervalSpread (F (coordShift (coordShift x i t) i s))) 0
  have hd : ∀ t ∈ Icc (0 : ℝ) h, HasDerivAt g (g' t) t := fun t ht ↦
    hasDerivAt_coordShift_comp (fun y ↦ intervalSpread (F y)) i x t
      (hdiff _ (coordShift_mem_of_convex hconv hx hxh hh ht))
  have hmon : MonotoneOn g (Icc 0 h) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hnonneg _ (coordShift_mem_of_convex hconv hx hxh hh (interior_subset ht)))
  have hle := hmon (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh.le
  simpa [g] using hle

/-- First-partial-derivative criterion for componentwise $\mu$-decreasingness on convex sets
(Section 3, line 244). -/
theorem isCompMuDecreasingOn_of_partialDeriv_nonpos {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {i : Fin n} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ Ω)
    (hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ (fun t : ℝ ↦ intervalSpread (F (coordShift y i t))) 0)
    (hnonpos : ∀ y ∈ Ω, deriv (fun t : ℝ ↦ intervalSpread (F (coordShift y i t))) 0 ≤ 0) :
    IsCompMuDecreasingOn F i Ω := by
  intro x h hx hxh hh
  let g : ℝ → ℝ := fun t ↦ intervalSpread (F (coordShift x i t))
  let g' : ℝ → ℝ :=
    fun t ↦ deriv (fun s : ℝ ↦ intervalSpread (F (coordShift (coordShift x i t) i s))) 0
  have hd : ∀ t ∈ Icc (0 : ℝ) h, HasDerivAt g (g' t) t := fun t ht ↦
    hasDerivAt_coordShift_comp (fun y ↦ intervalSpread (F y)) i x t
      (hdiff _ (coordShift_mem_of_convex hconv hx hxh hh ht))
  have hantimon : AntitoneOn g (Icc 0 h) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 h)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hnonpos _ (coordShift_mem_of_convex hconv hx hxh hh (interior_subset ht)))
  have hle := hantimon (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh.le
  simpa [g] using hle

/-- **Note 1 (Section 3, lines 251–265)**: for
$\hat{f}(x_1, x_2) = \hat{a} x_1 \oplus \hat{b} x_2^2$ with $\mu(\hat{a}) > 0$, the partial
gH-derivative $\frac{\partial \hat{f}(0, 0)}{\partial x_1} = \hat{a}$ exists while neither
$\frac{\partial \underline{f}(0, 0)}{\partial x_1}$ nor
$\frac{\partial \overline{f}(0, 0)}{\partial x_1}$ exists. -/
theorem note1_partial_exists_endpoints_not_diff (a b : NonemptyInterval ℝ)
    (ha : 0 < intervalSpread a) :
    let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
      fun x ↦ (x 0) • a + (x 1 ^ 2) • b
    HasIntervalPartialDerivAt F a 0 0 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (F (coordShift 0 0 t)).fst) 0 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (F (coordShift 0 0 t)).snd) 0 := by
  intro F
  have hline : ∀ t : ℝ, F (coordShift 0 0 t) = t • a := by
    intro t
    simp [F, coordShift_def]
  have hF0 : F 0 = 0 := by simp [F]
  refine ⟨?_, ?_, ?_⟩
  · rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def,
      hasMarkovDerivAt_iff_tendsto_add_zero]
    have hcongr : Tendsto (fun _ : ℝ ↦ a) (𝓝[≠] 0) (𝓝 a) := tendsto_const_nhds
    refine hcongr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hshift : (0 : EuclideanSpace ℝ (Fin 2)) + (0 + t) • EuclideanSpace.single 0 1 =
        coordShift 0 0 t := by
      simp [coordShift_def]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) + (0 : ℝ) • EuclideanSpace.single 0 1 = 0 := by
      simp
    rw [hshift, hline t, h0, hF0, markovSub_zero, ← mul_smul_real, inv_mul_cancel₀ ht, one_smul]
  · intro hdiff
    have hd := hdiff.hasDerivAt
    have hpos : Tendsto (slope (fun t ↦ (F (coordShift 0 0 t)).fst) 0) (𝓝[>] 0)
        (𝓝 (deriv (fun t ↦ (F (coordShift 0 0 t)).fst) 0)) :=
      hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    have hneg : Tendsto (slope (fun t ↦ (F (coordShift 0 0 t)).fst) 0) (𝓝[<] 0)
        (𝓝 (deriv (fun t ↦ (F (coordShift 0 0 t)).fst) 0)) :=
      hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
    have hp : Tendsto (fun _ : ℝ ↦ a.fst) (𝓝[>] 0)
        (𝓝 (deriv (fun t ↦ (F (coordShift 0 0 t)).fst) 0)) := by
      refine hpos.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, coordShift_zero, hF0, fst_zero, sub_zero, hline t,
        smul_of_nonneg ht.le]
      dsimp only
      rw [sub_zero, mul_div_cancel_left₀ _ ht.ne']
    have hn : Tendsto (fun _ : ℝ ↦ a.snd) (𝓝[<] 0)
        (𝓝 (deriv (fun t ↦ (F (coordShift 0 0 t)).fst) 0)) := by
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [slope_def_field, coordShift_zero, hF0, fst_zero, sub_zero, hline t,
        smul_of_nonpos ht.le]
      dsimp only
      rw [sub_zero, mul_div_cancel_left₀ _ ht.ne]
    have h1 := tendsto_nhds_unique hp tendsto_const_nhds
    have h2 := tendsto_nhds_unique hn tendsto_const_nhds
    linarith [show a.snd - a.fst > 0 from ha]
  · intro hdiff
    have hd := hdiff.hasDerivAt
    have hpos : Tendsto (slope (fun t ↦ (F (coordShift 0 0 t)).snd) 0) (𝓝[>] 0)
        (𝓝 (deriv (fun t ↦ (F (coordShift 0 0 t)).snd) 0)) :=
      hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    have hneg : Tendsto (slope (fun t ↦ (F (coordShift 0 0 t)).snd) 0) (𝓝[<] 0)
        (𝓝 (deriv (fun t ↦ (F (coordShift 0 0 t)).snd) 0)) :=
      hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
    have hp : Tendsto (fun _ : ℝ ↦ a.snd) (𝓝[>] 0)
        (𝓝 (deriv (fun t ↦ (F (coordShift 0 0 t)).snd) 0)) := by
      refine hpos.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, coordShift_zero, hF0, snd_zero, sub_zero, hline t,
        smul_of_nonneg ht.le]
      dsimp only
      rw [sub_zero, mul_div_cancel_left₀ _ ht.ne']
    have hn : Tendsto (fun _ : ℝ ↦ a.fst) (𝓝[<] 0)
        (𝓝 (deriv (fun t ↦ (F (coordShift 0 0 t)).snd) 0)) := by
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [slope_def_field, coordShift_zero, hF0, snd_zero, sub_zero, hline t,
        smul_of_nonpos ht.le]
      dsimp only
      rw [sub_zero, mul_div_cancel_left₀ _ ht.ne]
    have h1 := tendsto_nhds_unique hp tendsto_const_nhds
    have h2 := tendsto_nhds_unique hn tendsto_const_nhds
    linarith [show a.snd - a.fst > 0 from ha]

end Papers.arxiv_1902_10561
