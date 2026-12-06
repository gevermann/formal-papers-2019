module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the Plane
   with Polynomial Interactions", arXiv:1904.00496 (arXiv:1904.00496v1),
   https://arxiv.org/abs/1904.00496v1, DOI: https://doi.org/10.1063/1.5082249. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1904_00496.Models24
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Remark 4-1, Solvable Models for Pair `(3, 4)`, and Remark 4-2 (`arXiv:1904.00496v1`)

Homogeneous polynomial parameter counting and index-reversal swap symmetry (Remark 4-1), all 6
solvable planar models for coefficient pair $(y_3, y_4)$ (Subsections 4.39–4.44), and the
34-distinct-model count (Remark 4-2) of `arXiv:1904.00496v1`, proved under standard Lean axioms.

## Main declarations

- **Remark 4-1**: `Papers.arxiv_1904_00496.homogPoly2`,
  `Papers.arxiv_1904_00496.homogPoly2_diag`, `Papers.arxiv_1904_00496.homogPoly2_swap`,
  `Papers.arxiv_1904_00496.remark41_param_count`,
  `Papers.arxiv_1904_00496.remark41_printed_param_count_counterexample`,
  `Papers.arxiv_1904_00496.remark41_printed_case2_coeff_eq_counterexample`,
  `Papers.arxiv_1904_00496.remark41_diag_eq_iff`.
- **Pair `(3, 4)` models (Subsections 4.39–4.44)**: `Papers.arxiv_1904_00496.model4i34a_ode_iff`
  through `Papers.arxiv_1904_00496.model4ii34c_ode_iff`.
- **Remark 4-2**: `Papers.arxiv_1904_00496.remark42_distinct_model_count`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`):
- Remark 4-1 (Eqs. (27a)–(27d), `main.tex:788–828`), Remark 4-2 (`main.tex:830–848`), and
  Subsections 4.39–4.44 (`main.tex:1768–1885`, Eqs. (66a)–(71), including Eq. (66a) (`4i34a`,
  `main.tex:1772`), Eq. (67) (`4ii34c`, `main.tex:1800`), Eq. (68) (`4i34b`, `main.tex:1821`),
  Eq. (69) (`4ii34b`, `main.tex:1838`), Eq. (70) (`4i34c`, `main.tex:1855`), and Eq. (71)
  (`4ii34cc`, `main.tex:1872`)).

## Formalization Notes

- Remark 4-1, line 804 (`arXiv:1904.00496v1`): total coefficient count is `(K + 1)(K + 2)` rather
  than `(K + 1)^2` (`remark41_printed_param_count_counterexample`).
- Remark 4-1, lines 806–811 (`arXiv:1904.00496v1`): Case (ii) variable exchange reverses indices
  via `a^{(2,k)}_l = a^{(1,k)}_{k - l}` (`homogPoly2_swap`,
  `remark41_printed_case2_coeff_eq_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

private lemma hasDerivAt_affine_zero (c d : ℂ) : HasDerivAt (fun s : ℝ ↦ c + (s : ℂ) * d) d 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * d) ((1 : ℂ) * d) 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.mul_const d
  rw [one_mul] at hlin
  exact hlin.const_add c

/-! ### Section 1: Remark 4-1 -/

/-- Homogeneous bivariate polynomial `∑_{l = 0}^k a_l x₁^{k - l} x₂^l` of degree `k` over `ℂ`. -/
def homogPoly2 (a : ℕ → ℂ) (k : ℕ) (x₁ x₂ : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (k + 1), a l * x₁ ^ (k - l) * x₂ ^ l

theorem homogPoly2_def (a : ℕ → ℂ) (k : ℕ) (x₁ x₂ : ℂ) :
    homogPoly2 a k x₁ x₂ = ∑ l ∈ Finset.range (k + 1), a l * x₁ ^ (k - l) * x₂ ^ l := by rfl

/-- Diagonal evaluation `homogPoly2 a k x x = x^k * ∑_{l = 0}^k a_l`. -/
@[simp] theorem homogPoly2_diag (a : ℕ → ℂ) (k : ℕ) (x : ℂ) :
    homogPoly2 a k x x = x ^ k * ∑ l ∈ Finset.range (k + 1), a l := by
  rw [homogPoly2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hpow : x ^ (k - l) * x ^ l = x ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
  calc a l * x ^ (k - l) * x ^ l = a l * (x ^ (k - l) * x ^ l) := by ring
    _ = a l * x ^ k := by rw [hpow]
    _ = x ^ k * a l := by ring

/-- Exchange of variables `x₁ ↔ x₂` reverses the coefficient index `l ↦ k - l`. -/
theorem homogPoly2_swap (a : ℕ → ℂ) (k : ℕ) (x₁ x₂ : ℂ) :
    homogPoly2 a k x₂ x₁ = homogPoly2 (fun l ↦ a (k - l)) k x₁ x₂ := by
  rw [homogPoly2_def, homogPoly2_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [show k + 1 - 1 - l = k - l by omega, Nat.sub_sub_self hle]; ring

/-- Total coefficient count across `n ∈ Fin 2`, `0 ≤ k ≤ K` equals `(K + 1) * (K + 2)`. -/
theorem remark41_param_count (K : ℕ) :
    (∑ _n : Fin 2, ∑ k ∈ Finset.range (K + 1), (k + 1)) = (K + 1) * (K + 2) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  induction K with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add]; linarith

/-- Counterexample to the printed parameter count `(K + 1)^2` in Remark 4-1 (`K = 1`: `6 ≠ 4`). -/
theorem remark41_printed_param_count_counterexample :
    (∑ _n : Fin 2, ∑ k ∈ Finset.range (1 + 1), (k + 1)) ≠ (1 + 1) ^ 2 := by
  rw [remark41_param_count]; decide

/-- Counterexample to the printed Remark 4-1 Case (ii) symmetry restriction `a₁ l = a₂ l`: in
Model 4.(ii)1.2a (`a = 1, b = 1`) along a smooth non-coalescent trajectory (`x₁(0) = 2 ≠ 1 =
x₂(0)`), the degree-1 and degree-3 `homogPoly2` terms satisfy variable-swap symmetry
`p^{(2)}_k(x₁, x₂) = p^{(1)}_k(x₂, x₁)` with `a₂ l = a₁ (k - l)` via `homogPoly2_swap`, whereas
`a₁ l = a₂ l` fails (`a₁₁ 0 ≠ a₂₁ 0` and `a₁₃ 0 ≠ a₂₃ 0`), and no shared coefficient family `c`
can match both right-hand sides. -/
theorem remark41_printed_case2_coeff_eq_counterexample :
    ∃ (a₁₁ a₂₁ a₁₃ a₂₃ : ℕ → ℂ) (x₁ x₂ : ℝ → ℂ) (a b : ℂ) (t : ℝ),
      x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ≠ x₂ t ∧
      HasDerivAt x₁ (homogPoly2 a₁₁ 1 (x₁ t) (x₂ t) + homogPoly2 a₁₃ 3 (x₁ t) (x₂ t)) t ∧
      HasDerivAt x₂ (homogPoly2 a₂₁ 1 (x₁ t) (x₂ t) + homogPoly2 a₂₃ 3 (x₁ t) (x₂ t)) t ∧
      (∀ z₁ z₂ : ℂ,
        homogPoly2 a₁₁ 1 z₁ z₂ + homogPoly2 a₁₃ 3 z₁ z₂ =
          a * z₁ + b * (4 * z₁ ^ 3 + 9 * z₁ ^ 2 * z₂ - z₂ ^ 3)) ∧
      (∀ z₁ z₂ : ℂ,
        homogPoly2 a₂₁ 1 z₁ z₂ + homogPoly2 a₂₃ 3 z₁ z₂ =
          a * z₂ + b * (4 * z₂ ^ 3 + 9 * z₂ ^ 2 * z₁ - z₁ ^ 3)) ∧
      (∀ l ≤ 1, a₂₁ l = a₁₁ (1 - l)) ∧
      (∀ l ≤ 3, a₂₃ l = a₁₃ (3 - l)) ∧
      (∀ z₁ z₂ : ℂ,
        homogPoly2 a₂₁ 1 z₁ z₂ = homogPoly2 a₁₁ 1 z₂ z₁ ∧
          homogPoly2 a₂₃ 3 z₁ z₂ = homogPoly2 a₁₃ 3 z₂ z₁) ∧
      a₁₁ 0 ≠ a₂₁ 0 ∧
      a₁₃ 0 ≠ a₂₃ 0 ∧
      ¬ ∃ (K : ℕ) (c : ℕ → ℕ → ℂ),
        (∑ k ∈ Finset.range (K + 1), homogPoly2 (c k) k (x₁ t) (x₂ t) =
          a * x₁ t + b * (4 * x₁ t ^ 3 + 9 * x₁ t ^ 2 * x₂ t - x₂ t ^ 3)) ∧
        (∑ k ∈ Finset.range (K + 1), homogPoly2 (c k) k (x₁ t) (x₂ t) =
          a * x₂ t + b * (4 * x₂ t ^ 3 + 9 * x₂ t ^ 2 * x₁ t - x₁ t ^ 3)) := by
  let a : ℂ := 1
  let b : ℂ := 1
  let a₁₁ : ℕ → ℂ := fun l ↦ if l = 0 then a else 0
  let a₂₁ : ℕ → ℂ := fun l ↦ if l = 1 then a else 0
  let a₁₃ : ℕ → ℂ := fun l ↦
    if l = 0 then 4 * b else if l = 1 then 9 * b else if l = 3 then -b else 0
  let a₂₃ : ℕ → ℂ := fun l ↦
    if l = 0 then -b else if l = 2 then 9 * b else if l = 3 then 4 * b else 0
  let x₁ : ℝ → ℂ := fun s ↦ 2 + (s : ℂ) * 69
  let x₂ : ℝ → ℂ := fun s ↦ 1 + (s : ℂ) * 15
  have hp₁ : ∀ z₁ z₂ : ℂ,
      homogPoly2 a₁₁ 1 z₁ z₂ + homogPoly2 a₁₃ 3 z₁ z₂ =
        a * z₁ + b * (4 * z₁ ^ 3 + 9 * z₁ ^ 2 * z₂ - z₂ ^ 3) := fun z₁ z₂ ↦ by
    simp only [homogPoly2_def, a₁₁, a₁₃, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num; ring
  have hp₂ : ∀ z₁ z₂ : ℂ,
      homogPoly2 a₂₁ 1 z₁ z₂ + homogPoly2 a₂₃ 3 z₁ z₂ =
        a * z₂ + b * (4 * z₂ ^ 3 + 9 * z₂ ^ 2 * z₁ - z₁ ^ 3) := fun z₁ z₂ ↦ by
    simp only [homogPoly2_def, a₂₁, a₂₃, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num; ring
  have hx₁ :
      HasDerivAt x₁ (homogPoly2 a₁₁ 1 (x₁ 0) (x₂ 0) + homogPoly2 a₁₃ 3 (x₁ 0) (x₂ 0)) 0 := by
    rw [hp₁]; convert hasDerivAt_affine_zero 2 69 using 1; simp [x₁, x₂, a, b]; norm_num
  have hx₂ :
      HasDerivAt x₂ (homogPoly2 a₂₁ 1 (x₁ 0) (x₂ 0) + homogPoly2 a₂₃ 3 (x₁ 0) (x₂ 0)) 0 := by
    rw [hp₂]; convert hasDerivAt_affine_zero 1 15 using 1; simp [x₁, x₂, a, b]; norm_num
  have hrev₁ : ∀ l ≤ 1, a₂₁ l = a₁₁ (1 - l) := fun l hl ↦ by
    rcases l with _ | _ | l <;> [simp [a₁₁, a₂₁]; simp [a₁₁, a₂₁]; omega]
  have hrev₃ : ∀ l ≤ 3, a₂₃ l = a₁₃ (3 - l) := fun l hl ↦ by
    rcases l with _ | _ | _ | _ | l <;> first | omega | simp [a₁₃, a₂₃]
  have hswap : ∀ z₁ z₂ : ℂ,
      homogPoly2 a₂₁ 1 z₁ z₂ = homogPoly2 a₁₁ 1 z₂ z₁ ∧
        homogPoly2 a₂₃ 3 z₁ z₂ = homogPoly2 a₁₃ 3 z₂ z₁ := fun z₁ z₂ ↦ by
    refine ⟨?_, ?_⟩
    · rw [homogPoly2_swap a₁₁ 1 z₁ z₂, homogPoly2_def, homogPoly2_def]
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [hrev₁ l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    · rw [homogPoly2_swap a₁₃ 3 z₁ z₂, homogPoly2_def, homogPoly2_def]
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [hrev₃ l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
  refine ⟨a₁₁, a₂₁, a₁₃, a₂₃, x₁, x₂, a, b, 0, by simp [x₁], by simp [x₂], by simp [x₁, x₂],
    hx₁, hx₂, hp₁, hp₂, hrev₁, hrev₃, hswap, ?_, ?_, ?_⟩
  · simp [a₁₁, a₂₁, a]
  · simp [a₁₃, a₂₃, b]; norm_num
  · rintro ⟨K, c, h1, h2⟩
    have heq := h1.symm.trans h2
    simp only [x₁, x₂, a, b, Complex.ofReal_zero, zero_mul, add_zero] at heq
    norm_num at heq

/-- Diagonal coincidence criterion in Remark 4-1 for `x ≠ 0`. -/
theorem remark41_diag_eq_iff (a₁ a₂ : ℕ → ℂ) (k : ℕ) {x : ℂ} (hx : x ≠ 0) :
    homogPoly2 a₁ k x x = homogPoly2 a₂ k x x ↔
      ∑ l ∈ Finset.range (k + 1), a₁ l = ∑ l ∈ Finset.range (k + 1), a₂ l := by
  rw [homogPoly2_diag, homogPoly2_diag, mul_right_inj' (pow_ne_zero k hx)]

private lemma case1_y34_of_eq {x₁ x₂ : ℝ → ℂ} {f₁ f₂ R₃ R₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ f₁ t) (hx₂ : HasDerivAt x₂ f₂ t)
    (h₃ : -3 * x₁ t * ((x₁ t + 2 * x₂ t) * f₁ + x₁ t * f₂) = R₃)
    (h₄ : x₁ t ^ 2 * (3 * x₂ t * f₁ + x₁ t * f₂) = R₄) :
    HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) R₃ t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) R₄ t :=
  ⟨h₃ ▸ hasDerivAt_y3Case1 hx₁ hx₂, h₄ ▸ hasDerivAt_y4Case1 hx₁ hx₂⟩

private lemma case1_x_of_y34_eq {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ R₃ R₄ f₁ f₂ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) R₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) R₄ t)
    (h₁ : -(x₁ t * R₃ + 3 * R₄) / (3 * x₁ t ^ 2 * (x₁ t - x₂ t)) = f₁)
    (h₂ : (x₁ t * x₂ t * R₃ + (x₁ t + 2 * x₂ t) * R₄) /
      (x₁ t ^ 3 * (x₁ t - x₂ t)) = f₂) :
    dx₁ = f₁ ∧ dx₂ = f₂ := by
  obtain ⟨hd₁, hd₂⟩ := case1_dx1_dx2_of_dy3_dy4 hx₁ hx₂ hy₃ hy₄ hx₁_ne hx_ne
  exact ⟨hd₁.trans h₁, hd₂.trans h₂⟩

private lemma case2_y34_of_eq {x₁ x₂ : ℝ → ℂ} {f₁ f₂ R₃ R₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ f₁ t) (hx₂ : HasDerivAt x₂ f₂ t)
    (h₃ : -2 * (x₂ t * (2 * x₁ t + x₂ t) * f₁ + x₁ t * (x₁ t + 2 * x₂ t) * f₂) = R₃)
    (h₄ : 2 * x₁ t * x₂ t * (x₂ t * f₁ + x₁ t * f₂) = R₄) :
    HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) R₃ t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) R₄ t :=
  ⟨h₃ ▸ hasDerivAt_y3Case2 hx₁ hx₂, h₄ ▸ hasDerivAt_y4Case2 hx₁ hx₂⟩

private lemma case2_x_of_y34_eq {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ R₃ R₄ f₁ f₂ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) R₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) R₄ t)
    (h₁ : -(x₁ t * x₂ t * R₃ + (x₁ t + 2 * x₂ t) * R₄) /
      (2 * x₁ t * x₂ t ^ 2 * (x₁ t - x₂ t)) = f₁)
    (h₂ : (x₁ t * x₂ t * R₃ + (x₂ t + 2 * x₁ t) * R₄) /
      (2 * x₂ t * x₁ t ^ 2 * (x₁ t - x₂ t)) = f₂) :
    dx₁ = f₁ ∧ dx₂ = f₂ := by
  obtain ⟨hd₁, hd₂⟩ := case2_dx1_dx2_of_dy3_dy4 hx₁ hx₂ hy₃ hy₄ hx₁_ne hx₂_ne hx_ne
  exact ⟨hd₁.trans h₁, hd₂.trans h₂⟩

/-! ### Section 2: Pair `(3, 4)` models (Subsections 4.39–4.44) -/

/-- First right-hand side of Model 4.(i)3.4a. -/
def model4i34aRhs1 (a b x₁ x₂ : ℂ) : ℂ :=
  x₁ * (a + b * x₁ ^ 8 *
    (x₁ ^ 4 + 16 * x₁ ^ 3 * x₂ + 106 * (x₁ * x₂) ^ 2 +
      376 * x₁ * x₂ ^ 3 - 243 * x₂ ^ 4))

/-- Second right-hand side of Model 4.(i)3.4a. -/
def model4i34aRhs2 (a b x₁ x₂ : ℂ) : ℂ :=
  x₂ * (a - b * x₁ ^ 8 *
    (3 * x₁ ^ 4 + 48 * x₁ ^ 3 * x₂ + 318 * (x₁ * x₂) ^ 2 +
      104 * x₁ * x₂ ^ 3 - 729 * x₂ ^ 4))

theorem model4i34aRhs1_def (a b x₁ x₂ : ℂ) :
    model4i34aRhs1 a b x₁ x₂ =
      x₁ * (a + b * x₁ ^ 8 *
        (x₁ ^ 4 + 16 * x₁ ^ 3 * x₂ + 106 * (x₁ * x₂) ^ 2 +
          376 * x₁ * x₂ ^ 3 - 243 * x₂ ^ 4)) := by rfl

theorem model4i34aRhs2_def (a b x₁ x₂ : ℂ) :
    model4i34aRhs2 a b x₁ x₂ =
      x₂ * (a - b * x₁ ^ 8 *
        (3 * x₁ ^ 4 + 48 * x₁ ^ 3 * x₂ + 318 * (x₁ * x₂) ^ 2 +
          104 * x₁ * x₂ ^ 3 - 729 * x₂ ^ 4)) := by rfl

/-- Forward ODE reduction for Model 4.(i)3.4a to Case A.1 (`m₁ = 3, m₂ = 4, L = 1`). -/
theorem model4i34a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4i34aRhs1 a b (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4i34aRhs2 a b (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (3 * a * y3Case1 (x₁ t) (x₂ t) + 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 5) t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (4 * a * y4Case1 (x₁ t) (x₂ t) + 1024 * b * y4Case1 (x₁ t) (x₂ t) ^ 4) t := by
  apply case1_y34_of_eq hx₁ hx₂ <;>
    · simp only [model4i34aRhs1_def, model4i34aRhs2_def, y3Case1_def, y4Case1_def]; ring

/-- Converse ODE recovery for Model 4.(i)3.4a under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i34a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (3 * a * y3Case1 (x₁ t) (x₂ t) + 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 5) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (4 * a * y4Case1 (x₁ t) (x₂ t) + 1024 * b * y4Case1 (x₁ t) (x₂ t) ^ 4) t) :
    dx₁ = model4i34aRhs1 a b (x₁ t) (x₂ t) ∧
      dx₂ = model4i34aRhs2 a b (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case1_x_of_y34_eq hx₁_ne hx_ne hx₁ hx₂ hy₃ hy₄ <;>
    · simp only [y3Case1_def, y4Case1_def, model4i34aRhs1_def, model4i34aRhs2_def]; field_simp; ring

/-- Equivalence between Model 4.(i)3.4a and Case A.1 (`m₁ = 3, m₂ = 4, L = 1`) under `x₁ t ≠ 0`
and `x₁ t ≠ x₂ t`. -/
theorem model4i34a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4i34aRhs1 a b (x₁ t) (x₂ t) ∧
        dx₂ = model4i34aRhs2 a b (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (3 * a * y3Case1 (x₁ t) (x₂ t) + 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 5) t ∧
        HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (4 * a * y4Case1 (x₁ t) (x₂ t) + 1024 * b * y4Case1 (x₁ t) (x₂ t) ^ 4) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i34a_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₃, hy₄⟩ ↦ model4i34a_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₃ hy₄⟩

/-- Symmetric right-hand side `dx_n` for Model 4.(ii)3.4a evaluated at `(x_n, x_{n+1})`. -/
def model4ii34aRhs (a b u v : ℂ) : ℂ :=
  u * (a + b * (u * v) ^ 4 *
    (3 * u ^ 4 + 18 * u ^ 3 * v + 16 * (u * v) ^ 2 - 18 * u * v ^ 3 - 3 * v ^ 4))

theorem model4ii34aRhs_def (a b u v : ℂ) :
    model4ii34aRhs a b u v = u * (a + b * (u * v) ^ 4 *
      (3 * u ^ 4 + 18 * u ^ 3 * v + 16 * (u * v) ^ 2 - 18 * u * v ^ 3 - 3 * v ^ 4)) := by rfl

/-- Forward ODE reduction for Model 4.(ii)3.4a to Case A.1 (`m₁ = 3, m₂ = 4, L = 1`). -/
theorem model4ii34a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4ii34aRhs a b (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4ii34aRhs a b (x₂ t) (x₁ t)) t) :
    HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (3 * a * y3Case2 (x₁ t) (x₂ t) +
          (3 / 16 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 5) t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (4 * a * y4Case2 (x₁ t) (x₂ t) + 64 * b * y4Case2 (x₁ t) (x₂ t) ^ 4) t := by
  apply case2_y34_of_eq hx₁ hx₂ <;>
    · simp only [model4ii34aRhs_def, y3Case2_def, y4Case2_def]; ring

/-- Converse ODE recovery for Model 4.(ii)3.4a under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ≠ x₂ t`. -/
theorem model4ii34a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (3 * a * y3Case2 (x₁ t) (x₂ t) +
        (3 / 16 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 5) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (4 * a * y4Case2 (x₁ t) (x₂ t) + 64 * b * y4Case2 (x₁ t) (x₂ t) ^ 4) t) :
    dx₁ = model4ii34aRhs a b (x₁ t) (x₂ t) ∧
      dx₂ = model4ii34aRhs a b (x₂ t) (x₁ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case2_x_of_y34_eq hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₃ hy₄ <;>
    · simp only [y3Case2_def, y4Case2_def, model4ii34aRhs_def]; field_simp; ring

/-- Equivalence between Model 4.(ii)3.4a and Case A.1 (`m₁ = 3, m₂ = 4, L = 1`) under `x₁ t ≠ 0`,
`x₂ t ≠ 0`, and `x₁ t ≠ x₂ t`. -/
theorem model4ii34a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4ii34aRhs a b (x₁ t) (x₂ t) ∧
        dx₂ = model4ii34aRhs a b (x₂ t) (x₁ t)) ↔
      (HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (3 * a * y3Case2 (x₁ t) (x₂ t) +
            (3 / 16 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 5) t ∧
        HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (4 * a * y4Case2 (x₁ t) (x₂ t) + 64 * b * y4Case2 (x₁ t) (x₂ t) ^ 4) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii34a_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₃, hy₄⟩ ↦ model4ii34a_x_ode_of_y_ode hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₃ hy₄⟩

/-- Right-hand side of Model 4.(i)3.4b evaluated at `u ∈ {x₁, x₂}` with `X = x₁ ^ 3 * x₂`. -/
def model4i34bRhs (a b c u x₁ x₂ : ℂ) : ℂ :=
  u * (a + b * (x₁ ^ 3 * x₂) + c * (x₁ ^ 3 * x₂) ^ 2)

theorem model4i34bRhs_def (a b c u x₁ x₂ : ℂ) :
    model4i34bRhs a b c u x₁ x₂ = u * (a + b * (x₁ ^ 3 * x₂) + c * (x₁ ^ 3 * x₂) ^ 2) := by rfl

/-- Forward ODE reduction for Model 4.(i)3.4b to Case A.2 (`m₁ = 4, m₂ = 3, L = 3`). -/
theorem model4i34b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4i34bRhs a b c (x₁ t) (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4i34bRhs a b c (x₂ t) (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
          4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (y3Case1 (x₁ t) (x₂ t) * (3 * a + 3 * b * y4Case1 (x₁ t) (x₂ t) +
          3 * c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t := by
  refine (case1_y34_of_eq hx₁ hx₂ ?_ ?_).symm <;>
    · simp only [model4i34bRhs_def, y3Case1_def, y4Case1_def]; ring

/-- Converse ODE recovery for Model 4.(i)3.4b under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i34b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
        4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (y3Case1 (x₁ t) (x₂ t) * (3 * a + 3 * b * y4Case1 (x₁ t) (x₂ t) +
        3 * c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = model4i34bRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
      dx₂ = model4i34bRhs a b c (x₂ t) (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case1_x_of_y34_eq hx₁_ne hx_ne hx₁ hx₂ hy₃ hy₄ <;>
    · simp only [y3Case1_def, y4Case1_def, model4i34bRhs_def]; field_simp; ring

/-- Equivalence between Model 4.(i)3.4b and Case A.2 (`m₁ = 4, m₂ = 3, L = 3`) under `x₁ t ≠ 0`
and `x₁ t ≠ x₂ t`. -/
theorem model4i34b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4i34bRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
        dx₂ = model4i34bRhs a b c (x₂ t) (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
            4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (y3Case1 (x₁ t) (x₂ t) * (3 * a + 3 * b * y4Case1 (x₁ t) (x₂ t) +
            3 * c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i34b_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₄, hy₃⟩ ↦ model4i34b_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₄ hy₃⟩

/-- Right-hand side of Model 4.(ii)3.4b evaluated at `u ∈ {x₁, x₂}` with `X = (x₁ * x₂) ^ 2`. -/
def model4ii34bRhs (a b c u x₁ x₂ : ℂ) : ℂ :=
  u * (a + b * (x₁ * x₂) ^ 2 + c * ((x₁ * x₂) ^ 2) ^ 2)

theorem model4ii34bRhs_def (a b c u x₁ x₂ : ℂ) :
    model4ii34bRhs a b c u x₁ x₂ =
      u * (a + b * (x₁ * x₂) ^ 2 + c * ((x₁ * x₂) ^ 2) ^ 2) := by rfl

/-- Forward ODE reduction for Model 4.(ii)3.4b to Case A.2 (`m₁ = 4, m₂ = 3, L = 3`). -/
theorem model4ii34b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4ii34bRhs a b c (x₁ t) (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4ii34bRhs a b c (x₂ t) (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
          4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (y3Case2 (x₁ t) (x₂ t) * (3 * a + 3 * b * y4Case2 (x₁ t) (x₂ t) +
          3 * c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t := by
  refine (case2_y34_of_eq hx₁ hx₂ ?_ ?_).symm <;>
    · simp only [model4ii34bRhs_def, y3Case2_def, y4Case2_def]; ring

/-- Converse ODE recovery for Model 4.(ii)3.4b under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ≠ x₂ t`. -/
theorem model4ii34b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
        4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (y3Case2 (x₁ t) (x₂ t) * (3 * a + 3 * b * y4Case2 (x₁ t) (x₂ t) +
        3 * c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = model4ii34bRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
      dx₂ = model4ii34bRhs a b c (x₂ t) (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case2_x_of_y34_eq hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₃ hy₄ <;>
    · simp only [y3Case2_def, y4Case2_def, model4ii34bRhs_def]; field_simp; ring

/-- Equivalence between Model 4.(ii)3.4b and Case A.2 (`m₁ = 4, m₂ = 3, L = 3`) under `x₁ t ≠ 0`,
`x₂ t ≠ 0`, and `x₁ t ≠ x₂ t`. -/
theorem model4ii34b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4ii34bRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
        dx₂ = model4ii34bRhs a b c (x₂ t) (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
            4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (y3Case2 (x₁ t) (x₂ t) * (3 * a + 3 * b * y4Case2 (x₁ t) (x₂ t) +
            3 * c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii34b_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₄, hy₃⟩ ↦ model4ii34b_x_ode_of_y_ode hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₄ hy₃⟩

/-- Right-hand side of Model 4.(i)3.4c evaluated at `u ∈ {x₁, x₂}` with
`X = x₁ ^ 2 * (x₁ + 3 * x₂)`. -/
def model4i34cRhs (a b c u x₁ x₂ : ℂ) : ℂ :=
  u * (a + b * (x₁ ^ 2 * (x₁ + 3 * x₂)) + c * (x₁ ^ 2 * (x₁ + 3 * x₂)) ^ 2)

theorem model4i34cRhs_def (a b c u x₁ x₂ : ℂ) :
    model4i34cRhs a b c u x₁ x₂ =
      u * (a + b * (x₁ ^ 2 * (x₁ + 3 * x₂)) + c * (x₁ ^ 2 * (x₁ + 3 * x₂)) ^ 2) := by rfl

/-- Forward ODE reduction for Model 4.(i)3.4c to Case A.2 (`m₁ = 3, m₂ = 4, L = 3`). -/
theorem model4i34c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4i34cRhs a b c (x₁ t) (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4i34cRhs a b c (x₂ t) (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
          3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (y4Case1 (x₁ t) (x₂ t) * (4 * a - 4 * b * y3Case1 (x₁ t) (x₂ t) +
          4 * c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t := by
  apply case1_y34_of_eq hx₁ hx₂ <;>
    · simp only [model4i34cRhs_def, y3Case1_def, y4Case1_def]; ring

/-- Converse ODE recovery for Model 4.(i)3.4c under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i34c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
        3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (y4Case1 (x₁ t) (x₂ t) * (4 * a - 4 * b * y3Case1 (x₁ t) (x₂ t) +
        4 * c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = model4i34cRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
      dx₂ = model4i34cRhs a b c (x₂ t) (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case1_x_of_y34_eq hx₁_ne hx_ne hx₁ hx₂ hy₃ hy₄ <;>
    · simp only [y3Case1_def, y4Case1_def, model4i34cRhs_def]; field_simp; ring

/-- Equivalence between Model 4.(i)3.4c and Case A.2 (`m₁ = 3, m₂ = 4, L = 3`) under `x₁ t ≠ 0`
and `x₁ t ≠ x₂ t`. -/
theorem model4i34c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4i34cRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
        dx₂ = model4i34cRhs a b c (x₂ t) (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
            3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (y4Case1 (x₁ t) (x₂ t) * (4 * a - 4 * b * y3Case1 (x₁ t) (x₂ t) +
            4 * c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i34c_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₃, hy₄⟩ ↦ model4i34c_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₃ hy₄⟩

/-- Right-hand side of Model 4.(ii)3.4c evaluated at `u ∈ {x₁, x₂}` with
`X = x₁ * x₂ * (x₁ + x₂)`. -/
def model4ii34cRhs (a b c u x₁ x₂ : ℂ) : ℂ :=
  u * (a + b * (x₁ * x₂ * (x₁ + x₂)) + c * (x₁ * x₂ * (x₁ + x₂)) ^ 2)

theorem model4ii34cRhs_def (a b c u x₁ x₂ : ℂ) :
    model4ii34cRhs a b c u x₁ x₂ =
      u * (a + b * (x₁ * x₂ * (x₁ + x₂)) + c * (x₁ * x₂ * (x₁ + x₂)) ^ 2) := by rfl

/-- Forward ODE reduction for Model 4.(ii)3.4c to Case A.2 (`m₁ = 3, m₂ = 4, L = 3`). -/
theorem model4ii34c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4ii34cRhs a b c (x₁ t) (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4ii34cRhs a b c (x₂ t) (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
          (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (y4Case2 (x₁ t) (x₂ t) * (4 * a - 2 * b * y3Case2 (x₁ t) (x₂ t) +
          c * y3Case2 (x₁ t) (x₂ t) ^ 2)) t := by
  apply case2_y34_of_eq hx₁ hx₂ <;>
    · simp only [model4ii34cRhs_def, y3Case2_def, y4Case2_def]; ring

/-- Converse ODE recovery for Model 4.(ii)3.4c under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ≠ x₂ t`. -/
theorem model4ii34c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
        (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (y4Case2 (x₁ t) (x₂ t) * (4 * a - 2 * b * y3Case2 (x₁ t) (x₂ t) +
        c * y3Case2 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = model4ii34cRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
      dx₂ = model4ii34cRhs a b c (x₂ t) (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case2_x_of_y34_eq hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₃ hy₄ <;>
    · simp only [y3Case2_def, y4Case2_def, model4ii34cRhs_def]; field_simp; ring

/-- Equivalence between Model 4.(ii)3.4c and Case A.2 (`m₁ = 3, m₂ = 4, L = 3`) under `x₁ t ≠ 0`,
`x₂ t ≠ 0`, and `x₁ t ≠ x₂ t`. -/
theorem model4ii34c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4ii34cRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
        dx₂ = model4ii34cRhs a b c (x₂ t) (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
            (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (y4Case2 (x₁ t) (x₂ t) * (4 * a - 2 * b * y3Case2 (x₁ t) (x₂ t) +
            c * y3Case2 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii34c_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₃, hy₄⟩ ↦ model4ii34c_x_ode_of_y_ode hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₃ hy₄⟩

/-! ### Section 3: Remark 4-2 distinct-model count and shared right-hand sides -/

/-- Remark 4-2: among the 44 subsections of Section 4, the 6 duplicate identification groups
`(4.(i)1.2c ≡ 4.(i)2.3b)`, `(4.(ii)1.2c ≡ 4.(ii)2.3b)`,
`(4.(i)1.3c ≡ 4.(i)2.3c ≡ 4.(i)3.4c)`, `(4.(ii)1.3c ≡ 4.(ii)2.3c ≡ 4.(ii)3.4c)`,
`(4.(i)1.4c ≡ 4.(i)2.4c ≡ 4.(i)3.4b)`, and `(4.(ii)1.4c ≡ 4.(ii)2.4c ≡ 4.(ii)3.4b)` leave
`44 - (1 + 1 + 2 + 2 + 2 + 2) = 34` distinct ODE systems, and the shared right-hand sides coincide
algebraically with the corresponding polynomial invariants `y₂, y₃, y₄`. -/
theorem remark42_distinct_model_count :
    (44 - (1 + 1 + 2 + 2 + 2 + 2) : ℕ) = 34 ∧
      (∀ a b c u x₁ x₂ : ℂ,
        u * (a + b * (x₁ * (x₁ + x₂)) + c * (x₁ * (x₁ + x₂)) ^ 2) =
          u * (a + b * (y2Case1 x₁ x₂ / 3) + c * (y2Case1 x₁ x₂ / 3) ^ 2)) ∧
      (∀ a b c u x₁ x₂ : ℂ,
        u * (a + b * (x₁ ^ 2 + 4 * x₁ * x₂ + x₂ ^ 2) +
            c * (x₁ ^ 2 + 4 * x₁ * x₂ + x₂ ^ 2) ^ 2) =
          u * (a + b * y2Case2 x₁ x₂ + c * y2Case2 x₁ x₂ ^ 2)) ∧
      (∀ a b c u x₁ x₂ : ℂ,
        model4i34cRhs a b c u x₁ x₂ =
          u * (a + b * (-y3Case1 x₁ x₂) + c * (-y3Case1 x₁ x₂) ^ 2)) ∧
      (∀ a b c u x₁ x₂ : ℂ,
        model4ii34cRhs a b c u x₁ x₂ =
          u * (a + b * (-y3Case2 x₁ x₂ / 2) + c * (-y3Case2 x₁ x₂ / 2) ^ 2)) ∧
      (∀ a b c u x₁ x₂ : ℂ,
        model4i24cRhs a b c u x₁ x₂ = model4i34bRhs a b c u x₁ x₂ ∧
          model4i24cRhs a b c u x₁ x₂ =
            u * (a + b * y4Case1 x₁ x₂ + c * y4Case1 x₁ x₂ ^ 2)) ∧
      (∀ a b c u x₁ x₂ : ℂ,
        model4ii24cRhs a b c u x₁ x₂ = model4ii34bRhs a b c u x₁ x₂ ∧
          model4ii24cRhs a b c u x₁ x₂ =
            u * (a + b * y4Case2 x₁ x₂ + c * y4Case2 x₁ x₂ ^ 2)) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c u x₁ x₂; rw [y2Case1_def]; ring
  · intro a b c u x₁ x₂; rw [y2Case2_def]; ring
  · intro a b c u x₁ x₂; rw [model4i34cRhs_def, y3Case1_def]; ring
  · intro a b c u x₁ x₂; rw [model4ii34cRhs_def, y3Case2_def]; ring
  · intro a b c u x₁ x₂
    exact ⟨by rw [model4i24cRhs_def, model4i34bRhs_def],
      by rw [model4i24cRhs_def, y4Case1_def]⟩
  · intro a b c u x₁ x₂
    exact ⟨by rw [model4ii24cRhs_def, model4ii34bRhs_def],
      by rw [model4ii24cRhs_def, y4Case2_def]⟩

end Papers.arxiv_1904_00496

end

