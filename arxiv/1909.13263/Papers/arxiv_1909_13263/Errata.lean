module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samala Rathan and Biswarup Biswas, "Arc length based WENO scheme for Hamilton-Jacobi Equations",
arXiv:1909.13263, https://arxiv.org/abs/1909.13263 (published DOI 10.1007/s42967-020-00091-5).
Original paper copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.CellAverage

/-!
# Section 2, Step 1 Sign Discrepancies and Repaired Reconstruction Identities

Formal counterexamples and repaired fifth-order derivative reconstruction identities for the two
compiled typographical sign discrepancies in Section 2, Step 1, Eqs. (7) and (9) of Samala Rathan
and Biswarup Biswas, *Arc length based WENO scheme for Hamilton-Jacobi Equations* (`document.tex`,
`arXiv:1909.13263`):

1. **Printed formula for $p_1^-(x_i)$ (`document.tex`, Section 2, Step 1, Eq. (7), lines 100–104)**:
   the compiled equation prints $-\frac{9}{20}\Delta_x^+\phi_i$ instead of
   $+\frac{9}{20}\Delta_x^+\phi_i$, so its stencil coefficients sum to $1 / 10$ rather than $1$.
   On the smooth affine profile $\phi(x) = x$ with uniform grid spacing $\Delta x = 1$ at $i = 0$
   (satisfying every standing assumption of the paper, with all cell averages and $\phi'(0)$
   equal to $1$), `printedPolyLeftEval` evaluates to $1 / 10 \ne 1$, disagreeing with both the
   canonical quartic reconstruction `hjWeno5PolyLeft` (Eq. (6)) and the Step 3 linear-weight
   combination of `hjWeno5SubPolyLeft` (Eqs. (13)–(14)). Replacing $-\frac{9}{20}\Delta_x^+\phi_i$
   by $+\frac{9}{20}\Delta_x^+\phi_i$ restores exact agreement with both `hjWeno5PolyLeft` and the
   Step 3 combination as well as exactness on all polynomials of degree at most `5`.
2. **Printed formula for $p_1^+(x_i)$ (`document.tex`, Section 2, Step 1, Eq. (9), lines 110–114)**:
   besides mislabeling the left-hand side as $\phi_{x,i}^- = p_1^-(x_i)$ rather than
   $\phi_{x,i}^+ = p_1^+(x_i)$, the compiled equation prints $-\frac{1}{30}\Delta_x^+\phi_{i+2}$
   instead of $+\frac{1}{30}\Delta_x^+\phi_{i+2}$, so its stencil coefficients sum to $14 / 15$
   rather than $1$. On $\phi(x) = x$ with $\Delta x = 1$ at $i = 0$, `printedPolyRightEval`
   evaluates to $14 / 15 \ne 1$, disagreeing with `hjWeno5PolyRight` (Eq. (8)) and the symmetric
   Step 3 linear-weight combination of `hjWeno5SubPolyRight` (Eqs. (13)–(14)). Replacing
   $-\frac{1}{30}\Delta_x^+\phi_{i+2}$ by $+\frac{1}{30}\Delta_x^+\phi_{i+2}$ restores exact
   agreement with both and exactness on all polynomials of degree at most `5`.

## Main declarations

* `Papers.arxiv_1909_13263.printedPolyLeftEval`,
  `Papers.arxiv_1909_13263.printedPolyLeftEval_def`,
  `Papers.arxiv_1909_13263.printedPolyLeftEval_linear_eq_one_tenth`,
  `Papers.arxiv_1909_13263.printedPolyLeftEval_ne_polyLeft_eval_linear`,
  `Papers.arxiv_1909_13263.printedPolyLeftEval_ne_step3_linear`,
  `Papers.arxiv_1909_13263.repairedPolyLeftEval_eq`,
  `Papers.arxiv_1909_13263.repairedPolyLeftEval_poly_exact`:
  printed left-biased evaluation formula, general affine coefficient-sum characterization,
  concrete affine counterexamples against `hjWeno5PolyLeft` and Step 3, and repaired identities.
* `Papers.arxiv_1909_13263.printedPolyRightEval`,
  `Papers.arxiv_1909_13263.printedPolyRightEval_def`,
  `Papers.arxiv_1909_13263.printedPolyRightEval_linear_eq`,
  `Papers.arxiv_1909_13263.printedPolyRightEval_ne_polyRight_eval_linear`,
  `Papers.arxiv_1909_13263.printedPolyRightEval_ne_step3_linear`,
  `Papers.arxiv_1909_13263.repairedPolyRightEval_eq`,
  `Papers.arxiv_1909_13263.repairedPolyRightEval_poly_exact`:
  printed right-biased evaluation formula, general affine coefficient-sum characterization,
  concrete affine counterexamples against `hjWeno5PolyRight` and Step 3, and repaired identities.

## Source correspondence

* `document.tex` (`arXiv:1909.13263`), Section 2, Step 1:
  * Eq. (7), lines 100–104 (printed $p_1^-(x_i)$ equation): `printedPolyLeftEval`,
    `printedPolyLeftEval_ne_polyLeft_eval_linear`, `repairedPolyLeftEval_eq`.
  * Eq. (9), lines 110–114 (printed $p_1^+(x_i)$ equation): `printedPolyRightEval`,
    `printedPolyRightEval_ne_polyRight_eval_linear`, `repairedPolyRightEval_eq`.
  * Step 3, Eqs. (13)–(14), lines 142–152 (linear weights): `printedPolyLeftEval_ne_step3_linear`,
    `printedPolyRightEval_ne_step3_linear`, `repairedPolyLeftEval_eq`, `repairedPolyRightEval_eq`.

## Formalization notes

Two typographical sign discrepancies in Section 2, Step 1, Eqs. (7) and (9) of `document.tex`
(plus a left-hand-side label typo in Eq. (9), line 112), each refuted on the smooth affine profile
$\phi(x) = x$ with $\Delta x = 1$ at $i = 0$ and repaired to agree with the canonical fifth-order
reconstructions in `PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.CellAverage`. See
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

open NumericalAnalysis
open scoped Polynomial

namespace Papers.arxiv_1909_13263

/-! ### 1. Left-Biased Fourth-Degree Stencil Formula `p₁⁻(xᵢ)` -/

section PrintedLeftPoly

/-- Printed evaluation formula for $p_1^-(x_i)$ in Section 2, Step 1, Eq. (7) (`document.tex`,
lines 100–104), carrying the typographical minus sign on the $\frac{9}{20}\Delta_x^+\phi_i$ term. -/
noncomputable def printedPolyLeftEval (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1 / 30) * fwdDiff dx φ (i - 3) - (13 / 60) * fwdDiff dx φ (i - 2) +
    (47 / 60) * fwdDiff dx φ (i - 1) - (9 / 20) * fwdDiff dx φ i -
    (1 / 20) * fwdDiff dx φ (i + 1)

/-- Definitional unfolding of `Papers.arxiv_1909_13263.printedPolyLeftEval`. -/
lemma printedPolyLeftEval_def (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    printedPolyLeftEval dx φ i =
      (1 / 30) * fwdDiff dx φ (i - 3) - (13 / 60) * fwdDiff dx φ (i - 2) +
        (47 / 60) * fwdDiff dx φ (i - 1) - (9 / 20) * fwdDiff dx φ i -
        (1 / 20) * fwdDiff dx φ (i + 1) :=
  rfl

/-- General affine evaluation of `printedPolyLeftEval`: for any `dx ≠ 0` and any `a b : ℝ`, the
printed stencil coefficients sum to `1 / 10`, yielding `a / 10` rather than `a`. -/
theorem printedPolyLeftEval_linear_eq_one_tenth {dx : ℝ} (hdx : dx ≠ 0) (a b : ℝ) (i : ℤ) :
    printedPolyLeftEval dx (fun j ↦ a * uniformGridPoint dx j + b) i = a / 10 := by
  simp only [printedPolyLeftEval_def, fwdDiff_affine hdx]
  ring

/-- Counterexample for the printed $p_1^-(x_i)$ formula on $\phi(x) = x$ with $\Delta x = 1$ at
$i = 0$: `printedPolyLeftEval` gives `1 / 10`, whereas `(hjWeno5PolyLeft ...).eval` gives `1`. -/
theorem printedPolyLeftEval_ne_polyLeft_eval_linear :
    printedPolyLeftEval 1 (fun j ↦ uniformGridPoint 1 j) 0 = 1 / 10 ∧
      (hjWeno5PolyLeft 1 (fun j ↦ uniformGridPoint 1 j) 0).eval (uniformGridPoint 1 0) = 1 ∧
      printedPolyLeftEval 1 (fun j ↦ uniformGridPoint 1 j) 0 ≠
        (hjWeno5PolyLeft 1 (fun j ↦ uniformGridPoint 1 j) 0).eval (uniformGridPoint 1 0) := by
  have hfn : (fun j : ℤ ↦ uniformGridPoint 1 j) =
      fun j ↦ (1 : ℝ) * uniformGridPoint 1 j + 0 := by
    funext j
    ring
  have hprinted : printedPolyLeftEval 1 (fun j ↦ uniformGridPoint 1 j) 0 = 1 / 10 := by
    rw [hfn, printedPolyLeftEval_linear_eq_one_tenth one_ne_zero 1 0 0]
  have hcanon :
      (hjWeno5PolyLeft 1 (fun j ↦ uniformGridPoint 1 j) 0).eval (uniformGridPoint 1 0) = 1 := by
    rw [hjWeno5PolyLeft_eval, hfn]
    simp only [fwdDiff_affine one_ne_zero]
    norm_num
  exact ⟨hprinted, hcanon, by rw [hprinted, hcanon]; norm_num⟩

/-- Consistency witness on $\phi(x) = x$ with $\Delta x = 1$ at $i = 0$: every forward difference
equals the exact cell average `1` of $\phi' = 1$, the Step 3 linear-weight combination of
`hjWeno5SubPolyLeft` evaluates to `1`, and `printedPolyLeftEval` disagrees with it. -/
theorem printedPolyLeftEval_ne_step3_linear :
    (∀ j : ℤ,
        (1 / (1 : ℝ)) * ∫ ξ in uniformGridPoint 1 j..uniformGridPoint 1 (j + 1),
            (Polynomial.X : ℝ[X]).derivative.eval ξ =
          fwdDiff 1 (fun k ↦ uniformGridPoint 1 k) j ∧
        fwdDiff 1 (fun k ↦ uniformGridPoint 1 k) j = 1) ∧
      (Polynomial.X : ℝ[X]).derivative.eval (uniformGridPoint 1 0) = 1 ∧
      ∑ k : Fin 3, hjWeno5LinearWeights k *
          (hjWeno5SubPolyLeft k 1 (fun j ↦ uniformGridPoint 1 j) 0).eval
            (uniformGridPoint 1 0) = 1 ∧
      printedPolyLeftEval 1 (fun j ↦ uniformGridPoint 1 j) 0 ≠
        ∑ k : Fin 3, hjWeno5LinearWeights k *
          (hjWeno5SubPolyLeft k 1 (fun j ↦ uniformGridPoint 1 j) 0).eval
            (uniformGridPoint 1 0) := by
  have hfn : (fun k : ℤ ↦ uniformGridPoint 1 k) =
      fun k ↦ (1 : ℝ) * uniformGridPoint 1 k + 0 := by
    funext k
    ring
  have hcell : ∀ j : ℤ,
      (1 / (1 : ℝ)) * ∫ ξ in uniformGridPoint 1 j..uniformGridPoint 1 (j + 1),
          (Polynomial.X : ℝ[X]).derivative.eval ξ =
        fwdDiff 1 (fun k ↦ uniformGridPoint 1 k) j ∧
      fwdDiff 1 (fun k ↦ uniformGridPoint 1 k) j = 1 := fun j ↦ by
    refine ⟨?_, ?_⟩
    · simpa only [Polynomial.eval_X] using cellAvg_derivative_eq_fwdDiff 1 Polynomial.X j
    · rw [hfn]
      exact fwdDiff_affine one_ne_zero 1 0 j
  have hstep3 :
      ∑ k : Fin 3, hjWeno5LinearWeights k *
          (hjWeno5SubPolyLeft k 1 (fun j ↦ uniformGridPoint 1 j) 0).eval
            (uniformGridPoint 1 0) = 1 := by
    rw [sum_hjWeno5LinearWeights_mul_subPolyLeft_eval]
    exact printedPolyLeftEval_ne_polyLeft_eval_linear.2.1
  have hne :
      printedPolyLeftEval 1 (fun j ↦ uniformGridPoint 1 j) 0 ≠
        ∑ k : Fin 3, hjWeno5LinearWeights k *
          (hjWeno5SubPolyLeft k 1 (fun j ↦ uniformGridPoint 1 j) 0).eval
            (uniformGridPoint 1 0) := by
    rw [hstep3, printedPolyLeftEval_ne_polyLeft_eval_linear.1]
    norm_num
  exact ⟨hcell, by simp, hstep3, hne⟩

/-- Repaired formula for $p_1^-(x_i)$ with $+\frac{9}{20}\Delta_x^+\phi_i$: agrees identically
with `(hjWeno5PolyLeft dx φ i).eval (uniformGridPoint dx i)` and with the Step 3 linear-weight
combination of `hjWeno5SubPolyLeft`. -/
theorem repairedPolyLeftEval_eq (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (1 / 30) * fwdDiff dx φ (i - 3) - (13 / 60) * fwdDiff dx φ (i - 2) +
        (47 / 60) * fwdDiff dx φ (i - 1) + (9 / 20) * fwdDiff dx φ i -
        (1 / 20) * fwdDiff dx φ (i + 1) =
      (hjWeno5PolyLeft dx φ i).eval (uniformGridPoint dx i) ∧
    (1 / 30) * fwdDiff dx φ (i - 3) - (13 / 60) * fwdDiff dx φ (i - 2) +
        (47 / 60) * fwdDiff dx φ (i - 1) + (9 / 20) * fwdDiff dx φ i -
        (1 / 20) * fwdDiff dx φ (i + 1) =
      ∑ k : Fin 3, hjWeno5LinearWeights k *
        (hjWeno5SubPolyLeft k dx φ i).eval (uniformGridPoint dx i) :=
  ⟨(hjWeno5PolyLeft_eval dx φ i).symm,
    (hjWeno5PolyLeft_eval dx φ i).symm.trans
      (sum_hjWeno5LinearWeights_mul_subPolyLeft_eval dx φ i).symm⟩

/-- Exact fifth-order derivative reproduction of the repaired $p_1^-(x_i)$ formula on all
polynomials `f` of `natDegree ≤ 5` when `dx ≠ 0`. -/
theorem repairedPolyLeftEval_poly_exact {dx : ℝ} (hdx : dx ≠ 0) {f : ℝ[X]}
    (hf : f.natDegree ≤ 5) (i : ℤ) :
    (1 / 30) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) (i - 3) -
        (13 / 60) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) (i - 2) +
        (47 / 60) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) (i - 1) +
        (9 / 20) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) i -
        (1 / 20) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) (i + 1) =
      f.derivative.eval (uniformGridPoint dx i) := by
  rw [(repairedPolyLeftEval_eq dx (fun j ↦ f.eval (uniformGridPoint dx j)) i).1]
  exact hjWeno5PolyLeft_eval_poly_exact hdx hf i

end PrintedLeftPoly

/-! ### 2. Right-Biased Fourth-Degree Stencil Formula `p₁⁺(xᵢ)` -/

section PrintedRightPoly

/-- Printed evaluation formula for $p_1^+(x_i)$ in Section 2, Step 1, Eq. (9) (`document.tex`,
lines 110–114; left-hand side mislabeled $\phi_{x,i}^- = p_1^-(x_i)$), carrying the typographical
minus sign on the $\frac{1}{30}\Delta_x^+\phi_{i+2}$ term. -/
noncomputable def printedPolyRightEval (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  -(1 / 20) * fwdDiff dx φ (i - 2) + (9 / 20) * fwdDiff dx φ (i - 1) +
    (47 / 60) * fwdDiff dx φ i - (13 / 60) * fwdDiff dx φ (i + 1) -
    (1 / 30) * fwdDiff dx φ (i + 2)

/-- Definitional unfolding of `Papers.arxiv_1909_13263.printedPolyRightEval`. -/
lemma printedPolyRightEval_def (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    printedPolyRightEval dx φ i =
      -(1 / 20) * fwdDiff dx φ (i - 2) + (9 / 20) * fwdDiff dx φ (i - 1) +
        (47 / 60) * fwdDiff dx φ i - (13 / 60) * fwdDiff dx φ (i + 1) -
        (1 / 30) * fwdDiff dx φ (i + 2) :=
  rfl

/-- General affine evaluation of `printedPolyRightEval`: for any `dx ≠ 0` and any `a b : ℝ`, the
printed stencil coefficients sum to `14 / 15`, yielding `(14 / 15) * a` rather than `a`. -/
theorem printedPolyRightEval_linear_eq {dx : ℝ} (hdx : dx ≠ 0) (a b : ℝ) (i : ℤ) :
    printedPolyRightEval dx (fun j ↦ a * uniformGridPoint dx j + b) i = (14 / 15) * a := by
  simp only [printedPolyRightEval_def, fwdDiff_affine hdx]
  ring

/-- Counterexample for the printed $p_1^+(x_i)$ formula on $\phi(x) = x$ with $\Delta x = 1$ at
$i = 0$: `printedPolyRightEval` gives `14 / 15`, whereas `(hjWeno5PolyRight ...).eval` gives `1`. -/
theorem printedPolyRightEval_ne_polyRight_eval_linear :
    printedPolyRightEval 1 (fun j ↦ uniformGridPoint 1 j) 0 = 14 / 15 ∧
      (hjWeno5PolyRight 1 (fun j ↦ uniformGridPoint 1 j) 0).eval (uniformGridPoint 1 0) = 1 ∧
      printedPolyRightEval 1 (fun j ↦ uniformGridPoint 1 j) 0 ≠
        (hjWeno5PolyRight 1 (fun j ↦ uniformGridPoint 1 j) 0).eval (uniformGridPoint 1 0) := by
  have hfn : (fun j : ℤ ↦ uniformGridPoint 1 j) =
      fun j ↦ (1 : ℝ) * uniformGridPoint 1 j + 0 := by
    funext j
    ring
  have hprinted : printedPolyRightEval 1 (fun j ↦ uniformGridPoint 1 j) 0 = 14 / 15 := by
    rw [hfn, printedPolyRightEval_linear_eq one_ne_zero 1 0 0]
    norm_num
  have hcanon :
      (hjWeno5PolyRight 1 (fun j ↦ uniformGridPoint 1 j) 0).eval (uniformGridPoint 1 0) = 1 := by
    rw [hjWeno5PolyRight_eval, hfn]
    simp only [fwdDiff_affine one_ne_zero]
    norm_num
  exact ⟨hprinted, hcanon, by rw [hprinted, hcanon]; norm_num⟩

/-- Consistency witness on $\phi(x) = x$ with $\Delta x = 1$ at $i = 0$: every forward difference
equals the exact cell average `1` of $\phi' = 1$, the symmetric Step 3 linear-weight combination of
`hjWeno5SubPolyRight` evaluates to `1`, and `printedPolyRightEval` disagrees with it. -/
theorem printedPolyRightEval_ne_step3_linear :
    (∀ j : ℤ,
        (1 / (1 : ℝ)) * ∫ ξ in uniformGridPoint 1 j..uniformGridPoint 1 (j + 1),
            (Polynomial.X : ℝ[X]).derivative.eval ξ =
          fwdDiff 1 (fun k ↦ uniformGridPoint 1 k) j ∧
        fwdDiff 1 (fun k ↦ uniformGridPoint 1 k) j = 1) ∧
      (Polynomial.X : ℝ[X]).derivative.eval (uniformGridPoint 1 0) = 1 ∧
      ∑ k : Fin 3, hjWeno5LinearWeightsRight k *
          (hjWeno5SubPolyRight k 1 (fun j ↦ uniformGridPoint 1 j) 0).eval
            (uniformGridPoint 1 0) = 1 ∧
      printedPolyRightEval 1 (fun j ↦ uniformGridPoint 1 j) 0 ≠
        ∑ k : Fin 3, hjWeno5LinearWeightsRight k *
          (hjWeno5SubPolyRight k 1 (fun j ↦ uniformGridPoint 1 j) 0).eval
            (uniformGridPoint 1 0) := by
  have hfn : (fun k : ℤ ↦ uniformGridPoint 1 k) =
      fun k ↦ (1 : ℝ) * uniformGridPoint 1 k + 0 := by
    funext k
    ring
  have hcell : ∀ j : ℤ,
      (1 / (1 : ℝ)) * ∫ ξ in uniformGridPoint 1 j..uniformGridPoint 1 (j + 1),
          (Polynomial.X : ℝ[X]).derivative.eval ξ =
        fwdDiff 1 (fun k ↦ uniformGridPoint 1 k) j ∧
      fwdDiff 1 (fun k ↦ uniformGridPoint 1 k) j = 1 := fun j ↦ by
    refine ⟨?_, ?_⟩
    · simpa only [Polynomial.eval_X] using cellAvg_derivative_eq_fwdDiff 1 Polynomial.X j
    · rw [hfn]
      exact fwdDiff_affine one_ne_zero 1 0 j
  have hstep3 :
      ∑ k : Fin 3, hjWeno5LinearWeightsRight k *
          (hjWeno5SubPolyRight k 1 (fun j ↦ uniformGridPoint 1 j) 0).eval
            (uniformGridPoint 1 0) = 1 := by
    rw [sum_hjWeno5LinearWeightsRight_mul_subPolyRight_eval]
    exact printedPolyRightEval_ne_polyRight_eval_linear.2.1
  have hne :
      printedPolyRightEval 1 (fun j ↦ uniformGridPoint 1 j) 0 ≠
        ∑ k : Fin 3, hjWeno5LinearWeightsRight k *
          (hjWeno5SubPolyRight k 1 (fun j ↦ uniformGridPoint 1 j) 0).eval
            (uniformGridPoint 1 0) := by
    rw [hstep3, printedPolyRightEval_ne_polyRight_eval_linear.1]
    norm_num
  exact ⟨hcell, by simp, hstep3, hne⟩

/-- Repaired formula for $p_1^+(x_i)$ with $+\frac{1}{30}\Delta_x^+\phi_{i+2}$: agrees identically
with `(hjWeno5PolyRight dx φ i).eval (uniformGridPoint dx i)` and with the symmetric Step 3
linear-weight combination of `hjWeno5SubPolyRight`. -/
theorem repairedPolyRightEval_eq (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    -(1 / 20) * fwdDiff dx φ (i - 2) + (9 / 20) * fwdDiff dx φ (i - 1) +
        (47 / 60) * fwdDiff dx φ i - (13 / 60) * fwdDiff dx φ (i + 1) +
        (1 / 30) * fwdDiff dx φ (i + 2) =
      (hjWeno5PolyRight dx φ i).eval (uniformGridPoint dx i) ∧
    -(1 / 20) * fwdDiff dx φ (i - 2) + (9 / 20) * fwdDiff dx φ (i - 1) +
        (47 / 60) * fwdDiff dx φ i - (13 / 60) * fwdDiff dx φ (i + 1) +
        (1 / 30) * fwdDiff dx φ (i + 2) =
      ∑ k : Fin 3, hjWeno5LinearWeightsRight k *
        (hjWeno5SubPolyRight k dx φ i).eval (uniformGridPoint dx i) :=
  ⟨(hjWeno5PolyRight_eval dx φ i).symm,
    (hjWeno5PolyRight_eval dx φ i).symm.trans
      (sum_hjWeno5LinearWeightsRight_mul_subPolyRight_eval dx φ i).symm⟩

/-- Exact fifth-order derivative reproduction of the repaired $p_1^+(x_i)$ formula on all
polynomials `f` of `natDegree ≤ 5` when `dx ≠ 0`. -/
theorem repairedPolyRightEval_poly_exact {dx : ℝ} (hdx : dx ≠ 0) {f : ℝ[X]}
    (hf : f.natDegree ≤ 5) (i : ℤ) :
    -(1 / 20) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) (i - 2) +
        (9 / 20) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) (i - 1) +
        (47 / 60) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) i -
        (13 / 60) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) (i + 1) +
        (1 / 30) * fwdDiff dx (fun j ↦ f.eval (uniformGridPoint dx j)) (i + 2) =
      f.derivative.eval (uniformGridPoint dx i) := by
  rw [(repairedPolyRightEval_eq dx (fun j ↦ f.eval (uniformGridPoint dx j)) i).1]
  exact hjWeno5PolyRight_eval_poly_exact hdx hf i

end PrintedRightPoly

end Papers.arxiv_1909_13263
