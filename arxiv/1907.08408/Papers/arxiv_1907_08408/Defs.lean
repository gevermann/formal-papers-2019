module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samik Pakhira, Snehasish Bose, Sk Monowar
   Hossein, "Solutions of a class of nonlinear matrix equations", arXiv:1907.08408,
   https://arxiv.org/abs/1907.08408. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.Loewner.PowerLipschitz
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Definitions and Shared Matrix Power Helpers for arXiv:1907.08408

Shared solution predicates, spectral/scalar interval parameters, fixed-point iteration operators,
and reusable Loewner-order, real-power, and continuity lemmas for Pakhira–Bose–Hossein,
*Solutions of a class of nonlinear matrix equations* (`arXiv:1907.08408`).

## Main declarations

- Solution predicates: `Papers.arxiv_1907_08408.IsEq1Solution`,
  `Papers.arxiv_1907_08408.IsEqu2Solution`, `Papers.arxiv_1907_08408.IsEq17Solution`.
- Exponent ratios and matrix interval bounds: `Papers.arxiv_1907_08408.minExpRatio`,
  `Papers.arxiv_1907_08408.maxExpRatio`, `Papers.arxiv_1907_08408.lowerC`,
  `Papers.arxiv_1907_08408.upperC1`, `Papers.arxiv_1907_08408.thm1LowerM`,
  `Papers.arxiv_1907_08408.thm1UpperN`, `Papers.arxiv_1907_08408.thm2LowerA`,
  `Papers.arxiv_1907_08408.eq17LowerM1`, `Papers.arxiv_1907_08408.eq17UpperN1`.
- Iterative schemes and contraction constants: `Papers.arxiv_1907_08408.thm6Beta`,
  `Papers.arxiv_1907_08408.thm6Delta`, `Papers.arxiv_1907_08408.thm6Step`,
  `Papers.arxiv_1907_08408.thm6Iter`, `Papers.arxiv_1907_08408.thm7A`,
  `Papers.arxiv_1907_08408.thm7Theta`, `Papers.arxiv_1907_08408.thm7Delta`,
  `Papers.arxiv_1907_08408.thm7Step`, `Papers.arxiv_1907_08408.thm7PairIter`,
  `Papers.arxiv_1907_08408.thm7IterX`, `Papers.arxiv_1907_08408.thm7IterY`.
- Reusable Loewner, spectral-norm, real-power, and continuity lemmas:
  `Papers.arxiv_1907_08408.conjugate_le_conjugate`,
  `Papers.arxiv_1907_08408.posDef_mul_posDef_mul_conjTranspose`,
  `Papers.arxiv_1907_08408.posDef_conjTranspose_mul_posDef_mul`,
  `Papers.arxiv_1907_08408.conjTranspose_mul_self_le_sq_norm_smul_one`,
  `Papers.arxiv_1907_08408.l2_opNorm_conjTranspose_mul_mul_le`,
  `Papers.arxiv_1907_08408.smul_one_rpow`, `Papers.arxiv_1907_08408.smul_one_rpow_le_rpow`,
  `Papers.arxiv_1907_08408.rpow_le_smul_one_rpow`,
  `Papers.arxiv_1907_08408.rpow_neg_le_smul_one_rpow_neg`,
  `Papers.arxiv_1907_08408.smul_one_rpow_neg_le_rpow_neg`,
  `Papers.arxiv_1907_08408.continuousOn_rpow_nonneg`,
  `Papers.arxiv_1907_08408.continuousOn_rpow_neg_posDef`.

## Source correspondence

Corresponds to `MH.tex` (`arXiv:1907.08408`):
- Equations `\eqref{eq:1}` (`MH.tex:131`), `\eqref{equ:2}` (`MH.tex:136`), `\eqref{eq:15}`
  (`MH.tex:446`), and `\eqref{eq:17}` (`MH.tex:544`).
- Scalar/matrix constants in `\ref{theorem:1}`–`\ref{theorem:3}`, `\ref{thm 1}`–`\ref{thm 3}`,
  `\ref{thm 6}`, and `\ref{thm 7}`.

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open Set
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_1907_08408

section SolutionPredicates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix `X : Matrix n n ℂ` is a Hermitian positive definite solution of equation `(1)`,
`X ^ s + Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B = Q`. -/
def IsEq1Solution (s t p : ℝ) (A B Q X : Matrix n n ℂ) : Prop :=
  X.PosDef ∧ X ^ s + Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B = Q

/-- Definitional expansion of `IsEq1Solution`. -/
theorem isEq1Solution_def (s t p : ℝ) (A B Q X : Matrix n n ℂ) :
    IsEq1Solution s t p A B Q X =
      (X.PosDef ∧ X ^ s + Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B = Q) := by
  rfl

/-- Characterization of `IsEq1Solution`. -/
@[simp, grind =]
theorem isEq1Solution_iff (s t p : ℝ) (A B Q X : Matrix n n ℂ) :
    IsEq1Solution s t p A B Q X ↔
      X.PosDef ∧ X ^ s + Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B = Q := by
  rfl

/-- A matrix `Y : Matrix n n ℂ` is a Hermitian positive definite solution of equation `(2)` /
`(15)`: `Y + Aᴴ * Y ^ (-(t / s)) * A + Bᴴ * Y ^ (-(p / s)) * B = Q`. -/
def IsEqu2Solution (s t p : ℝ) (A B Q Y : Matrix n n ℂ) : Prop :=
  Y.PosDef ∧ Y + Aᴴ * Y ^ (-(t / s)) * A + Bᴴ * Y ^ (-(p / s)) * B = Q

/-- Definitional expansion of `IsEqu2Solution`. -/
theorem isEqu2Solution_def (s t p : ℝ) (A B Q Y : Matrix n n ℂ) :
    IsEqu2Solution s t p A B Q Y =
      (Y.PosDef ∧ Y + Aᴴ * Y ^ (-(t / s)) * A + Bᴴ * Y ^ (-(p / s)) * B = Q) := by
  rfl

/-- Characterization of `IsEqu2Solution`. -/
@[simp, grind =]
theorem isEqu2Solution_iff (s t p : ℝ) (A B Q Y : Matrix n n ℂ) :
    IsEqu2Solution s t p A B Q Y ↔
      Y.PosDef ∧ Y + Aᴴ * Y ^ (-(t / s)) * A + Bᴴ * Y ^ (-(p / s)) * B = Q := by
  rfl

/-- A matrix `Y : Matrix n n ℂ` is a Hermitian positive definite solution of equation `(17)`,
`Y ^ (s / t) + Aᴴ * Y⁻¹ * A + Bᴴ * Y ^ (-(p / t)) * B = Q`. -/
def IsEq17Solution (s t p : ℝ) (A B Q Y : Matrix n n ℂ) : Prop :=
  Y.PosDef ∧ Y ^ (s / t) + Aᴴ * Y⁻¹ * A + Bᴴ * Y ^ (-(p / t)) * B = Q

/-- Definitional expansion of `IsEq17Solution`. -/
theorem isEq17Solution_def (s t p : ℝ) (A B Q Y : Matrix n n ℂ) :
    IsEq17Solution s t p A B Q Y =
      (Y.PosDef ∧ Y ^ (s / t) + Aᴴ * Y⁻¹ * A + Bᴴ * Y ^ (-(p / t)) * B = Q) := by
  rfl

/-- Characterization of `IsEq17Solution`. -/
@[simp, grind =]
theorem isEq17Solution_iff (s t p : ℝ) (A B Q Y : Matrix n n ℂ) :
    IsEq17Solution s t p A B Q Y ↔
      Y.PosDef ∧ Y ^ (s / t) + Aᴴ * Y⁻¹ * A + Bᴴ * Y ^ (-(p / t)) * B = Q := by
  rfl

end SolutionPredicates

section ExponentRatios

/-- The minimum normalized exponent `q = min (t / s) (p / s)`. -/
def minExpRatio (s t p : ℝ) : ℝ := min (t / s) (p / s)

/-- Definitional expansion of `minExpRatio`. -/
theorem minExpRatio_def (s t p : ℝ) : minExpRatio s t p = min (t / s) (p / s) := by rfl

/-- The maximum normalized exponent `q̃ = max (t / s) (p / s)`. -/
def maxExpRatio (s t p : ℝ) : ℝ := max (t / s) (p / s)

/-- Definitional expansion of `maxExpRatio`. -/
theorem maxExpRatio_def (s t p : ℝ) : maxExpRatio s t p = max (t / s) (p / s) := by rfl

end ExponentRatios

section ParametersAndIterations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For Hermitian `Q`, the conjugated matrix `A * Q⁻¹ * Aᴴ` is Hermitian. -/
theorem isHermitian_mul_inv_mul_conjTranspose (A : Matrix n n ℂ) {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) : (A * Q⁻¹ * Aᴴ).IsHermitian := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.isHermitian_conjTranspose_mul_mul Aᴴ hQ.inv

omit [Fintype n] in
/-- For Hermitian `Q` and real scalar `r`, `Q - r • 1` is Hermitian. -/
theorem isHermitian_sub_smul_one {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (r : ℝ) :
    (Q - r • (1 : Matrix n n ℂ)).IsHermitian := by
  refine hQ.sub ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]

omit [DecidableEq n] in
/-- For any matrix `M`, `Mᴴ * M` is Hermitian. -/
theorem isHermitian_conjTranspose_mul_self (M : Matrix n n ℂ) : (Mᴴ * M).IsHermitian :=
  (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian

omit [DecidableEq n] in
/-- For Hermitian `Q` and scalars `u, v : ℝ`, `Q - u • (Aᴴ * A) - v • (Bᴴ * B)` is Hermitian. -/
theorem isHermitian_sub_smul_gram_sub_smul_gram {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (u v : ℝ) (A B : Matrix n n ℂ) :
    (Q - u • (Aᴴ * A) - v • (Bᴴ * B)).IsHermitian := by
  have hsmul : ∀ (c : ℝ) (M : Matrix n n ℂ), M.IsHermitian → (c • M).IsHermitian :=
    fun c M hM ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]
  exact (hQ.sub (hsmul u _ (isHermitian_conjTranspose_mul_self A))).sub
    (hsmul v _ (isHermitian_conjTranspose_mul_self B))

/-- Fixed-point operator `f(Y) = Q - Aᴴ * Y ^ (-(t / s)) * A - Bᴴ * Y ^ (-(p / s)) * B`
for equations `(2)` and `(15)`. -/
def thm6Step (s t p : ℝ) (A B Q Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Q - Aᴴ * Y ^ (-(t / s)) * A - Bᴴ * Y ^ (-(p / s)) * B

/-- Definitional expansion of `thm6Step`. -/
theorem thm6Step_def (s t p : ℝ) (A B Q Y : Matrix n n ℂ) :
    thm6Step s t p A B Q Y = Q - Aᴴ * Y ^ (-(t / s)) * A - Bᴴ * Y ^ (-(p / s)) * B := by
  rfl

/-- Fixed-point iteration sequence `Y_0 = α • 1`, `Y_{n+1} = thm6Step s t p A B Q (Y_n)`. -/
def thm6Iter (s t p α : ℝ) (A B Q : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => α • 1
  | k + 1 => thm6Step s t p A B Q (thm6Iter s t p α A B Q k)

/-- Initial iterate `thm6Iter s t p α A B Q 0 = α • 1`. -/
@[simp, grind =]
theorem thm6Iter_zero (s t p α : ℝ) (A B Q : Matrix n n ℂ) :
    thm6Iter s t p α A B Q 0 = α • (1 : Matrix n n ℂ) := by
  rfl

/-- Recurrence `thm6Iter s t p α A B Q (k + 1) = thm6Step s t p A B Q (thm6Iter ... k)`. -/
@[simp, grind =]
theorem thm6Iter_succ (s t p α : ℝ) (A B Q : Matrix n n ℂ) (k : ℕ) :
    thm6Iter s t p α A B Q (k + 1) = thm6Step s t p A B Q (thm6Iter s t p α A B Q k) := by
  rfl

/-- Contraction factor `δ = (t / s) * ‖A‖ ^ 2 * β ^ (-(t / s) - 1) +
(p / s) * ‖B‖ ^ 2 * β ^ (-(p / s) - 1)`. -/
def thm6Delta (s t p β : ℝ) (A B : Matrix n n ℂ) : ℝ :=
  (t / s) * ‖A‖ ^ 2 * β ^ (-(t / s) - 1) + (p / s) * ‖B‖ ^ 2 * β ^ (-(p / s) - 1)

/-- Definitional expansion of `thm6Delta`. -/
theorem thm6Delta_def (s t p β : ℝ) (A B : Matrix n n ℂ) :
    thm6Delta s t p β A B =
      (t / s) * ‖A‖ ^ 2 * β ^ (-(t / s) - 1) + (p / s) * ‖B‖ ^ 2 * β ^ (-(p / s) - 1) := by
  rfl

/-- Mixed monotone fixed-point operator
`F(X, Y) = A * (Q - X ^ (s / t) - Bᴴ * Y ^ (-(p / t)) * B)⁻¹ * Aᴴ` for equation `(17)`. -/
def thm7Step (s t p : ℝ) (A B Q X Y : Matrix n n ℂ) : Matrix n n ℂ :=
  A * (Q - X ^ (s / t) - Bᴴ * Y ^ (-(p / t)) * B)⁻¹ * Aᴴ

/-- Definitional expansion of `thm7Step`. -/
theorem thm7Step_def (s t p : ℝ) (A B Q X Y : Matrix n n ℂ) :
    thm7Step s t p A B Q X Y =
      A * (Q - X ^ (s / t) - Bᴴ * Y ^ (-(p / t)) * B)⁻¹ * Aᴴ := by
  rfl

/-- Coupled Picard iterate pair `(X_k, Y_k)` starting at `(a • 1, b • 1)`. -/
def thm7PairIter (s t p a b : ℝ) (A B Q : Matrix n n ℂ) : ℕ → Matrix n n ℂ × Matrix n n ℂ
  | 0 => (a • 1, b • 1)
  | k + 1 =>
    let z := thm7PairIter s t p a b A B Q k
    (thm7Step s t p A B Q z.1 z.2, thm7Step s t p A B Q z.2 z.1)

/-- First coupled sequence `X_k = (thm7PairIter ... k).1`. -/
def thm7IterX (s t p a b : ℝ) (A B Q : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  (thm7PairIter s t p a b A B Q k).1

/-- Second coupled sequence `Y_k = (thm7PairIter ... k).2`. -/
def thm7IterY (s t p a b : ℝ) (A B Q : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  (thm7PairIter s t p a b A B Q k).2

/-- Initial value `thm7PairIter s t p a b A B Q 0 = (a • 1, b • 1)`. -/
@[simp, grind =]
theorem thm7PairIter_zero (s t p a b : ℝ) (A B Q : Matrix n n ℂ) :
    thm7PairIter s t p a b A B Q 0 = (a • (1 : Matrix n n ℂ), b • (1 : Matrix n n ℂ)) := by
  rfl

/-- Recurrence step for `thm7PairIter`. -/
@[simp, grind =]
theorem thm7PairIter_succ (s t p a b : ℝ) (A B Q : Matrix n n ℂ) (k : ℕ) :
    thm7PairIter s t p a b A B Q (k + 1) =
      (thm7Step s t p A B Q (thm7IterX s t p a b A B Q k) (thm7IterY s t p a b A B Q k),
        thm7Step s t p A B Q (thm7IterY s t p a b A B Q k) (thm7IterX s t p a b A B Q k)) := by
  rfl

/-- Initial value `thm7IterX ... 0 = a • 1`. -/
@[simp, grind =]
theorem thm7IterX_zero (s t p a b : ℝ) (A B Q : Matrix n n ℂ) :
    thm7IterX s t p a b A B Q 0 = a • (1 : Matrix n n ℂ) := by
  rfl

/-- Initial value `thm7IterY ... 0 = b • 1`. -/
@[simp, grind =]
theorem thm7IterY_zero (s t p a b : ℝ) (A B Q : Matrix n n ℂ) :
    thm7IterY s t p a b A B Q 0 = b • (1 : Matrix n n ℂ) := by
  rfl

/-- Recurrence `X_{k+1} = thm7Step s t p A B Q X_k Y_k`. -/
@[simp, grind =]
theorem thm7IterX_succ (s t p a b : ℝ) (A B Q : Matrix n n ℂ) (k : ℕ) :
    thm7IterX s t p a b A B Q (k + 1) =
      thm7Step s t p A B Q (thm7IterX s t p a b A B Q k) (thm7IterY s t p a b A B Q k) := by
  rfl

/-- Recurrence `Y_{k+1} = thm7Step s t p A B Q Y_k X_k`. -/
@[simp, grind =]
theorem thm7IterY_succ (s t p a b : ℝ) (A B Q : Matrix n n ℂ) (k : ℕ) :
    thm7IterY s t p a b A B Q (k + 1) =
      thm7Step s t p A B Q (thm7IterY s t p a b A B Q k) (thm7IterX s t p a b A B Q k) := by
  rfl

/-- Contraction parameter `δ = 2 * max ((s / t) * ‖A‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (s / t - 1))
((p / t) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (-(p / t) - 1))`. -/
def thm7Delta (s t p a θ : ℝ) (A B : Matrix n n ℂ) : ℝ :=
  2 * max ((s / t) * ‖A‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (s / t - 1))
    ((p / t) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (-(p / t) - 1))

/-- Definitional expansion of `thm7Delta`. -/
theorem thm7Delta_def (s t p a θ : ℝ) (A B : Matrix n n ℂ) :
    thm7Delta s t p a θ A B =
      2 * max ((s / t) * ‖A‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (s / t - 1))
        ((p / t) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (-(p / t) - 1)) := by
  rfl

section NonemptyParams

variable [Nonempty n]

/-- Scalar lower bound `c = max (λ_n(A * Q⁻¹ * Aᴴ) ^ (1 / t)) (λ_n(B * Q⁻¹ * Bᴴ) ^ (1 / p))`. -/
def lowerC (t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : ℝ :=
  max ((isHermitian_mul_inv_mul_conjTranspose A hQ).minEigenvalue ^ (1 / t))
    ((isHermitian_mul_inv_mul_conjTranspose B hQ).minEigenvalue ^ (1 / p))

/-- Definitional expansion of `lowerC`. -/
theorem lowerC_def (t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    lowerC t p A B Q hQ =
      max ((isHermitian_mul_inv_mul_conjTranspose A hQ).minEigenvalue ^ (1 / t))
        ((isHermitian_mul_inv_mul_conjTranspose B hQ).minEigenvalue ^ (1 / p)) := by
  rfl

/-- Scalar `c₁ = max (λ_1(A * Q⁻¹ * Aᴴ) ^ (1 / t)) (λ_1(B * Q⁻¹ * Bᴴ) ^ (1 / p))`. -/
def upperC1 (t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : ℝ :=
  max ((isHermitian_mul_inv_mul_conjTranspose A hQ).maxEigenvalue ^ (1 / t))
    ((isHermitian_mul_inv_mul_conjTranspose B hQ).maxEigenvalue ^ (1 / p))

/-- Definitional expansion of `upperC1`. -/
theorem upperC1_def (t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    upperC1 t p A B Q hQ =
      max ((isHermitian_mul_inv_mul_conjTranspose A hQ).maxEigenvalue ^ (1 / t))
        ((isHermitian_mul_inv_mul_conjTranspose B hQ).maxEigenvalue ^ (1 / p)) := by
  rfl

/-- Auxiliary matrix `A' = A * (Q - c ^ s • 1)⁻¹ * Aᴴ`. -/
def thm1MatA (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : Matrix n n ℂ :=
  A * (Q - (lowerC t p A B Q hQ) ^ s • (1 : Matrix n n ℂ))⁻¹ * Aᴴ

/-- Definitional expansion of `thm1MatA`. -/
theorem thm1MatA_def (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    thm1MatA s t p A B Q hQ =
      A * (Q - (lowerC t p A B Q hQ) ^ s • (1 : Matrix n n ℂ))⁻¹ * Aᴴ := by
  rfl

/-- Auxiliary matrix `B' = B * (Q - c ^ s • 1)⁻¹ * Bᴴ`. -/
def thm1MatB (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : Matrix n n ℂ :=
  B * (Q - (lowerC t p A B Q hQ) ^ s • (1 : Matrix n n ℂ))⁻¹ * Bᴴ

/-- Definitional expansion of `thm1MatB`. -/
theorem thm1MatB_def (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    thm1MatB s t p A B Q hQ =
      B * (Q - (lowerC t p A B Q hQ) ^ s • (1 : Matrix n n ℂ))⁻¹ * Bᴴ := by
  rfl

/-- Lower scalar `m = max (λ_n(A') ^ (1 / t)) (λ_n(B') ^ (1 / p))` from the sharpened spectral
interval `[mI, N]`. -/
def thm1LowerM (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : ℝ :=
  max
    ((isHermitian_mul_inv_mul_conjTranspose A
      (isHermitian_sub_smul_one hQ (lowerC t p A B Q hQ ^ s))).minEigenvalue ^ (1 / t))
    ((isHermitian_mul_inv_mul_conjTranspose B
      (isHermitian_sub_smul_one hQ (lowerC t p A B Q hQ ^ s))).minEigenvalue ^ (1 / p))

/-- Definitional expansion of `thm1LowerM`. -/
theorem thm1LowerM_def (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    thm1LowerM s t p A B Q hQ =
      max
        ((isHermitian_mul_inv_mul_conjTranspose A
          (isHermitian_sub_smul_one hQ (lowerC t p A B Q hQ ^ s))).minEigenvalue ^ (1 / t))
        ((isHermitian_mul_inv_mul_conjTranspose B
          (isHermitian_sub_smul_one hQ (lowerC t p A B Q hQ ^ s))).minEigenvalue ^ (1 / p)) := by
  rfl

/-- Pre-root matrix `N^s` in the sharpened upper bound `[mI, N]`. -/
def thm1UpperNInner (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : Matrix n n ℂ :=
  Q - ((hQ.inv.minEigenvalue / hQ.inv.maxEigenvalue) ^ ((t - 1) / s)) •
      (Aᴴ * Q ^ (-(t / s)) * A) -
    ((hQ.inv.minEigenvalue / hQ.inv.maxEigenvalue) ^ ((p - 1) / s)) •
      (Bᴴ * Q ^ (-(p / s)) * B)

/-- Definitional expansion of `thm1UpperNInner`. -/
theorem thm1UpperNInner_def (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    thm1UpperNInner s t p A B Q hQ =
      Q - ((hQ.inv.minEigenvalue / hQ.inv.maxEigenvalue) ^ ((t - 1) / s)) •
          (Aᴴ * Q ^ (-(t / s)) * A) -
        ((hQ.inv.minEigenvalue / hQ.inv.maxEigenvalue) ^ ((p - 1) / s)) •
          (Bᴴ * Q ^ (-(p / s)) * B) := by
  rfl

/-- Upper matrix bound `N = (thm1UpperNInner s t p A B Q hQ) ^ (1 / s)`. -/
def thm1UpperN (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : Matrix n n ℂ :=
  (thm1UpperNInner s t p A B Q hQ) ^ (1 / s)

/-- Definitional expansion of `thm1UpperN`. -/
theorem thm1UpperN_def (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    thm1UpperN s t p A B Q hQ = (thm1UpperNInner s t p A B Q hQ) ^ (1 / s) := by
  rfl

/-- Scalar `a = λ_n(A * Q⁻¹ * Aᴴ) ^ (s / t) + λ_n(B * Q⁻¹ * Bᴴ) ^ (s / p)` in the uniqueness
criterion with `[cI, Q^(1/s)]`. -/
def thm2LowerA (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : ℝ :=
  (isHermitian_mul_inv_mul_conjTranspose A hQ).minEigenvalue ^ (s / t) +
    (isHermitian_mul_inv_mul_conjTranspose B hQ).minEigenvalue ^ (s / p)

/-- Definitional expansion of `thm2LowerA`. -/
theorem thm2LowerA_def (s t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    thm2LowerA s t p A B Q hQ =
      (isHermitian_mul_inv_mul_conjTranspose A hQ).minEigenvalue ^ (s / t) +
        (isHermitian_mul_inv_mul_conjTranspose B hQ).minEigenvalue ^ (s / p) := by
  rfl

/-- Lower spectral parameter `β = λ_n(Q - α ^ (-(t / s)) • (Aᴴ * A) - α ^ (-(p / s)) • (Bᴴ * B))`.
-/
def thm6Beta (s t p α : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : ℝ :=
  (isHermitian_sub_smul_gram_sub_smul_gram hQ (α ^ (-(t / s))) (α ^ (-(p / s))) A B).minEigenvalue

/-- Definitional expansion of `thm6Beta`. -/
theorem thm6Beta_def (s t p α : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    thm6Beta s t p α A B Q hQ =
      (isHermitian_sub_smul_gram_sub_smul_gram hQ
        (α ^ (-(t / s))) (α ^ (-(p / s))) A B).minEigenvalue := by
  rfl

/-- Scalar `a = λ_n(A * Q⁻¹ * Aᴴ)` in the coupled fixed-point iteration for equation `(17)`. -/
def thm7A (A Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : ℝ :=
  (isHermitian_mul_inv_mul_conjTranspose A hQ).minEigenvalue

/-- Definitional expansion of `thm7A`. -/
theorem thm7A_def (A Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    thm7A A Q hQ = (isHermitian_mul_inv_mul_conjTranspose A hQ).minEigenvalue := by
  rfl

/-- Scalar `θ = b⁻¹ * λ_n(Aᴴ * A)` in the coupled fixed-point iteration for equation `(17)`. -/
def thm7Theta (b : ℝ) (A : Matrix n n ℂ) : ℝ :=
  b⁻¹ * (isHermitian_conjTranspose_mul_self A).minEigenvalue

/-- Definitional expansion of `thm7Theta`. -/
theorem thm7Theta_def (b : ℝ) (A : Matrix n n ℂ) :
    thm7Theta b A = b⁻¹ * (isHermitian_conjTranspose_mul_self A).minEigenvalue := by
  rfl

/-- Lower scalar bound `m₁` for solutions of equation `(17)`. -/
def eq17LowerM1 (t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : ℝ :=
  let mAQ := (isHermitian_mul_inv_mul_conjTranspose A hQ).minEigenvalue
  let mBQ := (isHermitian_mul_inv_mul_conjTranspose B hQ).minEigenvalue
  let MBQ := (isHermitian_mul_inv_mul_conjTranspose B hQ).maxEigenvalue
  max mAQ ((mBQ / MBQ) ^ (t / p - 1) * mBQ ^ (t / p))

/-- Definitional expansion of `eq17LowerM1`. -/
theorem eq17LowerM1_def (t p : ℝ) (A B Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    eq17LowerM1 t p A B Q hQ =
      max (isHermitian_mul_inv_mul_conjTranspose A hQ).minEigenvalue
        (((isHermitian_mul_inv_mul_conjTranspose B hQ).minEigenvalue /
          (isHermitian_mul_inv_mul_conjTranspose B hQ).maxEigenvalue) ^ (t / p - 1) *
          (isHermitian_mul_inv_mul_conjTranspose B hQ).minEigenvalue ^ (t / p)) := by
  rfl

/-- Upper matrix bound `N₁ = (λ_1(Q) / λ_n(Q)) ^ (t / s - 1) • Q ^ (t / s)` for solutions of `(17)`.
-/
def eq17UpperN1 (s t : ℝ) (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : Matrix n n ℂ :=
  (hQ.maxEigenvalue / hQ.minEigenvalue) ^ (t / s - 1) • Q ^ (t / s)

/-- Definitional expansion of `eq17UpperN1`. -/
theorem eq17UpperN1_def (s t : ℝ) (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    eq17UpperN1 s t Q hQ = (hQ.maxEigenvalue / hQ.minEigenvalue) ^ (t / s - 1) • Q ^ (t / s) := by
  rfl

end NonemptyParams

end ParametersAndIterations

section SharedMatrixHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Congruence preserves Loewner inequalities: `A ≤ B → C * A * Cᴴ ≤ C * B * Cᴴ`. -/
theorem conjugate_le_conjugate {A B : Matrix n n ℂ} (C : Matrix n n ℂ) (hab : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

/-- Strict congruence preserves positive definiteness when `C` is invertible:
`A.PosDef → IsUnit C → (C * A * Cᴴ).PosDef`. -/
theorem posDef_mul_posDef_mul_conjTranspose {A C : Matrix n n ℂ} (hA : A.PosDef)
    (hC : IsUnit C) : (C * A * Cᴴ).PosDef := by
  have hCstar : IsUnit Cᴴ := by rw [← Matrix.star_eq_conjTranspose]; exact hC.star
  have heq : C * A * Cᴴ = (Cᴴ)ᴴ * A * Cᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  exact heq ▸ hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCstar)

/-- Left-conjugate congruence preserves positive definiteness when `C` is invertible:
`A.PosDef → IsUnit C → (Cᴴ * A * C).PosDef`. -/
theorem posDef_conjTranspose_mul_posDef_mul {A C : Matrix n n ℂ} (hA : A.PosDef)
    (hC : IsUnit C) : (Cᴴ * A * C).PosDef :=
  hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC)

/-- Gram matrix upper bound in the Loewner order: `Mᴴ * M ≤ ‖M‖ ^ 2 • 1`. -/
theorem conjTranspose_mul_self_le_sq_norm_smul_one (M : Matrix n n ℂ) :
    Mᴴ * M ≤ ‖M‖ ^ 2 • (1 : Matrix n n ℂ) := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim (Mᴴ * M) 0, Subsingleton.elim (1 : Matrix n n ℂ) 0]
  · have hM := Matrix.posSemidef_conjTranspose_mul_self M
    have hnorm : ‖Mᴴ * M‖ = ‖M‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
    have hle := Matrix.IsHermitian.le_maxEigenvalue_smul_one hM.isHermitian
    rwa [← hM.l2_opNorm_eq_maxEigenvalue, hnorm] at hle

/-- Operator-norm bound on symmetric congruence: `‖Aᴴ * M * A‖ ≤ ‖A‖ ^ 2 * ‖M‖`. -/
theorem l2_opNorm_conjTranspose_mul_mul_le (A M : Matrix n n ℂ) :
    ‖Aᴴ * M * A‖ ≤ ‖A‖ ^ 2 * ‖M‖ := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := ℂ)
  calc ‖Aᴴ * M * A‖
      ≤ ‖Aᴴ * M‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Aᴴ‖ * ‖M‖) * ‖A‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖A‖ ^ 2 * ‖M‖ := by rw [Matrix.l2_opNorm_conjTranspose, sq]; ring

/-- Real power of a positive scalar multiple of the identity: `(c • 1) ^ r = c ^ r • 1`. -/
theorem smul_one_rpow {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (c • (1 : Matrix n n ℂ)) ^ r = c ^ r • (1 : Matrix n n ℂ) := by
  rw [(Matrix.PosDef.one (n := n) (R := ℂ)).smul_rpow hc r, CFC.one_rpow]

/-- Lower scalar-identity bound propagates under arbitrary nonnegative real powers:
if `0 < c`, `0 ≤ r`, and `c • 1 ≤ X`, then `c ^ r • 1 ≤ X ^ r`. -/
theorem smul_one_rpow_le_rpow {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) {X : Matrix n n ℂ}
    (hX : c • (1 : Matrix n n ℂ) ≤ X) :
    c ^ r • (1 : Matrix n n ℂ) ≤ X ^ r := by
  have hc_psd : (c • (1 : Matrix n n ℂ)).PosSemidef :=
    ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hc).posSemidef
  have hcomm : Commute (c • (1 : Matrix n n ℂ)) X := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  simpa only [smul_one_rpow hc r] using hc_psd.rpow_le_rpow_of_commute hr hX hcomm

/-- Upper scalar-identity bound propagates under arbitrary nonnegative real powers:
if `X.PosSemidef`, `0 ≤ c`, `0 ≤ r`, and `X ≤ c • 1`, then `X ^ r ≤ c ^ r • 1`. -/
theorem rpow_le_smul_one_rpow {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) {X : Matrix n n ℂ}
    (hX : X.PosSemidef) (hXc : X ≤ c • (1 : Matrix n n ℂ)) :
    X ^ r ≤ c ^ r • (1 : Matrix n n ℂ) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_smul] at hXc ⊢
    have hX0 : X = 0 := le_antisymm hXc hX.nonneg
    subst hX0
    rcases hr.eq_or_lt with rfl | hr_pos
    · rw [CFC.rpow_zero 0 hX.nonneg, Real.rpow_zero, one_smul]
    · change CFC.rpow (0 : Matrix n n ℂ) r ≤ _
      rw [CFC.zero_rpow hr_pos.ne', Real.zero_rpow hr_pos.ne', zero_smul]
  · have hcomm : Commute X (c • (1 : Matrix n n ℂ)) := by
      rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    simpa only [smul_one_rpow hc_pos r] using hX.rpow_le_rpow_of_commute hr hXc hcomm

/-- Lower scalar-identity bound reverses to an upper bound under arbitrary nonpositive real powers:
if `0 < c`, `0 ≤ r`, and `c • 1 ≤ X`, then `X ^ (-r) ≤ c ^ (-r) • 1`. -/
theorem rpow_neg_le_smul_one_rpow_neg {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) {X : Matrix n n ℂ}
    (hX : c • (1 : Matrix n n ℂ) ≤ X) :
    X ^ (-r) ≤ c ^ (-r) • (1 : Matrix n n ℂ) := by
  have hXpos : X.PosDef := Matrix.posDef_of_smul_one_le hc hX
  have hinv : X⁻¹ ≤ c⁻¹ • (1 : Matrix n n ℂ) := by
    have h := ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hc).inv_le_inv hX
    have hcinv : (c • (1 : Matrix n n ℂ))⁻¹ = c⁻¹ • (1 : Matrix n n ℂ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne',
        one_smul]
    rwa [hcinv] at h
  rw [hXpos.rpow_neg r, Real.rpow_neg hc.le, ← Real.inv_rpow hc.le]
  exact rpow_le_smul_one_rpow (inv_nonneg.mpr hc.le) hr hXpos.inv.posSemidef hinv

/-- Upper scalar-identity bound reverses to a lower bound under arbitrary nonpositive real powers:
if `X.PosDef`, `0 < c`, `0 ≤ r`, and `X ≤ c • 1`, then `c ^ (-r) • 1 ≤ X ^ (-r)`. -/
theorem smul_one_rpow_neg_le_rpow_neg {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) {X : Matrix n n ℂ}
    (hX : X.PosDef) (hXc : X ≤ c • (1 : Matrix n n ℂ)) :
    c ^ (-r) • (1 : Matrix n n ℂ) ≤ X ^ (-r) := by
  have hinv : c⁻¹ • (1 : Matrix n n ℂ) ≤ X⁻¹ := by
    have h := hX.inv_le_inv hXc
    have hcinv : (c • (1 : Matrix n n ℂ))⁻¹ = c⁻¹ • (1 : Matrix n n ℂ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne',
        one_smul]
    rwa [hcinv] at h
  rw [hX.rpow_neg r, Real.rpow_neg hc.le, ← Real.inv_rpow hc.le]
  exact smul_one_rpow_le_rpow (inv_pos.mpr hc) hr hinv

/-- Continuity of `X ↦ X ^ r` (`0 ≤ r`) on any subset of Hermitian positive semidefinite matrices.
-/
theorem continuousOn_rpow_nonneg {S : Set (Matrix n n ℂ)} (hS : ∀ X ∈ S, X.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : ContinuousOn (fun X : Matrix n n ℂ ↦ X ^ r) S := by
  have hcfc : ContinuousOn (cfc (fun x : ℝ ↦ x ^ r) : Matrix n n ℂ → Matrix n n ℂ) S :=
    (TauCeti.continuousOn_matrix_cfc (Real.continuous_rpow_const hr)).mono
      fun X hX ↦ (hS X hX).isHermitian
  exact hcfc.congr fun X hX ↦ CFC.rpow_eq_cfc_real (hS X hX).nonneg

/-- Continuity of `X ↦ X ^ (-r)` (`0 ≤ r`) on any subset of positive definite matrices. -/
theorem continuousOn_rpow_neg_posDef {S : Set (Matrix n n ℂ)} (hS : ∀ X ∈ S, X.PosDef)
    {r : ℝ} (hr : 0 ≤ r) : ContinuousOn (fun X : Matrix n n ℂ ↦ X ^ (-r)) S := by
  have hinv_cont : ContinuousOn (fun X : Matrix n n ℂ ↦ X⁻¹) S := fun X hX ↦
    (ContinuousAt.matrix_inv continuousAt_id
      ((Matrix.isUnit_iff_isUnit_det X).mp (hS X hX).isUnit).ne_zero).continuousWithinAt
  have hpow_cont : ContinuousOn (cfc (fun x : ℝ ↦ x ^ r) : Matrix n n ℂ → Matrix n n ℂ)
      ((fun X : Matrix n n ℂ ↦ X⁻¹) '' S) := by
    refine (TauCeti.continuousOn_matrix_cfc (Real.continuous_rpow_const hr)).mono ?_
    rintro _ ⟨X, hX, rfl⟩
    exact (hS X hX).inv.isHermitian
  refine (hpow_cont.comp hinv_cont (Set.mapsTo_image _ S)).congr fun X hX ↦ ?_
  dsimp only [Function.comp_def]
  rw [(hS X hX).rpow_neg r, CFC.rpow_eq_cfc_real (hS X hX).inv.posSemidef.nonneg]

end SharedMatrixHelpers

end Papers.arxiv_1907_08408
