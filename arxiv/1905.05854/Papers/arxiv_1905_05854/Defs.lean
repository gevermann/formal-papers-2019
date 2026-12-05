module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Jokić, Ivica Nakić, "On Structured
   Lyapunov Functions and Dissipativity in Interconnected LTI Systems", arXiv:1905.05854 (v1),
   https://arxiv.org/abs/1905.05854v1, DOI: https://doi.org/10.1109/TAC.2019.2915751. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Core Definitions for Structured Lyapunov Functions and Dissipativity in Interconnected Systems

This module provides the core mathematical structures and foundational equivalences for the
formalization of Andrej Jokić and Ivica Nakić, *On Structured Lyapunov Functions and Dissipativity
in Interconnected LTI Systems* (`arXiv:1905.05854v1`), under standard Lean axioms:

1. **Quadratic supply functions** (`QuadraticSupply`), block-matrix representation, algebraic
   operations (`zero`, `neg`, `add`, `directSum`), interconnection-neutral supply rates
   (`neutralPartner`, `IsNeutral`), and output nonpositivity (`IsOutputNonpos`).
2. **Linear time-invariant systems** (`LTISystem`), strict quadratic dissipativity
   (`IsStrictlyDissipative`), the dissipativity linear matrix inequality (`dissipativityLMI`),
   storage-function differentiation along trajectories, and quadratic Lyapunov stability
   (`AdmitsQuadraticLyapunov`).
3. **Two-port open and autonomous interconnections** (`TwoPortLTI`, `IsWellPosedPair`,
   `interconnectTwo`, `IsWellPosedAutoPair`, `interconnectAutoMatrix`) with behavioral
   existence-and-uniqueness characterizations of the internal signals.
4. **Uncertain feedback systems** (`LTISystem.feedbackMatrix`, `UncertainOpenLTI`,
   `UncertainOpenLTI.feedbackLTI`), robust exponential stability, robust strict dissipativity,
   and the stability and performance multiplier linear matrix inequalities (`stabLMIb`,
   `perfLMI2b`).
-/

public section

open Matrix

namespace Papers.arxiv_1905_05854

/-! ### Private matrix-algebra helpers -/

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_mulVec_elim {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₁ n₂ ℝ) (C : Matrix m₂ n₁ ℝ) (D : Matrix m₂ n₂ ℝ)
    (x : n₁ → ℝ) (y : n₂ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  simp [Matrix.fromBlocks_mulVec]

private lemma quadForm_conj {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (W : Matrix m m ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Mᵀ * W * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (W *ᵥ (M *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma isSymm_conj {m n : Type*} [Fintype m]
    (M : Matrix m n ℝ) {W : Matrix m m ℝ} (hW : W.IsSymm) : (Mᵀ * W * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hW.eq, Matrix.mul_assoc]

private lemma quadForm_offDiag_symm {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (u w : ι → ℝ) :
    (Sum.elim u w) ⬝ᵥ (Matrix.fromBlocks 0 P P 0 *ᵥ Sum.elim u w) =
      2 * (u ⬝ᵥ (P *ᵥ w)) := by
  simp only [fromBlocks_mulVec_elim, Matrix.zero_mulVec, zero_add, add_zero, sum_elim_dotProduct]
  have hcomm : w ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← hP.eq, Matrix.vecMul_transpose, dotProduct_comm, hP.eq]
  linarith

private lemma isSymm_offDiag_symm {ι : Type*} {P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    (Matrix.fromBlocks (0 : Matrix ι ι ℝ) P P 0).IsSymm := by
  simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hP.eq]

private lemma symm_eq_zero_of_quadForm_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (h : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) = 0) : M = 0 := by
  classical
  ext i j
  have h1 := h (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h2 := h (Pi.single i (1 : ℝ))
  have h3 := h (Pi.single j (1 : ℝ))
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single_one,
    single_dotProduct, one_mul, Matrix.col_apply] at h1 h2 h3
  have hji : M j i = M i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM.eq i) j
  simp only [Matrix.zero_apply]
  linarith

private lemma sum_elim_ne_zero_iff {α β : Type*} (x : α → ℝ) (y : β → ℝ) :
    Sum.elim x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  rw [ne_eq, ← not_and_or]
  refine not_congr ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · ext a; simpa using congrFun h (Sum.inl a)
  · ext b; simpa using congrFun h (Sum.inr b)
  · ext z; cases z <;> simp [hx, hy]

private lemma sum_elim_comp {α β γ : Type*} (v : α ⊕ β → γ) :
    Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by ext z; cases z <;> rfl

private lemma isUnit_one_sub_mul_of {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Matrix p q ℝ) (Y : Matrix q p ℝ)
    (h : IsUnit (1 - X * Y)) : IsUnit (1 - Y * X) := by
  rcases h with ⟨u, hu⟩
  let U : Matrix p p ℝ := ↑u⁻¹
  have hmul : (1 - X * Y) * U = 1 := by rw [← hu]; exact u.mul_inv
  have hmul' : U * (1 - X * Y) = 1 := by rw [← hu]; exact u.inv_mul
  have hright : (1 - Y * X) * (1 + Y * U * X) = 1 := by
    have h1 : (1 - Y * X) * (Y * U * X) = Y * ((1 - X * Y) * U) * X := by
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.mul_one, h1, hmul, Matrix.mul_one, sub_add_cancel]
  have hleft : (1 + Y * U * X) * (1 - Y * X) = 1 := by
    have h1 : (Y * U * X) * (1 - Y * X) = Y * (U * (1 - X * Y)) * X := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    rw [Matrix.add_mul, Matrix.one_mul, h1, hmul', Matrix.mul_one, sub_add_cancel]
  exact ⟨⟨1 - Y * X, 1 + Y * U * X, hright, hleft⟩, rfl⟩

/-! ### 1. Quadratic Supply Functions -/

/-- A quadratic supply function `s(d, z) = [d; z]ᵀ [Q, S; Sᵀ, R] [d; z]` with symmetric
diagonal blocks `Q` and `R`. -/
@[ext]
structure QuadraticSupply (ι_d ι_z : Type*) where
  /-- Input quadratic weight matrix `Q`. -/
  Q : Matrix ι_d ι_d ℝ
  /-- Input-output cross weight matrix `S`. -/
  S : Matrix ι_d ι_z ℝ
  /-- Output quadratic weight matrix `R`. -/
  R : Matrix ι_z ι_z ℝ
  /-- Symmetry of the input weight matrix `Q`. -/
  hQ : Q.IsSymm
  /-- Symmetry of the output weight matrix `R`. -/
  hR : R.IsSymm

namespace QuadraticSupply

variable {ι_d ι_z ι_d1 ι_z1 ι_d2 ι_z2 ι_v ι_w : Type*}

/-- The symmetric block matrix `[[Q, S], [Sᵀ, R]]` representing a quadratic supply function. -/
def toBlockMatrix (s : QuadraticSupply ι_d ι_z) : Matrix (ι_d ⊕ ι_z) (ι_d ⊕ ι_z) ℝ :=
  Matrix.fromBlocks s.Q s.S s.Sᵀ s.R

theorem toBlockMatrix_def (s : QuadraticSupply ι_d ι_z) :
    s.toBlockMatrix = Matrix.fromBlocks s.Q s.S s.Sᵀ s.R := by rfl

theorem isSymm_toBlockMatrix (s : QuadraticSupply ι_d ι_z) : s.toBlockMatrix.IsSymm := by
  rw [toBlockMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, s.hQ.eq, s.hR.eq,
    Matrix.transpose_transpose]

/-- Evaluation of a quadratic supply function `s(d, z) = [d; z]ᵀ [Q, S; Sᵀ, R] [d; z]`. -/
def eval [Fintype ι_d] [Fintype ι_z] (s : QuadraticSupply ι_d ι_z)
    (d : ι_d → ℝ) (z : ι_z → ℝ) : ℝ :=
  (Sum.elim d z) ⬝ᵥ (s.toBlockMatrix *ᵥ Sum.elim d z)

theorem eval_def [Fintype ι_d] [Fintype ι_z] (s : QuadraticSupply ι_d ι_z)
    (d : ι_d → ℝ) (z : ι_z → ℝ) :
    s.eval d z = (Sum.elim d z) ⬝ᵥ (s.toBlockMatrix *ᵥ Sum.elim d z) := by rfl

theorem eval_eq_quadratic [Fintype ι_d] [Fintype ι_z] (s : QuadraticSupply ι_d ι_z)
    (d : ι_d → ℝ) (z : ι_z → ℝ) :
    s.eval d z = d ⬝ᵥ (s.Q *ᵥ d) + 2 * (d ⬝ᵥ (s.S *ᵥ z)) + z ⬝ᵥ (s.R *ᵥ z) := by
  rw [eval_def, toBlockMatrix_def, fromBlocks_mulVec_elim, sum_elim_dotProduct,
    dotProduct_add, dotProduct_add]
  have hcross : z ⬝ᵥ (s.Sᵀ *ᵥ d) = d ⬝ᵥ (s.S *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  linarith

@[simp]
theorem eval_zero_left [Fintype ι_d] [Fintype ι_z] (s : QuadraticSupply ι_d ι_z)
    (z : ι_z → ℝ) : s.eval 0 z = z ⬝ᵥ (s.R *ᵥ z) := by simp [eval_eq_quadratic]

@[simp]
theorem eval_zero_right [Fintype ι_d] [Fintype ι_z] (s : QuadraticSupply ι_d ι_z)
    (d : ι_d → ℝ) : s.eval d 0 = d ⬝ᵥ (s.Q *ᵥ d) := by simp [eval_eq_quadratic]

theorem eval_zero [Fintype ι_d] [Fintype ι_z] (s : QuadraticSupply ι_d ι_z) :
    s.eval 0 0 = 0 := by simp

/-- The identically zero quadratic supply function. -/
def zero : QuadraticSupply ι_d ι_z := ⟨0, 0, 0, Matrix.isSymm_zero, Matrix.isSymm_zero⟩

@[simp] theorem zero_Q : (zero : QuadraticSupply ι_d ι_z).Q = 0 := by rfl
@[simp] theorem zero_S : (zero : QuadraticSupply ι_d ι_z).S = 0 := by rfl
@[simp] theorem zero_R : (zero : QuadraticSupply ι_d ι_z).R = 0 := by rfl

@[simp]
theorem zero_eval [Fintype ι_d] [Fintype ι_z] (d : ι_d → ℝ) (z : ι_z → ℝ) :
    (zero : QuadraticSupply ι_d ι_z).eval d z = 0 := by simp [eval_eq_quadratic]

/-- Pointwise negation of a quadratic supply function. -/
def neg (s : QuadraticSupply ι_d ι_z) : QuadraticSupply ι_d ι_z :=
  ⟨-s.Q, -s.S, -s.R, s.hQ.neg, s.hR.neg⟩

@[simp] theorem neg_Q (s : QuadraticSupply ι_d ι_z) : s.neg.Q = -s.Q := by rfl
@[simp] theorem neg_S (s : QuadraticSupply ι_d ι_z) : s.neg.S = -s.S := by rfl
@[simp] theorem neg_R (s : QuadraticSupply ι_d ι_z) : s.neg.R = -s.R := by rfl

@[simp]
theorem neg_eval [Fintype ι_d] [Fintype ι_z] (s : QuadraticSupply ι_d ι_z)
    (d : ι_d → ℝ) (z : ι_z → ℝ) : s.neg.eval d z = -(s.eval d z) := by
  simp only [eval_eq_quadratic, neg_Q, neg_S, neg_R, Matrix.neg_mulVec, dotProduct_neg]; ring

/-- Pointwise sum of two quadratic supply functions on matching spaces. -/
def add (s₁ s₂ : QuadraticSupply ι_d ι_z) : QuadraticSupply ι_d ι_z :=
  ⟨s₁.Q + s₂.Q, s₁.S + s₂.S, s₁.R + s₂.R, s₁.hQ.add s₂.hQ, s₁.hR.add s₂.hR⟩

@[simp] theorem add_Q (s₁ s₂ : QuadraticSupply ι_d ι_z) : (s₁.add s₂).Q = s₁.Q + s₂.Q := by rfl
@[simp] theorem add_S (s₁ s₂ : QuadraticSupply ι_d ι_z) : (s₁.add s₂).S = s₁.S + s₂.S := by rfl
@[simp] theorem add_R (s₁ s₂ : QuadraticSupply ι_d ι_z) : (s₁.add s₂).R = s₁.R + s₂.R := by rfl

@[simp]
theorem add_eval [Fintype ι_d] [Fintype ι_z] (s₁ s₂ : QuadraticSupply ι_d ι_z)
    (d : ι_d → ℝ) (z : ι_z → ℝ) : (s₁.add s₂).eval d z = s₁.eval d z + s₂.eval d z := by
  simp only [eval_eq_quadratic, add_Q, add_S, add_R, Matrix.add_mulVec, dotProduct_add]; ring

/-- Block-diagonal direct sum of two quadratic supply functions. -/
def directSum (s₁ : QuadraticSupply ι_d1 ι_z1) (s₂ : QuadraticSupply ι_d2 ι_z2) :
    QuadraticSupply (ι_d1 ⊕ ι_d2) (ι_z1 ⊕ ι_z2) :=
  ⟨Matrix.fromBlocks s₁.Q 0 0 s₂.Q, Matrix.fromBlocks s₁.S 0 0 s₂.S,
    Matrix.fromBlocks s₁.R 0 0 s₂.R,
    by simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, s₁.hQ.eq, s₂.hQ.eq],
    by simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, s₁.hR.eq, s₂.hR.eq]⟩

@[simp] theorem directSum_Q (s₁ : QuadraticSupply ι_d1 ι_z1) (s₂ : QuadraticSupply ι_d2 ι_z2) :
    (s₁.directSum s₂).Q = Matrix.fromBlocks s₁.Q 0 0 s₂.Q := by rfl
@[simp] theorem directSum_S (s₁ : QuadraticSupply ι_d1 ι_z1) (s₂ : QuadraticSupply ι_d2 ι_z2) :
    (s₁.directSum s₂).S = Matrix.fromBlocks s₁.S 0 0 s₂.S := by rfl
@[simp] theorem directSum_R (s₁ : QuadraticSupply ι_d1 ι_z1) (s₂ : QuadraticSupply ι_d2 ι_z2) :
    (s₁.directSum s₂).R = Matrix.fromBlocks s₁.R 0 0 s₂.R := by rfl

@[simp]
theorem directSum_eval [Fintype ι_d1] [Fintype ι_z1] [Fintype ι_d2] [Fintype ι_z2]
    (s₁ : QuadraticSupply ι_d1 ι_z1) (s₂ : QuadraticSupply ι_d2 ι_z2)
    (d₁ : ι_d1 → ℝ) (d₂ : ι_d2 → ℝ) (z₁ : ι_z1 → ℝ) (z₂ : ι_z2 → ℝ) :
    (s₁.directSum s₂).eval (Sum.elim d₁ d₂) (Sum.elim z₁ z₂) =
      s₁.eval d₁ z₁ + s₂.eval d₂ z₂ := by
  simp only [eval_eq_quadratic, directSum_Q, directSum_S, directSum_R,
    fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero, zero_add, sum_elim_dotProduct]
  ring

theorem directSum_eval_general [Fintype ι_d1] [Fintype ι_z1] [Fintype ι_d2] [Fintype ι_z2]
    (s₁ : QuadraticSupply ι_d1 ι_z1) (s₂ : QuadraticSupply ι_d2 ι_z2)
    (d : ι_d1 ⊕ ι_d2 → ℝ) (z : ι_z1 ⊕ ι_z2 → ℝ) :
    (s₁.directSum s₂).eval d z =
      s₁.eval (d ∘ Sum.inl) (z ∘ Sum.inl) + s₂.eval (d ∘ Sum.inr) (z ∘ Sum.inr) := by
  conv_lhs => rw [← sum_elim_comp d, ← sum_elim_comp z]
  exact directSum_eval s₁ s₂ _ _ _ _

/-- The unique interconnection-neutral partner `(-R, -Sᵀ, -Q)` of a quadratic supply `s`. -/
def neutralPartner (s : QuadraticSupply ι_v ι_w) : QuadraticSupply ι_w ι_v :=
  ⟨-s.R, -s.Sᵀ, -s.Q, s.hR.neg, s.hQ.neg⟩

@[simp] theorem neutralPartner_Q (s : QuadraticSupply ι_v ι_w) :
    s.neutralPartner.Q = -s.R := by rfl
@[simp] theorem neutralPartner_S (s : QuadraticSupply ι_v ι_w) :
    s.neutralPartner.S = -s.Sᵀ := by rfl
@[simp] theorem neutralPartner_R (s : QuadraticSupply ι_v ι_w) :
    s.neutralPartner.R = -s.Q := by rfl

@[simp]
theorem neutralPartner_neutralPartner (s : QuadraticSupply ι_v ι_w) :
    s.neutralPartner.neutralPartner = s := by ext <;> simp

@[simp]
theorem neutralPartner_eval [Fintype ι_v] [Fintype ι_w] (s : QuadraticSupply ι_v ι_w)
    (w : ι_w → ℝ) (v : ι_v → ℝ) : s.neutralPartner.eval w v = -(s.eval v w) := by
  simp only [eval_eq_quadratic, neutralPartner_Q, neutralPartner_S, neutralPartner_R,
    Matrix.neg_mulVec, dotProduct_neg]
  have hcross : w ⬝ᵥ (s.Sᵀ *ᵥ v) = v ⬝ᵥ (s.S *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  linarith

section NeutralAndOutput

variable [Fintype ι_v] [Fintype ι_w]

/-- Two quadratic supply functions `s₁(v₁, w₁)` and `s₂(v₂, w₂)` are **interconnection neutral**
when `s₁(v, w) + s₂(w, v) = 0` for all `v, w` (i.e., under `v₁ = w₂`, `v₂ = w₁`). -/
def IsNeutral (s₁ : QuadraticSupply ι_v ι_w) (s₂ : QuadraticSupply ι_w ι_v) : Prop :=
  ∀ (v₁ : ι_v → ℝ) (w₁ : ι_w → ℝ), s₁.eval v₁ w₁ + s₂.eval w₁ v₁ = 0

theorem isNeutral_def (s₁ : QuadraticSupply ι_v ι_w) (s₂ : QuadraticSupply ι_w ι_v) :
    s₁.IsNeutral s₂ = ∀ (v₁ : ι_v → ℝ) (w₁ : ι_w → ℝ), s₁.eval v₁ w₁ + s₂.eval w₁ v₁ = 0 := by
  rfl

@[grind =]
theorem isNeutral_iff {s₁ : QuadraticSupply ι_v ι_w} {s₂ : QuadraticSupply ι_w ι_v} :
    s₁.IsNeutral s₂ ↔ ∀ (v₁ : ι_v → ℝ) (w₁ : ι_w → ℝ), s₁.eval v₁ w₁ + s₂.eval w₁ v₁ = 0 := by
  rfl

theorem isNeutral_neutralPartner (s : QuadraticSupply ι_v ι_w) :
    s.IsNeutral s.neutralPartner := fun _ _ ↦ by simp

theorem IsNeutral.symm {s₁ : QuadraticSupply ι_v ι_w} {s₂ : QuadraticSupply ι_w ι_v}
    (h : s₁.IsNeutral s₂) : s₂.IsNeutral s₁ := fun w v ↦ by rw [add_comm]; exact h v w

/-- Two quadratic supply functions are interconnection neutral if and only if the second equals
the `neutralPartner` of the first. -/
theorem isNeutral_iff_eq_neutralPartner {s₁ : QuadraticSupply ι_v ι_w}
    {s₂ : QuadraticSupply ι_w ι_v} : s₁.IsNeutral s₂ ↔ s₂ = s₁.neutralPartner := by
  constructor
  · intro h
    have hQ : s₂.Q = -s₁.R := eq_neg_of_add_eq_zero_left <|
      symm_eq_zero_of_quadForm_eq_zero (s₂.hQ.add s₁.hR) fun w ↦ by
        have hw := h 0 w; simp only [eval_zero_left, eval_zero_right] at hw
        rw [Matrix.add_mulVec, dotProduct_add]; linarith
    have hR : s₂.R = -s₁.Q := eq_neg_of_add_eq_zero_left <|
      symm_eq_zero_of_quadForm_eq_zero (s₂.hR.add s₁.hQ) fun v ↦ by
        have hv := h v 0; simp only [eval_zero_left, eval_zero_right] at hv
        rw [Matrix.add_mulVec, dotProduct_add]; linarith
    have hS : s₂.S = -s₁.Sᵀ := by
      classical
      ext i j
      have hij := h (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
      simp only [eval_eq_quadratic, hQ, hR, Matrix.neg_mulVec, dotProduct_neg] at hij
      have h1 : Pi.single j (1 : ℝ) ⬝ᵥ (s₁.S *ᵥ Pi.single i (1 : ℝ)) = s₁.S j i := by simp
      have h2 : Pi.single i (1 : ℝ) ⬝ᵥ (s₂.S *ᵥ Pi.single j (1 : ℝ)) = s₂.S i j := by simp
      rw [h1, h2] at hij
      simp only [Matrix.neg_apply, Matrix.transpose_apply]; linarith
    ext i j <;> simp [hQ, hS, hR]
  · rintro rfl; exact isNeutral_neutralPartner s₁

theorem isNeutral_iff_blocks {s₁ : QuadraticSupply ι_v ι_w} {s₂ : QuadraticSupply ι_w ι_v} :
    s₁.IsNeutral s₂ ↔ s₂.Q = -s₁.R ∧ s₂.S = -s₁.Sᵀ ∧ s₂.R = -s₁.Q := by
  rw [isNeutral_iff_eq_neutralPartner, QuadraticSupply.ext_iff]; rfl

/-- A quadratic supply function is **output-nonpositive** when `s(0, w) ≤ 0` for all `w ≠ 0`. -/
def IsOutputNonpos (s : QuadraticSupply ι_v ι_w) : Prop :=
  ∀ w : ι_w → ℝ, w ≠ 0 → s.eval 0 w ≤ 0

theorem isOutputNonpos_def (s : QuadraticSupply ι_v ι_w) :
    s.IsOutputNonpos = ∀ w : ι_w → ℝ, w ≠ 0 → s.eval 0 w ≤ 0 := by rfl

@[grind =]
theorem isOutputNonpos_iff {s : QuadraticSupply ι_v ι_w} :
    s.IsOutputNonpos ↔ ∀ w : ι_w → ℝ, w ≠ 0 → s.eval 0 w ≤ 0 := by rfl

theorem isOutputNonpos_iff_forall {s : QuadraticSupply ι_v ι_w} :
    s.IsOutputNonpos ↔ ∀ w : ι_w → ℝ, s.eval 0 w ≤ 0 :=
  ⟨fun h w ↦ if hw : w = 0 then by simp [hw] else h w hw, fun h w _ ↦ h w⟩

/-- Output nonpositivity is equivalent to positive semidefiniteness of `-R`. -/
theorem isOutputNonpos_iff_neg_R_posSemidef {s : QuadraticSupply ι_v ι_w} :
    s.IsOutputNonpos ↔ (-s.R).PosSemidef := by
  rw [isOutputNonpos_iff_forall, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.isHermitian_iff_isSymm]
  refine ⟨fun h ↦ ⟨s.hR.neg, fun w ↦ ?_⟩, fun ⟨_, h⟩ w ↦ ?_⟩
  · have hw := h w; simp only [eval_zero_left] at hw
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]; linarith
  · have hw := h w; simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hw
    simp only [eval_zero_left]; linarith

end NeutralAndOutput

end QuadraticSupply

/-! ### 2. LTI Systems, Strict Dissipativity, LMI Equivalence & Trajectories -/

/-- A continuous-time linear time-invariant system `ẋ = A x + B d`, `z = C x + D d`. -/
@[ext]
structure LTISystem (ι_x ι_d ι_z : Type*) where
  /-- State dynamics matrix `A`. -/
  A : Matrix ι_x ι_x ℝ
  /-- Input matrix `B`. -/
  B : Matrix ι_x ι_d ℝ
  /-- Output matrix `C`. -/
  C : Matrix ι_z ι_x ℝ
  /-- Direct feed-through matrix `D`. -/
  D : Matrix ι_z ι_d ℝ

namespace LTISystem

section Dissipativity

variable {ι_x ι_d ι_z : Type*} [Fintype ι_x] [Fintype ι_d] [Fintype ι_z]

/-- Strict quadratic dissipativity of `G` with respect to supply `s` and storage matrix `P`. -/
def IsStrictlyDissipative (G : LTISystem ι_x ι_d ι_z) (s : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ) : Prop :=
  P.IsSymm ∧ ∀ (x : ι_x → ℝ) (d : ι_d → ℝ), (x ≠ 0 ∨ d ≠ 0) →
    2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ d))) < s.eval d (G.C *ᵥ x + G.D *ᵥ d)

theorem isStrictlyDissipative_def (G : LTISystem ι_x ι_d ι_z) (s : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ) :
    G.IsStrictlyDissipative s P =
      (P.IsSymm ∧ ∀ (x : ι_x → ℝ) (d : ι_d → ℝ), (x ≠ 0 ∨ d ≠ 0) →
        2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ d))) < s.eval d (G.C *ᵥ x + G.D *ᵥ d)) := by rfl

@[grind =]
theorem isStrictlyDissipative_iff {G : LTISystem ι_x ι_d ι_z} {s : QuadraticSupply ι_d ι_z}
    {P : Matrix ι_x ι_x ℝ} :
    G.IsStrictlyDissipative s P ↔
      P.IsSymm ∧ ∀ (x : ι_x → ℝ) (d : ι_d → ℝ), (x ≠ 0 ∨ d ≠ 0) →
        2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ d))) < s.eval d (G.C *ᵥ x + G.D *ᵥ d) := by rfl

theorem IsStrictlyDissipative.isSymm {G : LTISystem ι_x ι_d ι_z} {s : QuadraticSupply ι_d ι_z}
    {P : Matrix ι_x ι_x ℝ} (h : G.IsStrictlyDissipative s P) : P.IsSymm := h.1

theorem IsStrictlyDissipative.le_all {G : LTISystem ι_x ι_d ι_z} {s : QuadraticSupply ι_d ι_z}
    {P : Matrix ι_x ι_x ℝ} (h : G.IsStrictlyDissipative s P) (x : ι_x → ℝ) (d : ι_d → ℝ) :
    2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ d))) ≤ s.eval d (G.C *ᵥ x + G.D *ᵥ d) := by
  by_cases h0 : x = 0 ∧ d = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rw [not_and_or] at h0; exact (h.2 x d h0).le

section LMI

variable [DecidableEq ι_x] [DecidableEq ι_d]

/-- The symmetric dissipativity LMI matrix characterizing strict quadratic dissipativity. -/
def dissipativityLMI (G : LTISystem ι_x ι_d ι_z) (s : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ) : Matrix (ι_x ⊕ ι_d) (ι_x ⊕ ι_d) ℝ :=
  (Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G.A G.B)ᵀ * Matrix.fromBlocks 0 P P 0 *
      Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G.A G.B -
    (Matrix.fromBlocks 0 (1 : Matrix ι_d ι_d ℝ) G.C G.D)ᵀ * s.toBlockMatrix *
      Matrix.fromBlocks 0 (1 : Matrix ι_d ι_d ℝ) G.C G.D

theorem dissipativityLMI_def (G : LTISystem ι_x ι_d ι_z) (s : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ) :
    G.dissipativityLMI s P =
      (Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G.A G.B)ᵀ * Matrix.fromBlocks 0 P P 0 *
          Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G.A G.B -
        (Matrix.fromBlocks 0 (1 : Matrix ι_d ι_d ℝ) G.C G.D)ᵀ * s.toBlockMatrix *
          Matrix.fromBlocks 0 (1 : Matrix ι_d ι_d ℝ) G.C G.D := by rfl

theorem isSymm_dissipativityLMI (G : LTISystem ι_x ι_d ι_z) (s : QuadraticSupply ι_d ι_z)
    {P : Matrix ι_x ι_x ℝ} (hP : P.IsSymm) : (G.dissipativityLMI s P).IsSymm := by
  rw [dissipativityLMI_def]
  exact (isSymm_conj _ (isSymm_offDiag_symm hP)).sub (isSymm_conj _ s.isSymm_toBlockMatrix)

theorem quadForm_dissipativityLMI (G : LTISystem ι_x ι_d ι_z) (s : QuadraticSupply ι_d ι_z)
    {P : Matrix ι_x ι_x ℝ} (hP : P.IsSymm) (x : ι_x → ℝ) (d : ι_d → ℝ) :
    (Sum.elim x d) ⬝ᵥ (G.dissipativityLMI s P *ᵥ Sum.elim x d) =
      2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ d))) - s.eval d (G.C *ᵥ x + G.D *ᵥ d) := by
  rw [dissipativityLMI_def, Matrix.sub_mulVec, dotProduct_sub, quadForm_conj, quadForm_conj]
  have h1 : Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G.A G.B *ᵥ Sum.elim x d =
      Sum.elim x (G.A *ᵥ x + G.B *ᵥ d) := by simp [fromBlocks_mulVec_elim]
  have h2 : Matrix.fromBlocks 0 (1 : Matrix ι_d ι_d ℝ) G.C G.D *ᵥ Sum.elim x d =
      Sum.elim d (G.C *ᵥ x + G.D *ᵥ d) := by simp [fromBlocks_mulVec_elim]
  rw [h1, h2, quadForm_offDiag_symm hP, ← QuadraticSupply.eval_def]

/-- Strict quadratic dissipativity is equivalent to symmetry of `P` and negative definiteness
of `G.dissipativityLMI s P`. -/
theorem isStrictlyDissipative_iff_lmi (G : LTISystem ι_x ι_d ι_z) (s : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ) :
    G.IsStrictlyDissipative s P ↔ P.IsSymm ∧ (-(G.dissipativityLMI s P)).PosDef := by
  rw [isStrictlyDissipative_iff, Matrix.posDef_iff_dotProduct_mulVec,
    Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨hP, hstrict⟩
    refine ⟨hP, (G.isSymm_dissipativityLMI s hP).neg, fun v hv ↦ ?_⟩
    rw [← sum_elim_comp v] at hv ⊢
    have hlt := hstrict (v ∘ Sum.inl) (v ∘ Sum.inr) ((sum_elim_ne_zero_iff _ _).1 hv)
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, G.quadForm_dissipativityLMI s hP]
    linarith
  · rintro ⟨hP, _, hpos⟩
    refine ⟨hP, fun x d hxd ↦ ?_⟩
    have hlt := hpos ((sum_elim_ne_zero_iff x d).2 hxd)
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
      G.quadForm_dissipativityLMI s hP] at hlt
    linarith

end LMI

/-- Time derivative of the quadratic storage function `V(x) = xᵀ P x` along an LTI trajectory. -/
theorem IsStrictlyDissipative.hasDerivAt_storage {G : LTISystem ι_x ι_d ι_z}
    {s : QuadraticSupply ι_d ι_z} {P : Matrix ι_x ι_x ℝ}
    (hG : G.IsStrictlyDissipative s P) {x : ℝ → ι_x → ℝ} {d : ℝ → ι_d → ℝ} {t : ℝ}
    (hx : HasDerivAt x (G.A *ᵥ x t + G.B *ᵥ d t) t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
      (2 * (x t ⬝ᵥ (P *ᵥ (G.A *ᵥ x t + G.B *ᵥ d t)))) t := by
  have hP : P.IsHermitian := Matrix.isHermitian_iff_isSymm.2 hG.isSymm
  have hmul := (Matrix.hasDerivAt_half_dotProduct_mulVec hP hx).const_mul (2 : ℝ)
  have heq : (fun τ ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (x τ ⬝ᵥ (P *ᵥ x τ)))) =
      (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ)) := by ext τ; ring
  rwa [heq] at hmul

/-- Differential strict dissipation inequality along a trajectory of a strictly dissipative
LTI system. -/
theorem IsStrictlyDissipative.hasDerivAt_storage_lt {G : LTISystem ι_x ι_d ι_z}
    {s : QuadraticSupply ι_d ι_z} {P : Matrix ι_x ι_x ℝ}
    (hG : G.IsStrictlyDissipative s P) {x : ℝ → ι_x → ℝ} {d : ℝ → ι_d → ℝ} {t : ℝ}
    (hx : HasDerivAt x (G.A *ᵥ x t + G.B *ᵥ d t) t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
      (2 * (x t ⬝ᵥ (P *ᵥ (G.A *ᵥ x t + G.B *ᵥ d t)))) t ∧
    ((x t ≠ 0 ∨ d t ≠ 0) →
      2 * (x t ⬝ᵥ (P *ᵥ (G.A *ᵥ x t + G.B *ᵥ d t))) <
        s.eval (d t) (G.C *ᵥ x t + G.D *ᵥ d t)) :=
  ⟨hG.hasDerivAt_storage hx, fun hne ↦ hG.2 (x t) (d t) hne⟩

end Dissipativity

end LTISystem

section QuadraticLyapunov

variable {ι_x : Type*} [Fintype ι_x]

/-- A square real matrix `A` admits a quadratic Lyapunov function `V(x) = xᵀ P x` when `P ≻ 0`
and `-(Aᵀ P + P A) ≻ 0`. -/
def AdmitsQuadraticLyapunov (A P : Matrix ι_x ι_x ℝ) : Prop :=
  P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef

theorem admitsQuadraticLyapunov_def (A P : Matrix ι_x ι_x ℝ) :
    AdmitsQuadraticLyapunov A P = (P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef) := by rfl

@[grind =]
theorem admitsQuadraticLyapunov_iff {A P : Matrix ι_x ι_x ℝ} :
    AdmitsQuadraticLyapunov A P ↔ P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by rfl

theorem AdmitsQuadraticLyapunov.posDef {A P : Matrix ι_x ι_x ℝ}
    (h : AdmitsQuadraticLyapunov A P) : P.PosDef := h.1

theorem AdmitsQuadraticLyapunov.neg_lyap_posDef {A P : Matrix ι_x ι_x ℝ}
    (h : AdmitsQuadraticLyapunov A P) : (-(Aᵀ * P + P * A)).PosDef := h.2

theorem AdmitsQuadraticLyapunov.dot_lt_zero {A P : Matrix ι_x ι_x ℝ}
    (h : AdmitsQuadraticLyapunov A P) {x : ι_x → ℝ} (hx : x ≠ 0) :
    2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) < 0 := by
  have hP : P.IsSymm := Matrix.isHermitian_iff_isSymm.1 h.posDef.1
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 h.neg_lyap_posDef).2 hx
  have hcomm : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.dotProduct_mulVec, ← hP.eq, Matrix.vecMul_transpose, dotProduct_comm, hP.eq]
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec,
    dotProduct_add] at hpos
  rw [hcomm, ← Matrix.mulVec_mulVec] at hpos
  linarith

theorem admitsQuadraticLyapunov_iff_forall_dot_lt_zero {A P : Matrix ι_x ι_x ℝ} :
    AdmitsQuadraticLyapunov A P ↔
      P.PosDef ∧ ∀ x : ι_x → ℝ, x ≠ 0 → 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) < 0 := by
  refine ⟨fun h ↦ ⟨h.posDef, fun _ hx ↦ h.dot_lt_zero hx⟩, fun ⟨hP, hdot⟩ ↦ ?_⟩
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.1 hP.1
  refine ⟨hP, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPsymm.eq, add_comm]
  · have hcomm : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.dotProduct_mulVec, ← hPsymm.eq, Matrix.vecMul_transpose, dotProduct_comm,
        hPsymm.eq]
    have hlt := hdot x hx
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add]
    rw [hcomm, ← Matrix.mulVec_mulVec]
    linarith

theorem AdmitsQuadraticLyapunov.isHurwitzStable [DecidableEq ι_x] {A P : Matrix ι_x ι_x ℝ}
    (h : AdmitsQuadraticLyapunov A P) : A.IsHurwitzStable :=
  Matrix.isHurwitzStable_of_posDef_lyapunov h.posDef h.neg_lyap_posDef

end QuadraticLyapunov

/-! ### 3. Two-Port Open & Autonomous Interconnected Systems -/

/-- A two-port open LTI system with interconnection port `(v, w)` and exogenous port `(d, z)`,
having zero direct feed-through from `d` to `w`:
`ẋ = A x + B v + E d`, `w = C x + D v`, `z = F x + K v + L d`. -/
@[ext]
structure TwoPortLTI (ι_x ι_v ι_w ι_d ι_z : Type*) where
  /-- State dynamics matrix `A`. -/
  A : Matrix ι_x ι_x ℝ
  /-- Interconnection input matrix `B`. -/
  B : Matrix ι_x ι_v ℝ
  /-- Exogenous input matrix `E`. -/
  E : Matrix ι_x ι_d ℝ
  /-- Interconnection output matrix `C`. -/
  C : Matrix ι_w ι_x ℝ
  /-- Interconnection direct feed-through matrix `D`. -/
  D : Matrix ι_w ι_v ℝ
  /-- Exogenous output state matrix `F`. -/
  F : Matrix ι_z ι_x ℝ
  /-- Interconnection-to-exogenous feed-through matrix `K`. -/
  K : Matrix ι_z ι_v ℝ
  /-- Exogenous direct feed-through matrix `L`. -/
  L : Matrix ι_z ι_d ℝ

namespace TwoPortLTI

variable {ι_x ι_v ι_w ι_d ι_z : Type*}

/-- View a two-port open system as a single-port `LTISystem` with stacked input `(v, d)` and
stacked output `(w, z)`. -/
def toLTISystem (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    LTISystem ι_x (ι_v ⊕ ι_d) (ι_w ⊕ ι_z) :=
  ⟨G.A, Matrix.fromCols G.B G.E, Matrix.fromRows G.C G.F, Matrix.fromBlocks G.D 0 G.K G.L⟩

@[simp] theorem toLTISystem_A (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    G.toLTISystem.A = G.A := by rfl
@[simp] theorem toLTISystem_B (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    G.toLTISystem.B = Matrix.fromCols G.B G.E := by rfl
@[simp] theorem toLTISystem_C (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    G.toLTISystem.C = Matrix.fromRows G.C G.F := by rfl
@[simp] theorem toLTISystem_D (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    G.toLTISystem.D = Matrix.fromBlocks G.D 0 G.K G.L := by rfl

theorem isStrictlyDissipative_toLTISystem_iff [Fintype ι_x] [Fintype ι_v] [Fintype ι_w]
    [Fintype ι_d] [Fintype ι_z] (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z)
    (s_int : QuadraticSupply ι_v ι_w) (s_ext : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ) :
    G.toLTISystem.IsStrictlyDissipative (s_int.directSum s_ext) P ↔
      P.IsSymm ∧ ∀ (x : ι_x → ℝ) (v : ι_v → ℝ) (d : ι_d → ℝ),
        (x ≠ 0 ∨ v ≠ 0 ∨ d ≠ 0) →
        2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ v + G.E *ᵥ d))) <
          s_int.eval v (G.C *ᵥ x + G.D *ᵥ v) +
            s_ext.eval d (G.F *ᵥ x + G.K *ᵥ v + G.L *ᵥ d) := by
  rw [LTISystem.isStrictlyDissipative_iff]
  have hB (v : ι_v → ℝ) (d : ι_d → ℝ) :
      Matrix.fromCols G.B G.E *ᵥ Sum.elim v d = G.B *ᵥ v + G.E *ᵥ d := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hCD (x : ι_x → ℝ) (v : ι_v → ℝ) (d : ι_d → ℝ) :
      Matrix.fromRows G.C G.F *ᵥ x + Matrix.fromBlocks G.D 0 G.K G.L *ᵥ Sum.elim v d =
        Sum.elim (G.C *ᵥ x + G.D *ᵥ v) (G.F *ᵥ x + G.K *ᵥ v + G.L *ᵥ d) := by
    rw [fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero]
    ext j; cases j <;> simp [Matrix.fromRows_mulVec, add_assoc]
  constructor
  · rintro ⟨hP, h⟩
    refine ⟨hP, fun x v d hne ↦ ?_⟩
    have hlt := h x (Sum.elim v d) (by simpa [sum_elim_ne_zero_iff] using hne)
    simp only [toLTISystem_A, toLTISystem_B, toLTISystem_C, toLTISystem_D, hB, hCD,
      QuadraticSupply.directSum_eval, ← add_assoc] at hlt
    exact hlt
  · rintro ⟨hP, h⟩
    refine ⟨hP, fun x vd hne ↦ ?_⟩
    rw [← sum_elim_comp vd] at hne ⊢
    rw [sum_elim_ne_zero_iff] at hne
    have hlt := h x (vd ∘ Sum.inl) (vd ∘ Sum.inr) hne
    simp only [toLTISystem_A, toLTISystem_B, toLTISystem_C, toLTISystem_D, hB, hCD,
      QuadraticSupply.directSum_eval, ← add_assoc]
    exact hlt

end TwoPortLTI

/-- Sylvester/Woodbury invertibility symmetry: `I - D₁ D₂` is invertible if and only if
`I - D₂ D₁` is invertible. -/
theorem isUnit_one_sub_mul_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D₁ : Matrix m n ℝ) (D₂ : Matrix n m ℝ) :
    IsUnit (1 - D₁ * D₂) ↔ IsUnit (1 - D₂ * D₁) :=
  ⟨isUnit_one_sub_mul_of D₁ D₂, isUnit_one_sub_mul_of D₂ D₁⟩

private lemma mul_inv_one_sub_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {D₁ : Matrix m n ℝ} {D₂ : Matrix n m ℝ} (h : IsUnit (1 - D₁ * D₂)) :
    D₂ * (1 - D₁ * D₂)⁻¹ = (1 - D₂ * D₁)⁻¹ * D₂ := by
  have hd1 := (Matrix.isUnit_iff_isUnit_det _).1 h
  have hd2 := (Matrix.isUnit_iff_isUnit_det _).1 ((isUnit_one_sub_mul_iff D₁ D₂).1 h)
  have hswap : (1 - D₂ * D₁) * D₂ = D₂ * (1 - D₁ * D₂) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  calc D₂ * (1 - D₁ * D₂)⁻¹
      = ((1 - D₂ * D₁)⁻¹ * (1 - D₂ * D₁)) * D₂ * (1 - D₁ * D₂)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hd2, Matrix.one_mul]
    _ = (1 - D₂ * D₁)⁻¹ * ((1 - D₂ * D₁) * D₂) * (1 - D₁ * D₂)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (1 - D₂ * D₁)⁻¹ * (D₂ * (1 - D₁ * D₂)) * (1 - D₁ * D₂)⁻¹ := by rw [hswap]
    _ = (1 - D₂ * D₁)⁻¹ * D₂ * ((1 - D₁ * D₂) * (1 - D₁ * D₂)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (1 - D₂ * D₁)⁻¹ * D₂ := by rw [Matrix.mul_nonsing_inv _ hd1, Matrix.mul_one]

private lemma inv_one_sub_mul_eq_one_add {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {D₁ : Matrix m n ℝ} {D₂ : Matrix n m ℝ} (h : IsUnit (1 - D₁ * D₂)) :
    (1 - D₁ * D₂)⁻¹ = 1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂ := by
  have hd1 := (Matrix.isUnit_iff_isUnit_det _).1 h
  have hd2 := (Matrix.isUnit_iff_isUnit_det _).1 ((isUnit_one_sub_mul_iff D₁ D₂).1 h)
  have hid : (1 - D₁ * D₂) * (1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂) = 1 := by
    have h1 : (1 - D₁ * D₂) * (D₁ * (1 - D₂ * D₁)⁻¹ * D₂) =
        D₁ * ((1 - D₂ * D₁) * (1 - D₂ * D₁)⁻¹) * D₂ := by
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.mul_one, h1, Matrix.mul_nonsing_inv _ hd2,
      Matrix.mul_one, sub_add_cancel]
  calc (1 - D₁ * D₂)⁻¹ = (1 - D₁ * D₂)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (1 - D₁ * D₂)⁻¹ * ((1 - D₁ * D₂) * (1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂)) := by rw [hid]
    _ = ((1 - D₁ * D₂)⁻¹ * (1 - D₁ * D₂)) * (1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂) := by
        rw [← Matrix.mul_assoc]
    _ = 1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂ := by rw [Matrix.nonsing_inv_mul _ hd1, Matrix.one_mul]

private lemma algebraic_loop_solve {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {D₁ : Matrix m n ℝ} {D₂ : Matrix n m ℝ} (h : IsUnit (1 - D₁ * D₂))
    (c₁ : m → ℝ) (c₂ : n → ℝ) :
    (1 - D₁ * D₂)⁻¹ *ᵥ (c₁ + D₁ *ᵥ c₂) =
      c₁ + D₁ *ᵥ ((1 - D₂ * D₁)⁻¹ *ᵥ (c₂ + D₂ *ᵥ c₁)) := by
  have h2 := (isUnit_one_sub_mul_iff D₁ D₂).1 h
  have hswap := mul_inv_one_sub_mul_eq h2
  have hadd := inv_one_sub_mul_eq_one_add h
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hswap, hadd,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

private lemma algebraic_loop_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {D₁ : Matrix m n ℝ} {D₂ : Matrix n m ℝ}
    (h : IsUnit (1 - D₁ * D₂)) {c₁ w₁ : m → ℝ} {c₂ w₂ : n → ℝ}
    (hw₁ : w₁ = c₁ + D₁ *ᵥ w₂) (hw₂ : w₂ = c₂ + D₂ *ᵥ w₁) :
    w₁ = (1 - D₁ * D₂)⁻¹ *ᵥ (c₁ + D₁ *ᵥ c₂) := by
  have hd1 := (Matrix.isUnit_iff_isUnit_det _).1 h
  have heq : (1 - D₁ * D₂) *ᵥ w₁ = c₁ + D₁ *ᵥ c₂ := by
    have h1 : w₁ = c₁ + D₁ *ᵥ (c₂ + D₂ *ᵥ w₁) := by rw [← hw₂]; exact hw₁
    rw [Matrix.mulVec_add] at h1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    ext i
    have hi := congrFun h1 i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  calc w₁ = ((1 - D₁ * D₂)⁻¹ * (1 - D₁ * D₂)) *ᵥ w₁ := by
        rw [Matrix.nonsing_inv_mul _ hd1, Matrix.one_mulVec]
    _ = (1 - D₁ * D₂)⁻¹ *ᵥ ((1 - D₁ * D₂) *ᵥ w₁) := by rw [← Matrix.mulVec_mulVec]
    _ = (1 - D₁ * D₂)⁻¹ *ᵥ (c₁ + D₁ *ᵥ c₂) := by rw [heq]

section TwoPortInterconnection

variable {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
variable [Fintype ι_w1] [Fintype ι_w2] [DecidableEq ι_w1]

/-- Well-posedness of interconnecting two two-port LTI systems `G₁` and `G₂` under
`v₁ = w₂`, `v₂ = w₁`, i.e., invertibility of `I - D₁ D₂`. -/
def IsWellPosedPair (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) : Prop :=
  IsUnit (1 - G₁.D * G₂.D)

theorem isWellPosedPair_def (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    IsWellPosedPair G₁ G₂ = IsUnit (1 - G₁.D * G₂.D) := by rfl

@[grind =]
theorem isWellPosedPair_iff {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1}
    {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2} :
    IsWellPosedPair G₁ G₂ ↔ IsUnit (1 - G₁.D * G₂.D) := by rfl

theorem isWellPosedPair_symm [DecidableEq ι_w2]
    {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1} {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2} :
    IsWellPosedPair G₁ G₂ ↔ IsWellPosedPair G₂ G₁ :=
  isUnit_one_sub_mul_iff G₁.D G₂.D

theorem isWellPosedPair_of_zero {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1}
    {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2} (h1 : G₁.D = 0) (h2 : G₂.D = 0) :
    IsWellPosedPair G₁ G₂ := by
  rw [isWellPosedPair_iff, h1, h2, Matrix.zero_mul, sub_zero]; exact isUnit_one

variable [DecidableEq ι_w2]

/-- Closed-loop LTI system obtained by interconnecting two two-port open LTI systems `G₁` and
`G₂` through `v₁ = w₂` and `v₂ = w₁`. -/
noncomputable def interconnectTwo (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    LTISystem (ι_x1 ⊕ ι_x2) (ι_d1 ⊕ ι_d2) (ι_z1 ⊕ ι_z2) :=
  let M₁ := (1 - G₁.D * G₂.D)⁻¹
  let M₂ := (1 - G₂.D * G₁.D)⁻¹
  { A := Matrix.fromBlocks
      (G₁.A + G₁.B * M₂ * G₂.D * G₁.C) (G₁.B * M₂ * G₂.C)
      (G₂.B * M₁ * G₁.C) (G₂.A + G₂.B * M₁ * G₁.D * G₂.C)
    B := Matrix.fromBlocks G₁.E 0 0 G₂.E
    C := Matrix.fromBlocks
      (G₁.F + G₁.K * M₂ * G₂.D * G₁.C) (G₁.K * M₂ * G₂.C)
      (G₂.K * M₁ * G₁.C) (G₂.F + G₂.K * M₁ * G₁.D * G₂.C)
    D := Matrix.fromBlocks G₁.L 0 0 G₂.L }

theorem interconnectTwo_A (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (interconnectTwo G₁ G₂).A =
      Matrix.fromBlocks
        (G₁.A + G₁.B * (1 - G₂.D * G₁.D)⁻¹ * G₂.D * G₁.C)
        (G₁.B * (1 - G₂.D * G₁.D)⁻¹ * G₂.C)
        (G₂.B * (1 - G₁.D * G₂.D)⁻¹ * G₁.C)
        (G₂.A + G₂.B * (1 - G₁.D * G₂.D)⁻¹ * G₁.D * G₂.C) := by rfl

@[simp] theorem interconnectTwo_B (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (interconnectTwo G₁ G₂).B = Matrix.fromBlocks G₁.E 0 0 G₂.E := by rfl

theorem interconnectTwo_C (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (interconnectTwo G₁ G₂).C =
      Matrix.fromBlocks
        (G₁.F + G₁.K * (1 - G₂.D * G₁.D)⁻¹ * G₂.D * G₁.C)
        (G₁.K * (1 - G₂.D * G₁.D)⁻¹ * G₂.C)
        (G₂.K * (1 - G₁.D * G₂.D)⁻¹ * G₁.C)
        (G₂.F + G₂.K * (1 - G₁.D * G₂.D)⁻¹ * G₁.D * G₂.C) := by rfl

@[simp] theorem interconnectTwo_D (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (interconnectTwo G₁ G₂).D = Matrix.fromBlocks G₁.L 0 0 G₂.L := by rfl

/-- Behavioral characterization of `interconnectTwo`: under well-posedness, for every state pair
`(x₁, x₂)` there exist unique interconnection signals `(v₁, v₂, w₁, w₂)` satisfying the
algebraic loop equations, and the closed-loop dynamics and outputs match those of the subsystems
evaluated at `(v₁, v₂, w₁, w₂)`. -/
theorem interconnectTwo_signals_unique
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_d1] [Fintype ι_d2]
    {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1} {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2}
    (hwp : IsWellPosedPair G₁ G₂) (x₁ : ι_x1 → ℝ) (x₂ : ι_x2 → ℝ) :
    (∃! p : (ι_w2 → ℝ) × (ι_w1 → ℝ) × (ι_w1 → ℝ) × (ι_w2 → ℝ),
      p.2.2.1 = G₁.C *ᵥ x₁ + G₁.D *ᵥ p.1 ∧
      p.2.2.2 = G₂.C *ᵥ x₂ + G₂.D *ᵥ p.2.1 ∧
      p.1 = p.2.2.2 ∧
      p.2.1 = p.2.2.1) ∧
    ∀ (v₁ : ι_w2 → ℝ) (v₂ : ι_w1 → ℝ) (w₁ : ι_w1 → ℝ) (w₂ : ι_w2 → ℝ),
      w₁ = G₁.C *ᵥ x₁ + G₁.D *ᵥ v₁ →
      w₂ = G₂.C *ᵥ x₂ + G₂.D *ᵥ v₂ →
      v₁ = w₂ → v₂ = w₁ →
      ∀ (d₁ : ι_d1 → ℝ) (d₂ : ι_d2 → ℝ),
        (interconnectTwo G₁ G₂).A *ᵥ Sum.elim x₁ x₂ +
            (interconnectTwo G₁ G₂).B *ᵥ Sum.elim d₁ d₂ =
          Sum.elim (G₁.A *ᵥ x₁ + G₁.B *ᵥ v₁ + G₁.E *ᵥ d₁)
            (G₂.A *ᵥ x₂ + G₂.B *ᵥ v₂ + G₂.E *ᵥ d₂) ∧
        (interconnectTwo G₁ G₂).C *ᵥ Sum.elim x₁ x₂ +
            (interconnectTwo G₁ G₂).D *ᵥ Sum.elim d₁ d₂ =
          Sum.elim (G₁.F *ᵥ x₁ + G₁.K *ᵥ v₁ + G₁.L *ᵥ d₁)
            (G₂.F *ᵥ x₂ + G₂.K *ᵥ v₂ + G₂.L *ᵥ d₂) := by
  have hwp1 : IsUnit (1 - G₁.D * G₂.D) := hwp
  have hwp2 : IsUnit (1 - G₂.D * G₁.D) := isWellPosedPair_symm.1 hwp
  let w₁₀ := (1 - G₁.D * G₂.D)⁻¹ *ᵥ (G₁.C *ᵥ x₁ + G₁.D *ᵥ (G₂.C *ᵥ x₂))
  let w₂₀ := (1 - G₂.D * G₁.D)⁻¹ *ᵥ (G₂.C *ᵥ x₂ + G₂.D *ᵥ (G₁.C *ᵥ x₁))
  have huniq : ∀ v₁ v₂ w₁ w₂,
      w₁ = G₁.C *ᵥ x₁ + G₁.D *ᵥ v₁ → w₂ = G₂.C *ᵥ x₂ + G₂.D *ᵥ v₂ →
      v₁ = w₂ → v₂ = w₁ → w₁ = w₁₀ ∧ w₂ = w₂₀ := by
    intro v₁ v₂ w₁ w₂ hw₁ hw₂ hv₁ hv₂
    subst hv₁; subst hv₂
    exact ⟨algebraic_loop_eq hwp1 hw₁ hw₂, algebraic_loop_eq hwp2 hw₂ hw₁⟩
  constructor
  · refine ⟨(w₂₀, w₁₀, w₁₀, w₂₀),
      ⟨algebraic_loop_solve hwp1 _ _, algebraic_loop_solve hwp2 _ _, rfl, rfl⟩, ?_⟩
    rintro ⟨v₁, v₂, w₁, w₂⟩ ⟨hw₁, hw₂, hv₁, hv₂⟩
    dsimp only at hw₁ hw₂ hv₁ hv₂
    rcases huniq v₁ v₂ w₁ w₂ hw₁ hw₂ hv₁ hv₂ with ⟨rfl, rfl⟩
    subst hv₁; subst hv₂; rfl
  · intro v₁ v₂ w₁ w₂ hw₁ hw₂ hv₁ hv₂ d₁ d₂
    rcases huniq v₁ v₂ w₁ w₂ hw₁ hw₂ hv₁ hv₂ with ⟨rfl, rfl⟩
    subst hv₁; subst hv₂
    constructor
    · rw [interconnectTwo_A, interconnectTwo_B, fromBlocks_mulVec_elim, fromBlocks_mulVec_elim]
      simp only [Matrix.zero_mulVec, add_zero, zero_add]
      ext i; cases i <;>
        simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.add_mulVec,
          Matrix.mulVec_add, ← Matrix.mulVec_mulVec, w₁₀, w₂₀] <;> ring
    · rw [interconnectTwo_C, interconnectTwo_D, fromBlocks_mulVec_elim, fromBlocks_mulVec_elim]
      simp only [Matrix.zero_mulVec, add_zero, zero_add]
      ext i; cases i <;>
        simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.add_mulVec,
          Matrix.mulVec_add, ← Matrix.mulVec_mulVec, w₁₀, w₂₀] <;> ring

theorem interconnectTwo_of_zero_D {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1}
    {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2} (h1 : G₁.D = 0) (h2 : G₂.D = 0) :
    (interconnectTwo G₁ G₂).A =
      Matrix.fromBlocks G₁.A (G₁.B * G₂.C) (G₂.B * G₁.C) G₂.A ∧
    (interconnectTwo G₁ G₂).C =
      Matrix.fromBlocks G₁.F (G₁.K * G₂.C) (G₂.K * G₁.C) G₂.F := by
  simp [interconnectTwo_A, interconnectTwo_C, h1, h2]

end TwoPortInterconnection

section AutonomousInterconnection

variable {ι_x ι_v ι_w ι_x1 ι_x2 ι_w1 ι_w2 : Type*}

/-- Embed an autonomous interconnection component `LTISystem ι_x ι_v ι_w` as a `TwoPortLTI`
with trivial exogenous port `(Fin 0, Fin 0)`. -/
def LTISystem.toTwoPort (G : LTISystem ι_x ι_v ι_w) :
    TwoPortLTI ι_x ι_v ι_w (Fin 0) (Fin 0) :=
  ⟨G.A, G.B, 0, G.C, G.D, 0, 0, 0⟩

@[simp] theorem LTISystem.toTwoPort_A (G : LTISystem ι_x ι_v ι_w) : G.toTwoPort.A = G.A := by rfl
@[simp] theorem LTISystem.toTwoPort_B (G : LTISystem ι_x ι_v ι_w) : G.toTwoPort.B = G.B := by rfl
@[simp] theorem LTISystem.toTwoPort_E (G : LTISystem ι_x ι_v ι_w) : G.toTwoPort.E = 0 := by rfl
@[simp] theorem LTISystem.toTwoPort_C (G : LTISystem ι_x ι_v ι_w) : G.toTwoPort.C = G.C := by rfl
@[simp] theorem LTISystem.toTwoPort_D (G : LTISystem ι_x ι_v ι_w) : G.toTwoPort.D = G.D := by rfl
@[simp] theorem LTISystem.toTwoPort_F (G : LTISystem ι_x ι_v ι_w) : G.toTwoPort.F = 0 := by rfl
@[simp] theorem LTISystem.toTwoPort_K (G : LTISystem ι_x ι_v ι_w) : G.toTwoPort.K = 0 := by rfl
@[simp] theorem LTISystem.toTwoPort_L (G : LTISystem ι_x ι_v ι_w) : G.toTwoPort.L = 0 := by rfl

variable [Fintype ι_w1] [Fintype ι_w2] [DecidableEq ι_w1]

/-- Well-posedness of the autonomous interconnection of two `LTISystem` components under
`v₁ = w₂`, `v₂ = w₁`. -/
def IsWellPosedAutoPair (G₁ : LTISystem ι_x1 ι_w2 ι_w1) (G₂ : LTISystem ι_x2 ι_w1 ι_w2) : Prop :=
  IsUnit (1 - G₁.D * G₂.D)

theorem isWellPosedAutoPair_def (G₁ : LTISystem ι_x1 ι_w2 ι_w1)
    (G₂ : LTISystem ι_x2 ι_w1 ι_w2) :
    IsWellPosedAutoPair G₁ G₂ = IsUnit (1 - G₁.D * G₂.D) := by rfl

@[grind =]
theorem isWellPosedAutoPair_iff {G₁ : LTISystem ι_x1 ι_w2 ι_w1}
    {G₂ : LTISystem ι_x2 ι_w1 ι_w2} :
    IsWellPosedAutoPair G₁ G₂ ↔ IsUnit (1 - G₁.D * G₂.D) := by rfl

theorem isWellPosedAutoPair_symm [DecidableEq ι_w2]
    {G₁ : LTISystem ι_x1 ι_w2 ι_w1} {G₂ : LTISystem ι_x2 ι_w1 ι_w2} :
    IsWellPosedAutoPair G₁ G₂ ↔ IsWellPosedAutoPair G₂ G₁ :=
  isUnit_one_sub_mul_iff G₁.D G₂.D

variable [DecidableEq ι_w2]

/-- Closed-loop state matrix of the autonomous interconnection of `G₁` and `G₂`. -/
noncomputable def interconnectAutoMatrix (G₁ : LTISystem ι_x1 ι_w2 ι_w1)
    (G₂ : LTISystem ι_x2 ι_w1 ι_w2) : Matrix (ι_x1 ⊕ ι_x2) (ι_x1 ⊕ ι_x2) ℝ :=
  (interconnectTwo G₁.toTwoPort G₂.toTwoPort).A

theorem interconnectAutoMatrix_def (G₁ : LTISystem ι_x1 ι_w2 ι_w1)
    (G₂ : LTISystem ι_x2 ι_w1 ι_w2) :
    interconnectAutoMatrix G₁ G₂ = (interconnectTwo G₁.toTwoPort G₂.toTwoPort).A := by rfl

theorem interconnectAutoMatrix_of_zero_D {G₁ : LTISystem ι_x1 ι_w2 ι_w1}
    {G₂ : LTISystem ι_x2 ι_w1 ι_w2} (h1 : G₁.D = 0) (h2 : G₂.D = 0) :
    interconnectAutoMatrix G₁ G₂ =
      Matrix.fromBlocks G₁.A (G₁.B * G₂.C) (G₂.B * G₁.C) G₂.A :=
  (interconnectTwo_of_zero_D (G₁ := G₁.toTwoPort) (G₂ := G₂.toTwoPort) h1 h2).1

/-- Behavioral characterization of `interconnectAutoMatrix`. -/
theorem interconnectAutoMatrix_mulVec [Fintype ι_x1] [Fintype ι_x2]
    {G₁ : LTISystem ι_x1 ι_w2 ι_w1} {G₂ : LTISystem ι_x2 ι_w1 ι_w2}
    (hwp : IsWellPosedAutoPair G₁ G₂) (x₁ : ι_x1 → ℝ) (x₂ : ι_x2 → ℝ) :
    (∃! p : (ι_w2 → ℝ) × (ι_w1 → ℝ) × (ι_w1 → ℝ) × (ι_w2 → ℝ),
      p.2.2.1 = G₁.C *ᵥ x₁ + G₁.D *ᵥ p.1 ∧
      p.2.2.2 = G₂.C *ᵥ x₂ + G₂.D *ᵥ p.2.1 ∧
      p.1 = p.2.2.2 ∧
      p.2.1 = p.2.2.1) ∧
    ∀ (v₁ : ι_w2 → ℝ) (v₂ : ι_w1 → ℝ) (w₁ : ι_w1 → ℝ) (w₂ : ι_w2 → ℝ),
      w₁ = G₁.C *ᵥ x₁ + G₁.D *ᵥ v₁ →
      w₂ = G₂.C *ᵥ x₂ + G₂.D *ᵥ v₂ →
      v₁ = w₂ → v₂ = w₁ →
      interconnectAutoMatrix G₁ G₂ *ᵥ Sum.elim x₁ x₂ =
        Sum.elim (G₁.A *ᵥ x₁ + G₁.B *ᵥ v₁) (G₂.A *ᵥ x₂ + G₂.B *ᵥ v₂) := by
  have h := interconnectTwo_signals_unique (G₁ := G₁.toTwoPort) (G₂ := G₂.toTwoPort) hwp x₁ x₂
  refine ⟨h.1, fun v₁ v₂ w₁ w₂ hw₁ hw₂ hv₁ hv₂ ↦ ?_⟩
  simpa [interconnectAutoMatrix_def] using (h.2 v₁ v₂ w₁ w₂ hw₁ hw₂ hv₁ hv₂ 0 0).1

end AutonomousInterconnection

/-! ### 4. Uncertain Feedback Systems -/

namespace LTISystem

section UncertainAuto

variable {ι_x ι_v ι_w : Type*} [Fintype ι_v] [Fintype ι_w]

section Feedback

variable [DecidableEq ι_w]

/-- Well-posedness of the feedback interconnection `v = H w` across `Hset`. -/
def IsWellPosedOn (G₀ : LTISystem ι_x ι_v ι_w) (Hset : Set (Matrix ι_v ι_w ℝ)) : Prop :=
  ∀ H ∈ Hset, IsUnit (1 - G₀.D * H)

theorem isWellPosedOn_def (G₀ : LTISystem ι_x ι_v ι_w) (Hset : Set (Matrix ι_v ι_w ℝ)) :
    G₀.IsWellPosedOn Hset = ∀ H ∈ Hset, IsUnit (1 - G₀.D * H) := by rfl

@[grind =]
theorem isWellPosedOn_iff {G₀ : LTISystem ι_x ι_v ι_w} {Hset : Set (Matrix ι_v ι_w ℝ)} :
    G₀.IsWellPosedOn Hset ↔ ∀ H ∈ Hset, IsUnit (1 - G₀.D * H) := by rfl

/-- Closed-loop state matrix `A + B H (I - D H)⁻¹ C` of `G₀` under linear feedback `v = H w`. -/
noncomputable def feedbackMatrix (G₀ : LTISystem ι_x ι_v ι_w) (H : Matrix ι_v ι_w ℝ) :
    Matrix ι_x ι_x ℝ :=
  G₀.A + G₀.B * H * (1 - G₀.D * H)⁻¹ * G₀.C

theorem feedbackMatrix_def (G₀ : LTISystem ι_x ι_v ι_w) (H : Matrix ι_v ι_w ℝ) :
    G₀.feedbackMatrix H = G₀.A + G₀.B * H * (1 - G₀.D * H)⁻¹ * G₀.C := by rfl

/-- Behavioral characterization of `LTISystem.feedbackMatrix`. -/
theorem feedbackMatrix_mulVec [Fintype ι_x] (G₀ : LTISystem ι_x ι_v ι_w)
    {H : Matrix ι_v ι_w ℝ} (hwp : IsUnit (1 - G₀.D * H)) (x : ι_x → ℝ) :
    let w := (1 - G₀.D * H)⁻¹ *ᵥ (G₀.C *ᵥ x)
    let v := H *ᵥ w
    w = G₀.C *ᵥ x + G₀.D *ᵥ v ∧ G₀.feedbackMatrix H *ᵥ x = G₀.A *ᵥ x + G₀.B *ᵥ v := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hwp
  intro w v
  constructor
  · have heq : (1 - G₀.D * H) *ᵥ w = G₀.C *ᵥ x := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at heq
    ext i; have hi := congrFun heq i; simp only [Pi.sub_apply, Pi.add_apply, v] at hi ⊢; linarith
  · rw [feedbackMatrix_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]

/-- Robust exponential stability of an autonomous uncertain system with common Lyapunov `P`. -/
def IsRobustlyExpStableWith [Fintype ι_x] (G₀ : LTISystem ι_x ι_v ι_w)
    (Hset : Set (Matrix ι_v ι_w ℝ)) (P : Matrix ι_x ι_x ℝ) : Prop :=
  G₀.IsWellPosedOn Hset ∧ P.PosDef ∧
    ∀ H ∈ Hset, (-((G₀.feedbackMatrix H)ᵀ * P + P * G₀.feedbackMatrix H)).PosDef

theorem isRobustlyExpStableWith_def [Fintype ι_x] (G₀ : LTISystem ι_x ι_v ι_w)
    (Hset : Set (Matrix ι_v ι_w ℝ)) (P : Matrix ι_x ι_x ℝ) :
    G₀.IsRobustlyExpStableWith Hset P =
      (G₀.IsWellPosedOn Hset ∧ P.PosDef ∧
        ∀ H ∈ Hset, (-((G₀.feedbackMatrix H)ᵀ * P + P * G₀.feedbackMatrix H)).PosDef) := by rfl

@[grind =]
theorem isRobustlyExpStableWith_iff [Fintype ι_x] {G₀ : LTISystem ι_x ι_v ι_w}
    {Hset : Set (Matrix ι_v ι_w ℝ)} {P : Matrix ι_x ι_x ℝ} :
    G₀.IsRobustlyExpStableWith Hset P ↔
      G₀.IsWellPosedOn Hset ∧ P.PosDef ∧
        ∀ H ∈ Hset, (-((G₀.feedbackMatrix H)ᵀ * P + P * G₀.feedbackMatrix H)).PosDef := by rfl

/-- Robust exponential stability of an autonomous uncertain feedback system. -/
def IsRobustlyExpStable [Fintype ι_x] (G₀ : LTISystem ι_x ι_v ι_w)
    (Hset : Set (Matrix ι_v ι_w ℝ)) : Prop :=
  ∃ P, G₀.IsRobustlyExpStableWith Hset P

theorem isRobustlyExpStable_def [Fintype ι_x] (G₀ : LTISystem ι_x ι_v ι_w)
    (Hset : Set (Matrix ι_v ι_w ℝ)) :
    G₀.IsRobustlyExpStable Hset = ∃ P, G₀.IsRobustlyExpStableWith Hset P := by rfl

@[grind =]
theorem isRobustlyExpStable_iff [Fintype ι_x] {G₀ : LTISystem ι_x ι_v ι_w}
    {Hset : Set (Matrix ι_v ι_w ℝ)} :
    G₀.IsRobustlyExpStable Hset ↔ ∃ P, G₀.IsRobustlyExpStableWith Hset P := by rfl

end Feedback

section StabLMI

variable [Fintype ι_x] [DecidableEq ι_x] [DecidableEq ι_v]

/-- The multiplier stability LMI matrix for an autonomous uncertain feedback system `G₀`. -/
def stabLMIb (G₀ : LTISystem ι_x ι_v ι_w) (P : Matrix ι_x ι_x ℝ)
    (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ) :
    Matrix (ι_x ⊕ ι_v) (ι_x ⊕ ι_v) ℝ :=
  (Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G₀.A G₀.B)ᵀ * Matrix.fromBlocks 0 P P 0 *
      Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G₀.A G₀.B +
    (Matrix.fromBlocks 0 (1 : Matrix ι_v ι_v ℝ) G₀.C G₀.D)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
      Matrix.fromBlocks 0 (1 : Matrix ι_v ι_v ℝ) G₀.C G₀.D

theorem stabLMIb_def (G₀ : LTISystem ι_x ι_v ι_w) (P : Matrix ι_x ι_x ℝ)
    (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ) :
    G₀.stabLMIb P Q S R =
      (Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G₀.A G₀.B)ᵀ * Matrix.fromBlocks 0 P P 0 *
          Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G₀.A G₀.B +
        (Matrix.fromBlocks 0 (1 : Matrix ι_v ι_v ℝ) G₀.C G₀.D)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
          Matrix.fromBlocks 0 (1 : Matrix ι_v ι_v ℝ) G₀.C G₀.D := by rfl

theorem isSymm_stabLMIb (G₀ : LTISystem ι_x ι_v ι_w) {P : Matrix ι_x ι_x ℝ}
    {Q : Matrix ι_v ι_v ℝ} (S : Matrix ι_v ι_w ℝ) {R : Matrix ι_w ι_w ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) : (G₀.stabLMIb P Q S R).IsSymm := by
  rw [stabLMIb_def]
  have hM : (Matrix.fromBlocks Q S Sᵀ R).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hQ.eq, hR.eq, Matrix.transpose_transpose]
  exact (isSymm_conj _ (isSymm_offDiag_symm hP)).add (isSymm_conj _ hM)

theorem quadForm_stabLMIb (G₀ : LTISystem ι_x ι_v ι_w) {P : Matrix ι_x ι_x ℝ}
    (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ)
    (hP : P.IsSymm) (x : ι_x → ℝ) (v : ι_v → ℝ) :
    (Sum.elim x v) ⬝ᵥ (G₀.stabLMIb P Q S R *ᵥ Sum.elim x v) =
      2 * (x ⬝ᵥ (P *ᵥ (G₀.A *ᵥ x + G₀.B *ᵥ v))) +
      (Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v)) ⬝ᵥ
        (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v)) := by
  rw [stabLMIb_def, Matrix.add_mulVec, dotProduct_add, quadForm_conj, quadForm_conj]
  have h1 : Matrix.fromBlocks (1 : Matrix ι_x ι_x ℝ) 0 G₀.A G₀.B *ᵥ Sum.elim x v =
      Sum.elim x (G₀.A *ᵥ x + G₀.B *ᵥ v) := by simp [fromBlocks_mulVec_elim]
  have h2 : Matrix.fromBlocks 0 (1 : Matrix ι_v ι_v ℝ) G₀.C G₀.D *ᵥ Sum.elim x v =
      Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v) := by simp [fromBlocks_mulVec_elim]
  rw [h1, h2, quadForm_offDiag_symm hP]

theorem neg_stabLMIb_posDef_iff (G₀ : LTISystem ι_x ι_v ι_w) {P : Matrix ι_x ι_x ℝ}
    {Q : Matrix ι_v ι_v ℝ} (S : Matrix ι_v ι_w ℝ) {R : Matrix ι_w ι_w ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (-(G₀.stabLMIb P Q S R)).PosDef ↔
      ∀ (x : ι_x → ℝ) (v : ι_v → ℝ), (x ≠ 0 ∨ v ≠ 0) →
        2 * (x ⬝ᵥ (P *ᵥ (G₀.A *ᵥ x + G₀.B *ᵥ v))) +
        (Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v)) ⬝ᵥ
          (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v)) < 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨_, hpos⟩ x v hxv
    have hlt := hpos ((sum_elim_ne_zero_iff x v).2 hxv)
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
      G₀.quadForm_stabLMIb Q S R hP] at hlt
    linarith
  · intro h
    refine ⟨(G₀.isSymm_stabLMIb S hP hQ hR).neg, fun u hu ↦ ?_⟩
    rw [← sum_elim_comp u] at hu ⊢
    have hlt := h (u ∘ Sum.inl) (u ∘ Sum.inr) ((sum_elim_ne_zero_iff _ _).1 hu)
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, G₀.quadForm_stabLMIb Q S R hP]
    linarith

end StabLMI

end UncertainAuto

end LTISystem

/-- An open LTI plant prepared for uncertain feedback interconnection `v = H w`, with
exogenous input `d` and output `z`:
`ẋ = A x + B v + E d`, `w = C x + D v + M d`, `z = K x + F v + L d`. -/
@[ext]
structure UncertainOpenLTI (ι_x ι_v ι_w ι_d ι_z : Type*) where
  /-- State dynamics matrix `A`. -/
  A : Matrix ι_x ι_x ℝ
  /-- Uncertainty input matrix `B`. -/
  B : Matrix ι_x ι_v ℝ
  /-- Exogenous input matrix `E`. -/
  E : Matrix ι_x ι_d ℝ
  /-- Uncertainty output state matrix `C`. -/
  C : Matrix ι_w ι_x ℝ
  /-- Uncertainty loop direct feed-through matrix `D`. -/
  D : Matrix ι_w ι_v ℝ
  /-- Exogenous-to-uncertainty feed-through matrix `M`. -/
  M : Matrix ι_w ι_d ℝ
  /-- Exogenous output state matrix `K`. -/
  K : Matrix ι_z ι_x ℝ
  /-- Uncertainty-to-exogenous feed-through matrix `F`. -/
  F : Matrix ι_z ι_v ℝ
  /-- Exogenous direct feed-through matrix `L`. -/
  L : Matrix ι_z ι_d ℝ

namespace UncertainOpenLTI

variable {ι_x ι_v ι_w ι_d ι_z : Type*} [Fintype ι_v] [Fintype ι_w]

section Feedback

variable [DecidableEq ι_w]

/-- Well-posedness of the uncertain feedback interconnection `v = H w` on `Hset`. -/
def IsWellPosedOn (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) : Prop :=
  ∀ H ∈ Hset, IsUnit (1 - G₀.D * H)

theorem isWellPosedOn_def (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) :
    G₀.IsWellPosedOn Hset = ∀ H ∈ Hset, IsUnit (1 - G₀.D * H) := by rfl

@[grind =]
theorem isWellPosedOn_iff {G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z}
    {Hset : Set (Matrix ι_v ι_w ℝ)} :
    G₀.IsWellPosedOn Hset ↔ ∀ H ∈ Hset, IsUnit (1 - G₀.D * H) := by rfl

/-- Closed-loop `LTISystem` mapping `d` to `z` under linear feedback `v = H w`. -/
noncomputable def feedbackLTI (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (H : Matrix ι_v ι_w ℝ) : LTISystem ι_x ι_d ι_z :=
  let U := H * (1 - G₀.D * H)⁻¹
  ⟨G₀.A + G₀.B * U * G₀.C, G₀.E + G₀.B * U * G₀.M,
    G₀.K + G₀.F * U * G₀.C, G₀.L + G₀.F * U * G₀.M⟩

theorem feedbackLTI_A (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (H : Matrix ι_v ι_w ℝ) :
    (G₀.feedbackLTI H).A = G₀.A + G₀.B * (H * (1 - G₀.D * H)⁻¹) * G₀.C := by rfl
theorem feedbackLTI_B (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (H : Matrix ι_v ι_w ℝ) :
    (G₀.feedbackLTI H).B = G₀.E + G₀.B * (H * (1 - G₀.D * H)⁻¹) * G₀.M := by rfl
theorem feedbackLTI_C (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (H : Matrix ι_v ι_w ℝ) :
    (G₀.feedbackLTI H).C = G₀.K + G₀.F * (H * (1 - G₀.D * H)⁻¹) * G₀.C := by rfl
theorem feedbackLTI_D (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (H : Matrix ι_v ι_w ℝ) :
    (G₀.feedbackLTI H).D = G₀.L + G₀.F * (H * (1 - G₀.D * H)⁻¹) * G₀.M := by rfl

/-- Behavioral characterization of `UncertainOpenLTI.feedbackLTI`. -/
theorem feedbackLTI_eval [Fintype ι_x] [Fintype ι_d]
    (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) {H : Matrix ι_v ι_w ℝ}
    (hwp : IsUnit (1 - G₀.D * H)) (x : ι_x → ℝ) (d : ι_d → ℝ) :
    let w := (1 - G₀.D * H)⁻¹ *ᵥ (G₀.C *ᵥ x + G₀.M *ᵥ d)
    let v := H *ᵥ w
    w = G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d ∧
    (G₀.feedbackLTI H).A *ᵥ x + (G₀.feedbackLTI H).B *ᵥ d =
      G₀.A *ᵥ x + G₀.B *ᵥ v + G₀.E *ᵥ d ∧
    (G₀.feedbackLTI H).C *ᵥ x + (G₀.feedbackLTI H).D *ᵥ d =
      G₀.K *ᵥ x + G₀.F *ᵥ v + G₀.L *ᵥ d := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hwp
  intro w v
  refine ⟨?_, ?_, ?_⟩
  · have heq : (1 - G₀.D * H) *ᵥ w = G₀.C *ᵥ x + G₀.M *ᵥ d := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at heq
    ext i; have hi := congrFun heq i; simp only [Pi.sub_apply, Pi.add_apply, v] at hi ⊢; linarith
  · rw [feedbackLTI_A, feedbackLTI_B]; ext i
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, v, w]
    ring
  · rw [feedbackLTI_C, feedbackLTI_D]; ext i
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, v, w]
    ring

variable [Fintype ι_x]

/-- Robust exponential stability of an open uncertain system (at `d = 0`) with common
quadratic Lyapunov matrix `P`. -/
def IsRobustlyExpStableWith (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) (P : Matrix ι_x ι_x ℝ) : Prop :=
  G₀.IsWellPosedOn Hset ∧ P.PosDef ∧
    ∀ H ∈ Hset, (-((G₀.feedbackLTI H).Aᵀ * P + P * (G₀.feedbackLTI H).A)).PosDef

theorem isRobustlyExpStableWith_def (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) (P : Matrix ι_x ι_x ℝ) :
    G₀.IsRobustlyExpStableWith Hset P =
      (G₀.IsWellPosedOn Hset ∧ P.PosDef ∧
        ∀ H ∈ Hset, (-((G₀.feedbackLTI H).Aᵀ * P + P * (G₀.feedbackLTI H).A)).PosDef) := by rfl

@[grind =]
theorem isRobustlyExpStableWith_iff {G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z}
    {Hset : Set (Matrix ι_v ι_w ℝ)} {P : Matrix ι_x ι_x ℝ} :
    G₀.IsRobustlyExpStableWith Hset P ↔
      G₀.IsWellPosedOn Hset ∧ P.PosDef ∧
        ∀ H ∈ Hset, (-((G₀.feedbackLTI H).Aᵀ * P + P * (G₀.feedbackLTI H).A)).PosDef := by rfl

/-- Robust exponential stability of an open uncertain system. -/
def IsRobustlyExpStable (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) : Prop :=
  ∃ P, G₀.IsRobustlyExpStableWith Hset P

theorem isRobustlyExpStable_def (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) :
    G₀.IsRobustlyExpStable Hset = ∃ P, G₀.IsRobustlyExpStableWith Hset P := by rfl

@[grind =]
theorem isRobustlyExpStable_iff {G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z}
    {Hset : Set (Matrix ι_v ι_w ℝ)} :
    G₀.IsRobustlyExpStable Hset ↔ ∃ P, G₀.IsRobustlyExpStableWith Hset P := by rfl

variable [Fintype ι_d] [Fintype ι_z]

/-- Robust strict dissipativity of an open uncertain system with common storage matrix `P`. -/
def IsRobustlyStrictlyDissipativeWith (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) (s : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ) : Prop :=
  G₀.IsWellPosedOn Hset ∧ ∀ H ∈ Hset, (G₀.feedbackLTI H).IsStrictlyDissipative s P

theorem isRobustlyStrictlyDissipativeWith_def (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) (s : QuadraticSupply ι_d ι_z) (P : Matrix ι_x ι_x ℝ) :
    G₀.IsRobustlyStrictlyDissipativeWith Hset s P =
      (G₀.IsWellPosedOn Hset ∧ ∀ H ∈ Hset, (G₀.feedbackLTI H).IsStrictlyDissipative s P) := by rfl

@[grind =]
theorem isRobustlyStrictlyDissipativeWith_iff {G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z}
    {Hset : Set (Matrix ι_v ι_w ℝ)} {s : QuadraticSupply ι_d ι_z} {P : Matrix ι_x ι_x ℝ} :
    G₀.IsRobustlyStrictlyDissipativeWith Hset s P ↔
      G₀.IsWellPosedOn Hset ∧ ∀ H ∈ Hset, (G₀.feedbackLTI H).IsStrictlyDissipative s P := by rfl

/-- Robust strict dissipativity of an open uncertain system with respect to supply `s`. -/
def IsRobustlyStrictlyDissipative (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) (s : QuadraticSupply ι_d ι_z) : Prop :=
  ∃ P, G₀.IsRobustlyStrictlyDissipativeWith Hset s P

theorem isRobustlyStrictlyDissipative_def (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (Hset : Set (Matrix ι_v ι_w ℝ)) (s : QuadraticSupply ι_d ι_z) :
    G₀.IsRobustlyStrictlyDissipative Hset s =
      ∃ P, G₀.IsRobustlyStrictlyDissipativeWith Hset s P := by rfl

@[grind =]
theorem isRobustlyStrictlyDissipative_iff {G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z}
    {Hset : Set (Matrix ι_v ι_w ℝ)} {s : QuadraticSupply ι_d ι_z} :
    G₀.IsRobustlyStrictlyDissipative Hset s ↔
      ∃ P, G₀.IsRobustlyStrictlyDissipativeWith Hset s P := by rfl

end Feedback

section PerfLMI

variable [Fintype ι_x] [Fintype ι_d] [Fintype ι_z]
variable [DecidableEq ι_x] [DecidableEq ι_v] [DecidableEq ι_d]

/-- The multiplier robust-performance LMI matrix for an open uncertain feedback system `G₀`
with performance supply `sP`, storage matrix `P`, and multiplier blocks `(Q, S, R)`. -/
def perfLMI2b (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (sP : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ)
    (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ) :
    Matrix ((ι_x ⊕ ι_v) ⊕ ι_d) ((ι_x ⊕ ι_v) ⊕ ι_d) ℝ :=
  let M_P := Matrix.fromBlocks
    (Matrix.fromCols (1 : Matrix ι_x ι_x ℝ) (0 : Matrix ι_x ι_v ℝ)) 0
    (Matrix.fromCols G₀.A G₀.B) G₀.E
  let M_mult := Matrix.fromBlocks
    (Matrix.fromCols (0 : Matrix ι_v ι_x ℝ) (1 : Matrix ι_v ι_v ℝ)) 0
    (Matrix.fromCols G₀.C G₀.D) G₀.M
  let M_perf := Matrix.fromBlocks
    (0 : Matrix ι_d (ι_x ⊕ ι_v) ℝ) (1 : Matrix ι_d ι_d ℝ)
    (Matrix.fromCols G₀.K G₀.F) G₀.L
  M_Pᵀ * Matrix.fromBlocks 0 P P 0 * M_P +
    M_multᵀ * Matrix.fromBlocks Q S Sᵀ R * M_mult -
    M_perfᵀ * sP.toBlockMatrix * M_perf

theorem perfLMI2b_def (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (sP : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ)
    (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ) :
    G₀.perfLMI2b sP P Q S R =
      (Matrix.fromBlocks (Matrix.fromCols (1 : Matrix ι_x ι_x ℝ) 0) 0
          (Matrix.fromCols G₀.A G₀.B) G₀.E)ᵀ * Matrix.fromBlocks 0 P P 0 *
        Matrix.fromBlocks (Matrix.fromCols (1 : Matrix ι_x ι_x ℝ) 0) 0
          (Matrix.fromCols G₀.A G₀.B) G₀.E +
      (Matrix.fromBlocks (Matrix.fromCols 0 (1 : Matrix ι_v ι_v ℝ)) 0
          (Matrix.fromCols G₀.C G₀.D) G₀.M)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
        Matrix.fromBlocks (Matrix.fromCols 0 (1 : Matrix ι_v ι_v ℝ)) 0
          (Matrix.fromCols G₀.C G₀.D) G₀.M -
      (Matrix.fromBlocks 0 (1 : Matrix ι_d ι_d ℝ) (Matrix.fromCols G₀.K G₀.F) G₀.L)ᵀ *
        sP.toBlockMatrix *
        Matrix.fromBlocks 0 (1 : Matrix ι_d ι_d ℝ) (Matrix.fromCols G₀.K G₀.F) G₀.L := by rfl

theorem isSymm_perfLMI2b (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (sP : QuadraticSupply ι_d ι_z) {P : Matrix ι_x ι_x ℝ} {Q : Matrix ι_v ι_v ℝ}
    (S : Matrix ι_v ι_w ℝ) {R : Matrix ι_w ι_w ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) : (G₀.perfLMI2b sP P Q S R).IsSymm := by
  rw [perfLMI2b_def]
  have hM : (Matrix.fromBlocks Q S Sᵀ R).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hQ.eq, hR.eq, Matrix.transpose_transpose]
  exact ((isSymm_conj _ (isSymm_offDiag_symm hP)).add (isSymm_conj _ hM)).sub
    (isSymm_conj _ sP.isSymm_toBlockMatrix)

theorem quadForm_perfLMI2b (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (sP : QuadraticSupply ι_d ι_z) {P : Matrix ι_x ι_x ℝ} (Q : Matrix ι_v ι_v ℝ)
    (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ)
    (hP : P.IsSymm) (x : ι_x → ℝ) (v : ι_v → ℝ) (d : ι_d → ℝ) :
    (Sum.elim (Sum.elim x v) d) ⬝ᵥ
        (G₀.perfLMI2b sP P Q S R *ᵥ Sum.elim (Sum.elim x v) d) =
      2 * (x ⬝ᵥ (P *ᵥ (G₀.A *ᵥ x + G₀.B *ᵥ v + G₀.E *ᵥ d))) +
      (Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d)) ⬝ᵥ
        (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d)) -
      sP.eval d (G₀.K *ᵥ x + G₀.F *ᵥ v + G₀.L *ᵥ d) := by
  rw [perfLMI2b_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, dotProduct_add,
    quadForm_conj, quadForm_conj, quadForm_conj]
  have h1 : Matrix.fromBlocks (Matrix.fromCols (1 : Matrix ι_x ι_x ℝ) 0) 0
      (Matrix.fromCols G₀.A G₀.B) G₀.E *ᵥ Sum.elim (Sum.elim x v) d =
      Sum.elim x (G₀.A *ᵥ x + G₀.B *ᵥ v + G₀.E *ᵥ d) := by simp [fromBlocks_mulVec_elim]
  have h2 : Matrix.fromBlocks (Matrix.fromCols 0 (1 : Matrix ι_v ι_v ℝ)) 0
      (Matrix.fromCols G₀.C G₀.D) G₀.M *ᵥ Sum.elim (Sum.elim x v) d =
      Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d) := by simp [fromBlocks_mulVec_elim]
  have h3 : Matrix.fromBlocks 0 (1 : Matrix ι_d ι_d ℝ)
      (Matrix.fromCols G₀.K G₀.F) G₀.L *ᵥ Sum.elim (Sum.elim x v) d =
      Sum.elim d (G₀.K *ᵥ x + G₀.F *ᵥ v + G₀.L *ᵥ d) := by simp [fromBlocks_mulVec_elim]
  rw [h1, h2, h3, quadForm_offDiag_symm hP, ← QuadraticSupply.eval_def]

theorem neg_perfLMI2b_posDef_iff (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z)
    (sP : QuadraticSupply ι_d ι_z) {P : Matrix ι_x ι_x ℝ} {Q : Matrix ι_v ι_v ℝ}
    (S : Matrix ι_v ι_w ℝ) {R : Matrix ι_w ι_w ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (-(G₀.perfLMI2b sP P Q S R)).PosDef ↔
      ∀ (x : ι_x → ℝ) (v : ι_v → ℝ) (d : ι_d → ℝ), (x ≠ 0 ∨ v ≠ 0 ∨ d ≠ 0) →
        2 * (x ⬝ᵥ (P *ᵥ (G₀.A *ᵥ x + G₀.B *ᵥ v + G₀.E *ᵥ d))) +
        (Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d)) ⬝ᵥ
          (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d)) <
          sP.eval d (G₀.K *ᵥ x + G₀.F *ᵥ v + G₀.L *ᵥ d) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨_, hpos⟩ x v d hxvd
    have hne : Sum.elim (Sum.elim x v) d ≠ 0 := by
      rw [sum_elim_ne_zero_iff, sum_elim_ne_zero_iff]; tauto
    have hlt := hpos hne
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
      G₀.quadForm_perfLMI2b sP Q S R hP] at hlt
    linarith
  · intro h
    refine ⟨(G₀.isSymm_perfLMI2b sP S hP hQ hR).neg, fun u hu ↦ ?_⟩
    let uv := u ∘ Sum.inl; let d := u ∘ Sum.inr; let x := uv ∘ Sum.inl; let v := uv ∘ Sum.inr
    have hu_eq : Sum.elim (Sum.elim x v) d = u := by rw [sum_elim_comp, sum_elim_comp]
    rw [← hu_eq] at hu ⊢
    have hxvd : x ≠ 0 ∨ v ≠ 0 ∨ d ≠ 0 := by
      rw [sum_elim_ne_zero_iff, sum_elim_ne_zero_iff] at hu; tauto
    have hlt := h x v d hxvd
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, G₀.quadForm_perfLMI2b sP Q S R hP]
    linarith

end PerfLMI

end UncertainOpenLTI

end Papers.arxiv_1905_05854
