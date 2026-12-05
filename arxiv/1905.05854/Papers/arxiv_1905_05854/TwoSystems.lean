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

public import PaperLib.Optimization.RobustControl.BlockSProcedure
public import Papers.arxiv_1905_05854.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two-System Dissipativity Separation Theorem and Autonomous Corollary

This module formalizes the constructive separation of quadratic storage and supply functions for
two interconnected linear time-invariant systems with full row-rank interconnection output
matrices under standard Lean axioms:

- **Multiplier extraction (`exists_fullBlock_multiplier_of_twoSys`)**: Reformulation of two
  interconnected two-port systems `G₁`, `G₂` as a block-diagonal uncertain system
  `twoSysPlant G₁ G₂` in feedback with the swap matrix `swapFeedback`, extracting a symmetric
  full-block multiplier `(Q, S, R)` via `RobustControl.fullBlockSProcedure_necessity`.
- **Schur-complement reduction (`SubsystemSchurReduction`, `qsr_inequality_iff_perfLMI2b`)**:
  Coordinate splitting along `ker Cᵢ` and `Cᵢᵀ (Cᵢ Cᵢᵀ)⁻¹` together with double Schur-complement
  elimination, reducing the multiplier LMI to a block-diagonal matrix inequality in `(Q, S, R)`
  and establishing sign-definiteness properties in the zero-feedthrough case.
- **Neutral multiplier synthesis (`neg_cM_posDef_of_qsr`, `open_separation_of_multiplier`)**:
  Construction of the convexly parameterized interconnection-neutral structured multiplier and
  decomposition into independent subsystem dissipativity inequalities.
- **Main results (`open_separation_theorem`, `autonomous_separation_corollary`)**: The open
  two-system separation theorem and its autonomous Lyapunov-to-dissipativity corollary.
-/

public section

open scoped RealInnerProductSpace
open Matrix

namespace Papers.arxiv_1905_05854

/-! ### 1. Matrix Quadratic-Form and Kernel–Right-Inverse Helpers -/

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) : Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_mulVec_elim {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₁ n₂ ℝ) (C : Matrix m₂ n₁ ℝ) (D : Matrix m₂ n₂ ℝ)
    (x : n₁ → ℝ) (y : n₂ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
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

private lemma isSymm_mul_add_transpose {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) : (A * B + Bᵀ * Aᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

private lemma sum_elim_ne_zero_iff {α β : Type*} (x : α → ℝ) (y : β → ℝ) :
    Sum.elim x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  rw [ne_eq, ← not_and_or]
  refine not_congr ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · ext a; simpa using congrFun h (Sum.inl a)
  · ext b; simpa using congrFun h (Sum.inr b)
  · ext z; cases z <;> simp [hx, hy]

private lemma sum_elim_comp {α β γ : Type*} (v : α ⊕ β → γ) :
    Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by ext z; cases z <;> rfl

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg v) fun h0 ↦ hv <| funext fun i ↦
    mul_self_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_self_nonneg (v j)).mp h0.symm i (Finset.mem_univ i)

private lemma neg_inv_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : (-A).PosDef) : (-(A⁻¹)).PosDef := by
  have hAsymm : A.IsSymm := by simpa [Matrix.IsSymm] using Matrix.isHermitian_iff_isSymm.1 hA.1
  have hinv_symm : (-(A⁻¹)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hAsymm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.2 hinv_symm) ?_
  intro x hx
  let y : n → ℝ := (-A)⁻¹ *ᵥ x
  have hy_eq : (-A) *ᵥ y = x := by
    dsimp [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit), Matrix.one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by rw [← hy_eq, hy0, Matrix.mulVec_zero])
  have hpos := hA.dotProduct_mulVec_pos hy_ne
  simp only [star_trivial, hy_eq] at hpos
  have hy_neg : y = -(A⁻¹) *ᵥ x := by
    have hdet1 := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
    have hdet2 := (Matrix.isUnit_iff_isUnit_det _).1 (by simpa using hA.isUnit.neg)
    have hmul : (-A) *ᵥ (-(A⁻¹) *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.mul_nonsing_inv _ hdet2, Matrix.one_mulVec]
    calc y = ((-A)⁻¹ * (-A)) *ᵥ y := by rw [Matrix.nonsing_inv_mul _ hdet1, Matrix.one_mulVec]
      _ = (-A)⁻¹ *ᵥ ((-A) *ᵥ (-(A⁻¹) *ᵥ x)) := by rw [← Matrix.mulVec_mulVec, hy_eq, hmul]
      _ = -(A⁻¹) *ᵥ x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet1, Matrix.one_mulVec]
  have hcomm : x ⬝ᵥ ((-(A⁻¹)) *ᵥ x) = y ⬝ᵥ x := by
    rw [hy_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_neg,
      Matrix.transpose_nonsing_inv, hAsymm.eq, dotProduct_comm]
  simpa [star_trivial, hcomm] using hpos

private lemma neg_conj_posSemidef {n m : Type*} [Fintype n] [Finite m]
    {A : Matrix n n ℝ} (hA : (-A).PosDef) (B : Matrix n m ℝ) : (-(Bᵀ * A * B)).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  have hAsymm : A.IsSymm := by simpa [Matrix.IsSymm] using Matrix.isHermitian_iff_isSymm.1 hA.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.2 (isSymm_conj B hAsymm).neg) fun x ↦ ?_
  have heq : x ⬝ᵥ ((-(Bᵀ * A * B)) *ᵥ x) = (B *ᵥ x) ⬝ᵥ ((-A) *ᵥ (B *ᵥ x)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, quadForm_conj, Matrix.neg_mulVec, dotProduct_neg]
  simpa [star_trivial, heq] using hA.posSemidef.dotProduct_mulVec_nonneg (B *ᵥ x)

private lemma quadForm_complete_square {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : (-K).PosDef) (L : Matrix n m ℝ) (α : n → ℝ) (y : m → ℝ) :
    α ⬝ᵥ (K *ᵥ α) + 2 * (α ⬝ᵥ (L *ᵥ y)) =
      (α + K⁻¹ *ᵥ (L *ᵥ y)) ⬝ᵥ (K *ᵥ (α + K⁻¹ *ᵥ (L *ᵥ y))) - y ⬝ᵥ ((Lᵀ * K⁻¹ * L) *ᵥ y) := by
  have hKsymm : K.IsSymm := by simpa [Matrix.IsSymm] using Matrix.isHermitian_iff_isSymm.1 hK.1
  have hdetK : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).1 (by simpa using hK.isUnit.neg)
  let u : n → ℝ := K⁻¹ *ᵥ (L *ᵥ y)
  have hKu : K *ᵥ u = L *ᵥ y := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetK, Matrix.one_mulVec]
  have huKα : u ⬝ᵥ (K *ᵥ α) = α ⬝ᵥ (L *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKsymm.eq, dotProduct_comm, hKu]
  have huKu : u ⬝ᵥ (K *ᵥ u) = y ⬝ᵥ ((Lᵀ * K⁻¹ * L) *ᵥ y) := by
    rw [hKu, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hexp : (α + u) ⬝ᵥ (K *ᵥ (α + u)) =
      α ⬝ᵥ (K *ᵥ α) + α ⬝ᵥ (K *ᵥ u) + u ⬝ᵥ (K *ᵥ α) + u ⬝ᵥ (K *ᵥ u) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
  rw [hexp, huKα, huKu, hKu]; ring

private lemma sum_elim_add_elim {α β : Type*} (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b + Sum.elim c d = Sum.elim (a + c) (b + d) := by ext z; cases z <;> rfl

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    dotProduct_comm]

private lemma dotProduct_symm_mulVec {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (u v : n → ℝ) : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

private lemma cross_quad_form {ι_x m a b : Type*} [Fintype ι_x] [Fintype m] [Fintype a]
    [Fintype b] (V : Matrix ι_x m ℝ) (K : Matrix m m ℝ) (X : Matrix ι_x a ℝ) (Y : Matrix ι_x b ℝ)
    (p : a → ℝ) (q : b → ℝ) :
    (Vᵀ *ᵥ (Y *ᵥ q)) ⬝ᵥ (K *ᵥ (Vᵀ *ᵥ (X *ᵥ p))) = q ⬝ᵥ ((Yᵀ * V * K * Vᵀ * X) *ᵥ p) := by
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm, dotProduct_transpose_mulVec]

private lemma neg_quadForm_nonneg_of_posDef {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : (-A).PosDef) (v : n → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ 0 := by
  have h := hA.posSemidef.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at h; linarith

private lemma neg_quadForm_pos_of_posDef {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : (-A).PosDef) {v : n → ℝ} (hv : v ≠ 0) : v ⬝ᵥ (A *ᵥ v) < 0 := by
  have h := hA.dotProduct_mulVec_pos hv
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at h; linarith

private lemma exists_surjective_rightInv_kerBasis {ι_x ι_w : Type*}
    [Fintype ι_x] [Fintype ι_w] [DecidableEq ι_w]
    (C : Matrix ι_w ι_x ℝ) (hC : Function.Surjective C.mulVec) :
    ∃ (k : ℕ) (V : Matrix ι_x (Fin k) ℝ) (W : Matrix ι_x ι_w ℝ),
      C * V = 0 ∧ Vᵀ * V = 1 ∧ Vᵀ * W = 0 ∧ C * W = 1 ∧
      ∀ x : ι_x → ℝ, V *ᵥ (Vᵀ *ᵥ x) + W *ᵥ (C *ᵥ x) = x := by
  classical
  let K₀ : Submodule ℝ (EuclideanSpace ℝ ι_x) := LinearMap.ker C.toEuclideanLin
  let k : ℕ := Module.finrank ℝ K₀
  let b₀ : OrthonormalBasis (Fin k) ℝ K₀ := stdOrthonormalBasis ℝ K₀
  let V : Matrix ι_x (Fin k) ℝ := Matrix.of fun i j ↦ (b₀ j : EuclideanSpace ℝ ι_x).ofLp i
  have hCV : C * V = 0 := by
    ext r j
    have hker : C.toEuclideanLin (b₀ j : EuclideanSpace ℝ ι_x) = 0 := (b₀ j).property
    have hcoord : (C *ᵥ (b₀ j : EuclideanSpace ℝ ι_x).ofLp) r = 0 :=
      congrFun (congrArg WithLp.ofLp hker) r
    simpa [Matrix.mul_apply, V, Matrix.mulVec, dotProduct] using hcoord
  have hVtV : Vᵀ * V = 1 := by
    ext i j
    have horth := (orthonormal_iff_ite.mp b₀.orthonormal) i j
    have hinner : inner ℝ (b₀ i) (b₀ j) = ∑ r : ι_x, V r i * V r j := by
      rw [Submodule.coe_inner]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, V, Matrix.of_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hinner] at horth
    simpa [Matrix.mul_apply, Matrix.one_apply] using horth
  have hCCt_posDef : (C * Cᵀ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.isHermitian_iff_isSymm]; simp [Matrix.IsSymm, Matrix.transpose_mul])
      fun y hy ↦ ?_
    obtain ⟨x, hx⟩ := hC y
    have hCty : Cᵀ *ᵥ y ≠ 0 := fun h0 ↦ by
      have hdot : y ⬝ᵥ y = 0 := by
        calc y ⬝ᵥ y = (C *ᵥ x) ⬝ᵥ y := by rw [hx]
          _ = x ⬝ᵥ (Cᵀ *ᵥ y) := by rw [dotProduct_comm, ← dotProduct_transpose_mulVec]
          _ = 0 := by rw [h0, dotProduct_zero]
      exact hy <| funext fun j ↦ mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg (y r)).mp hdot j
          (Finset.mem_univ j)
    have hpos := dotProduct_self_pos_of_ne_zero hCty
    have heq : y ⬝ᵥ ((C * Cᵀ) *ᵥ y) = (Cᵀ *ᵥ y) ⬝ᵥ (Cᵀ *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, ← dotProduct_transpose_mulVec]
    simpa [star_trivial, heq] using hpos
  let W : Matrix ι_x ι_w ℝ := Cᵀ * (C * Cᵀ)⁻¹
  have hCW : C * W = 1 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hCCt_posDef.isUnit
    dsimp [W]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  have hVtW : Vᵀ * W = 0 := by
    dsimp [W]
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hCV, Matrix.transpose_zero, Matrix.zero_mul]
  refine ⟨k, V, W, hCV, hVtV, hVtW, hCW, fun x ↦ ?_⟩
  let r : ι_x → ℝ := x - V *ᵥ (Vᵀ *ᵥ x) - W *ᵥ (C *ᵥ x)
  have hVtr : Vᵀ *ᵥ r = 0 := by
    dsimp [r]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hVtW, Matrix.zero_mulVec, sub_self, zero_sub, neg_zero]
  have hCr : C *ᵥ r = 0 := by
    dsimp [r]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hCV, Matrix.zero_mulVec,
      sub_zero, Matrix.mulVec_mulVec, hCW, Matrix.one_mulVec, sub_self]
  let ur : EuclideanSpace ℝ ι_x := WithLp.toLp 2 r
  have hur_K₀ : ur ∈ K₀ := by change C.toEuclideanLin ur = 0; ext j; exact congrFun hCr j
  have hur_orth : ur ∈ K₀ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu_eq : u = ∑ j : Fin k, b₀.repr ⟨u, hu⟩ j • (b₀ j : EuclideanSpace ℝ ι_x) := by
      simpa using congrArg Subtype.val ((b₀.sum_repr ⟨u, hu⟩).symm)
    rw [hu_eq, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hinner : inner ℝ (b₀ j : EuclideanSpace ℝ ι_x) ur = (Vᵀ *ᵥ r) j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ur, V, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [inner_smul_left, hinner, hVtr, Pi.zero_apply, mul_zero]
  have hur_zero : ur = 0 :=
    (Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint K₀)) ur hur_K₀ hur_orth
  have hr_zero : r = 0 := by ext i; exact congrFun (congrArg WithLp.ofLp hur_zero) i
  ext i
  have hi := congrFun hr_zero i
  simp only [r, Pi.sub_apply, Pi.zero_apply, Pi.add_apply] at hi ⊢; linarith

/-! ### 2. Two-System Uncertain Plant and Multiplier Extraction -/

/-- Swap feedback matrix `H = [[0, I], [I, 0]]` enforcing `v₁ = w₂` and `v₂ = w₁`. -/
def swapFeedback (ι_w1 ι_w2 : Type*) [DecidableEq ι_w1] [DecidableEq ι_w2] :
    Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ :=
  Matrix.fromBlocks 0 1 1 0

theorem swapFeedback_def (ι_w1 ι_w2 : Type*) [DecidableEq ι_w1] [DecidableEq ι_w2] :
    swapFeedback ι_w1 ι_w2 = Matrix.fromBlocks 0 1 1 0 := by rfl

@[simp]
theorem swapFeedback_mulVec_elim {ι_w1 ι_w2 : Type*} [Fintype ι_w1] [Fintype ι_w2]
    [DecidableEq ι_w1] [DecidableEq ι_w2] (w₁ : ι_w1 → ℝ) (w₂ : ι_w2 → ℝ) :
    swapFeedback ι_w1 ι_w2 *ᵥ Sum.elim w₁ w₂ = Sum.elim w₂ w₁ := by
  simp [swapFeedback_def, fromBlocks_mulVec_elim]

section TwoSysPlant
variable {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}

/-- Block-diagonal uncertain open plant `G₀ = diag(G₁, G₂)` with `M = 0`. -/
def twoSysPlant (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    UncertainOpenLTI (ι_x1 ⊕ ι_x2) (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) (ι_d1 ⊕ ι_d2) (ι_z1 ⊕ ι_z2) where
  A := Matrix.fromBlocks G₁.A 0 0 G₂.A
  B := Matrix.fromBlocks G₁.B 0 0 G₂.B
  E := Matrix.fromBlocks G₁.E 0 0 G₂.E
  C := Matrix.fromBlocks G₁.C 0 0 G₂.C
  D := Matrix.fromBlocks G₁.D 0 0 G₂.D
  M := 0
  K := Matrix.fromBlocks G₁.F 0 0 G₂.F
  F := Matrix.fromBlocks G₁.K 0 0 G₂.K
  L := Matrix.fromBlocks G₁.L 0 0 G₂.L

@[simp] theorem twoSysPlant_A (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).A = Matrix.fromBlocks G₁.A 0 0 G₂.A := by rfl
@[simp] theorem twoSysPlant_B (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).B = Matrix.fromBlocks G₁.B 0 0 G₂.B := by rfl
@[simp] theorem twoSysPlant_E (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).E = Matrix.fromBlocks G₁.E 0 0 G₂.E := by rfl
@[simp] theorem twoSysPlant_C (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).C = Matrix.fromBlocks G₁.C 0 0 G₂.C := by rfl
@[simp] theorem twoSysPlant_D (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).D = Matrix.fromBlocks G₁.D 0 0 G₂.D := by rfl
@[simp] theorem twoSysPlant_M (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) : (twoSysPlant G₁ G₂).M = 0 := by rfl
@[simp] theorem twoSysPlant_K (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).K = Matrix.fromBlocks G₁.F 0 0 G₂.F := by rfl
@[simp] theorem twoSysPlant_F (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).F = Matrix.fromBlocks G₁.K 0 0 G₂.K := by rfl
@[simp] theorem twoSysPlant_L (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).L = Matrix.fromBlocks G₁.L 0 0 G₂.L := by rfl

end TwoSysPlant

/-- Strict dissipativity of the well-posed interconnection `interconnectTwo G₁ G₂` yields a
symmetric full-block multiplier `(Q, S, R)` satisfying the singleton feedback inequality and the
open uncertain performance LMI `perfLMI2b`. -/
theorem exists_fullBlock_multiplier_of_twoSys
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_x1] [DecidableEq ι_x2] [DecidableEq ι_w1] [DecidableEq ι_w2]
    [DecidableEq ι_d1] [DecidableEq ι_d2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hwp : IsWellPosedPair G₁ G₂)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hdiss : (interconnectTwo G₁ G₂).IsStrictlyDissipative
      (s₁_ext.directSum s₂_ext) (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (Q : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) (S : Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ)
      (R : Matrix (ι_w1 ⊕ ι_w2) (ι_w1 ⊕ ι_w2) ℝ),
      Q.IsSymm ∧ R.IsSymm ∧
      ((Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1)ᵀ *
        Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1).PosSemidef ∧
      (-((twoSysPlant G₁ G₂).perfLMI2b (s₁_ext.directSum s₂_ext)
        (Matrix.fromBlocks P₁ 0 0 P₂) Q S R)).PosDef := by
  let G₀ := twoSysPlant G₁ G₂
  let P : Matrix (ι_x1 ⊕ ι_x2) (ι_x1 ⊕ ι_x2) ℝ := Matrix.fromBlocks P₁ 0 0 P₂
  let sP := s₁_ext.directSum s₂_ext
  let H₀ := swapFeedback ι_w1 ι_w2
  let M₀ := G₀.perfLMI2b sP P 0 0 0
  let U : Matrix ((ι_w2 ⊕ ι_w1) ⊕ (ι_w1 ⊕ ι_w2))
      (((ι_x1 ⊕ ι_x2) ⊕ (ι_w2 ⊕ ι_w1)) ⊕ (ι_d1 ⊕ ι_d2)) ℝ :=
    Matrix.fromBlocks (Matrix.fromCols (0 : Matrix (ι_w2 ⊕ ι_w1) (ι_x1 ⊕ ι_x2) ℝ) 1) 0
      (Matrix.fromCols G₀.C G₀.D) G₀.M
  have hM₀_symm : M₀.IsSymm :=
    G₀.isSymm_perfLMI2b sP 0 hdiss.isSymm Matrix.isSymm_zero Matrix.isSymm_zero
  have hdecomp : ∀ Q S R, M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U = G₀.perfLMI2b sP P Q S R := by
    intro Q S R
    simp only [M₀, U, UncertainOpenLTI.perfLMI2b_def, Matrix.fromBlocks_zero,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]; abel
  obtain ⟨Q, S, R, hQ, hR, hH, hLMI⟩ := by
    refine RobustControl.fullBlockSProcedure_necessity
      hM₀_symm U (Set.singleton_nonempty H₀) isCompact_singleton fun H hHmem ξ hξ hU ↦ ?_
    rw [Set.mem_singleton_iff] at hHmem; subst hHmem
    let xv := ξ ∘ Sum.inl; let d := ξ ∘ Sum.inr
    let x := xv ∘ Sum.inl; let v := xv ∘ Sum.inr
    have hξ_eq : Sum.elim (Sum.elim x v) d = ξ := by rw [sum_elim_comp, sum_elim_comp]
    have hUξ : U *ᵥ ξ = Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v) := by
      rw [← hξ_eq]; simp [U, G₀, fromBlocks_mulVec_elim]
    have hHrel : v = H₀ *ᵥ (G₀.C *ᵥ x + G₀.D *ᵥ v) := by simpa [hUξ] using hU
    let x₁ := x ∘ Sum.inl; let x₂ := x ∘ Sum.inr
    let v₁ := v ∘ Sum.inl; let v₂ := v ∘ Sum.inr
    let d₁ := d ∘ Sum.inl; let d₂ := d ∘ Sum.inr
    let w₁ := G₁.C *ᵥ x₁ + G₁.D *ᵥ v₁; let w₂ := G₂.C *ᵥ x₂ + G₂.D *ᵥ v₂
    have hx : x = Sum.elim x₁ x₂ := (sum_elim_comp x).symm
    have hv : v = Sum.elim v₁ v₂ := (sum_elim_comp v).symm
    have hd : d = Sum.elim d₁ d₂ := (sum_elim_comp d).symm
    have hG₀CD : G₀.C *ᵥ x + G₀.D *ᵥ v = Sum.elim w₁ w₂ := by
      rw [hx, hv]; simp [G₀, fromBlocks_mulVec_elim, sum_elim_add_elim, w₁, w₂]
    have hv_elim : Sum.elim v₁ v₂ = Sum.elim w₂ w₁ := by
      rw [sum_elim_comp, hHrel, hG₀CD, swapFeedback_mulVec_elim]
    have hv₁ : v₁ = w₂ := by ext i; exact congrFun hv_elim (Sum.inl i)
    have hv₂ : v₂ = w₁ := by ext j; exact congrFun hv_elim (Sum.inr j)
    obtain ⟨hexuniq, hsys⟩ := interconnectTwo_signals_unique hwp x₁ x₂
    have hxd_ne : x ≠ 0 ∨ d ≠ 0 := by
      by_contra h0; push Not at h0; rcases h0 with ⟨hx0, hd0⟩
      have hx₁ : x₁ = 0 := by ext i; exact congrFun hx0 (Sum.inl i)
      have hx₂ : x₂ = 0 := by ext i; exact congrFun hx0 (Sum.inr i)
      obtain ⟨p, _, hp⟩ := hexuniq
      have heq := (hp (v₁, v₂, w₁, w₂) ⟨rfl, rfl, hv₁, hv₂⟩).trans
        (hp (0, 0, 0, 0) ⟨by simp [hx₁], by simp [hx₂], rfl, rfl⟩).symm
      have hw₁0 : w₁ = 0 := congrArg (fun q ↦ q.2.2.1) heq
      have hw₂0 : w₂ = 0 := congrArg (fun q ↦ q.2.2.2) heq
      have hv0 : v = 0 := by rw [hv, hv₁, hv₂, hw₁0, hw₂0]; ext z; cases z <;> rfl
      apply hξ; rw [← hξ_eq, hx0, hv0, hd0]
      ext z; cases z with | inl y => cases y <;> rfl | inr y => rfl
    obtain ⟨hAB, hCD⟩ := hsys v₁ v₂ w₁ w₂ rfl rfl hv₁ hv₂ d₁ d₂
    have hG₀ABE : G₀.A *ᵥ x + G₀.B *ᵥ v + G₀.E *ᵥ d =
        (interconnectTwo G₁ G₂).A *ᵥ x + (interconnectTwo G₁ G₂).B *ᵥ d := by
      rw [hx, hv, hd, hAB]; simp [G₀, fromBlocks_mulVec_elim, sum_elim_add_elim]
    have hG₀KFL : G₀.K *ᵥ x + G₀.F *ᵥ v + G₀.L *ᵥ d =
        (interconnectTwo G₁ G₂).C *ᵥ x + (interconnectTwo G₁ G₂).D *ᵥ d := by
      rw [hx, hv, hd, hCD]; simp [G₀, fromBlocks_mulVec_elim, sum_elim_add_elim]
    rw [← hξ_eq, G₀.quadForm_perfLMI2b sP 0 0 0 hdiss.isSymm]
    simp only [Matrix.transpose_zero, Matrix.fromBlocks_zero, Matrix.zero_mulVec, dotProduct_zero,
      add_zero, hG₀ABE, hG₀KFL]
    linarith [(LTISystem.isStrictlyDissipative_iff.1 hdiss).2 x d hxd_ne]
  rw [hdecomp] at hLMI
  exact ⟨Q, S, R, hQ, hR, hH _ rfl, hLMI⟩

/-! ### 3. Subsystem Schur-Complement Reduction -/

/-- Schur-complement data `(cQ, cS, cR)` associated with a single two-port subsystem `G`,
external supply `s_ext`, and quadratic storage matrix `P`. -/
structure SubsystemSchurReduction {ι_x ι_v ι_w ι_d ι_z : Type*}
    [Fintype ι_x] [Fintype ι_v] [Fintype ι_w] [Fintype ι_d] [Fintype ι_z]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (s_ext : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ) where
  /-- Input-port Schur-complement block `cQ`. -/
  cQ : Matrix ι_v ι_v ℝ
  /-- Cross-port Schur-complement block `cS`. -/
  cS : Matrix ι_v ι_w ℝ
  /-- Output-port Schur-complement block `cR`. -/
  cR : Matrix ι_w ι_w ℝ
  /-- Symmetry of `cQ`. -/
  hcQ : cQ.IsSymm
  /-- Symmetry of `cR`. -/
  hcR : cR.IsSymm
  /-- Negative definiteness of the kernel-projected state block `Vᵀ M V`. -/
  negKM_posDef : Prop
  /-- Negative definiteness of the exogenous Schur complement `Z`. -/
  negZ_posDef : Prop
  /-- Extraction of `negKM_posDef` and `negZ_posDef` from negativity on `ker C × {0} × ℝ^d`. -/
  negKM_and_negZ_of_neg_quadForm :
    (∀ (x : ι_x → ℝ) (v : ι_v → ℝ) (d : ι_d → ℝ), (x ≠ 0 ∨ v ≠ 0 ∨ d ≠ 0) →
      G.C *ᵥ x = 0 → v = 0 →
      2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ v + G.E *ᵥ d))) -
        s_ext.eval d (G.F *ᵥ x + G.K *ᵥ v + G.L *ᵥ d) < 0) →
    negKM_posDef ∧ negZ_posDef
  /-- Exact double Schur-complement decomposition of the subsystem dissipation quadratic form. -/
  quadForm_decomp :
    negKM_posDef → negZ_posDef →
    ∃ (k : ℕ) (rem_x : (ι_x → ℝ) → (ι_v → ℝ) → (ι_d → ℝ) → (Fin k → ℝ))
      (rem_d : (ι_x → ℝ) → (ι_v → ℝ) → (ι_d → ℝ) → (ι_d → ℝ))
      (K_M : Matrix (Fin k) (Fin k) ℝ) (Z : Matrix ι_d ι_d ℝ),
      (-K_M).PosDef ∧ (-Z).PosDef ∧
      (∀ x v d,
        2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ v + G.E *ᵥ d))) -
          s_ext.eval d (G.F *ᵥ x + G.K *ᵥ v + G.L *ᵥ d) =
        rem_x x v d ⬝ᵥ (K_M *ᵥ rem_x x v d) + rem_d x v d ⬝ᵥ (Z *ᵥ rem_d x v d) +
        (Sum.elim v (G.C *ᵥ x)) ⬝ᵥ
          (Matrix.fromBlocks cQ cS cSᵀ cR *ᵥ Sum.elim v (G.C *ᵥ x))) ∧
      (∀ x v d, rem_x x v d = 0 → rem_d x v d = 0 → v = 0 → G.C *ᵥ x = 0 →
        x = 0 ∧ v = 0 ∧ d = 0) ∧
      (∀ (v : ι_v → ℝ) (y : ι_w → ℝ), ∃ (x : ι_x → ℝ) (d : ι_d → ℝ),
        G.C *ᵥ x = y ∧ rem_x x v d = 0 ∧ rem_d x v d = 0)
  /-- Positive semidefiniteness of `cQ` when `G.K = 0`. -/
  zeroK_cQ_posSemidef : G.K = 0 → negKM_posDef → negZ_posDef → cQ.PosSemidef

/-- Construct the Schur-complement reduction for a two-port subsystem `G` whose output matrix
`G.C` has full row rank (`Function.Surjective G.C.mulVec`). -/
noncomputable def exists_subsystemSchurReduction {ι_x ι_v ι_w ι_d ι_z : Type*}
    [Fintype ι_x] [Fintype ι_v] [Fintype ι_w] [Fintype ι_d] [Fintype ι_z]
    [DecidableEq ι_w] [DecidableEq ι_d]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (hC : Function.Surjective G.C.mulVec)
    (s_ext : QuadraticSupply ι_d ι_z) (P : Matrix ι_x ι_x ℝ) (hP : P.IsSymm) :
    SubsystemSchurReduction G s_ext P := by
  let bData := exists_surjective_rightInv_kerBasis G.C hC
  let k : ℕ := Classical.choose bData
  let V : Matrix ι_x (Fin k) ℝ := Classical.choose (Classical.choose_spec bData)
  let W : Matrix ι_x ι_w ℝ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec bData))
  obtain ⟨hCV, hVtV, hVtW, hCW, hVW⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec bData))
  let M : Matrix ι_x ι_x ℝ := G.Aᵀ * P + P * G.A - G.Fᵀ * s_ext.R * G.F
  let N_A : Matrix ι_x ι_v ℝ := P * G.B - G.Fᵀ * s_ext.R * G.K
  let N_B : Matrix ι_x ι_d ℝ := P * G.E - G.Fᵀ * s_ext.Sᵀ - G.Fᵀ * s_ext.R * G.L
  let N_C : Matrix ι_v ι_d ℝ := -(G.Kᵀ * s_ext.Sᵀ) - G.Kᵀ * s_ext.R * G.L
  let N_D : Matrix ι_d ι_d ℝ := -s_ext.Q - s_ext.S * G.L - G.Lᵀ * s_ext.Sᵀ - G.Lᵀ * s_ext.R * G.L
  let N_K : Matrix ι_v ι_v ℝ := -(G.Kᵀ * s_ext.R * G.K)
  have hMsymm : M.IsSymm := by
    refine (?_ : (G.Aᵀ * P + P * G.A).IsSymm).sub (isSymm_conj G.F s_ext.hR)
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, add_comm]
  have hNDsymm : N_D.IsSymm := by
    have hsub : N_D = (-s_ext.Q) - (s_ext.S * G.L + G.Lᵀ * s_ext.Sᵀ) - G.Lᵀ * s_ext.R * G.L := by
      dsimp [N_D]; abel
    rw [hsub]
    exact (s_ext.hQ.neg.sub (isSymm_mul_add_transpose s_ext.S G.L)).sub (isSymm_conj G.L s_ext.hR)
  have hNKsymm : N_K.IsSymm := (isSymm_conj G.K s_ext.hR).neg
  let K_M : Matrix (Fin k) (Fin k) ℝ := Vᵀ * M * V
  let Z : Matrix ι_d ι_d ℝ := N_D - N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_B
  let Z_tilde : Matrix ι_v ι_d ℝ := N_C - N_Aᵀ * V * K_M⁻¹ * Vᵀ * N_B
  let Z_ttilde : Matrix ι_d ι_x ℝ := N_Bᵀ - N_Bᵀ * V * K_M⁻¹ * Vᵀ * M
  let r_hat : Matrix ι_x ι_x ℝ := M - M * V * K_M⁻¹ * Vᵀ * M - Z_ttildeᵀ * Z⁻¹ * Z_ttilde
  let s_hat : Matrix ι_v ι_x ℝ := N_Aᵀ - N_Aᵀ * V * K_M⁻¹ * Vᵀ * M - Z_tilde * Z⁻¹ * Z_ttilde
  let q_hat : Matrix ι_v ι_v ℝ := N_K - N_Aᵀ * V * K_M⁻¹ * Vᵀ * N_A - Z_tilde * Z⁻¹ * Z_tildeᵀ
  let cQ : Matrix ι_v ι_v ℝ := q_hat
  let cS : Matrix ι_v ι_w ℝ := s_hat * W
  let cR : Matrix ι_w ι_w ℝ := Wᵀ * r_hat * W
  have hKMsymm : K_M.IsSymm := isSymm_conj V hMsymm
  have hKM_inv_symm : K_M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hKMsymm.eq]
  have hZsymm : Z.IsSymm := by
    have heq : N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_B = (Vᵀ * N_B)ᵀ * K_M⁻¹ * (Vᵀ * N_B) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [show Z = N_D - N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_B from rfl, heq]
    exact hNDsymm.sub (isSymm_conj (Vᵀ * N_B) hKM_inv_symm)
  have hZ_inv_symm : Z⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hZsymm.eq]
  have hcQ_symm : cQ.IsSymm := by
    have heq1 : N_Aᵀ * V * K_M⁻¹ * Vᵀ * N_A = (Vᵀ * N_A)ᵀ * K_M⁻¹ * (Vᵀ * N_A) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have heq2 : Z_tilde * Z⁻¹ * Z_tildeᵀ = (Z_tildeᵀ)ᵀ * Z⁻¹ * Z_tildeᵀ := by simp
    dsimp [cQ, q_hat]; rw [heq1, heq2]
    exact (hNKsymm.sub (isSymm_conj (Vᵀ * N_A) hKM_inv_symm)).sub
      (isSymm_conj Z_tildeᵀ hZ_inv_symm)
  have hcR_symm : cR.IsSymm := by
    have heq1 : M * V * K_M⁻¹ * Vᵀ * M = (Vᵀ * M)ᵀ * K_M⁻¹ * (Vᵀ * M) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, hMsymm.eq]
    refine isSymm_conj W ?_
    dsimp [r_hat]; rw [heq1]
    exact (hMsymm.sub (isSymm_conj (Vᵀ * M) hKM_inv_symm)).sub (isSymm_conj Z_ttilde hZ_inv_symm)
  have hquad_raw : ∀ (x : ι_x → ℝ) (v : ι_v → ℝ) (d : ι_d → ℝ),
      2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ v + G.E *ᵥ d))) -
        s_ext.eval d (G.F *ᵥ x + G.K *ᵥ v + G.L *ᵥ d) =
      x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (N_A *ᵥ v)) + 2 * (x ⬝ᵥ (N_B *ᵥ d)) +
        v ⬝ᵥ (N_K *ᵥ v) + 2 * (v ⬝ᵥ (N_C *ᵥ d)) + d ⬝ᵥ (N_D *ᵥ d) := by
    intro x v d
    rw [QuadraticSupply.eval_eq_quadratic]
    have hPAx : (P *ᵥ x) ⬝ᵥ (G.A *ᵥ x) = x ⬝ᵥ (P *ᵥ (G.A *ᵥ x)) := by
      rw [dotProduct_comm, dotProduct_symm_mulVec hP]
    have hRcomm (a b : ι_z → ℝ) : (s_ext.R *ᵥ a) ⬝ᵥ b = b ⬝ᵥ (s_ext.R *ᵥ a) := dotProduct_comm _ _
    have hScomm (a : ι_d → ℝ) (b : ι_z → ℝ) : (s_ext.Sᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (s_ext.S *ᵥ b) := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec]
    dsimp [M, N_A, N_B, N_C, N_D, N_K]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.mulVec_add,
      add_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_neg, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec, hPAx, hRcomm, hScomm,
      dotProduct_symm_mulVec s_ext.hR (G.F *ᵥ x) (G.K *ᵥ v),
      dotProduct_symm_mulVec s_ext.hR (G.F *ᵥ x) (G.L *ᵥ d),
      dotProduct_symm_mulVec s_ext.hR (G.K *ᵥ v) (G.L *ᵥ d)]
    ring
  refine ⟨cQ, cS, cR, hcQ_symm, hcR_symm, (-K_M).PosDef, (-Z).PosDef, ?_, ?_, ?_⟩
  · intro hneg
    have hker_form : ∀ (α : Fin k → ℝ) (d : ι_d → ℝ),
        2 * ((V *ᵥ α) ⬝ᵥ (P *ᵥ (G.A *ᵥ (V *ᵥ α) + G.B *ᵥ 0 + G.E *ᵥ d))) -
          s_ext.eval d (G.F *ᵥ (V *ᵥ α) + G.K *ᵥ 0 + G.L *ᵥ d) =
        α ⬝ᵥ (K_M *ᵥ α) + 2 * (α ⬝ᵥ ((Vᵀ * N_B) *ᵥ d)) + d ⬝ᵥ (N_D *ᵥ d) := by
      intro α d
      rw [hquad_raw]
      simp only [Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, mul_zero, add_zero]
      have h1 : (V *ᵥ α) ⬝ᵥ (M *ᵥ (V *ᵥ α)) = α ⬝ᵥ (K_M *ᵥ α) := by
        dsimp [K_M]; rw [quadForm_conj]
      have h2 : (V *ᵥ α) ⬝ᵥ (N_B *ᵥ d) = α ⬝ᵥ ((Vᵀ * N_B) *ᵥ d) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_transpose_mulVec]
      rw [h1, h2]
    have hKM : (-K_M).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.2 hKMsymm.neg) fun α hα ↦ ?_
      have hVα : V *ᵥ α ≠ 0 := fun h0 ↦ hα (by
        calc α = (Vᵀ * V) *ᵥ α := by rw [hVtV, Matrix.one_mulVec]
          _ = Vᵀ *ᵥ (V *ᵥ α) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero])
      have hlt := hneg (V *ᵥ α) 0 0 (Or.inl hVα)
        (by rw [Matrix.mulVec_mulVec, hCV, Matrix.zero_mulVec]) rfl
      rw [hker_form] at hlt
      simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, Matrix.neg_mulVec,
        dotProduct_neg, star_trivial] at hlt ⊢; linarith
    refine ⟨hKM, Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.2 hZsymm.neg) fun d hd ↦ ?_⟩
    let α : Fin k → ℝ := -(K_M⁻¹ *ᵥ ((Vᵀ * N_B) *ᵥ d))
    have hlt := hneg (V *ᵥ α) 0 d (Or.inr (Or.inr hd))
      (by rw [Matrix.mulVec_mulVec, hCV, Matrix.zero_mulVec]) rfl
    rw [hker_form] at hlt
    have hsq := quadForm_complete_square hKM (Vᵀ * N_B) α d
    rw [neg_add_cancel (K_M⁻¹ *ᵥ ((Vᵀ * N_B) *ᵥ d)), Matrix.mulVec_zero, dotProduct_zero,
      zero_sub] at hsq
    have hZeq : d ⬝ᵥ (Z *ᵥ d) = d ⬝ᵥ (N_D *ᵥ d) -
        d ⬝ᵥ (((Vᵀ * N_B)ᵀ * K_M⁻¹ * (Vᵀ * N_B)) *ᵥ d) := by
      have hmat : Z = N_D - (Vᵀ * N_B)ᵀ * K_M⁻¹ * (Vᵀ * N_B) := by
        dsimp [Z]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmat, Matrix.sub_mulVec, dotProduct_sub]
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]; linarith
  · intro hKM hZ
    let rem_x : (ι_x → ℝ) → (ι_v → ℝ) → (ι_d → ℝ) → (Fin k → ℝ) := fun x v d ↦
      Vᵀ *ᵥ x + K_M⁻¹ *ᵥ (Vᵀ *ᵥ (M *ᵥ (W *ᵥ (G.C *ᵥ x)) + N_A *ᵥ v + N_B *ᵥ d))
    let rem_d : (ι_x → ℝ) → (ι_v → ℝ) → (ι_d → ℝ) → (ι_d → ℝ) := fun x v d ↦
      d + Z⁻¹ *ᵥ (Z_ttilde *ᵥ (W *ᵥ (G.C *ᵥ x)) + Z_tildeᵀ *ᵥ v)
    refine ⟨k, rem_x, rem_d, K_M, Z, hKM, hZ, ?_, ?_, ?_⟩
    · intro x v d
      let α : Fin k → ℝ := Vᵀ *ᵥ x
      let y : ι_w → ℝ := G.C *ᵥ x
      let xy : ι_x → ℝ := W *ᵥ y
      let u : Fin k → ℝ := Vᵀ *ᵥ (M *ᵥ xy + N_A *ᵥ v + N_B *ᵥ d)
      have hstep1 : x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (N_A *ᵥ v)) + 2 * (x ⬝ᵥ (N_B *ᵥ d)) =
          α ⬝ᵥ (K_M *ᵥ α) + 2 * (α ⬝ᵥ u) +
            xy ⬝ᵥ (M *ᵥ xy) + 2 * (xy ⬝ᵥ (N_A *ᵥ v)) + 2 * (xy ⬝ᵥ (N_B *ᵥ d)) := by
        have hVα (z : ι_x → ℝ) : (V *ᵥ α) ⬝ᵥ z = α ⬝ᵥ (Vᵀ *ᵥ z) := by
          rw [dotProduct_comm, dotProduct_transpose_mulVec]
        have hxyMVα : xy ⬝ᵥ (M *ᵥ (V *ᵥ α)) = α ⬝ᵥ (Vᵀ *ᵥ (M *ᵥ xy)) := by
          rw [dotProduct_symm_mulVec hMsymm, hVα]
        calc x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (N_A *ᵥ v)) + 2 * (x ⬝ᵥ (N_B *ᵥ d))
            = (V *ᵥ α + xy) ⬝ᵥ (M *ᵥ (V *ᵥ α + xy)) +
                2 * ((V *ᵥ α + xy) ⬝ᵥ (N_A *ᵥ v)) + 2 * ((V *ᵥ α + xy) ⬝ᵥ (N_B *ᵥ d)) := by
              rw [hVW x]
          _ = α ⬝ᵥ (K_M *ᵥ α) + 2 * (α ⬝ᵥ u) +
                xy ⬝ᵥ (M *ᵥ xy) + 2 * (xy ⬝ᵥ (N_A *ᵥ v)) + 2 * (xy ⬝ᵥ (N_B *ᵥ d)) := by
              dsimp [K_M, u]; rw [quadForm_conj]
              simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hVα, hxyMVα]; ring
      have hsq1 := quadForm_complete_square hKM (1 : Matrix (Fin k) (Fin k) ℝ) α u
      simp only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hsq1
      have hu_expand : u ⬝ᵥ (K_M⁻¹ *ᵥ u) =
          xy ⬝ᵥ ((M * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy) +
          2 * (v ⬝ᵥ ((N_Aᵀ * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy)) +
          2 * (d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy)) +
          v ⬝ᵥ ((N_Aᵀ * V * K_M⁻¹ * Vᵀ * N_A) *ᵥ v) +
          2 * (d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_A) *ᵥ v)) +
          d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_B) *ᵥ d) := by
        have hM_cross : (Vᵀ *ᵥ (M *ᵥ xy)) ⬝ᵥ (K_M⁻¹ *ᵥ (Vᵀ *ᵥ (M *ᵥ xy))) =
            xy ⬝ᵥ ((M * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy) := by
          simpa [hMsymm.eq] using cross_quad_form V K_M⁻¹ M M xy xy
        have h12 := cross_quad_form V K_M⁻¹ M N_A xy v
        have h21 : (Vᵀ *ᵥ (M *ᵥ xy)) ⬝ᵥ (K_M⁻¹ *ᵥ (Vᵀ *ᵥ (N_A *ᵥ v))) =
            v ⬝ᵥ ((N_Aᵀ * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy) := by
          rw [dotProduct_symm_mulVec hKM_inv_symm, h12]
        have h13 := cross_quad_form V K_M⁻¹ M N_B xy d
        have h31 : (Vᵀ *ᵥ (M *ᵥ xy)) ⬝ᵥ (K_M⁻¹ *ᵥ (Vᵀ *ᵥ (N_B *ᵥ d))) =
            d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy) := by
          rw [dotProduct_symm_mulVec hKM_inv_symm, h13]
        have h22 := cross_quad_form V K_M⁻¹ N_A N_A v v
        have h23 := cross_quad_form V K_M⁻¹ N_A N_B v d
        have h32 : (Vᵀ *ᵥ (N_A *ᵥ v)) ⬝ᵥ (K_M⁻¹ *ᵥ (Vᵀ *ᵥ (N_B *ᵥ d))) =
            d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_A) *ᵥ v) := by
          rw [dotProduct_symm_mulVec hKM_inv_symm, h23]
        have h33 := cross_quad_form V K_M⁻¹ N_B N_B d d
        dsimp [u]
        simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hM_cross, h12, h21, h13,
          h31, h22, h23, h32, h33]; ring
      let w : ι_d → ℝ := Z_ttilde *ᵥ xy + Z_tildeᵀ *ᵥ v
      have hgroup_d :
          d ⬝ᵥ (N_D *ᵥ d) + 2 * (xy ⬝ᵥ (N_B *ᵥ d)) + 2 * (v ⬝ᵥ (N_C *ᵥ d)) -
            (2 * (d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy)) +
             2 * (d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_A) *ᵥ v)) +
             d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_B) *ᵥ d)) =
          d ⬝ᵥ (Z *ᵥ d) + 2 * (d ⬝ᵥ w) := by
        have hZtilde_t : Z_tildeᵀ = N_Cᵀ - N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_A := by
          dsimp [Z_tilde]
          simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc, hKM_inv_symm.eq]
        dsimp [Z, Z_ttilde, w]; rw [hZtilde_t]
        simp only [Matrix.sub_mulVec, dotProduct_sub, dotProduct_add,
          (dotProduct_transpose_mulVec N_B xy d).symm,
          (dotProduct_transpose_mulVec N_C v d).symm]; ring
      have hsq2 := quadForm_complete_square hZ (1 : Matrix ι_d ι_d ℝ) d w
      simp only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hsq2
      have hw_expand : w ⬝ᵥ (Z⁻¹ *ᵥ w) =
          xy ⬝ᵥ ((Z_ttildeᵀ * Z⁻¹ * Z_ttilde) *ᵥ xy) +
          2 * (v ⬝ᵥ ((Z_tilde * Z⁻¹ * Z_ttilde) *ᵥ xy)) +
          v ⬝ᵥ ((Z_tilde * Z⁻¹ * Z_tildeᵀ) *ᵥ v) := by
        have hc1 := (quadForm_conj Z_ttilde Z⁻¹ xy).symm
        have hc2 : (Z_tildeᵀ *ᵥ v) ⬝ᵥ (Z⁻¹ *ᵥ (Z_ttilde *ᵥ xy)) =
            v ⬝ᵥ ((Z_tilde * Z⁻¹ * Z_ttilde) *ᵥ xy) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          rw [dotProduct_comm, dotProduct_transpose_mulVec]
        have hc3 : (Z_ttilde *ᵥ xy) ⬝ᵥ (Z⁻¹ *ᵥ (Z_tildeᵀ *ᵥ v)) =
            v ⬝ᵥ ((Z_tilde * Z⁻¹ * Z_ttilde) *ᵥ xy) := by
          rw [dotProduct_symm_mulVec hZ_inv_symm, hc2]
        have hc4 : (Z_tildeᵀ *ᵥ v) ⬝ᵥ (Z⁻¹ *ᵥ (Z_tildeᵀ *ᵥ v)) =
            v ⬝ᵥ ((Z_tilde * Z⁻¹ * Z_tildeᵀ) *ᵥ v) := by
          simpa using (quadForm_conj Z_tildeᵀ Z⁻¹ v).symm
        dsimp [w]
        simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hc1, hc2, hc3, hc4]; ring
      have hfinal_quad :
          (Sum.elim v y) ⬝ᵥ (Matrix.fromBlocks cQ cS cSᵀ cR *ᵥ Sum.elim v y) =
            v ⬝ᵥ (q_hat *ᵥ v) + 2 * (v ⬝ᵥ (s_hat *ᵥ xy)) + xy ⬝ᵥ (r_hat *ᵥ xy) := by
        rw [fromBlocks_mulVec_elim, sum_elim_dotProduct, dotProduct_add, dotProduct_add]
        have hcSy : cS *ᵥ y = s_hat *ᵥ xy := by dsimp only [cS, xy]; rw [← Matrix.mulVec_mulVec]
        have hcRy : y ⬝ᵥ (cR *ᵥ y) = xy ⬝ᵥ (r_hat *ᵥ xy) := by
          dsimp only [cR, xy]; rw [quadForm_conj]
        rw [dotProduct_transpose_mulVec cS v y, hcSy, hcRy]; dsimp [cQ]; ring
      have hrem_x_eq : rem_x x v d = α + K_M⁻¹ *ᵥ u := rfl
      have hrem_d_eq : rem_d x v d = d + Z⁻¹ *ᵥ w := rfl
      rw [hquad_raw, hstep1, hsq1, hu_expand, hfinal_quad, hrem_x_eq, hrem_d_eq]
      have hcombine :
          xy ⬝ᵥ (M *ᵥ xy) + 2 * (xy ⬝ᵥ (N_A *ᵥ v)) + 2 * (xy ⬝ᵥ (N_B *ᵥ d)) +
            v ⬝ᵥ (N_K *ᵥ v) + 2 * (v ⬝ᵥ (N_C *ᵥ d)) + d ⬝ᵥ (N_D *ᵥ d) -
            (xy ⬝ᵥ ((M * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy) +
             2 * (v ⬝ᵥ ((N_Aᵀ * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy)) +
             2 * (d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy)) +
             v ⬝ᵥ ((N_Aᵀ * V * K_M⁻¹ * Vᵀ * N_A) *ᵥ v) +
             2 * (d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_A) *ᵥ v)) +
             d ⬝ᵥ ((N_Bᵀ * V * K_M⁻¹ * Vᵀ * N_B) *ᵥ d)) =
          (d ⬝ᵥ (Z *ᵥ d) + 2 * (d ⬝ᵥ w)) +
            (xy ⬝ᵥ ((M - M * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy) +
             2 * (v ⬝ᵥ ((N_Aᵀ - N_Aᵀ * V * K_M⁻¹ * Vᵀ * M) *ᵥ xy)) +
             v ⬝ᵥ ((N_K - N_Aᵀ * V * K_M⁻¹ * Vᵀ * N_A) *ᵥ v)) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub, (dotProduct_transpose_mulVec N_A xy v).symm]
        linarith [hgroup_d]
      dsimp only [r_hat, s_hat, q_hat]
      simp only [Matrix.sub_mulVec, dotProduct_sub] at hcombine ⊢
      linarith [hcombine, hsq2, hw_expand]
    · intro x v d hrx hrd hv hy
      have hd0 : d = 0 := by dsimp only [rem_d] at hrd; rw [hv, hy] at hrd; simpa using hrd
      have hVtx0 : Vᵀ *ᵥ x = 0 := by
        dsimp only [rem_x] at hrx; rw [hv, hy, hd0] at hrx; simpa using hrx
      refine ⟨?_, hv, hd0⟩
      rw [← hVW x, hVtx0, hy, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    · intro v y
      let d : ι_d → ℝ := -(Z⁻¹ *ᵥ (Z_ttilde *ᵥ (W *ᵥ y) + Z_tildeᵀ *ᵥ v))
      let α : Fin k → ℝ := -(K_M⁻¹ *ᵥ (Vᵀ *ᵥ (M *ᵥ (W *ᵥ y) + N_A *ᵥ v + N_B *ᵥ d)))
      let x : ι_x → ℝ := V *ᵥ α + W *ᵥ y
      have hCx : G.C *ᵥ x = y := by
        dsimp [x]; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hCV, Matrix.zero_mulVec, zero_add,
          Matrix.mulVec_mulVec, hCW, Matrix.one_mulVec]
      have hVtx : Vᵀ *ᵥ x = α := by
        dsimp [x]; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, hVtW, Matrix.zero_mulVec, add_zero]
      exact ⟨x, d, hCx, by dsimp [rem_x]; rw [hCx, hVtx]; exact neg_add_cancel _,
        by dsimp [rem_d]; rw [hCx]; exact neg_add_cancel _⟩
  · intro hK hKM hZ
    have hq_eq : cQ =
        (-((Vᵀ * N_A)ᵀ * K_M⁻¹ * (Vᵀ * N_A))) + (-((Z_tildeᵀ)ᵀ * Z⁻¹ * Z_tildeᵀ)) := by
      dsimp [cQ, q_hat]; rw [show N_K = 0 by simp [N_K, hK]]
      simp only [zero_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      abel
    rw [hq_eq]
    exact (neg_conj_posSemidef (neg_inv_posDef hKM) (Vᵀ * N_A)).add
      (neg_conj_posSemidef (neg_inv_posDef hZ) Z_tildeᵀ)

/-- Equivalence between the open uncertain performance LMI `perfLMI2b` for `twoSysPlant G₁ G₂` and
the block-reduced matrix inequality in `(Q, S, R)`. -/
theorem qsr_inequality_iff_perfLMI2b
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_x1] [DecidableEq ι_x2] [DecidableEq ι_w1] [DecidableEq ι_w2]
    [DecidableEq ι_d1] [DecidableEq ι_d2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    (sr₁ : SubsystemSchurReduction G₁ s₁_ext P₁) (sr₂ : SubsystemSchurReduction G₂ s₂_ext P₂)
    {Q : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ} (S : Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ)
    {R : Matrix (ι_w1 ⊕ ι_w2) (ι_w1 ⊕ ι_w2) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (-((twoSysPlant G₁ G₂).perfLMI2b (s₁_ext.directSum s₂_ext)
      (Matrix.fromBlocks P₁ 0 0 P₂) Q S R)).PosDef ↔
      sr₁.negKM_posDef ∧ sr₂.negKM_posDef ∧ sr₁.negZ_posDef ∧ sr₂.negZ_posDef ∧
      (-((Matrix.fromBlocks (1 : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) 0
          (Matrix.fromBlocks G₁.D 0 0 G₂.D) 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
        Matrix.fromBlocks (1 : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) 0
          (Matrix.fromBlocks G₁.D 0 0 G₂.D) 1 +
        Matrix.fromBlocks (Matrix.fromBlocks sr₁.cQ 0 0 sr₂.cQ)
          (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS) (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS)ᵀ
          (Matrix.fromBlocks sr₁.cR 0 0 sr₂.cR))).PosDef := by
  let G₀ := twoSysPlant G₁ G₂
  let P : Matrix (ι_x1 ⊕ ι_x2) (ι_x1 ⊕ ι_x2) ℝ := Matrix.fromBlocks P₁ 0 0 P₂
  let sP := s₁_ext.directSum s₂_ext
  let D : Matrix (ι_w1 ⊕ ι_w2) (ι_w2 ⊕ ι_w1) ℝ := Matrix.fromBlocks G₁.D 0 0 G₂.D
  let T : Matrix ((ι_w2 ⊕ ι_w1) ⊕ (ι_w1 ⊕ ι_w2)) ((ι_w2 ⊕ ι_w1) ⊕ (ι_w1 ⊕ ι_w2)) ℝ :=
    Matrix.fromBlocks 1 0 D 1
  let cQ := Matrix.fromBlocks sr₁.cQ 0 0 sr₂.cQ
  let cS := Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS
  let cR := Matrix.fromBlocks sr₁.cR 0 0 sr₂.cR
  let Ψ := Tᵀ * Matrix.fromBlocks Q S Sᵀ R * T + Matrix.fromBlocks cQ cS cSᵀ cR
  have hPsymm : P.IsSymm := by
    simp [P, Matrix.IsSymm, Matrix.fromBlocks_transpose, hP₁.eq, hP₂.eq]
  have hcQsymm : cQ.IsSymm := by
    simp [cQ, Matrix.IsSymm, Matrix.fromBlocks_transpose, sr₁.hcQ.eq, sr₂.hcQ.eq]
  have hcRsymm : cR.IsSymm := by
    simp [cR, Matrix.IsSymm, Matrix.fromBlocks_transpose, sr₁.hcR.eq, sr₂.hcR.eq]
  have hΨsymm : Ψ.IsSymm :=
    (isSymm_conj _ (by simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hQ.eq, hR.eq])).add
      (by simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hcQsymm.eq, hcRsymm.eq])
  have hsplit_perf : ∀ (x : ι_x1 ⊕ ι_x2 → ℝ) (v : ι_w2 ⊕ ι_w1 → ℝ) (d : ι_d1 ⊕ ι_d2 → ℝ),
      2 * (x ⬝ᵥ (P *ᵥ (G₀.A *ᵥ x + G₀.B *ᵥ v + G₀.E *ᵥ d))) +
        (Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d)) ⬝ᵥ
          (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d)) -
        sP.eval d (G₀.K *ᵥ x + G₀.F *ᵥ v + G₀.L *ᵥ d) =
      (2 * ((x ∘ Sum.inl) ⬝ᵥ (P₁ *ᵥ (G₁.A *ᵥ (x ∘ Sum.inl) + G₁.B *ᵥ (v ∘ Sum.inl) +
        G₁.E *ᵥ (d ∘ Sum.inl)))) - s₁_ext.eval (d ∘ Sum.inl) (G₁.F *ᵥ (x ∘ Sum.inl) +
        G₁.K *ᵥ (v ∘ Sum.inl) + G₁.L *ᵥ (d ∘ Sum.inl))) +
      (2 * ((x ∘ Sum.inr) ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ (x ∘ Sum.inr) + G₂.B *ᵥ (v ∘ Sum.inr) +
        G₂.E *ᵥ (d ∘ Sum.inr)))) - s₂_ext.eval (d ∘ Sum.inr) (G₂.F *ᵥ (x ∘ Sum.inr) +
        G₂.K *ᵥ (v ∘ Sum.inr) + G₂.L *ᵥ (d ∘ Sum.inr))) +
      (Sum.elim v (Sum.elim (G₁.C *ᵥ (x ∘ Sum.inl)) (G₂.C *ᵥ (x ∘ Sum.inr)))) ⬝ᵥ
        ((Tᵀ * Matrix.fromBlocks Q S Sᵀ R * T) *ᵥ
          Sum.elim v (Sum.elim (G₁.C *ᵥ (x ∘ Sum.inl)) (G₂.C *ᵥ (x ∘ Sum.inr)))) := by
    intro x v d
    let x₁ := x ∘ Sum.inl; let x₂ := x ∘ Sum.inr
    let v₁ := v ∘ Sum.inl; let v₂ := v ∘ Sum.inr
    let d₁ := d ∘ Sum.inl; let d₂ := d ∘ Sum.inr
    have hx : x = Sum.elim x₁ x₂ := (sum_elim_comp x).symm
    have hv : v = Sum.elim v₁ v₂ := (sum_elim_comp v).symm
    have hd : d = Sum.elim d₁ d₂ := (sum_elim_comp d).symm
    have h1 : x ⬝ᵥ (P *ᵥ (G₀.A *ᵥ x + G₀.B *ᵥ v + G₀.E *ᵥ d)) =
        x₁ ⬝ᵥ (P₁ *ᵥ (G₁.A *ᵥ x₁ + G₁.B *ᵥ v₁ + G₁.E *ᵥ d₁)) +
        x₂ ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ x₂ + G₂.B *ᵥ v₂ + G₂.E *ᵥ d₂)) := by
      rw [hx, hv, hd]; simp [G₀, P, fromBlocks_mulVec_elim, sum_elim_add_elim, add_assoc]
    have h2 : sP.eval d (G₀.K *ᵥ x + G₀.F *ᵥ v + G₀.L *ᵥ d) =
        s₁_ext.eval d₁ (G₁.F *ᵥ x₁ + G₁.K *ᵥ v₁ + G₁.L *ᵥ d₁) +
        s₂_ext.eval d₂ (G₂.F *ᵥ x₂ + G₂.K *ᵥ v₂ + G₂.L *ᵥ d₂) := by
      rw [hx, hv, hd]
      simp [G₀, sP, fromBlocks_mulVec_elim, sum_elim_add_elim, QuadraticSupply.directSum_eval,
        add_assoc]
    have h4 : Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d) =
        T *ᵥ Sum.elim v (Sum.elim (G₁.C *ᵥ x₁) (G₂.C *ᵥ x₂)) := by
      have h3 : G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d =
          Sum.elim (G₁.C *ᵥ x₁) (G₂.C *ᵥ x₂) + D *ᵥ v := by
        rw [hx, hv]; simp [G₀, D, fromBlocks_mulVec_elim, add_comm]
      rw [h3]; dsimp [T]; rw [fromBlocks_mulVec_elim]; simp [add_comm]
    rw [h1, h2, h4, ← quadForm_conj]; dsimp only [x₁, x₂, v₁, v₂, d₁, d₂]; ring
  have hc_block_quad : ∀ (v : ι_w2 ⊕ ι_w1 → ℝ) (y : ι_w1 ⊕ ι_w2 → ℝ),
      (Sum.elim v y) ⬝ᵥ (Matrix.fromBlocks cQ cS cSᵀ cR *ᵥ Sum.elim v y) =
        (Sum.elim (v ∘ Sum.inl) (y ∘ Sum.inl)) ⬝ᵥ
          (Matrix.fromBlocks sr₁.cQ sr₁.cS sr₁.cSᵀ sr₁.cR *ᵥ
            Sum.elim (v ∘ Sum.inl) (y ∘ Sum.inl)) +
        (Sum.elim (v ∘ Sum.inr) (y ∘ Sum.inr)) ⬝ᵥ
          (Matrix.fromBlocks sr₂.cQ sr₂.cS sr₂.cSᵀ sr₂.cR *ᵥ
            Sum.elim (v ∘ Sum.inr) (y ∘ Sum.inr)) := by
    intro v y; let v₁ := v ∘ Sum.inl; let v₂ := v ∘ Sum.inr
    let y₁ := y ∘ Sum.inl; let y₂ := y ∘ Sum.inr
    rw [show v = Sum.elim v₁ v₂ from (sum_elim_comp v).symm,
      show y = Sum.elim y₁ y₂ from (sum_elim_comp y).symm]
    simp [cQ, cS, cR, Matrix.fromBlocks_transpose, fromBlocks_mulVec_elim, dotProduct_add]; ring
  have hzero_vec :
      (Sum.elim (0 : ι_w2 ⊕ ι_w1 → ℝ) (Sum.elim (0 : ι_w1 → ℝ) (0 : ι_w2 → ℝ))) = 0 := by
    ext z; cases z with | inl y => cases y <;> rfl | inr y => cases y <;> rfl
  constructor
  · intro hLMI
    have hneg := (G₀.neg_perfLMI2b_posDef_iff sP S hPsymm hQ hR).1 hLMI
    have hKMZ₁ : sr₁.negKM_posDef ∧ sr₁.negZ_posDef := by
      refine sr₁.negKM_and_negZ_of_neg_quadForm fun x₁ v₁ d₁ hxvd₁ hCx₁ hv₁ ↦ ?_
      subst hv₁
      have hlt' := sub_neg.2 (hneg (Sum.elim x₁ 0) 0 (Sum.elim d₁ 0) (by
        simpa [sum_elim_ne_zero_iff] using hxvd₁))
      rw [hsplit_perf] at hlt'
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.zero_comp, Matrix.mulVec_zero, mul_zero,
        QuadraticSupply.eval_zero, sub_zero, add_zero, hCx₁, hzero_vec, dotProduct_zero] at hlt'
      simpa only [Matrix.mulVec_zero, add_zero] using hlt'
    have hKMZ₂ : sr₂.negKM_posDef ∧ sr₂.negZ_posDef := by
      refine sr₂.negKM_and_negZ_of_neg_quadForm fun x₂ v₂ d₂ hxvd₂ hCx₂ hv₂ ↦ ?_
      subst hv₂
      have hlt' := sub_neg.2 (hneg (Sum.elim 0 x₂) 0 (Sum.elim 0 d₂) (by
        simpa [sum_elim_ne_zero_iff] using hxvd₂))
      rw [hsplit_perf] at hlt'
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.zero_comp, Matrix.mulVec_zero, mul_zero,
        QuadraticSupply.eval_zero, sub_zero, zero_add, add_zero, hCx₂, hzero_vec,
        dotProduct_zero] at hlt'
      simpa only [Matrix.mulVec_zero, add_zero] using hlt'
    refine ⟨hKMZ₁.1, hKMZ₂.1, hKMZ₁.2, hKMZ₂.2, ?_⟩
    obtain ⟨k₁, rem_x1, rem_d1, KM₁, Z₁, _, _, hqf₁, _, hsol₁⟩ :=
      sr₁.quadForm_decomp hKMZ₁.1 hKMZ₁.2
    obtain ⟨k₂, rem_x2, rem_d2, KM₂, Z₂, _, _, hqf₂, _, hsol₂⟩ :=
      sr₂.quadForm_decomp hKMZ₂.1 hKMZ₂.2
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.2 hΨsymm.neg) fun u hu ↦ ?_
    let v := u ∘ Sum.inl; let y := u ∘ Sum.inr
    have hu_eq : Sum.elim v y = u := sum_elim_comp u
    obtain ⟨x₁, d₁, hCx₁, hrx₁, hrd₁⟩ := hsol₁ (v ∘ Sum.inl) (y ∘ Sum.inl)
    obtain ⟨x₂, d₂, hCx₂, hrx₂, hrd₂⟩ := hsol₂ (v ∘ Sum.inr) (y ∘ Sum.inr)
    let x := Sum.elim x₁ x₂; let d := Sum.elim d₁ d₂
    have hxvd_ne : x ≠ 0 ∨ v ≠ 0 ∨ d ≠ 0 := by
      by_cases hv0 : v = 0
      · refine Or.inl fun hx0 ↦ hu ?_
        rw [← hu_eq, hv0]
        ext z; cases z with
        | inl i => rfl
        | inr j =>
          cases j with
          | inl j₁ =>
            have hx₁0 : x₁ = 0 := by ext i; exact congrFun hx0 (Sum.inl i)
            exact congrFun (show y ∘ Sum.inl = 0 by rw [← hCx₁, hx₁0, Matrix.mulVec_zero]) j₁
          | inr j₂ =>
            have hx₂0 : x₂ = 0 := by ext i; exact congrFun hx0 (Sum.inr i)
            exact congrFun (show y ∘ Sum.inr = 0 by rw [← hCx₂, hx₂0, Matrix.mulVec_zero]) j₂
      · exact Or.inr (Or.inl hv0)
    have hlt' := sub_neg.2 (hneg x v d hxvd_ne)
    rw [hsplit_perf, hqf₁, hqf₂] at hlt'
    simp only [x, d, Sum.elim_comp_inl, Sum.elim_comp_inr, hrx₁, hrd₁, hrx₂, hrd₂, hCx₁, hCx₂,
      Matrix.mulVec_zero, dotProduct_zero, zero_add] at hlt'
    rw [← hc_block_quad, sum_elim_comp y] at hlt'
    have hΨu : (Sum.elim v y) ⬝ᵥ (Ψ *ᵥ Sum.elim v y) < 0 := by
      dsimp [Ψ]; rw [Matrix.add_mulVec, dotProduct_add]; linarith
    rw [← hu_eq]; simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]; exact neg_pos.2 hΨu
  · rintro ⟨hKM₁, hKM₂, hZ₁, hZ₂, hΨpos⟩
    obtain ⟨k₁, rem_x1, rem_d1, KM₁, Z₁, hKM₁_pd, hZ₁_pd, hqf₁, hzero₁, _⟩ :=
      sr₁.quadForm_decomp hKM₁ hZ₁
    obtain ⟨k₂, rem_x2, rem_d2, KM₂, Z₂, hKM₂_pd, hZ₂_pd, hqf₂, hzero₂, _⟩ :=
      sr₂.quadForm_decomp hKM₂ hZ₂
    refine (G₀.neg_perfLMI2b_posDef_iff sP S hPsymm hQ hR).2 fun x v d hxvd ↦ ?_
    let x₁ := x ∘ Sum.inl; let x₂ := x ∘ Sum.inr
    let v₁ := v ∘ Sum.inl; let v₂ := v ∘ Sum.inr
    let d₁ := d ∘ Sum.inl; let d₂ := d ∘ Sum.inr
    let y : ι_w1 ⊕ ι_w2 → ℝ := Sum.elim (G₁.C *ᵥ x₁) (G₂.C *ᵥ x₂)
    have hle1 := neg_quadForm_nonneg_of_posDef hKM₁_pd (rem_x1 x₁ v₁ d₁)
    have hle2 := neg_quadForm_nonneg_of_posDef hZ₁_pd (rem_d1 x₁ v₁ d₁)
    have hle3 := neg_quadForm_nonneg_of_posDef hKM₂_pd (rem_x2 x₂ v₂ d₂)
    have hle4 := neg_quadForm_nonneg_of_posDef hZ₂_pd (rem_d2 x₂ v₂ d₂)
    have hle5 := neg_quadForm_nonneg_of_posDef hΨpos (Sum.elim v y)
    have hnotall : ¬ (rem_x1 x₁ v₁ d₁ = 0 ∧ rem_d1 x₁ v₁ d₁ = 0 ∧
        rem_x2 x₂ v₂ d₂ = 0 ∧ rem_d2 x₂ v₂ d₂ = 0 ∧ Sum.elim v y = 0) := by
      rintro ⟨hrx₁, hrd₁, hrx₂, hrd₂, hvy⟩
      have hv0 : v = 0 := by ext i; exact congrFun hvy (Sum.inl i)
      have hy0 : y = 0 := by ext j; exact congrFun hvy (Sum.inr j)
      obtain ⟨hx₁0, _, hd₁0⟩ := hzero₁ x₁ v₁ d₁ hrx₁ hrd₁
        (by ext i; exact congrFun hv0 (Sum.inl i)) (by ext i; exact congrFun hy0 (Sum.inl i))
      obtain ⟨hx₂0, _, hd₂0⟩ := hzero₂ x₂ v₂ d₂ hrx₂ hrd₂
        (by ext i; exact congrFun hv0 (Sum.inr i)) (by ext i; exact congrFun hy0 (Sum.inr i))
      have hx0 : x = 0 := by
        rw [← sum_elim_comp x]; change Sum.elim x₁ x₂ = 0; rw [hx₁0, hx₂0]; ext z; cases z <;> rfl
      have hd0 : d = 0 := by
        rw [← sum_elim_comp d]; change Sum.elim d₁ d₂ = 0; rw [hd₁0, hd₂0]; ext z; cases z <;> rfl
      rcases hxvd with h | h | h <;> exact h (by assumption)
    have hstrict :
        rem_x1 x₁ v₁ d₁ ⬝ᵥ (KM₁ *ᵥ rem_x1 x₁ v₁ d₁) + rem_d1 x₁ v₁ d₁ ⬝ᵥ (Z₁ *ᵥ rem_d1 x₁ v₁ d₁) +
        rem_x2 x₂ v₂ d₂ ⬝ᵥ (KM₂ *ᵥ rem_x2 x₂ v₂ d₂) + rem_d2 x₂ v₂ d₂ ⬝ᵥ (Z₂ *ᵥ rem_d2 x₂ v₂ d₂) +
        (Sum.elim v y) ⬝ᵥ (Ψ *ᵥ Sum.elim v y) < 0 := by
      by_cases h1 : rem_x1 x₁ v₁ d₁ = 0
      · by_cases h2 : rem_d1 x₁ v₁ d₁ = 0
        · by_cases h3 : rem_x2 x₂ v₂ d₂ = 0
          · by_cases h4 : rem_d2 x₂ v₂ d₂ = 0
            · linarith [neg_quadForm_pos_of_posDef hΨpos fun h5 ↦ hnotall ⟨h1, h2, h3, h4, h5⟩]
            · linarith [neg_quadForm_pos_of_posDef hZ₂_pd h4]
          · linarith [neg_quadForm_pos_of_posDef hKM₂_pd h3]
        · linarith [neg_quadForm_pos_of_posDef hZ₁_pd h2]
      · linarith [neg_quadForm_pos_of_posDef hKM₁_pd h1]
    have hΨ_quad : (Sum.elim v y) ⬝ᵥ (Ψ *ᵥ Sum.elim v y) =
        (Sum.elim v y) ⬝ᵥ ((Tᵀ * Matrix.fromBlocks Q S Sᵀ R * T) *ᵥ Sum.elim v y) +
        (Sum.elim v y) ⬝ᵥ (Matrix.fromBlocks cQ cS cSᵀ cR *ᵥ Sum.elim v y) := by
      dsimp [Ψ]; rw [Matrix.add_mulVec, dotProduct_add]
    rw [hΨ_quad, hc_block_quad v y] at hstrict
    simp only [y, Sum.elim_comp_inl, Sum.elim_comp_inr] at hstrict
    refine sub_neg.1 ?_
    rw [hsplit_perf, hqf₁, hqf₂]; dsimp only [x₁, x₂, v₁, v₂, d₁, d₂] at hstrict; linarith

/-- When `G₁.D = 0`, `G₂.D = 0`, and `R.PosSemidef`, the reduced multiplier inequality forces
`(-sr₁.cR).PosSemidef` and `(-sr₂.cR).PosSemidef`. -/
theorem neg_cR_posSemidef_of_qsr_zeroD
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_w1] [Fintype ι_w2] [DecidableEq ι_w1] [DecidableEq ι_w2]
    {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1} {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2}
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    {s₁_ext : QuadraticSupply ι_d1 ι_z1} {s₂_ext : QuadraticSupply ι_d2 ι_z2}
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ}
    {sr₁ : SubsystemSchurReduction G₁ s₁_ext P₁} {sr₂ : SubsystemSchurReduction G₂ s₂_ext P₂}
    {Q : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ} {S : Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ}
    {R : Matrix (ι_w1 ⊕ ι_w2) (ι_w1 ⊕ ι_w2) ℝ} (hR : R.PosSemidef)
    (hQSR : (-((Matrix.fromBlocks (1 : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) 0
        (Matrix.fromBlocks G₁.D 0 0 G₂.D) 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
      Matrix.fromBlocks (1 : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) 0
        (Matrix.fromBlocks G₁.D 0 0 G₂.D) 1 +
      Matrix.fromBlocks (Matrix.fromBlocks sr₁.cQ 0 0 sr₂.cQ)
        (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS) (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS)ᵀ
        (Matrix.fromBlocks sr₁.cR 0 0 sr₂.cR))).PosDef) :
    (-sr₁.cR).PosSemidef ∧ (-sr₂.cR).PosSemidef := by
  have hD0 : Matrix.fromBlocks G₁.D 0 0 G₂.D = 0 := by simp [hD₁, hD₂]
  have hQuad : ∀ y : ι_w1 ⊕ ι_w2 → ℝ, y ⬝ᵥ (Matrix.fromBlocks sr₁.cR 0 0 sr₂.cR *ᵥ y) ≤ 0 := by
    intro y
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hne : Sum.elim (0 : ι_w2 ⊕ ι_w1 → ℝ) y ≠ 0 := (sum_elim_ne_zero_iff _ _).2 (Or.inr hy0)
      have hpos := hQSR.dotProduct_mulVec_pos hne
      have hRnonneg := hR.dotProduct_mulVec_nonneg y
      simp only [star_trivial, hD0, Matrix.fromBlocks_one, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_add,
        fromBlocks_mulVec_elim, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct,
        sum_elim_dotProduct] at hpos hRnonneg; linarith
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.2 sr₁.hcR.neg) fun y₁ ↦ ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.2 sr₂.hcR.neg) fun y₂ ↦ ?_⟩
  · have h := hQuad (Sum.elim y₁ 0)
    simp only [fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero, sum_elim_dotProduct,
      zero_dotProduct] at h
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]; linarith
  · have h := hQuad (Sum.elim 0 y₂)
    simp only [fromBlocks_mulVec_elim, Matrix.zero_mulVec, zero_add, sum_elim_dotProduct,
      zero_dotProduct] at h
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]; linarith

/-! ### 4. Structured Neutral Multiplier Construction -/

/-- Combining the singleton feedback inequality with the reduced multiplier inequality implies
negative definiteness of the structured coupled Schur matrix `cM = [[cM₁, cM₂], [cM₂ᵀ, cM₃]]`. -/
theorem neg_cM_posDef_of_qsr
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    {s₁_ext : QuadraticSupply ι_d1 ι_z1} {s₂_ext : QuadraticSupply ι_d2 ι_z2}
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ}
    (sr₁ : SubsystemSchurReduction G₁ s₁_ext P₁) (sr₂ : SubsystemSchurReduction G₂ s₂_ext P₂)
    {Q : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ} {S : Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ}
    {R : Matrix (ι_w1 ⊕ ι_w2) (ι_w1 ⊕ ι_w2) ℝ}
    (hNN1 : ((Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1)ᵀ *
      Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1).PosSemidef)
    (hQSR : (-((Matrix.fromBlocks (1 : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) 0
        (Matrix.fromBlocks G₁.D 0 0 G₂.D) 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
      Matrix.fromBlocks (1 : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) 0
        (Matrix.fromBlocks G₁.D 0 0 G₂.D) 1 +
      Matrix.fromBlocks (Matrix.fromBlocks sr₁.cQ 0 0 sr₂.cQ)
        (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS) (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS)ᵀ
        (Matrix.fromBlocks sr₁.cR 0 0 sr₂.cR))).PosDef) :
    (-(Matrix.fromBlocks
      (sr₁.cR + sr₂.cQ - sr₂.cS * G₂.D - G₂.Dᵀ * sr₂.cSᵀ + G₂.Dᵀ * sr₂.cR * G₂.D)
      (sr₁.cSᵀ + sr₂.cS - sr₁.cR * G₁.D - G₂.Dᵀ * sr₂.cR)
      (sr₁.cSᵀ + sr₂.cS - sr₁.cR * G₁.D - G₂.Dᵀ * sr₂.cR)ᵀ
      (sr₁.cQ + sr₂.cR - sr₁.cS * G₁.D - G₁.Dᵀ * sr₁.cSᵀ + G₁.Dᵀ * sr₁.cR * G₁.D))).PosDef := by
  let cM₁ := sr₁.cR + sr₂.cQ - sr₂.cS * G₂.D - G₂.Dᵀ * sr₂.cSᵀ + G₂.Dᵀ * sr₂.cR * G₂.D
  let cM₂ := sr₁.cSᵀ + sr₂.cS - sr₁.cR * G₁.D - G₂.Dᵀ * sr₂.cR
  let cM₃ := sr₁.cQ + sr₂.cR - sr₁.cS * G₁.D - G₁.Dᵀ * sr₁.cSᵀ + G₁.Dᵀ * sr₁.cR * G₁.D
  have hcM₁_symm : cM₁.IsSymm := by
    have heq : cM₁ =
        (sr₁.cR + sr₂.cQ) - (sr₂.cS * G₂.D + G₂.Dᵀ * sr₂.cSᵀ) + G₂.Dᵀ * sr₂.cR * G₂.D := by
      dsimp [cM₁]; abel
    rw [heq]
    exact ((sr₁.hcR.add sr₂.hcQ).sub (isSymm_mul_add_transpose sr₂.cS G₂.D)).add
      (isSymm_conj G₂.D sr₂.hcR)
  have hcM₃_symm : cM₃.IsSymm := by
    have heq : cM₃ =
        (sr₁.cQ + sr₂.cR) - (sr₁.cS * G₁.D + G₁.Dᵀ * sr₁.cSᵀ) + G₁.Dᵀ * sr₁.cR * G₁.D := by
      dsimp [cM₃]; abel
    rw [heq]
    exact ((sr₁.hcQ.add sr₂.hcR).sub (isSymm_mul_add_transpose sr₁.cS G₁.D)).add
      (isSymm_conj G₁.D sr₁.hcR)
  have hcM_symm : (Matrix.fromBlocks cM₁ cM₂ cM₂ᵀ cM₃).IsSymm := by
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hcM₁_symm.eq, hcM₃_symm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.2 hcM_symm.neg) fun w hw ↦ ?_
  let w₁ := w ∘ Sum.inl; let w₂ := w ∘ Sum.inr
  have hw_elim : Sum.elim w₁ w₂ = w := sum_elim_comp w
  let u_top : ι_w2 ⊕ ι_w1 → ℝ := Sum.elim w₂ w₁
  let u_bot : ι_w1 ⊕ ι_w2 → ℝ := Sum.elim (w₁ - G₁.D *ᵥ w₂) (w₂ - G₂.D *ᵥ w₁)
  let u := Sum.elim u_top u_bot
  have hu_ne : u ≠ 0 := fun hu0 ↦ hw (by
    rw [← hw_elim]; ext z; cases z with
    | inl i => exact congrFun hu0 (Sum.inl (Sum.inr i))
    | inr j => exact congrFun hu0 (Sum.inl (Sum.inl j)))
  have hT_eq : Matrix.fromBlocks (1 : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) 0
      (Matrix.fromBlocks G₁.D 0 0 G₂.D) 1 *ᵥ u =
      Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1 *ᵥ w := by
    rw [← hw_elim]; dsimp [u, u_top, u_bot]
    simp only [fromBlocks_mulVec_elim, Matrix.fromRows_mulVec, swapFeedback_mulVec_elim,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    ext z; cases z with | inl y => cases y <;> rfl | inr y => cases y <;> simp
  have hpos := hQSR.dotProduct_mulVec_pos hu_ne
  have hnonneg := hNN1.dotProduct_mulVec_nonneg w
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
    quadForm_conj, hT_eq] at hpos hnonneg
  have hc_eq : u ⬝ᵥ (Matrix.fromBlocks (Matrix.fromBlocks sr₁.cQ 0 0 sr₂.cQ)
      (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS) (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS)ᵀ
      (Matrix.fromBlocks sr₁.cR 0 0 sr₂.cR) *ᵥ u) =
      w ⬝ᵥ (Matrix.fromBlocks cM₁ cM₂ cM₂ᵀ cM₃ *ᵥ w) := by
    have hR₁c (a b : ι_w1 → ℝ) : (sr₁.cR *ᵥ a) ⬝ᵥ b = b ⬝ᵥ (sr₁.cR *ᵥ a) := dotProduct_comm _ _
    have hR₂c (a b : ι_w2 → ℝ) : (sr₂.cR *ᵥ a) ⬝ᵥ b = b ⬝ᵥ (sr₂.cR *ᵥ a) := dotProduct_comm _ _
    have hS₁ (a : ι_w2 → ℝ) (b : ι_w1 → ℝ) : (sr₁.cSᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (sr₁.cS *ᵥ b) := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec]
    have hS₂ (a : ι_w1 → ℝ) (b : ι_w2 → ℝ) : (sr₂.cSᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (sr₂.cS *ᵥ b) := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec]
    have hM₂t : cM₂ᵀ = sr₁.cS + sr₂.cSᵀ - G₁.Dᵀ * sr₁.cR - sr₂.cR * G₂.D := by
      dsimp [cM₂]; simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, sr₁.hcR.eq, sr₂.hcR.eq]
    rw [← hw_elim]; dsimp [u, u_top, u_bot]; rw [hM₂t]; dsimp [cM₁, cM₂, cM₃]
    simp only [fromBlocks_mulVec_elim, sum_elim_dotProduct, Matrix.zero_mulVec, add_zero,
      zero_add, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.add_mulVec,
      Matrix.sub_mulVec, Matrix.mulVec_sub, sub_dotProduct, dotProduct_add, dotProduct_sub,
      ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, hR₁c, hR₂c, hS₁, hS₂,
      dotProduct_symm_mulVec sr₁.hcR w₁ (G₁.D *ᵥ w₂),
      dotProduct_symm_mulVec sr₂.hcR w₂ (G₂.D *ᵥ w₁)]
    ring
  rw [hc_eq] at hpos; simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]; linarith

private noncomputable def neutralSupplyPair {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    {s₁_ext : QuadraticSupply ι_d1 ι_z1} {s₂_ext : QuadraticSupply ι_d2 ι_z2}
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ}
    (sr₁ : SubsystemSchurReduction G₁ s₁_ext P₁) (sr₂ : SubsystemSchurReduction G₂ s₂_ext P₂) :
    QuadraticSupply ι_w2 ι_w1 × QuadraticSupply ι_w1 ι_w2 :=
  let a : ℝ := 1 / 2
  let Q₁D := a • (-sr₁.cQ + G₁.Dᵀ * sr₁.cSᵀ + sr₁.cS * G₁.D - G₁.Dᵀ * sr₁.cR * G₁.D) +
    (1 - a) • sr₂.cR
  let S₁D := a • (-sr₁.cS + G₁.Dᵀ * sr₁.cR) + (1 - a) • (sr₂.cSᵀ - sr₂.cR * G₂.D)
  let R₁D := a • (-sr₁.cR) +
    (1 - a) • (sr₂.cQ - sr₂.cS * G₂.D - G₂.Dᵀ * sr₂.cSᵀ + G₂.Dᵀ * sr₂.cR * G₂.D)
  have hQ₁D : Q₁D.IsSymm := by
    have heq : -sr₁.cQ + G₁.Dᵀ * sr₁.cSᵀ + sr₁.cS * G₁.D - G₁.Dᵀ * sr₁.cR * G₁.D =
        (-sr₁.cQ) + (sr₁.cS * G₁.D + G₁.Dᵀ * sr₁.cSᵀ) - G₁.Dᵀ * sr₁.cR * G₁.D := by abel
    dsimp [Q₁D]; rw [heq]
    exact (((sr₁.hcQ.neg.add (isSymm_mul_add_transpose sr₁.cS G₁.D)).sub
      (isSymm_conj G₁.D sr₁.hcR)).smul a).add (sr₂.hcR.smul _)
  have hR₁D : R₁D.IsSymm := by
    have heq : sr₂.cQ - sr₂.cS * G₂.D - G₂.Dᵀ * sr₂.cSᵀ + G₂.Dᵀ * sr₂.cR * G₂.D =
        sr₂.cQ - (sr₂.cS * G₂.D + G₂.Dᵀ * sr₂.cSᵀ) + G₂.Dᵀ * sr₂.cR * G₂.D := by abel
    dsimp [R₁D]; rw [heq]
    exact (sr₁.hcR.neg.smul a).add (((sr₂.hcQ.sub (isSymm_mul_add_transpose sr₂.cS G₂.D)).add
      (isSymm_conj G₂.D sr₂.hcR)).smul _)
  let s₁ : QuadraticSupply ι_w2 ι_w1 := ⟨-Q₁D, -S₁D, -R₁D, hQ₁D.neg, hR₁D.neg⟩
  ⟨s₁, s₁.neutralPartner⟩

private lemma neutralSupplyPair_spec
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    (sr₁ : SubsystemSchurReduction G₁ s₁_ext P₁) (sr₂ : SubsystemSchurReduction G₂ s₂_ext P₂)
    (hKM₁ : sr₁.negKM_posDef) (hKM₂ : sr₂.negKM_posDef)
    (hZ₁ : sr₁.negZ_posDef) (hZ₂ : sr₂.negZ_posDef)
    (hcM_pd : (-(Matrix.fromBlocks
      (sr₁.cR + sr₂.cQ - sr₂.cS * G₂.D - G₂.Dᵀ * sr₂.cSᵀ + G₂.Dᵀ * sr₂.cR * G₂.D)
      (sr₁.cSᵀ + sr₂.cS - sr₁.cR * G₁.D - G₂.Dᵀ * sr₂.cR)
      (sr₁.cSᵀ + sr₂.cS - sr₁.cR * G₁.D - G₂.Dᵀ * sr₂.cR)ᵀ
      (sr₁.cQ + sr₂.cR - sr₁.cS * G₁.D - G₁.Dᵀ * sr₁.cSᵀ + G₁.Dᵀ * sr₁.cR * G₁.D))).PosDef) :
    let pair := neutralSupplyPair G₁ G₂ sr₁ sr₂
    pair.1.IsNeutral pair.2 ∧
    G₁.toLTISystem.IsStrictlyDissipative (pair.1.directSum s₁_ext) P₁ ∧
    G₂.toLTISystem.IsStrictlyDissipative (pair.2.directSum s₂_ext) P₂ := by
  classical
  dsimp only
  let s₁_int := (neutralSupplyPair G₁ G₂ sr₁ sr₂).1
  let a : ℝ := 1 / 2
  let Q₁D := -s₁_int.Q; let S₁D := -s₁_int.S; let R₁D := -s₁_int.R
  let Q₂D := -R₁D; let S₂D := -S₁Dᵀ; let R₂D := -Q₁D
  have hQD_symm : (Matrix.fromBlocks Q₁D 0 0 Q₂D).IsSymm := by
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, Q₂D, Q₁D, R₁D, s₁_int.hQ.eq, s₁_int.hR.eq]
  have hRD_symm : (Matrix.fromBlocks R₁D 0 0 R₂D).IsSymm := by
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, R₂D, Q₁D, R₁D, s₁_int.hQ.eq, s₁_int.hR.eq]
  let QD := Matrix.fromBlocks Q₁D 0 0 Q₂D
  let SD := Matrix.fromBlocks S₁D 0 0 S₂D
  let RD := Matrix.fromBlocks R₁D 0 0 R₂D
  let D := Matrix.fromBlocks G₁.D 0 0 G₂.D
  let T : Matrix ((ι_w2 ⊕ ι_w1) ⊕ (ι_w1 ⊕ ι_w2)) ((ι_w2 ⊕ ι_w1) ⊕ (ι_w1 ⊕ ι_w2)) ℝ :=
    Matrix.fromBlocks 1 0 D 1
  let ΨD := Tᵀ * Matrix.fromBlocks QD SD SDᵀ RD * T +
    Matrix.fromBlocks (Matrix.fromBlocks sr₁.cQ 0 0 sr₂.cQ)
      (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS) (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS)ᵀ
      (Matrix.fromBlocks sr₁.cR 0 0 sr₂.cR)
  have hΨD_symm : ΨD.IsSymm :=
    (isSymm_conj _ (by
      simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, QD, RD, hQD_symm.eq, hRD_symm.eq])).add
      (by simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, sr₁.hcQ.eq, sr₂.hcQ.eq, sr₁.hcR.eq,
        sr₂.hcR.eq])
  have hΨD_pd : (-ΨD).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.2 hΨD_symm.neg) fun u hu ↦ ?_
    let v := u ∘ Sum.inl; let y := u ∘ Sum.inr
    let v₁ := v ∘ Sum.inl; let v₂ := v ∘ Sum.inr
    let y₁ := y ∘ Sum.inl; let y₂ := y ∘ Sum.inr
    let z₁ : ι_w1 → ℝ := y₁ + G₁.D *ᵥ v₁; let z₂ : ι_w2 → ℝ := y₂ + G₂.D *ᵥ v₂
    let wA : ι_w1 ⊕ ι_w2 → ℝ := Sum.elim z₁ v₁; let wB : ι_w1 ⊕ ι_w2 → ℝ := Sum.elim v₂ z₂
    let cM := Matrix.fromBlocks
      (sr₁.cR + sr₂.cQ - sr₂.cS * G₂.D - G₂.Dᵀ * sr₂.cSᵀ + G₂.Dᵀ * sr₂.cR * G₂.D)
      (sr₁.cSᵀ + sr₂.cS - sr₁.cR * G₁.D - G₂.Dᵀ * sr₂.cR)
      (sr₁.cSᵀ + sr₂.cS - sr₁.cR * G₁.D - G₂.Dᵀ * sr₂.cR)ᵀ
      (sr₁.cQ + sr₂.cR - sr₁.cS * G₁.D - G₁.Dᵀ * sr₁.cSᵀ + G₁.Dᵀ * sr₁.cR * G₁.D)
    have hCond1 : u ⬝ᵥ (ΨD *ᵥ u) =
        (1 - a) * (wA ⬝ᵥ (cM *ᵥ wA)) + a * (wB ⬝ᵥ (cM *ᵥ wB)) := by
      have hu_eq : Sum.elim (Sum.elim v₁ v₂) (Sum.elim y₁ y₂) = u := by
        rw [sum_elim_comp v, sum_elim_comp y, sum_elim_comp u]
      have hPsi_split : u ⬝ᵥ (ΨD *ᵥ u) =
          (T *ᵥ u) ⬝ᵥ (Matrix.fromBlocks QD SD SDᵀ RD *ᵥ (T *ᵥ u)) +
          u ⬝ᵥ (Matrix.fromBlocks (Matrix.fromBlocks sr₁.cQ 0 0 sr₂.cQ)
            (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS) (Matrix.fromBlocks sr₁.cS 0 0 sr₂.cS)ᵀ
            (Matrix.fromBlocks sr₁.cR 0 0 sr₂.cR) *ᵥ u) := by
        dsimp [ΨD]; rw [Matrix.add_mulVec, dotProduct_add, quadForm_conj]
      have hTu : T *ᵥ u = Sum.elim (Sum.elim v₁ v₂) (Sum.elim z₁ z₂) := by
        rw [← hu_eq]; dsimp [T, D, z₁, z₂]
        simp [fromBlocks_mulVec_elim, sum_elim_add_elim, add_comm]
      rw [hPsi_split, hTu]; conv_lhs => arg 2; rw [← hu_eq]
      dsimp only [QD, SD, RD, Q₂D, S₂D, R₂D, Q₁D, S₁D, R₁D, s₁_int, neutralSupplyPair,
        wA, wB, z₁, z₂, cM, a]
      simp only [fromBlocks_mulVec_elim, sum_elim_dotProduct, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, sr₁.hcR.eq,
        sr₂.hcR.eq, Matrix.zero_mulVec, add_zero, zero_add, neg_neg, Matrix.add_mulVec,
        Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        add_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
        smul_eq_mul, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
      have c3 (x y : ι_w1 → ℝ) : (sr₁.cR *ᵥ x) ⬝ᵥ y = y ⬝ᵥ (sr₁.cR *ᵥ x) := dotProduct_comm _ _
      have c4 (x y : ι_w2 → ℝ) : (sr₂.cR *ᵥ x) ⬝ᵥ y = y ⬝ᵥ (sr₂.cR *ᵥ x) := dotProduct_comm _ _
      have c5 (x : ι_w2 → ℝ) (y : ι_w1 → ℝ) : (sr₁.cSᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (sr₁.cS *ᵥ y) := by
        rw [dotProduct_comm, dotProduct_transpose_mulVec]
      have c6 (x : ι_w1 → ℝ) (y : ι_w2 → ℝ) : (sr₂.cSᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (sr₂.cS *ᵥ y) := by
        rw [dotProduct_comm, dotProduct_transpose_mulVec]
      simp only [c3, c4, c5, c6, dotProduct_symm_mulVec sr₁.hcR y₁ (G₁.D *ᵥ v₁),
        dotProduct_symm_mulVec sr₂.hcR y₂ (G₂.D *ᵥ v₂)]; ring
    have hw_ne : wA ≠ 0 ∨ wB ≠ 0 := by
      by_contra h0; push Not at h0; rcases h0 with ⟨hwA0, hwB0⟩
      have hz₁0 : z₁ = 0 := by ext i; exact congrFun hwA0 (Sum.inl i)
      have hv₁0 : v₁ = 0 := by ext j; exact congrFun hwA0 (Sum.inr j)
      have hv₂0 : v₂ = 0 := by ext i; exact congrFun hwB0 (Sum.inl i)
      have hz₂0 : z₂ = 0 := by ext j; exact congrFun hwB0 (Sum.inr j)
      have hy₁0 : y₁ = 0 := by dsimp [z₁] at hz₁0; simpa [hv₁0] using hz₁0
      have hy₂0 : y₂ = 0 := by dsimp [z₂] at hz₂0; simpa [hv₂0] using hz₂0
      have hv0 : v = 0 := by
        rw [← sum_elim_comp v]; change Sum.elim v₁ v₂ = 0; rw [hv₁0, hv₂0]; ext z; cases z <;> rfl
      have hy0 : y = 0 := by
        rw [← sum_elim_comp y]; change Sum.elim y₁ y₂ = 0; rw [hy₁0, hy₂0]; ext z; cases z <;> rfl
      exact hu (by
        rw [← sum_elim_comp u]; change Sum.elim v y = 0; rw [hv0, hy0]; ext z; cases z <;> rfl)
    have ha1 : 0 < a := by norm_num [a]
    have ha2 : 0 < 1 - a := by norm_num [a]
    have hleA := neg_quadForm_nonneg_of_posDef hcM_pd wA
    have hleB := neg_quadForm_nonneg_of_posDef hcM_pd wB
    have hlt : (1 - a) * (wA ⬝ᵥ (cM *ᵥ wA)) + a * (wB ⬝ᵥ (cM *ᵥ wB)) < 0 := by
      rcases hw_ne with hwA | hwB
      · nlinarith [neg_quadForm_pos_of_posDef hcM_pd hwA]
      · nlinarith [neg_quadForm_pos_of_posDef hcM_pd hwB]
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, hCond1]; linarith
  have hPsymm : (Matrix.fromBlocks P₁ 0 0 P₂).IsSymm := by
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hP₁.eq, hP₂.eq]
  have hneg_D := ((twoSysPlant G₁ G₂).neg_perfLMI2b_posDef_iff (s₁_ext.directSum s₂_ext) SD
    hPsymm hQD_symm hRD_symm).1 ((qsr_inequality_iff_perfLMI2b G₁ G₂ s₁_ext s₂_ext hP₁ hP₂
    sr₁ sr₂ SD hQD_symm hRD_symm).2 ⟨hKM₁, hKM₂, hZ₁, hZ₂, hΨD_pd⟩)
  refine ⟨s₁_int.isNeutral_neutralPartner, ?_, ?_⟩
  · rw [TwoPortLTI.isStrictlyDissipative_toLTISystem_iff]
    refine ⟨hP₁, fun x₁ v₁ d₁ hxvd₁ ↦ ?_⟩
    have hlt := hneg_D (Sum.elim x₁ 0) (Sum.elim v₁ 0) (Sum.elim d₁ 0) (by
      simpa [sum_elim_ne_zero_iff] using hxvd₁)
    simp only [twoSysPlant_A, twoSysPlant_B, twoSysPlant_E, twoSysPlant_C, twoSysPlant_D,
      twoSysPlant_M, twoSysPlant_K, twoSysPlant_F, twoSysPlant_L, fromBlocks_mulVec_elim,
      sum_elim_add_elim, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.zero_mulVec,
      Matrix.mulVec_zero, add_zero, sum_elim_dotProduct, dotProduct_zero,
      QuadraticSupply.directSum_eval, QuadraticSupply.eval_zero, SD, Q₁D, S₁D, R₁D,
      Matrix.transpose_neg, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg,
      dotProduct_transpose_mulVec] at hlt
    rw [QuadraticSupply.eval_eq_quadratic]; linarith
  · rw [TwoPortLTI.isStrictlyDissipative_toLTISystem_iff]
    refine ⟨hP₂, fun x₂ v₂ d₂ hxvd₂ ↦ ?_⟩
    have hlt := hneg_D (Sum.elim 0 x₂) (Sum.elim 0 v₂) (Sum.elim 0 d₂) (by
      simpa [sum_elim_ne_zero_iff] using hxvd₂)
    simp only [twoSysPlant_A, twoSysPlant_B, twoSysPlant_E, twoSysPlant_C, twoSysPlant_D,
      twoSysPlant_M, twoSysPlant_K, twoSysPlant_F, twoSysPlant_L, fromBlocks_mulVec_elim,
      sum_elim_add_elim, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.zero_mulVec,
      Matrix.mulVec_zero, add_zero, zero_add, sum_elim_dotProduct, dotProduct_zero,
      QuadraticSupply.directSum_eval, QuadraticSupply.eval_zero, SD, Q₂D, S₂D, R₂D, Q₁D, S₁D, R₁D,
      Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg, dotProduct_add,
      dotProduct_transpose_mulVec] at hlt
    have hs₂_eq : (neutralSupplyPair G₁ G₂ sr₁ sr₂).2 = s₁_int.neutralPartner := rfl
    rw [hs₂_eq, QuadraticSupply.neutralPartner_eval, QuadraticSupply.eval_eq_quadratic]; linarith

/-- From any symmetric full-block multiplier `(Q, S, R)` satisfying the singleton feedback
inequality and the strict performance inequality on `twoSysPlant G₁ G₂`, constructs
interconnection-neutral quadratic supply functions `s₁_int` and `s₂_int` for which `G₁` and `G₂`
are strictly dissipative with the original storage matrices `P₁` and `P₂`. -/
theorem open_separation_of_multiplier
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hC₁ : Function.Surjective G₁.C.mulVec) (hC₂ : Function.Surjective G₂.C.mulVec)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    {Q : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ} {S : Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ}
    {R : Matrix (ι_w1 ⊕ ι_w2) (ι_w1 ⊕ ι_w2) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hNN1 : ((Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1)ᵀ *
      Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1).PosSemidef)
    (hNN2 : ∀ (x : ι_x1 ⊕ ι_x2 → ℝ) (v : ι_w2 ⊕ ι_w1 → ℝ) (d : ι_d1 ⊕ ι_d2 → ℝ),
      (x ≠ 0 ∨ v ≠ 0 ∨ d ≠ 0) →
      2 * (x ⬝ᵥ (Matrix.fromBlocks P₁ 0 0 P₂ *ᵥ
        ((twoSysPlant G₁ G₂).A *ᵥ x + (twoSysPlant G₁ G₂).B *ᵥ v +
          (twoSysPlant G₁ G₂).E *ᵥ d))) +
      (Sum.elim v ((twoSysPlant G₁ G₂).C *ᵥ x + (twoSysPlant G₁ G₂).D *ᵥ v +
        (twoSysPlant G₁ G₂).M *ᵥ d)) ⬝ᵥ
        (Matrix.fromBlocks Q S Sᵀ R *ᵥ
          Sum.elim v ((twoSysPlant G₁ G₂).C *ᵥ x + (twoSysPlant G₁ G₂).D *ᵥ v +
            (twoSysPlant G₁ G₂).M *ᵥ d)) <
      (s₁_ext.directSum s₂_ext).eval d
        ((twoSysPlant G₁ G₂).K *ᵥ x + (twoSysPlant G₁ G₂).F *ᵥ v +
          (twoSysPlant G₁ G₂).L *ᵥ d)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁ ∧
      G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂ := by
  classical
  let sr₁ := exists_subsystemSchurReduction G₁ hC₁ s₁_ext P₁ hP₁
  let sr₂ := exists_subsystemSchurReduction G₂ hC₂ s₂_ext P₂ hP₂
  have hPsymm : (Matrix.fromBlocks P₁ 0 0 P₂).IsSymm := by
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hP₁.eq, hP₂.eq]
  obtain ⟨hKM₁, hKM₂, hZ₁, hZ₂, hQSR⟩ :=
    (qsr_inequality_iff_perfLMI2b G₁ G₂ s₁_ext s₂_ext hP₁ hP₂ sr₁ sr₂ S hQ hR).1
      (((twoSysPlant G₁ G₂).neg_perfLMI2b_posDef_iff
        (s₁_ext.directSum s₂_ext) S hPsymm hQ hR).2 hNN2)
  exact ⟨_, _, neutralSupplyPair_spec G₁ G₂ s₁_ext s₂_ext hP₁ hP₂ sr₁ sr₂ hKM₁ hKM₂ hZ₁ hZ₂
    (neg_cM_posDef_of_qsr G₁ G₂ sr₁ sr₂ hNN1 hQSR)⟩

/-- When `Gᵢ.D = 0` and `Gᵢ.K = 0` and the multiplier output block `R` satisfies `R.PosSemidef`,
the constructed interconnection-neutral supplies `s₁_int` and `s₂_int` also satisfy output
nonpositivity (`IsOutputNonpos`). -/
theorem open_separation_zeroDKL_of_posSemidef_R
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0) (hK₁ : G₁.K = 0) (hK₂ : G₂.K = 0)
    (hC₁ : Function.Surjective G₁.C.mulVec) (hC₂ : Function.Surjective G₂.C.mulVec)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    {Q : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ} {S : Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ}
    {R : Matrix (ι_w1 ⊕ ι_w2) (ι_w1 ⊕ ι_w2) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hR_psd : R.PosSemidef)
    (hNN1 : ((Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1)ᵀ *
      Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1).PosSemidef)
    (hNN2 : ∀ (x : ι_x1 ⊕ ι_x2 → ℝ) (v : ι_w2 ⊕ ι_w1 → ℝ) (d : ι_d1 ⊕ ι_d2 → ℝ),
      (x ≠ 0 ∨ v ≠ 0 ∨ d ≠ 0) →
      2 * (x ⬝ᵥ (Matrix.fromBlocks P₁ 0 0 P₂ *ᵥ
        ((twoSysPlant G₁ G₂).A *ᵥ x + (twoSysPlant G₁ G₂).B *ᵥ v +
          (twoSysPlant G₁ G₂).E *ᵥ d))) +
      (Sum.elim v ((twoSysPlant G₁ G₂).C *ᵥ x + (twoSysPlant G₁ G₂).D *ᵥ v +
        (twoSysPlant G₁ G₂).M *ᵥ d)) ⬝ᵥ
        (Matrix.fromBlocks Q S Sᵀ R *ᵥ
          Sum.elim v ((twoSysPlant G₁ G₂).C *ᵥ x + (twoSysPlant G₁ G₂).D *ᵥ v +
            (twoSysPlant G₁ G₂).M *ᵥ d)) <
      (s₁_ext.directSum s₂_ext).eval d
        ((twoSysPlant G₁ G₂).K *ᵥ x + (twoSysPlant G₁ G₂).F *ᵥ v +
          (twoSysPlant G₁ G₂).L *ᵥ d)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧ s₁_int.IsOutputNonpos ∧ s₂_int.IsOutputNonpos ∧
      G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁ ∧
      G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂ := by
  classical
  let sr₁ := exists_subsystemSchurReduction G₁ hC₁ s₁_ext P₁ hP₁
  let sr₂ := exists_subsystemSchurReduction G₂ hC₂ s₂_ext P₂ hP₂
  have hPsymm : (Matrix.fromBlocks P₁ 0 0 P₂).IsSymm := by
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hP₁.eq, hP₂.eq]
  obtain ⟨hKM₁, hKM₂, hZ₁, hZ₂, hQSR⟩ :=
    (qsr_inequality_iff_perfLMI2b G₁ G₂ s₁_ext s₂_ext hP₁ hP₂ sr₁ sr₂ S hQ hR).1
      (((twoSysPlant G₁ G₂).neg_perfLMI2b_posDef_iff
        (s₁_ext.directSum s₂_ext) S hPsymm hQ hR).2 hNN2)
  have hcQ₁_psd : sr₁.cQ.PosSemidef := sr₁.zeroK_cQ_posSemidef hK₁ hKM₁ hZ₁
  have hcQ₂_psd : sr₂.cQ.PosSemidef := sr₂.zeroK_cQ_posSemidef hK₂ hKM₂ hZ₂
  obtain ⟨hncR₁_psd, hncR₂_psd⟩ := neg_cR_posSemidef_of_qsr_zeroD hD₁ hD₂ hR_psd hQSR
  obtain ⟨hneut, hdiss₁, hdiss₂⟩ := neutralSupplyPair_spec G₁ G₂ s₁_ext s₂_ext hP₁ hP₂ sr₁ sr₂
    hKM₁ hKM₂ hZ₁ hZ₂ (neg_cM_posDef_of_qsr G₁ G₂ sr₁ sr₂ hNN1 hQSR)
  have hs₁_nonpos : (neutralSupplyPair G₁ G₂ sr₁ sr₂).1.IsOutputNonpos := by
    rw [QuadraticSupply.isOutputNonpos_iff_neg_R_posSemidef]
    have heq : -(neutralSupplyPair G₁ G₂ sr₁ sr₂).1.R =
        (1 / 2 : ℝ) • (-sr₁.cR) + (1 - (1 / 2 : ℝ)) • sr₂.cQ := by simp [neutralSupplyPair, hD₂]
    rw [heq]; exact (hncR₁_psd.smul (by norm_num)).add (hcQ₂_psd.smul (by norm_num))
  have hs₂_nonpos : (neutralSupplyPair G₁ G₂ sr₁ sr₂).2.IsOutputNonpos := by
    rw [QuadraticSupply.isOutputNonpos_iff_neg_R_posSemidef]
    have heq : -(neutralSupplyPair G₁ G₂ sr₁ sr₂).2.R =
        (1 / 2 : ℝ) • sr₁.cQ + (1 - (1 / 2 : ℝ)) • (-sr₂.cR) := by
      simp [neutralSupplyPair, hD₁]; abel
    rw [heq]; exact (hcQ₁_psd.smul (by norm_num)).add (hncR₂_psd.smul (by norm_num))
  exact ⟨_, _, hneut, hs₁_nonpos, hs₂_nonpos, hdiss₁, hdiss₂⟩

/-! ### 5. Main Theorems: Open Two-System Separation and Autonomous Corollary -/

/-- Let `G₁` and `G₂` be two interconnected open LTI systems whose interconnection output matrices
`G₁.C` and `G₂.C` have full row rank (`Function.Surjective Gᵢ.C.mulVec`), and suppose their
interconnection `interconnectTwo G₁ G₂` is well-posed and strictly dissipative with respect to an
additive external supply `s₁_ext.directSum s₂_ext` and an additive quadratic storage matrix
`diag(P₁, P₂)`. Then there exist interconnection-neutral quadratic supply functions `s₁_int` and
`s₂_int` such that each subsystem `Gᵢ` is strictly dissipative with respect to
`sᵢ_int.directSum sᵢ_ext` and `Pᵢ`. -/
theorem open_separation_theorem
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hC₁ : Function.Surjective G₁.C.mulVec)
    (hC₂ : Function.Surjective G₂.C.mulVec)
    (hwp : IsWellPosedPair G₁ G₂)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hdiss : (interconnectTwo G₁ G₂).IsStrictlyDissipative
      (s₁_ext.directSum s₂_ext) (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁ ∧
      G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂ := by
  classical
  have hPsymm : (Matrix.fromBlocks P₁ 0 0 P₂).IsSymm := hdiss.isSymm
  have hP₁ : P₁.IsSymm := by
    ext i j; simpa [Matrix.fromBlocks_transpose] using
      congrFun (congrFun hPsymm.eq (Sum.inl i)) (Sum.inl j)
  have hP₂ : P₂.IsSymm := by
    ext i j; simpa [Matrix.fromBlocks_transpose] using
      congrFun (congrFun hPsymm.eq (Sum.inr i)) (Sum.inr j)
  obtain ⟨Q, S, R, hQ, hR, hNN1, hLMI⟩ :=
    exists_fullBlock_multiplier_of_twoSys G₁ G₂ hwp s₁_ext s₂_ext P₁ P₂ hdiss
  refine open_separation_of_multiplier G₁ G₂ hC₁ hC₂ s₁_ext s₂_ext hP₁ hP₂ hQ hR hNN1 ?_
  exact ((twoSysPlant G₁ G₂).neg_perfLMI2b_posDef_iff (s₁_ext.directSum s₂_ext) S hPsymm hQ hR).1
    hLMI

/-- Let `G₁` and `G₂` be two interconnected autonomous LTI systems whose interconnection output
matrices `G₁.C` and `G₂.C` have full row rank, and suppose their closed-loop interconnection
`interconnectAutoMatrix G₁ G₂` is well-posed and admits an additive quadratic Lyapunov function
with storage matrix `diag(P₁, P₂)`. Then there exist interconnection-neutral quadratic supply
functions `s₁_int` and `s₂_int` such that `G₁` and `G₂` are strictly dissipative with respect to
`s₁_int` and `s₂_int` with storage matrices `P₁` and `P₂`. -/
theorem autonomous_separation_corollary
    {ι_x1 ι_x2 ι_w1 ι_w2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : LTISystem ι_x1 ι_w2 ι_w1) (G₂ : LTISystem ι_x2 ι_w1 ι_w2)
    (hC₁ : Function.Surjective G₁.C.mulVec)
    (hC₂ : Function.Surjective G₂.C.mulVec)
    (hwp : IsWellPosedAutoPair G₁ G₂)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hlyap : AdmitsQuadraticLyapunov (interconnectAutoMatrix G₁ G₂)
      (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      G₁.IsStrictlyDissipative s₁_int P₁ ∧
      G₂.IsStrictlyDissipative s₂_int P₂ := by
  let s₀ : QuadraticSupply (Fin 0) (Fin 0) := QuadraticSupply.zero
  have hdiss : (interconnectTwo G₁.toTwoPort G₂.toTwoPort).IsStrictlyDissipative
      (s₀.directSum s₀) (Matrix.fromBlocks P₁ 0 0 P₂) := by
    rw [LTISystem.isStrictlyDissipative_iff]
    refine ⟨Matrix.isHermitian_iff_isSymm.1 hlyap.posDef.1, fun x d hxd ↦ ?_⟩
    have hd0 : d = 0 := by ext z; cases z with | inl i | inr i => exact Fin.elim0 i
    have hx0 : x ≠ 0 := hxd.elim id fun hd ↦ False.elim (hd hd0)
    rw [hd0, Matrix.mulVec_zero, add_zero, (interconnectAutoMatrix_def G₁ G₂).symm,
      QuadraticSupply.directSum_eval_general, QuadraticSupply.zero_eval,
      QuadraticSupply.zero_eval, add_zero]
    exact hlyap.dot_lt_zero hx0
  have hC₁' : Function.Surjective G₁.toTwoPort.C.mulVec := by rwa [LTISystem.toTwoPort_C]
  have hC₂' : Function.Surjective G₂.toTwoPort.C.mulVec := by rwa [LTISystem.toTwoPort_C]
  have hwp' : IsWellPosedPair G₁.toTwoPort G₂.toTwoPort := by
    rw [isWellPosedPair_iff, LTISystem.toTwoPort_D, LTISystem.toTwoPort_D]
    exact isWellPosedAutoPair_iff.1 hwp
  obtain ⟨s₁_int, s₂_int, hneut, hdiss₁, hdiss₂⟩ :=
    open_separation_theorem G₁.toTwoPort G₂.toTwoPort hC₁' hC₂' hwp' s₀ s₀ P₁ P₂ hdiss
  refine ⟨s₁_int, s₂_int, hneut, ?_, ?_⟩
  · rw [LTISystem.isStrictlyDissipative_iff]
    have h1 :=
      (TwoPortLTI.isStrictlyDissipative_toLTISystem_iff G₁.toTwoPort s₁_int s₀ P₁).1 hdiss₁
    exact ⟨h1.1, fun x v hxv ↦ by simpa [s₀] using h1.2 x v 0 (by tauto)⟩
  · rw [LTISystem.isStrictlyDissipative_iff]
    have h2 :=
      (TwoPortLTI.isStrictlyDissipative_toLTISystem_iff G₂.toTwoPort s₂_int s₀ P₂).1 hdiss₂
    exact ⟨h2.1, fun x v hxv ↦ by simpa [s₀] using h2.2 x v 0 (by tauto)⟩

end Papers.arxiv_1905_05854
