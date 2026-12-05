module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Stefanie Jegelka, "Optimal
   approximation for unconstrained non-submodular minimization", arXiv:1905.12145 (v4),
   https://arxiv.org/abs/1905.12145. Original paper copyright (c) 2019-2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1905_12145.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noisy Column Subset Selection: Marginal Gains and Weak DR-Modularity

This module formalizes the noisy column subset selection objective and its marginal-gain and weak
DR-modularity analysis from Appendix C.2 (`appendix.tex:299-406`) of El Halabi and Jegelka
(`arXiv:1905.12145 (v4)`), under standard Lean axioms.

## Main declarations

* `ridgeLoss`, `ridgeLossGain`: regularized least-squares objective
  `(1 / 2) * ‖y - A x‖ ^ 2 + (σ ^ 2 / 2) * ‖x‖ ^ 2` and normalized support-restricted gain
  `ℓ(0) - inf { ℓ(x) | ∀ i, i ∉ S → x i = 0 }`.
* `restrictedGram`, `posDef_restrictedGram_of_ne_zero`, `posDef_restrictedGram_of_posDef`:
  positive definiteness of the support-restricted Gram matrix `(Aᵀ * A + σ ^ 2 • 1)|_{S × S}`.
* `ridgeMinimizer`, `ridgeResidual`, `ridgePhi`: support-restricted minimizer `x^S(y)`, residual
  `R^S(y) = y - A x^S(y)`, and denominator quantity `φ(S, i)`.
* `prop_marg_ls`: closed-form marginal gain formulas
  `G(i | S) = (x^{S ∪ {i}}(y)_i) ^ 2 * φ(S, i) = (⟪y, R^S(a_i)⟫ / (2 * √φ(S, i))) ^ 2`
  (Proposition 9, `appendix.tex:305-347`).
* `colSelGain`, `prop_col_sel_wdr_mod_repaired`, `prop_col_sel_wdr_mod_noiseless`: sharp
  `(β, β)`-weak DR-modularity of the noisy column subset selection objective with
  `β = λ_min(A) ^ 4 / (λ_max(A) ^ 2 * (λ_min(A) ^ 2 + σ ^ 2))` (strictly strengthening
  Proposition 10 at `appendix.tex:352-404`), recovering `β = 1 / κ(A) ^ 2` at `σ = 0`.
* `prop_col_sel_wdr_mod_counterexample`: explicit `3 × 3` rational symmetric positive-definite
  counterexample refuting the un-squared `(λ_min(A) / (σ ^ 2 + λ_min(A))) ^ 2 / κ(A) ^ 2` formula
  (from an earlier preprint revision and the isolated mid-proof typo at `appendix.tex:397`) when
  `σ > 0` and `λ_min(A) < 1`.

## Source correspondence

* Appendix C.2, Proposition 9 (`appendix.tex:305-347`): `ridgeLoss`, `ridgeLossGain`,
  `ridgeMinimizer`, `ridgeResidual`, `ridgePhi`, `prop_marg_ls`.
* Appendix C.2, Proposition 10 (`appendix.tex:352-406`): `colSelGain`,
  `prop_col_sel_wdr_mod_repaired`, `prop_col_sel_wdr_mod_noiseless`,
  `prop_col_sel_wdr_mod_counterexample`.
-/

public section

namespace Papers.arxiv_1905_12145

open scoped InnerProductSpace Matrix

/-! ### 1. Ridge Least-Squares Objective, Restricted Gram Matrix, and Minimizer -/

section RidgeObjective

/-- Regularized least-squares objective `(1 / 2) * ‖y - A x‖ ^ 2 + (σ ^ 2 / 2) * ‖x‖ ^ 2` for a
design matrix `A : Matrix m V ℝ`, target `y : EuclideanSpace ℝ m`, and regularization parameter
`σ : ℝ`. -/
noncomputable def ridgeLoss {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (x : EuclideanSpace ℝ V) : ℝ :=
  (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 + (σ ^ 2 / 2) * ‖x‖ ^ 2

theorem ridgeLoss_def {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V] (A : Matrix m V ℝ)
    (y : EuclideanSpace ℝ m) (σ : ℝ) :
    ridgeLoss A y σ = fun x ↦ (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 + (σ ^ 2 / 2) * ‖x‖ ^ 2 :=
  by rfl

@[simp]
theorem ridgeLoss_apply {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V] (A : Matrix m V ℝ)
    (y : EuclideanSpace ℝ m) (σ : ℝ) (x : EuclideanSpace ℝ V) :
    ridgeLoss A y σ x = (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 + (σ ^ 2 / 2) * ‖x‖ ^ 2 :=
  by rfl

/-- Value of `ridgeLoss A y σ` at `0`. -/
theorem ridgeLoss_zero {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V] (A : Matrix m V ℝ)
    (y : EuclideanSpace ℝ m) (σ : ℝ) :
    ridgeLoss A y σ 0 = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  simp [ridgeLoss_apply]

/-- `ridgeLoss A y σ x` is nonnegative for all `A`, `y`, `σ`, and `x`. -/
theorem ridgeLoss_nonneg {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V] (A : Matrix m V ℝ)
    (y : EuclideanSpace ℝ m) (σ : ℝ) (x : EuclideanSpace ℝ V) :
    0 ≤ ridgeLoss A y σ x := by
  rw [ridgeLoss_apply]
  positivity

/-- Support-restricted least-squares loss reduction
`G(S) = ℓ(0) - inf { ℓ(x) | ∀ i, i ∉ S → x i = 0 }` for `ℓ = ridgeLoss A y σ`. -/
noncomputable def ridgeLossGain {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) : ℝ :=
  ridgeLoss A y σ 0 - sInf (ridgeLoss A y σ '' {x | ∀ i, i ∉ S → x i = 0})

theorem ridgeLossGain_def {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V] (A : Matrix m V ℝ)
    (y : EuclideanSpace ℝ m) (σ : ℝ) :
    ridgeLossGain A y σ =
      fun S ↦ ridgeLoss A y σ 0 - sInf (ridgeLoss A y σ '' {x | ∀ i, i ∉ S → x i = 0}) :=
  by rfl

theorem ridgeLossGain_apply {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) :
    ridgeLossGain A y σ S =
      ridgeLoss A y σ 0 - sInf (ridgeLoss A y σ '' {x | ∀ i, i ∉ S → x i = 0}) :=
  by rfl

/-- Principal submatrix `(Aᵀ * A + σ ^ 2 • 1)|_{S × S}` governing the normal equations on `S`. -/
def restrictedGram {m V : Type*} [Fintype m] [DecidableEq V] (A : Matrix m V ℝ) (σ : ℝ)
    (S : Finset V) : Matrix S S ℝ :=
  (Aᵀ * A + σ ^ 2 • (1 : Matrix V V ℝ)).submatrix Subtype.val Subtype.val

theorem restrictedGram_def {m V : Type*} [Fintype m] [DecidableEq V] (A : Matrix m V ℝ) (σ : ℝ)
    (S : Finset V) :
    restrictedGram A σ S =
      (Aᵀ * A + σ ^ 2 • (1 : Matrix V V ℝ)).submatrix Subtype.val Subtype.val :=
  by rfl

@[simp]
theorem restrictedGram_apply {m V : Type*} [Fintype m] [DecidableEq V] (A : Matrix m V ℝ) (σ : ℝ)
    (S : Finset V) (i j : S) :
    restrictedGram A σ S i j = (Aᵀ * A + σ ^ 2 • (1 : Matrix V V ℝ)) i.1 j.1 :=
  by rfl

/-- When `σ ≠ 0` (in particular when `0 < σ`), the restricted Gram matrix `restrictedGram A σ S`
is positive definite for any rectangular matrix `A` and subset `S`. -/
theorem posDef_restrictedGram_of_ne_zero {m V : Type*} [Fintype m] [Finite V] [DecidableEq V]
    (A : Matrix m V ℝ) {σ : ℝ} (hσ : σ ≠ 0) (S : Finset V) :
    (restrictedGram A σ S).PosDef := by
  have hAtA : (Aᵀ * A).PosSemidef := Matrix.posSemidef_transpose_mul_self A
  have hI : (σ ^ 2 • (1 : Matrix V V ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  exact (hI.posSemidef_add hAtA).submatrix Subtype.val_injective

/-- When `0 < σ`, the restricted Gram matrix `restrictedGram A σ S` is positive definite. -/
theorem posDef_restrictedGram_of_pos {m V : Type*} [Fintype m] [Finite V] [DecidableEq V]
    (A : Matrix m V ℝ) {σ : ℝ} (hσ : 0 < σ) (S : Finset V) :
    (restrictedGram A σ S).PosDef :=
  posDef_restrictedGram_of_ne_zero A hσ.ne' S

/-- When `A : Matrix V V ℝ` is positive definite, the restricted Gram matrix `restrictedGram A σ S`
is positive definite for every `σ : ℝ` and `S : Finset V`. -/
theorem posDef_restrictedGram_of_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosDef) (σ : ℝ) (S : Finset V) :
    (restrictedGram A σ S).PosDef := by
  have hAtA : (Aᵀ * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self A hA.mulVec_injective
  have hI : (σ ^ 2 • (1 : Matrix V V ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  exact (hAtA.add_posSemidef hI).submatrix Subtype.val_injective

private def supportSubmodule {V : Type*}
    (S : Finset V) : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | ∀ i, i ∉ S → x i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := by simp
  smul_mem' c x hx i hi := by simp [hx i hi]

private noncomputable def augLin {m V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ (m ⊕ V) where
  toFun x := WithLp.toLp 2 (Sum.elim (A.toEuclideanLin x).ofLp (σ • x.ofLp))
  map_add' x₁ x₂ := by
    ext (r | c)
    · change (A.toEuclideanLin (x₁ + x₂)) r = (A.toEuclideanLin x₁) r + (A.toEuclideanLin x₂) r
      simp [map_add]
    · change σ * (x₁ c + x₂ c) = σ * x₁ c + σ * x₂ c
      ring
  map_smul' a x := by
    ext (r | c)
    · change (A.toEuclideanLin (a • x)) r = a * (A.toEuclideanLin x) r
      simp [map_smul]
    · change σ * (a * x c) = a * (σ * x c)
      ring

private lemma exists_ridge_variational {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) :
    ∃ x₀ : EuclideanSpace ℝ V, (∀ i, i ∉ S → x₀ i = 0) ∧
      ∀ w : EuclideanSpace ℝ V, (∀ i, i ∉ S → w i = 0) →
        ⟪A.toEuclideanLin w, y - A.toEuclideanLin x₀⟫_ℝ = σ ^ 2 * ⟪w, x₀⟫_ℝ := by
  let K : Submodule ℝ (EuclideanSpace ℝ (m ⊕ V)) := (supportSubmodule S).map (augLin A σ)
  let yAug : EuclideanSpace ℝ (m ⊕ V) := WithLp.toLp 2 (Sum.elim y.ofLp 0)
  obtain ⟨u, huK, z, hzOrth, hyAug⟩ := K.exists_add_mem_mem_orthogonal yAug
  obtain ⟨x₀, hx₀S, rfl⟩ := Submodule.mem_map.mp huK
  refine ⟨x₀, hx₀S, fun w hwS ↦ ?_⟩
  have hwK : augLin A σ w ∈ K := Submodule.mem_map_of_mem hwS
  have hz_eq : z = yAug - augLin A σ x₀ := eq_sub_of_add_eq' hyAug.symm
  have horth : ⟪augLin A σ w, yAug - augLin A σ x₀⟫_ℝ = 0 := by
    rw [← hz_eq, real_inner_comm]
    exact (K.mem_orthogonal' z).mp hzOrth (augLin A σ w) hwK
  rw [PiLp.inner_apply, Fintype.sum_sum_type] at horth
  have h1 : (∑ r : m, ⟪(augLin A σ w) (Sum.inl r), (yAug - augLin A σ x₀) (Sum.inl r)⟫_ℝ) =
      ⟪A.toEuclideanLin w, y - A.toEuclideanLin x₀⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rfl
  have h2 : (∑ c : V, ⟪(augLin A σ w) (Sum.inr c), (yAug - augLin A σ x₀) (Sum.inr c)⟫_ℝ) =
      -(σ ^ 2 * ⟪w, x₀⟫_ℝ) := by
    rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (0 - σ * x₀ c) * (σ * w c) = -(σ ^ 2 * (x₀ c * w c))
    ring
  linarith

/-- Support-restricted minimizer `x^S(y)` of `ridgeLoss A y σ` over
`{x : EuclideanSpace ℝ V | ∀ i, i ∉ S → x i = 0}`. -/
noncomputable def ridgeMinimizer {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) : EuclideanSpace ℝ V :=
  Classical.choose (exists_ridge_variational A y σ S)

/-- `ridgeMinimizer A y σ S` vanishes outside `S`. -/
theorem ridgeMinimizer_eq_zero_of_notMem {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) {i : V} (hi : i ∉ S) :
    ridgeMinimizer A y σ S i = 0 :=
  (Classical.choose_spec (exists_ridge_variational A y σ S)).1 i hi

/-- Subspace variational optimality condition for `ridgeMinimizer A y σ S`. -/
theorem ridgeMinimizer_variational {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) {w : EuclideanSpace ℝ V}
    (hw : ∀ i, i ∉ S → w i = 0) :
    ⟪A.toEuclideanLin w, y - A.toEuclideanLin (ridgeMinimizer A y σ S)⟫_ℝ =
      σ ^ 2 * ⟪w, ridgeMinimizer A y σ S⟫_ℝ :=
  (Classical.choose_spec (exists_ridge_variational A y σ S)).2 w hw

/-- The `i`-th column of `A : Matrix m V ℝ` as an element of `EuclideanSpace ℝ m`, defined by
`A.toEuclideanLin (WithLp.toLp 2 (Pi.single i 1))`. -/
noncomputable def matrixCol {m V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (i : V) : EuclideanSpace ℝ m :=
  A.toEuclideanLin (WithLp.toLp 2 (Pi.single i 1))

theorem matrixCol_def {m V : Type*} [Fintype V] [DecidableEq V] (A : Matrix m V ℝ) :
    matrixCol A = fun i ↦ A.toEuclideanLin (WithLp.toLp 2 (Pi.single i 1)) :=
  by rfl

theorem matrixCol_apply_vec {m V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (i : V) :
    matrixCol A i = A.toEuclideanLin (WithLp.toLp 2 (Pi.single i 1)) :=
  by rfl

@[simp]
theorem matrixCol_coord {m V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (i : V) (r : m) :
    matrixCol A i r = A r i := by
  simp [matrixCol_apply_vec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Normal equations `-A_Sᵀ R^S(y) + σ ^ 2 x^S(y) = 0` for `ridgeMinimizer A y σ S`. -/
theorem ridgeMinimizer_normal_eq {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) {j : V} (hj : j ∈ S) :
    ⟪A.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)),
      y - A.toEuclideanLin (ridgeMinimizer A y σ S)⟫_ℝ =
      σ ^ 2 * ridgeMinimizer A y σ S j := by
  have hw : ∀ i, i ∉ S → (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ V) i = 0 := by
    intro i hi
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    exact Pi.single_eq_of_ne hij 1
  have hvar := ridgeMinimizer_variational A y σ S hw
  have hinner : ⟪(WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ V),
      ridgeMinimizer A y σ S⟫_ℝ = ridgeMinimizer A y σ S j := by
    simpa [EuclideanSpace.single] using
      EuclideanSpace.inner_single_left (𝕜 := ℝ) j (1 : ℝ) (ridgeMinimizer A y σ S)
  rwa [hinner] at hvar

private lemma ridgeLoss_eq_add_sq_of_variational {m V : Type*} [Fintype m] [Fintype V]
    [DecidableEq V] (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) {S : Finset V}
    {x₀ x : EuclideanSpace ℝ V} (hx₀ : ∀ i, i ∉ S → x₀ i = 0)
    (hvar : ∀ w : EuclideanSpace ℝ V, (∀ i, i ∉ S → w i = 0) →
      ⟪A.toEuclideanLin w, y - A.toEuclideanLin x₀⟫_ℝ = σ ^ 2 * ⟪w, x₀⟫_ℝ)
    (hx : ∀ i, i ∉ S → x i = 0) :
    ridgeLoss A y σ x =
      ridgeLoss A y σ x₀ + (1 / 2 : ℝ) * ‖A.toEuclideanLin (x - x₀)‖ ^ 2 +
        (σ ^ 2 / 2) * ‖x - x₀‖ ^ 2 := by
  set d : EuclideanSpace ℝ V := x - x₀
  have hd : ∀ i, i ∉ S → d i = 0 := fun i hi ↦ by simp [d, hx i hi, hx₀ i hi]
  have hd_var : ⟪y - A.toEuclideanLin x₀, A.toEuclideanLin d⟫_ℝ = σ ^ 2 * ⟪x₀, d⟫_ℝ := by
    rw [real_inner_comm, hvar d hd, real_inner_comm]
  have hy_sub : y - A.toEuclideanLin x = (y - A.toEuclideanLin x₀) - A.toEuclideanLin d := by
    have hd_eq : A.toEuclideanLin d = A.toEuclideanLin x - A.toEuclideanLin x₀ := map_sub _ x x₀
    rw [hd_eq]
    abel
  have hx_add : x = x₀ + d := by simp [d]
  have hn1 : ‖y - A.toEuclideanLin x‖ ^ 2 =
      ‖y - A.toEuclideanLin x₀‖ ^ 2 - 2 * ⟪y - A.toEuclideanLin x₀, A.toEuclideanLin d⟫_ℝ +
        ‖A.toEuclideanLin d‖ ^ 2 := by
    rw [hy_sub, norm_sub_sq_real]
  have hn2 : ‖x‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * ⟪x₀, d⟫_ℝ + ‖d‖ ^ 2 := by
    nth_rw 1 [hx_add]
    exact norm_add_sq_real x₀ d
  rw [ridgeLoss_apply, ridgeLoss_apply, hn1, hn2, hd_var]
  ring

private lemma variational_of_normal_eq {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) {S : Finset V}
    {x₀ : EuclideanSpace ℝ V}
    (hnorm : ∀ j ∈ S, ⟪A.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)),
      y - A.toEuclideanLin x₀⟫_ℝ = σ ^ 2 * x₀ j) :
    ∀ w : EuclideanSpace ℝ V, (∀ i, i ∉ S → w i = 0) →
      ⟪A.toEuclideanLin w, y - A.toEuclideanLin x₀⟫_ℝ = σ ^ 2 * ⟪w, x₀⟫_ℝ := by
  intro w hw
  have hw_sum : w = ∑ j ∈ S, w j • (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ V) := by
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change w i = ∑ j ∈ S, w j * (Pi.single j (1 : ℝ) : V → ℝ) i
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi'; exact False.elim (hi' hi)
    · rw [hw i hi, Finset.sum_eq_zero]
      intro j hj
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [Pi.single_eq_of_ne hij]
  have h1 : ⟪A.toEuclideanLin w, y - A.toEuclideanLin x₀⟫_ℝ =
      ∑ j ∈ S, w j * ⟪A.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)),
        y - A.toEuclideanLin x₀⟫_ℝ := by
    nth_rw 1 [hw_sum]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_left]
  have h2 : ⟪w, x₀⟫_ℝ = ∑ j ∈ S, w j * x₀ j := by
    nth_rw 1 [hw_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left]
    congr 1
    simpa [EuclideanSpace.single] using EuclideanSpace.inner_single_left (𝕜 := ℝ) j (1 : ℝ) x₀
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hnorm j hj]
  ring

/-- `ridgeMinimizer A y σ S` globally minimizes `ridgeLoss A y σ` over all vectors supported on
`S`. -/
theorem ridgeLoss_ridgeMinimizer_le {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) {x : EuclideanSpace ℝ V}
    (hx : ∀ i, i ∉ S → x i = 0) :
    ridgeLoss A y σ (ridgeMinimizer A y σ S) ≤ ridgeLoss A y σ x := by
  rw [ridgeLoss_eq_add_sq_of_variational A y σ
    (fun i hi ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S hi)
    (fun w hw ↦ ridgeMinimizer_variational A y σ S hw) hx]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (x - ridgeMinimizer A y σ S)‖ ^ 2 := by positivity
  have h2 : 0 ≤ (σ ^ 2 / 2) * ‖x - ridgeMinimizer A y σ S‖ ^ 2 := by positivity
  linarith

/-- The support-restricted infimum of `ridgeLoss A y σ` is attained at `ridgeMinimizer A y σ S`. -/
theorem sInf_ridgeLoss_eq {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V] (A : Matrix m V ℝ)
    (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) :
    sInf (ridgeLoss A y σ '' {x | ∀ i, i ∉ S → x i = 0}) =
      ridgeLoss A y σ (ridgeMinimizer A y σ S) := by
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨ridgeMinimizer A y σ S,
      fun i hi ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S hi, rfl⟩
    rintro _ ⟨x, -, rfl⟩
    exact ridgeLoss_nonneg A y σ x
  · refine le_csInf ⟨_, ⟨ridgeMinimizer A y σ S,
      fun i hi ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S hi, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ridgeLoss_ridgeMinimizer_le A y σ S hx

/-- Closed-form expression for `ridgeLossGain` via `ridgeMinimizer`. -/
theorem ridgeLossGain_eq_sub_ridgeMinimizer {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) :
    ridgeLossGain A y σ S = ridgeLoss A y σ 0 - ridgeLoss A y σ (ridgeMinimizer A y σ S) := by
  rw [ridgeLossGain_apply, sInf_ridgeLoss_eq]

@[simp]
theorem ridgeMinimizer_empty {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) :
    ridgeMinimizer A y σ ∅ = 0 := by
  ext i
  exact ridgeMinimizer_eq_zero_of_notMem A y σ ∅ (Finset.notMem_empty i)

@[simp]
theorem ridgeLossGain_empty {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) :
    ridgeLossGain A y σ ∅ = 0 := by
  rw [ridgeLossGain_eq_sub_ridgeMinimizer, ridgeMinimizer_empty, sub_self]

/-- `ridgeLossGain A y σ` is monotone (non-decreasing) with respect to set inclusion. -/
theorem ridgeLossGain_monotone {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) :
    Monotone (ridgeLossGain A y σ) := by
  intro S₁ S₂ hS
  rw [ridgeLossGain_eq_sub_ridgeMinimizer, ridgeLossGain_eq_sub_ridgeMinimizer]
  have hsub : ∀ i, i ∉ S₂ → ridgeMinimizer A y σ S₁ i = 0 :=
    fun i hi ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S₁ (fun h ↦ hi (hS h))
  linarith [ridgeLoss_ridgeMinimizer_le A y σ S₂ hsub]

/-- Uniqueness of `ridgeMinimizer` when `σ ≠ 0`: any vector supported on `S` satisfying the normal
equations on `S` equals `ridgeMinimizer A y σ S`. -/
theorem eq_ridgeMinimizer_of_normal_eq_of_ne_zero {m V : Type*} [Fintype m] [Fintype V]
    [DecidableEq V] (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) {σ : ℝ} (hσ : σ ≠ 0)
    {S : Finset V} {x : EuclideanSpace ℝ V} (hx : ∀ i, i ∉ S → x i = 0)
    (hnorm : ∀ j ∈ S, ⟪A.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)),
      y - A.toEuclideanLin x⟫_ℝ = σ ^ 2 * x j) :
    x = ridgeMinimizer A y σ S := by
  have hvar := variational_of_normal_eq A y σ hnorm
  have hle1 : ridgeLoss A y σ x ≤ ridgeLoss A y σ (ridgeMinimizer A y σ S) := by
    rw [ridgeLoss_eq_add_sq_of_variational A y σ hx hvar
      (fun i hi ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S hi)]
    have hA0 : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (ridgeMinimizer A y σ S - x)‖ ^ 2 := by
      positivity
    have hS0 : 0 ≤ (σ ^ 2 / 2) * ‖ridgeMinimizer A y σ S - x‖ ^ 2 := by positivity
    linarith
  have hId := ridgeLoss_eq_add_sq_of_variational A y σ
    (fun i hi ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S hi)
    (fun w hw ↦ ridgeMinimizer_variational A y σ S hw) hx
  have hA0 : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (x - ridgeMinimizer A y σ S)‖ ^ 2 := by positivity
  have hsq_pos : 0 < σ ^ 2 / 2 := by positivity
  have hnorm_le : ‖x - ridgeMinimizer A y σ S‖ ^ 2 ≤ 0 := by nlinarith
  have hzero : ‖x - ridgeMinimizer A y σ S‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Uniqueness of `ridgeMinimizer` when `A : Matrix V V ℝ` is positive definite: any vector
supported on `S` satisfying the normal equations on `S` equals `ridgeMinimizer A y σ S`. -/
theorem eq_ridgeMinimizer_of_normal_eq_of_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosDef) (y : EuclideanSpace ℝ V) (σ : ℝ)
    {S : Finset V} {x : EuclideanSpace ℝ V} (hx : ∀ i, i ∉ S → x i = 0)
    (hnorm : ∀ j ∈ S, ⟪A.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)),
      y - A.toEuclideanLin x⟫_ℝ = σ ^ 2 * x j) :
    x = ridgeMinimizer A y σ S := by
  have hvar := variational_of_normal_eq A y σ hnorm
  have hle1 : ridgeLoss A y σ x ≤ ridgeLoss A y σ (ridgeMinimizer A y σ S) := by
    rw [ridgeLoss_eq_add_sq_of_variational A y σ hx hvar
      (fun i hi ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S hi)]
    have hA0 : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (ridgeMinimizer A y σ S - x)‖ ^ 2 := by
      positivity
    have hS0 : 0 ≤ (σ ^ 2 / 2) * ‖ridgeMinimizer A y σ S - x‖ ^ 2 := by positivity
    linarith
  have hId := ridgeLoss_eq_add_sq_of_variational A y σ
    (fun i hi ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S hi)
    (fun w hw ↦ ridgeMinimizer_variational A y σ S hw) hx
  have hS0 : 0 ≤ (σ ^ 2 / 2) * ‖x - ridgeMinimizer A y σ S‖ ^ 2 := by positivity
  have hAnorm_le : ‖A.toEuclideanLin (x - ridgeMinimizer A y σ S)‖ ^ 2 ≤ 0 := by linarith
  have hAzero : A.toEuclideanLin (x - ridgeMinimizer A y σ S) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hAnorm_le (sq_nonneg _)))
  have hmul : A.mulVec (x - ridgeMinimizer A y σ S).ofLp = A.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    ext r
    exact congrArg (fun v : EuclideanSpace ℝ V ↦ v r) hAzero
  have hdiff : (x - ridgeMinimizer A y σ S).ofLp = 0 := hA.mulVec_injective hmul
  ext i
  have hi := congrFun hdiff i
  simpa using sub_eq_zero.mp hi

end RidgeObjective

/-! ### 2. Closed-Form Marginal Gains (Proposition 9, `appendix.tex:305-347`) -/

section MarginalGains

/-- Support-restricted regression residual `R^S(y) = y - A x^S(y)`. -/
noncomputable def ridgeResidual {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) : EuclideanSpace ℝ m :=
  y - A.toEuclideanLin (ridgeMinimizer A y σ S)

theorem ridgeResidual_def {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V] (A : Matrix m V ℝ)
    (y : EuclideanSpace ℝ m) (σ : ℝ) :
    ridgeResidual A y σ = fun S ↦ y - A.toEuclideanLin (ridgeMinimizer A y σ S) :=
  by rfl

@[simp]
theorem ridgeResidual_apply {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) (S : Finset V) :
    ridgeResidual A y σ S = y - A.toEuclideanLin (ridgeMinimizer A y σ S) :=
  by rfl

/-- Scaling quantity
`φ(S, i) = (1 / 2) * ‖R^S(a_i)‖ ^ 2 + (σ ^ 2 / 2) * ‖x^S(a_i)‖ ^ 2 + σ ^ 2 / 2` governing the
marginal gain of adding column `i` to `S`. -/
noncomputable def ridgePhi {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) (S : Finset V) (i : V) : ℝ :=
  let a := matrixCol A i
  let xS := ridgeMinimizer A a σ S
  let RS := a - A.toEuclideanLin xS
  (1 / 2 : ℝ) * ‖RS‖ ^ 2 + (σ ^ 2 / 2) * ‖xS‖ ^ 2 + σ ^ 2 / 2

theorem ridgePhi_def {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) (S : Finset V) :
    ridgePhi A σ S = fun i ↦
      (1 / 2 : ℝ) * ‖matrixCol A i - A.toEuclideanLin (ridgeMinimizer A (matrixCol A i) σ S)‖ ^ 2 +
        (σ ^ 2 / 2) * ‖ridgeMinimizer A (matrixCol A i) σ S‖ ^ 2 + σ ^ 2 / 2 :=
  by rfl

@[simp]
theorem ridgePhi_apply {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) (S : Finset V) (i : V) :
    ridgePhi A σ S i =
      (1 / 2 : ℝ) * ‖matrixCol A i - A.toEuclideanLin (ridgeMinimizer A (matrixCol A i) σ S)‖ ^ 2 +
        (σ ^ 2 / 2) * ‖ridgeMinimizer A (matrixCol A i) σ S‖ ^ 2 + σ ^ 2 / 2 :=
  by rfl

/-- `ridgePhi A σ S i` is nonnegative for all `A`, `σ`, `S`, and `i`. -/
theorem ridgePhi_nonneg {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) (S : Finset V) (i : V) :
    0 ≤ ridgePhi A σ S i := by
  rw [ridgePhi_apply]
  positivity

/-- First closed-form identity for the marginal gain `G(i | S) = (x^{S ∪ {i}}(y)_i) ^ 2 * φ(S, i)`
and inner-product relation `⟪y, R^S(a_i)⟫_ℝ = 2 * x^{S ∪ {i}}(y)_i * φ(S, i)` when `i ∉ S`. -/
theorem marginalReturn_ridgeLossGain_eq_sq_mul_ridgePhi {m V : Type*} [Fintype m] [Fintype V]
    [DecidableEq V] (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ)
    {S : Finset V} {i : V} (hi : i ∉ S) :
    marginalReturn (ridgeLossGain A y σ) i S =
      (ridgeMinimizer A y σ (insert i S) i) ^ 2 * ridgePhi A σ S i ∧
      ⟪y, matrixCol A i - A.toEuclideanLin (ridgeMinimizer A (matrixCol A i) σ S)⟫_ℝ =
        2 * ridgeMinimizer A y σ (insert i S) i * ridgePhi A σ S i := by
  set ai := matrixCol A i
  set xSi := ridgeMinimizer A y σ (insert i S)
  set RSi := y - A.toEuclideanLin xSi
  set xSa := ridgeMinimizer A ai σ S
  set RSa := ai - A.toEuclideanLin xSa
  set γ : ℝ := xSi i
  set ei : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single i 1)
  set xSiS : EuclideanSpace ℝ V := xSi - γ • ei
  have hxSiS_i : xSiS i = 0 := by simp [xSiS, γ, ei]
  have hxSiS_supp : ∀ k, k ∉ S → xSiS k = 0 := by
    intro k hk
    by_cases hki : k = i
    · subst hki; exact hxSiS_i
    · have hk_ins : k ∉ insert i S := by simp [hki, hk]
      have h1 : xSi k = 0 := ridgeMinimizer_eq_zero_of_notMem A y σ (insert i S) hk_ins
      have h2 : ei k = 0 := Pi.single_eq_of_ne hki 1
      simp [xSiS, h1, h2]
  have hxSi_decomp : xSi = xSiS + γ • ei := by simp [xSiS]
  have hxSi_norm : ‖xSi‖ ^ 2 = ‖xSiS‖ ^ 2 + γ ^ 2 := by
    have horth : ⟪xSiS, γ • ei⟫_ℝ = 0 := by
      rw [real_inner_smul_right, real_inner_comm]
      have h1 : ⟪ei, xSiS⟫_ℝ = xSiS i := by
        simpa [ei, EuclideanSpace.single] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 xSiS
      rw [h1, hxSiS_i, mul_zero]
    have hnorm_ei : ‖γ • ei‖ ^ 2 = γ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hei1 : ‖ei‖ = 1 := by simp [ei]
      rw [hei1, one_pow, mul_one]
    nth_rw 1 [hxSi_decomp]
    rw [norm_add_sq_real, horth, hnorm_ei]
    ring
  set xHat : EuclideanSpace ℝ V := xSiS + γ • xSa
  have hxHat_supp : ∀ k, k ∉ S → xHat k = 0 := by
    intro k hk
    have h1 : xSiS k = 0 := hxSiS_supp k hk
    have h2 : xSa k = 0 := ridgeMinimizer_eq_zero_of_notMem A ai σ S hk
    simp [xHat, h1, h2]
  have hy_sub_xHat : y - A.toEuclideanLin xHat = γ • RSa + RSi := by
    have hAxSi : A.toEuclideanLin xSi = A.toEuclideanLin xSiS + γ • ai := by
      nth_rw 1 [hxSi_decomp]
      rw [map_add, map_smul]
      rfl
    have hAxHat : A.toEuclideanLin xHat = A.toEuclideanLin xSiS + γ • A.toEuclideanLin xSa := by
      simp [xHat, map_add, map_smul]
    have hdiff : A.toEuclideanLin xSi - A.toEuclideanLin xHat = γ • RSa := by
      rw [hAxSi, hAxHat]
      simp [RSa, smul_sub]
    calc y - A.toEuclideanLin xHat
        = (y - A.toEuclideanLin xSi) + (A.toEuclideanLin xSi - A.toEuclideanLin xHat) := by abel
      _ = RSi + γ • RSa := by rw [hdiff]
      _ = γ • RSa + RSi := add_comm _ _
  have hxHat_var : ∀ w : EuclideanSpace ℝ V, (∀ k, k ∉ S → w k = 0) →
      ⟪A.toEuclideanLin w, y - A.toEuclideanLin xHat⟫_ℝ = σ ^ 2 * ⟪w, xHat⟫_ℝ := by
    intro w hw
    have hw_ins : ∀ k, k ∉ insert i S → w k = 0 :=
      fun k hk ↦ hw k (fun h ↦ hk (Finset.mem_insert_of_mem h))
    have hw_i : w i = 0 := hw i hi
    have hw_ei : ⟪w, ei⟫_ℝ = 0 := by
      rw [real_inner_comm]
      have h1 : ⟪ei, w⟫_ℝ = w i := by
        simpa [ei, EuclideanSpace.single] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 w
      rw [h1, hw_i]
    have h1 := ridgeMinimizer_variational A ai σ S hw
    have h2 := ridgeMinimizer_variational A y σ (insert i S) hw_ins
    have hwxSi : ⟪w, xSi⟫_ℝ = ⟪w, xSiS⟫_ℝ := by
      nth_rw 1 [hxSi_decomp]
      rw [inner_add_right, real_inner_smul_right, hw_ei, mul_zero, add_zero]
    rw [hy_sub_xHat, inner_add_right, real_inner_smul_right]
    change γ * ⟪A.toEuclideanLin w, RSa⟫_ℝ + ⟪A.toEuclideanLin w, RSi⟫_ℝ =
      σ ^ 2 * ⟪w, xSiS + γ • xSa⟫_ℝ
    rw [h1, h2, hwxSi, inner_add_right, real_inner_smul_right]
    ring
  have hloss_xHat : ridgeLoss A y σ (ridgeMinimizer A y σ S) = ridgeLoss A y σ xHat := by
    have hle1 := ridgeLoss_ridgeMinimizer_le A y σ S hxHat_supp
    have hle2 : ridgeLoss A y σ xHat ≤ ridgeLoss A y σ (ridgeMinimizer A y σ S) := by
      rw [ridgeLoss_eq_add_sq_of_variational A y σ hxHat_supp hxHat_var
        (fun k hk ↦ ridgeMinimizer_eq_zero_of_notMem A y σ S hk)]
      have p1 : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (ridgeMinimizer A y σ S - xHat)‖ ^ 2 := by
        positivity
      have p2 : 0 ≤ (σ ^ 2 / 2) * ‖ridgeMinimizer A y σ S - xHat‖ ^ 2 := by positivity
      linarith
    exact le_antisymm hle1 hle2
  have hRSa_RSi : ⟪RSa, RSi⟫_ℝ = σ ^ 2 * γ - σ ^ 2 * ⟪xSa, xSiS⟫_ℝ := by
    have hai_RSi : ⟪ai, RSi⟫_ℝ = σ ^ 2 * γ :=
      ridgeMinimizer_normal_eq A y σ (insert i S) (Finset.mem_insert_self i S)
    have hxSa_ins : ∀ k, k ∉ insert i S → xSa k = 0 :=
      fun k hk ↦ ridgeMinimizer_eq_zero_of_notMem A ai σ S
        (fun h ↦ hk (Finset.mem_insert_of_mem h))
    have hxSa_RSi : ⟪A.toEuclideanLin xSa, RSi⟫_ℝ = σ ^ 2 * ⟪xSa, xSiS⟫_ℝ := by
      have h := ridgeMinimizer_variational A y σ (insert i S) hxSa_ins
      have hxSa_ei : ⟪xSa, ei⟫_ℝ = 0 := by
        rw [real_inner_comm]
        have h1 : ⟪ei, xSa⟫_ℝ = xSa i := by
          simpa [ei, EuclideanSpace.single] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 xSa
        rw [h1, ridgeMinimizer_eq_zero_of_notMem A ai σ S hi]
      have hxSa_xSi : ⟪xSa, xSi⟫_ℝ = ⟪xSa, xSiS⟫_ℝ := by
        nth_rw 1 [hxSi_decomp]
        rw [inner_add_right, real_inner_smul_right, hxSa_ei, mul_zero, add_zero]
      rwa [hxSa_xSi] at h
    calc ⟪RSa, RSi⟫_ℝ = ⟪ai, RSi⟫_ℝ - ⟪A.toEuclideanLin xSa, RSi⟫_ℝ := inner_sub_left _ _ _
      _ = σ ^ 2 * γ - σ ^ 2 * ⟪xSa, xSiS⟫_ℝ := by rw [hai_RSi, hxSa_RSi]
  have hmarg : marginalReturn (ridgeLossGain A y σ) i S = γ ^ 2 * ridgePhi A σ S i := by
    rw [marginalReturn_def, ridgeLossGain_eq_sub_ridgeMinimizer,
      ridgeLossGain_eq_sub_ridgeMinimizer, hloss_xHat]
    have hdiff : (ridgeLoss A y σ 0 - ridgeLoss A y σ xSi) -
        (ridgeLoss A y σ 0 - ridgeLoss A y σ xHat) =
        ridgeLoss A y σ xHat - ridgeLoss A y σ xSi := by ring
    rw [hdiff, ridgeLoss_apply, ridgeLoss_apply, hy_sub_xHat]
    have hn_res : ‖γ • RSa + RSi‖ ^ 2 =
        γ ^ 2 * ‖RSa‖ ^ 2 + 2 * γ * ⟪RSa, RSi⟫_ℝ + ‖RSi‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      ring
    have hn_xHat : ‖xHat‖ ^ 2 =
        ‖xSiS‖ ^ 2 + 2 * γ * ⟪xSa, xSiS⟫_ℝ + γ ^ 2 * ‖xSa‖ ^ 2 := by
      change ‖xSiS + γ • xSa‖ ^ 2 = _
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        real_inner_comm xSiS xSa]
      ring
    change (1 / 2 : ℝ) * ‖γ • RSa + RSi‖ ^ 2 + (σ ^ 2 / 2) * ‖xHat‖ ^ 2 -
      ((1 / 2 : ℝ) * ‖RSi‖ ^ 2 + (σ ^ 2 / 2) * ‖xSi‖ ^ 2) = γ ^ 2 * ridgePhi A σ S i
    rw [hn_res, hn_xHat, hxSi_norm, hRSa_RSi, ridgePhi_apply]
    change (1 / 2 : ℝ) * (γ ^ 2 * ‖RSa‖ ^ 2 + 2 * γ * (σ ^ 2 * γ - σ ^ 2 * ⟪xSa, xSiS⟫_ℝ) +
        ‖RSi‖ ^ 2) + (σ ^ 2 / 2) * (‖xSiS‖ ^ 2 + 2 * γ * ⟪xSa, xSiS⟫_ℝ + γ ^ 2 * ‖xSa‖ ^ 2) -
      ((1 / 2 : ℝ) * ‖RSi‖ ^ 2 + (σ ^ 2 / 2) * (‖xSiS‖ ^ 2 + γ ^ 2)) =
      γ ^ 2 * ((1 / 2 : ℝ) * ‖RSa‖ ^ 2 + (σ ^ 2 / 2) * ‖xSa‖ ^ 2 + σ ^ 2 / 2)
    ring
  have hy_RSa : ⟪y, RSa⟫_ℝ = 2 * γ * ridgePhi A σ S i := by
    have hy_eq : y = A.toEuclideanLin xHat + γ • RSa + RSi := by
      calc y = A.toEuclideanLin xHat + (y - A.toEuclideanLin xHat) := (add_sub_cancel _ _).symm
        _ = A.toEuclideanLin xHat + γ • RSa + RSi := by rw [hy_sub_xHat, add_assoc]
    have hAxHat_RSa : ⟪A.toEuclideanLin xHat, RSa⟫_ℝ =
        σ ^ 2 * ⟪xSiS, xSa⟫_ℝ + γ * σ ^ 2 * ‖xSa‖ ^ 2 := by
      have h := ridgeMinimizer_variational A ai σ S hxHat_supp
      change ⟪A.toEuclideanLin xHat, RSa⟫_ℝ = _
      rw [h]
      change σ ^ 2 * ⟪xSiS + γ • xSa, xSa⟫_ℝ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hRSi_RSa : ⟪RSi, RSa⟫_ℝ = σ ^ 2 * γ - σ ^ 2 * ⟪xSiS, xSa⟫_ℝ := by
      rw [real_inner_comm, hRSa_RSi, real_inner_comm xSa xSiS]
    calc ⟪y, RSa⟫_ℝ
        = ⟪A.toEuclideanLin xHat + γ • RSa + RSi, RSa⟫_ℝ := by nth_rw 1 [hy_eq]
      _ = ⟪A.toEuclideanLin xHat, RSa⟫_ℝ + ⟪γ • RSa, RSa⟫_ℝ + ⟪RSi, RSa⟫_ℝ := by
          rw [inner_add_left, inner_add_left]
      _ = (σ ^ 2 * ⟪xSiS, xSa⟫_ℝ + γ * σ ^ 2 * ‖xSa‖ ^ 2) + γ * ‖RSa‖ ^ 2 +
            (σ ^ 2 * γ - σ ^ 2 * ⟪xSiS, xSa⟫_ℝ) := by
          rw [hAxHat_RSa, hRSi_RSa, real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = 2 * γ * ((1 / 2 : ℝ) * ‖RSa‖ ^ 2 + (σ ^ 2 / 2) * ‖xSa‖ ^ 2 + σ ^ 2 / 2) := by ring
      _ = 2 * γ * ridgePhi A σ S i := rfl
  exact ⟨hmarg, hy_RSa⟩

/-- Closed-form marginal gains of the support-restricted regularized least-squares objective: for
`i ∉ S` and `0 < ridgePhi A σ S i`,
`G(i | S) = (x^{S ∪ {i}}(y)_i) ^ 2 * φ(S, i) = (⟪y, R^S(a_i)⟫ / (2 * √φ(S, i))) ^ 2`. -/
theorem prop_marg_ls {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (σ : ℝ) {S : Finset V} {i : V}
    (hi : i ∉ S) (hphi : 0 < ridgePhi A σ S i) :
    marginalReturn (ridgeLossGain A y σ) i S =
      (ridgeMinimizer A y σ (insert i S) i) ^ 2 * ridgePhi A σ S i ∧
      marginalReturn (ridgeLossGain A y σ) i S =
        (⟪y, matrixCol A i - A.toEuclideanLin (ridgeMinimizer A (matrixCol A i) σ S)⟫_ℝ /
          (2 * Real.sqrt (ridgePhi A σ S i))) ^ 2 := by
  obtain ⟨h1, h2⟩ := marginalReturn_ridgeLossGain_eq_sq_mul_ridgePhi A y σ hi
  refine ⟨h1, ?_⟩
  rw [h1, h2, div_pow, mul_pow 2 (Real.sqrt (ridgePhi A σ S i)), Real.sq_sqrt hphi.le]
  have hne : ridgePhi A σ S i ≠ 0 := hphi.ne'
  field_simp

end MarginalGains

/-! ### 3. Weak DR-Modularity of Noisy Column Selection (Prop. 10, `appendix.tex:352-404`) -/

section ColumnSelectionWDR

/-- Noisy column subset selection objective
`G(S) = ∑ j : V, ridgeLossGain A (matrixCol A j) σ S`. -/
noncomputable def colSelGain {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) (S : Finset V) : ℝ :=
  ∑ j : V, ridgeLossGain A (matrixCol A j) σ S

theorem colSelGain_def {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) :
    colSelGain A σ = fun S ↦ ∑ j : V, ridgeLossGain A (matrixCol A j) σ S :=
  by rfl

theorem colSelGain_apply {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) (S : Finset V) :
    colSelGain A σ S = ∑ j : V, ridgeLossGain A (matrixCol A j) σ S :=
  by rfl

@[simp]
theorem colSelGain_empty {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) :
    colSelGain A σ ∅ = 0 := by
  simp [colSelGain_apply]

/-- `colSelGain A σ` is monotone (non-decreasing) with respect to set inclusion. -/
theorem colSelGain_monotone {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (σ : ℝ) :
    Monotone (colSelGain A σ) := by
  intro S₁ S₂ hS
  rw [colSelGain_apply, colSelGain_apply]
  exact Finset.sum_le_sum fun j _ ↦ ridgeLossGain_monotone A (matrixCol A j) σ hS

private lemma inner_matrixCol_left_eq_transpose {m V : Type*} [Fintype m] [Fintype V]
    [DecidableEq m] [DecidableEq V] (A : Matrix m V ℝ) (j : V) (r : EuclideanSpace ℝ m) :
    ⟪matrixCol A j, r⟫_ℝ = (Aᵀ.toEuclideanLin r) j := by
  rw [PiLp.inner_apply]
  have hrhs : (Aᵀ.toEuclideanLin r) j = ∑ k : m, A k j * r k := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matrixCol_coord]
  change r k * A k j = A k j * r k
  ring

/-- When `0 < ridgePhi A σ S i` and `i ∉ S`, the marginal gain of `colSelGain A σ` equals
`‖Aᵀ R^S(a_i)‖ ^ 2 / (4 * ridgePhi A σ S i)`. -/
theorem marginalReturn_colSelGain_eq {m V : Type*} [Fintype m] [Fintype V] [DecidableEq m]
    [DecidableEq V] (A : Matrix m V ℝ) (σ : ℝ) {S : Finset V} {i : V}
    (hi : i ∉ S) (hphi : 0 < ridgePhi A σ S i) :
    marginalReturn (colSelGain A σ) i S =
      ‖Aᵀ.toEuclideanLin
        (matrixCol A i - A.toEuclideanLin (ridgeMinimizer A (matrixCol A i) σ S))‖ ^ 2 /
        (4 * ridgePhi A σ S i) := by
  set RS := matrixCol A i - A.toEuclideanLin (ridgeMinimizer A (matrixCol A i) σ S)
  have hsum_marg : marginalReturn (colSelGain A σ) i S =
      ∑ j : V, marginalReturn (ridgeLossGain A (matrixCol A j) σ) i S := by
    simp only [marginalReturn_def, colSelGain_apply, ← Finset.sum_sub_distrib]
  rw [hsum_marg]
  have hterm : ∀ j : V, marginalReturn (ridgeLossGain A (matrixCol A j) σ) i S =
      ((Aᵀ.toEuclideanLin RS) j) ^ 2 / (4 * ridgePhi A σ S i) := by
    intro j
    rw [(prop_marg_ls A (matrixCol A j) σ hi hphi).2, inner_matrixCol_left_eq_transpose,
      div_pow, mul_pow 2 (Real.sqrt (ridgePhi A σ S i)), Real.sq_sqrt hphi.le]
    ring
  simp_rw [hterm, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]

private lemma exists_eigenvalue_eq_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hH : A.IsHermitian) (k : Fin (Fintype.card V)) :
    ∃ j : V, hH.eigenvalues j = hH.eigenvalues₀ k := by
  have hmem : (RCLike.ofReal (hH.eigenvalues₀ k) : ℝ) ∈ A.charpoly.roots := by
    rw [hH.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
  rw [hH.roots_charpoly_eq_eigenvalues] at hmem
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  exact ⟨j, by simpa using hj⟩

private lemma posDef_eigenvalues₀_pos {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosDef) (k : Fin (Fintype.card V)) :
    0 < hA.isHermitian.eigenvalues₀ k := by
  obtain ⟨j, hj⟩ := exists_eigenvalue_eq_eigenvalues₀ hA.isHermitian k
  rw [← hj]
  exact hA.eigenvalues_pos j

/-- Sharp marginal sandwich and `(β, β)`-weak DR-modularity for noisy column subset selection
on a symmetric positive-definite matrix `A : Matrix V V ℝ`: `colSelGain A σ` is non-decreasing
and `(β, β)`-weakly DR-modular with
`β = λ_min(A) ^ 4 / (λ_max(A) ^ 2 * (λ_min(A) ^ 2 + σ ^ 2))`, strictly strengthening
Proposition 10 (`appendix.tex:352-404`). -/
theorem prop_col_sel_wdr_mod_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.PosDef) (σ : ℝ) :
    let lamMax := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMin := hA.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let β := lamMin ^ 4 / (lamMax ^ 2 * (lamMin ^ 2 + σ ^ 2))
    Monotone (colSelGain A σ) ∧
      IsWeaklyDRModular (colSelGain A σ) β β ∧
      ∀ ⦃S : Finset V⦄ ⦃i : V⦄, i ∉ S →
        (1 / 2 : ℝ) * (lamMin ^ 4 / (lamMin ^ 2 + σ ^ 2)) ≤
            marginalReturn (colSelGain A σ) i S ∧
          marginalReturn (colSelGain A σ) i S ≤ (1 / 2 : ℝ) * lamMax ^ 2 := by
  dsimp only
  set lamMax := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMin := hA.isHermitian.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set β := lamMin ^ 4 / (lamMax ^ 2 * (lamMin ^ 2 + σ ^ 2))
  have hlamMin_pos : 0 < lamMin := posDef_eigenvalues₀_pos hA _
  have hlamMax_pos : 0 < lamMax := posDef_eigenvalues₀_pos hA _
  have hβ_pos : 0 < β := by positivity
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hbounds : ∀ ⦃S : Finset V⦄ ⦃i : V⦄, i ∉ S →
      (1 / 2 : ℝ) * (lamMin ^ 4 / (lamMin ^ 2 + σ ^ 2)) ≤
          marginalReturn (colSelGain A σ) i S ∧
        marginalReturn (colSelGain A σ) i S ≤ (1 / 2 : ℝ) * lamMax ^ 2 := by
    intro S i hi
    set ai := matrixCol A i
    set xS := ridgeMinimizer A ai σ S
    set RS := ai - A.toEuclideanLin xS
    set ei : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single i 1)
    set v : EuclideanSpace ℝ V := xS - ei
    have hxS_i : xS i = 0 := ridgeMinimizer_eq_zero_of_notMem A ai σ S hi
    have hv_norm_sq : ‖v‖ ^ 2 = ‖xS‖ ^ 2 + 1 := by
      have horth : ⟪xS, ei⟫_ℝ = 0 := by
        rw [real_inner_comm]
        have h1 : ⟪ei, xS⟫_ℝ = xS i := by
          simpa [ei, EuclideanSpace.single] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 xS
        rw [h1, hxS_i]
      have hei_norm : ‖ei‖ = 1 := by simp [ei]
      rw [norm_sub_sq_real, horth, hei_norm]
      ring
    have hAv : A.toEuclideanLin v = -RS := by
      simp [v, RS, ai, ei, matrixCol_apply_vec, map_sub]
    have hRS_ge_v : lamMin * ‖v‖ ≤ ‖RS‖ := by
      have h1 := hA.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin v
      rwa [hAv, norm_neg] at h1
    have hv_ge_one : 1 ≤ ‖v‖ := by
      have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [hv_norm_sq]
        have : 0 ≤ ‖xS‖ ^ 2 := sq_nonneg _
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    have hRS_pos : 0 < ‖RS‖ :=
      lt_of_lt_of_le (mul_pos hlamMin_pos (lt_of_lt_of_le zero_lt_one hv_ge_one)) hRS_ge_v
    have hphi_pos : 0 < ridgePhi A σ S i := by
      rw [ridgePhi_apply]
      change 0 < (1 / 2 : ℝ) * ‖RS‖ ^ 2 + (σ ^ 2 / 2) * ‖xS‖ ^ 2 + σ ^ 2 / 2
      have h1 : 0 < (1 / 2 : ℝ) * ‖RS‖ ^ 2 := by positivity
      have h2 : 0 ≤ (σ ^ 2 / 2) * ‖xS‖ ^ 2 + σ ^ 2 / 2 := by positivity
      linarith
    have hmarg_eq := marginalReturn_colSelGain_eq A σ hi hphi_pos
    rw [hAt] at hmarg_eq
    change (1 / 2 : ℝ) * (lamMin ^ 4 / (lamMin ^ 2 + σ ^ 2)) ≤
        marginalReturn (colSelGain A σ) i S ∧
      marginalReturn (colSelGain A σ) i S ≤ (1 / 2 : ℝ) * lamMax ^ 2
    rw [hmarg_eq]
    change (1 / 2 : ℝ) * (lamMin ^ 4 / (lamMin ^ 2 + σ ^ 2)) ≤
        ‖A.toEuclideanLin RS‖ ^ 2 / (4 * ridgePhi A σ S i) ∧
      ‖A.toEuclideanLin RS‖ ^ 2 / (4 * ridgePhi A σ S i) ≤ (1 / 2 : ℝ) * lamMax ^ 2
    constructor
    · have hARS_lo : lamMin ^ 2 * ‖RS‖ ^ 2 ≤ ‖A.toEuclideanLin RS‖ ^ 2 := by
        have h1 := hA.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin RS
        have h2 := mul_self_le_mul_self (by positivity) h1
        nlinarith
      have hv_sq_le : lamMin ^ 2 * (‖xS‖ ^ 2 + 1) ≤ ‖RS‖ ^ 2 := by
        have h2 := mul_self_le_mul_self (by positivity) hRS_ge_v
        nlinarith [hv_norm_sq]
      have hphi_ub : 4 * ridgePhi A σ S i * lamMin ^ 2 ≤
          2 * (lamMin ^ 2 + σ ^ 2) * ‖RS‖ ^ 2 := by
        rw [ridgePhi_apply]
        change 4 * ((1 / 2 : ℝ) * ‖RS‖ ^ 2 + (σ ^ 2 / 2) * ‖xS‖ ^ 2 + σ ^ 2 / 2) * lamMin ^ 2 ≤
          2 * (lamMin ^ 2 + σ ^ 2) * ‖RS‖ ^ 2
        have hmul := mul_le_mul_of_nonneg_left hv_sq_le (sq_nonneg σ)
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      have h1 : (1 / 2 : ℝ) * (lamMin ^ 4 / (lamMin ^ 2 + σ ^ 2)) *
          (4 * ridgePhi A σ S i) * (lamMin ^ 2 + σ ^ 2) =
          (1 / 2 : ℝ) * lamMin ^ 2 * (4 * ridgePhi A σ S i * lamMin ^ 2) := by
        have hne : lamMin ^ 2 + σ ^ 2 ≠ 0 := by positivity
        field_simp
      have h2 : (1 / 2 : ℝ) * lamMin ^ 2 * (4 * ridgePhi A σ S i * lamMin ^ 2) ≤
          ‖A.toEuclideanLin RS‖ ^ 2 * (lamMin ^ 2 + σ ^ 2) := by
        calc (1 / 2 : ℝ) * lamMin ^ 2 * (4 * ridgePhi A σ S i * lamMin ^ 2)
            ≤ (1 / 2 : ℝ) * lamMin ^ 2 * (2 * (lamMin ^ 2 + σ ^ 2) * ‖RS‖ ^ 2) := by gcongr
          _ = (lamMin ^ 2 * ‖RS‖ ^ 2) * (lamMin ^ 2 + σ ^ 2) := by ring
          _ ≤ ‖A.toEuclideanLin RS‖ ^ 2 * (lamMin ^ 2 + σ ^ 2) := by gcongr
      exact le_of_mul_le_mul_right (h1.trans_le h2) (by positivity)
    · have hARS_hi : ‖A.toEuclideanLin RS‖ ^ 2 ≤ lamMax ^ 2 * ‖RS‖ ^ 2 := by
        have h1 := hA.posSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm RS
        have h2 := mul_self_le_mul_self (norm_nonneg _) h1
        nlinarith
      have hphi_lb : 2 * ‖RS‖ ^ 2 ≤ 4 * ridgePhi A σ S i := by
        rw [ridgePhi_apply]
        change 2 * ‖RS‖ ^ 2 ≤ 4 * ((1 / 2 : ℝ) * ‖RS‖ ^ 2 + (σ ^ 2 / 2) * ‖xS‖ ^ 2 + σ ^ 2 / 2)
        have h1 : 0 ≤ (σ ^ 2 / 2) * ‖xS‖ ^ 2 + σ ^ 2 / 2 := by positivity
        linarith
      rw [div_le_iff₀ (by positivity)]
      calc ‖A.toEuclideanLin RS‖ ^ 2 ≤ lamMax ^ 2 * ‖RS‖ ^ 2 := hARS_hi
        _ = (1 / 2 : ℝ) * lamMax ^ 2 * (2 * ‖RS‖ ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * lamMax ^ 2 * (4 * ridgePhi A σ S i) := by gcongr
  have hwdr : IsWeaklyDRModular (colSelGain A σ) β β := by
    rw [isWeaklyDRModular_iff, isWeaklyDRSubmodular_iff, isWeaklyDRSupermodular_iff]
    have hβ_mul : β * ((1 / 2 : ℝ) * lamMax ^ 2) =
        (1 / 2 : ℝ) * (lamMin ^ 4 / (lamMin ^ 2 + σ ^ 2)) := by
      dsimp only [β]
      have hne1 : lamMax ^ 2 ≠ 0 := by positivity
      have hne2 : lamMin ^ 2 + σ ^ 2 ≠ 0 := by positivity
      field_simp
    refine ⟨⟨hβ_pos, fun S₁ S₂ i hS hiS₂ ↦ ?_⟩, ⟨hβ_pos, fun S₁ S₂ i hS hiS₂ ↦ ?_⟩⟩
    · have hiS₁ : i ∉ S₁ := fun h ↦ hiS₂ (hS h)
      calc β * marginalReturn (colSelGain A σ) i S₂
          ≤ β * ((1 / 2 : ℝ) * lamMax ^ 2) :=
            mul_le_mul_of_nonneg_left (hbounds hiS₂).2 hβ_pos.le
        _ = (1 / 2 : ℝ) * (lamMin ^ 4 / (lamMin ^ 2 + σ ^ 2)) := hβ_mul
        _ ≤ marginalReturn (colSelGain A σ) i S₁ := (hbounds hiS₁).1
    · have hiS₁ : i ∉ S₁ := fun h ↦ hiS₂ (hS h)
      calc β * marginalReturn (colSelGain A σ) i S₁
          ≤ β * ((1 / 2 : ℝ) * lamMax ^ 2) :=
            mul_le_mul_of_nonneg_left (hbounds hiS₁).2 hβ_pos.le
        _ = (1 / 2 : ℝ) * (lamMin ^ 4 / (lamMin ^ 2 + σ ^ 2)) := hβ_mul
        _ ≤ marginalReturn (colSelGain A σ) i S₂ := (hbounds hiS₂).1
  exact ⟨colSelGain_monotone A σ, hwdr, hbounds⟩

/-- Noiseless (`σ = 0`) specialization of `prop_col_sel_wdr_mod_repaired`: `colSelGain A 0` is
non-decreasing and `(1 / κ(A) ^ 2, 1 / κ(A) ^ 2)`-weakly DR-modular with condition number
`κ(A) = λ_max(A) / λ_min(A)`. -/
theorem prop_col_sel_wdr_mod_noiseless {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.PosDef) :
    let lamMax := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMin := hA.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let κ := lamMax / lamMin
    Monotone (colSelGain A 0) ∧ IsWeaklyDRModular (colSelGain A 0) (1 / κ ^ 2) (1 / κ ^ 2) := by
  dsimp only
  obtain ⟨hmono, hwdr, -⟩ := prop_col_sel_wdr_mod_repaired hA 0
  set lamMax := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMin := hA.isHermitian.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamMin_pos : 0 < lamMin := posDef_eigenvalues₀_pos hA _
  have hlamMax_pos : 0 < lamMax := posDef_eigenvalues₀_pos hA _
  have hβ_eq : lamMin ^ 4 / (lamMax ^ 2 * (lamMin ^ 2 + 0 ^ 2)) = 1 / (lamMax / lamMin) ^ 2 := by
    have h1 : lamMin ≠ 0 := hlamMin_pos.ne'
    have h2 : lamMax ≠ 0 := hlamMax_pos.ne'
    field_simp
    ring
  rw [hβ_eq] at hwdr
  exact ⟨hmono, hwdr⟩

end ColumnSelectionWDR

/-! ### 4. Counterexample to the Un-Squared Noise Factor (`appendix.tex:397`) -/

section Counterexample

private noncomputable def cexHouseholder : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![7 / 9, -4 / 9, -4 / 9], ![-4 / 9, 1 / 9, -8 / 9], ![-4 / 9, -8 / 9, 1 / 9]]

private noncomputable def cexDiag : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1 / 50, 1 / 100, 1]

private noncomputable def cexMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  cexHouseholder * cexDiag * cexHouseholder

private lemma cexHouseholder_transpose : cexHouseholderᵀ = cexHouseholder := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cexHouseholder]

private lemma cexHouseholder_mul_self : cexHouseholder * cexHouseholder = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cexHouseholder, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma cexMatrix_entries :
    cexMatrix = Matrix.of
      ![![857 / 4050, 157 / 405, -106 / 2025],
        ![157 / 405, 6433 / 8100, -194 / 2025],
        ![-106 / 2025, -194 / 2025, 49 / 2025]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cexMatrix, cexHouseholder, cexDiag, Matrix.mul_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_three] <;> norm_num

private lemma cexHouseholder_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖cexHouseholder.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [cexHouseholder, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma cexMatrix_quad (x : EuclideanSpace ℝ (Fin 3)) :
    let w := cexHouseholder.toEuclideanLin x
    ⟪x, cexMatrix.toEuclideanLin x⟫_ℝ =
      (1 / 50 : ℝ) * (w 0) ^ 2 + (1 / 100 : ℝ) * (w 1) ^ 2 + (w 2) ^ 2 := by
  intro w
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [w, cexMatrix_entries, cexHouseholder, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

private lemma cexMatrix_posDef : cexMatrix.PosDef := by
  have hD : cexDiag.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hU_conj : cexHouseholderᴴ = cexHouseholder := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, cexHouseholder_transpose]
  have hU_inj : Function.Injective cexHouseholder.mulVec := by
    intro u v huv
    calc u = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec u := (Matrix.one_mulVec u).symm
      _ = (cexHouseholder * cexHouseholder).mulVec u := by rw [cexHouseholder_mul_self]
      _ = cexHouseholder.mulVec (cexHouseholder.mulVec u) :=
          (Matrix.mulVec_mulVec u cexHouseholder cexHouseholder).symm
      _ = cexHouseholder.mulVec (cexHouseholder.mulVec v) := by rw [huv]
      _ = (cexHouseholder * cexHouseholder).mulVec v :=
          Matrix.mulVec_mulVec v cexHouseholder cexHouseholder
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v := by rw [cexHouseholder_mul_self]
      _ = v := Matrix.one_mulVec v
  have h := hD.conjTranspose_mul_mul_same hU_inj
  rwa [hU_conj] at h

private lemma cexMatrix_eigenvalues :
    cexMatrix_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 ∧
      cexMatrix_posDef.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 / 100 := by
  set hH := cexMatrix_posDef.isHermitian
  have hsand : ∀ x : EuclideanSpace ℝ (Fin 3),
      (1 / 100 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, cexMatrix.toEuclideanLin x⟫_ℝ ∧
        ⟪x, cexMatrix.toEuclideanLin x⟫_ℝ ≤ 1 * ‖x‖ ^ 2 := by
    intro x
    set w := cexHouseholder.toEuclideanLin x
    have hq : ⟪x, cexMatrix.toEuclideanLin x⟫_ℝ =
        (1 / 50 : ℝ) * (w 0) ^ 2 + (1 / 100 : ℝ) * (w 1) ^ 2 + (w 2) ^ 2 := cexMatrix_quad x
    have hn : ‖x‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
      rw [← cexHouseholder_norm_sq x, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [hq, hn]
    constructor <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have heig_bounds : ∀ j : Fin 3,
      (1 / 100 : ℝ) ≤ hH.eigenvalues j ∧ hH.eigenvalues j ≤ 1 := by
    intro j
    have hb_norm : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.norm_eq_one j
    have heq : hH.eigenvalues j =
        ⟪hH.eigenvectorBasis j, cexMatrix.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℝ := by
      rw [hH.eigenvalues_eq j]
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct_comm]
    obtain ⟨hlo, hhi⟩ := hsand (hH.eigenvectorBasis j)
    rw [hb_norm, ← heq] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hmax_le : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 := by
    obtain ⟨j, hj⟩ := exists_eigenvalue_eq_eigenvalues₀ hH ⟨0, Fintype.card_pos⟩
    exact hj ▸ (heig_bounds j).2
  have hmin_ge : (1 / 100 : ℝ) ≤ hH.eigenvalues₀
      ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    obtain ⟨j, hj⟩ := exists_eigenvalue_eq_eigenvalues₀ hH _
    exact hj ▸ (heig_bounds j).1
  set u₁ : EuclideanSpace ℝ (Fin 3) := cexHouseholder.toEuclideanLin (EuclideanSpace.single 1 1)
  set u₂ : EuclideanSpace ℝ (Fin 3) := cexHouseholder.toEuclideanLin (EuclideanSpace.single 2 1)
  have hu₁_norm : ‖u₁‖ ^ 2 = 1 := by rw [cexHouseholder_norm_sq]; simp
  have hu₂_norm : ‖u₂‖ ^ 2 = 1 := by rw [cexHouseholder_norm_sq]; simp
  have hUu₁ : cexHouseholder.toEuclideanLin u₁ = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;>
      simp [u₁, cexHouseholder, EuclideanSpace.single, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three] <;> norm_num
  have hUu₂ : cexHouseholder.toEuclideanLin u₂ = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;>
      simp [u₂, cexHouseholder, EuclideanSpace.single, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three] <;> norm_num
  have hAu₁ : ⟪u₁, cexMatrix.toEuclideanLin u₁⟫_ℝ = 1 / 100 := by
    have hq := cexMatrix_quad u₁; dsimp only at hq; rw [hUu₁] at hq
    simpa [EuclideanSpace.single] using hq
  have hAu₂ : ⟪u₂, cexMatrix.toEuclideanLin u₂⟫_ℝ = 1 := by
    have hq := cexMatrix_quad u₂; dsimp only at hq; rw [hUu₂] at hq
    simpa [EuclideanSpace.single] using hq
  have hmin_le : hH.eigenvalues₀
      ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ 1 / 100 := by
    have hlo := hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin u₁
    rwa [hu₁_norm, hAu₁, mul_one] at hlo
  have hmax_ge : 1 ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hhi := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq u₂
    rwa [hu₂_norm, hAu₂, mul_one] at hhi
  exact ⟨le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge⟩

/-- Explicit `3 × 3` symmetric positive-definite counterexample on `Fin 3` showing that when
`σ > 0` and `λ_min(A) < 1`, the un-squared noise parameter
`β_unsquared = (λ_min(A) / (σ ^ 2 + λ_min(A))) ^ 2 * (1 / κ(A) ^ 2)` (from an earlier preprint
revision and the isolated mid-proof typo at `appendix.tex:397`) violates weak DR-supermodularity
(`G(2 | {0, 1}) < β_unsquared * G(2 | ∅)`), hence violates `(β_unsquared, β_unsquared)`-weak
DR-modularity. -/
theorem prop_col_sel_wdr_mod_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef) (σ : ℝ),
      0 < σ ∧
      let lamMax := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
      let lamMin := hA.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let κ := lamMax / lamMin
      let βPaper := (lamMin / (σ ^ 2 + lamMin)) ^ 2 * (1 / κ ^ 2)
      lamMax = 1 ∧ lamMin = 1 / 100 ∧ σ ^ 2 = 1 / 1000 ∧
        marginalReturn (colSelGain A σ) 2 {0, 1} <
          βPaper * marginalReturn (colSelGain A σ) 2 ∅ ∧
        ¬ IsWeaklyDRSupermodular (colSelGain A σ) βPaper ∧
        ¬ IsWeaklyDRModular (colSelGain A σ) βPaper βPaper := by
  set σ : ℝ := Real.sqrt (1 / 1000)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hσ_sq : σ ^ 2 = 1 / 1000 := Real.sq_sqrt (by norm_num)
  refine ⟨cexMatrix, cexMatrix_posDef, σ, hσ_pos, ?_⟩
  dsimp only
  set lamMax := cexMatrix_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMin := cexMatrix_posDef.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set βPaper := (lamMin / (σ ^ 2 + lamMin)) ^ 2 * (1 / (lamMax / lamMin) ^ 2)
  obtain ⟨hmax, hmin⟩ := cexMatrix_eigenvalues
  have hAt : cexMatrixᵀ = cexMatrix := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using cexMatrix_posDef.isHermitian.eq
  have h2_not_empty : (2 : Fin 3) ∉ (∅ : Finset (Fin 3)) := Finset.notMem_empty 2
  have hphi_empty : ridgePhi cexMatrix σ ∅ 2 = 1823 / 270000 := by
    rw [ridgePhi_apply, ridgeMinimizer_empty, map_zero, sub_zero, norm_zero, hσ_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [matrixCol_coord, cexMatrix_entries, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hmarg_empty : marginalReturn (colSelGain cexMatrix σ) 2 ∅ = 104167 / 227875 := by
    rw [marginalReturn_colSelGain_eq cexMatrix σ h2_not_empty (by rw [hphi_empty]; norm_num),
      hAt, hphi_empty, ridgeMinimizer_empty, map_zero, sub_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, matrixCol_coord, cexMatrix_entries, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h2_not_01 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  set x01 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-3032 / 23227, -1384 / 23227, 0]
  have hx01_supp : ∀ k : Fin 3, k ∉ ({0, 1} : Finset (Fin 3)) → x01 k = 0 := by
    intro k hk
    fin_cases k
    · exact False.elim (hk (by simp))
    · exact False.elim (hk (by simp))
    · rfl
  have hx01_norm_eq : ∀ j ∈ ({0, 1} : Finset (Fin 3)),
      ⟪cexMatrix.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)),
        matrixCol cexMatrix 2 - cexMatrix.toEuclideanLin x01⟫_ℝ = σ ^ 2 * x01 j := by
    intro j hj
    rw [hσ_sq, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j
    · simp only [x01, matrixCol_coord, cexMatrix_entries, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
        conj_trivial, PiLp.sub_apply]
      norm_num [Pi.single_apply]
    · simp only [x01, matrixCol_coord, cexMatrix_entries, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
        conj_trivial, PiLp.sub_apply]
      norm_num [Pi.single_apply]
    · exact False.elim (h2_not_01 hj)
  have hmin_01 : ridgeMinimizer cexMatrix (matrixCol cexMatrix 2) σ {0, 1} = x01 :=
    (eq_ridgeMinimizer_of_normal_eq_of_posDef cexMatrix_posDef _ σ hx01_supp hx01_norm_eq).symm
  have hphi_01 : ridgePhi cexMatrix σ {0, 1} 2 = 27027 / 46454000 := by
    rw [ridgePhi_apply, hmin_01, hσ_sq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [x01, PiLp.sub_apply, matrixCol_coord, cexMatrix_entries, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hmarg_01 : marginalReturn (colSelGain cexMatrix σ) 2 {0, 1} = 11828 / 581255675 := by
    rw [marginalReturn_colSelGain_eq cexMatrix σ h2_not_01 (by rw [hphi_01]; norm_num),
      hAt, hphi_01, hmin_01, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [x01, PiLp.sub_apply, matrixCol_coord, cexMatrix_entries, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hlt : marginalReturn (colSelGain cexMatrix σ) 2 {0, 1} <
      βPaper * marginalReturn (colSelGain cexMatrix σ) 2 ∅ := by
    dsimp only [βPaper, lamMax, lamMin]
    rw [hmax, hmin, hσ_sq, hmarg_01, hmarg_empty]
    norm_num
  have hnot_sup : ¬ IsWeaklyDRSupermodular (colSelGain cexMatrix σ) βPaper := by
    intro hsup
    have hle := hsup.apply (Finset.empty_subset {0, 1}) h2_not_01
    linarith
  exact ⟨hmax, hmin, hσ_sq, hlt, hnot_sup, fun hmod ↦ hnot_sup hmod.supermodular⟩

end Counterexample

end Papers.arxiv_1905_12145
