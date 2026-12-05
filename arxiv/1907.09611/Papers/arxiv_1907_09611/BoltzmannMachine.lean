module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_1907_09611.SpinPseudolikelihood

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw

/-!
# Fully visible Boltzmann machines (`section:boltzmann`, `theorem:boltzmann`)

Formalizes §7.3 (`section:boltzmann`, `equation:boltzmann`, `theorem:boltzmann`) of Jeffrey W.
Miller, *Asymptotic normality, concentration, and coverage of generalized posteriors*
(`arXiv:1907.09611`, v2), under standard Lean axioms: parameter packing (`boltzmannDim`,
`boltzmannParamEquiv`, `boltzmannTheta`, `boltzmannBias`, `boltzmannMat`), neighborhood features
(`boltzmannFeature`), Gibbs conditional factorization (`boltzmann_condProb_eq`),
`theorem:boltzmann` and its BvM/Laplace corollary, and a 2-node i.i.d. Rademacher witness.

## Source correspondence
* `section:boltzmann`, `equation:boltzmann`, `theorem:boltzmann` (`arXiv:1907.09611v2`).

## Formalization Notes
None.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Boltzmann parameter packing and neighborhood features -/

/-- Parameter dimension `D(d) = d + d * (d - 1) / 2` for a `d`-node Boltzmann machine. -/
def boltzmannDim (d : ℕ) : ℕ := d + d * (d - 1) / 2
theorem boltzmannDim_def (d : ℕ) : boltzmannDim d = d + d * (d - 1) / 2 := by rfl
theorem boltzmannDim_two : boltzmannDim 2 = 3 := by decide

private lemma card_strictUpperPairs (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d * (d - 1) / 2 := by
  let e : {p : Fin d × Fin d // p.1 < p.2} ≃ Σ k : Fin d, Fin k.val :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
      invFun := fun q ↦ ⟨(⟨q.2.val, Nat.lt_trans q.2.isLt q.1.isLt⟩, q.1), q.2.isLt⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) d, Finset.sum_range_id]

/-- Canonical equivalence `Fin d ⊕ {p : Fin d × Fin d // p.1 < p.2} ≃ Fin (boltzmannDim d)`. -/
def boltzmannParamEquiv (d : ℕ) : Fin d ⊕ {p : Fin d × Fin d // p.1 < p.2} ≃
    Fin (boltzmannDim d) := Fintype.equivFinOfCardEq (by
  rw [Fintype.card_sum, Fintype.card_fin, card_strictUpperPairs, boltzmannDim_def])

/-- Pack `(A, b)` into `θ(A, b) ∈ EuclideanSpace ℝ (Fin (boltzmannDim d))`. -/
def boltzmannTheta {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (boltzmannDim d)) :=
  WithLp.toLp 2 fun r : Fin (boltzmannDim d) ↦ Sum.elim b
    (fun p : {p : Fin d × Fin d // p.1 < p.2} ↦ A p.1.1 p.1.2) ((boltzmannParamEquiv d).symm r)
theorem boltzmannTheta_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    boltzmannTheta A b = WithLp.toLp 2 fun r : Fin (boltzmannDim d) ↦ Sum.elim b
      (fun p : {p : Fin d × Fin d // p.1 < p.2} ↦ A p.1.1 p.1.2)
      ((boltzmannParamEquiv d).symm r) := by rfl
@[simp, grind =] theorem boltzmannTheta_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (r : Fin (boltzmannDim d)) : boltzmannTheta A b r = Sum.elim b
      (fun p : {p : Fin d × Fin d // p.1 < p.2} ↦ A p.1.1 p.1.2)
      ((boltzmannParamEquiv d).symm r) := by rfl

/-- Extract the bias vector `b ∈ ℝ^d` from `θ ∈ EuclideanSpace ℝ (Fin (boltzmannDim d))`. -/
def boltzmannBias {d : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) : Fin d → ℝ :=
  fun j ↦ θ (boltzmannParamEquiv d (Sum.inl j))
theorem boltzmannBias_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) :
    boltzmannBias θ = fun j ↦ θ (boltzmannParamEquiv d (Sum.inl j)) := by rfl
@[simp, grind =] theorem boltzmannBias_apply {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) (j : Fin d) :
    boltzmannBias θ j = θ (boltzmannParamEquiv d (Sum.inl j)) := by rfl

/-- Extract the strictly upper-triangular matrix `A ∈ ℝ^{d × d}` from `θ`. -/
def boltzmannMat {d : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ if h : j < k then θ (boltzmannParamEquiv d (Sum.inr ⟨(j, k), h⟩)) else 0
theorem boltzmannMat_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) :
    boltzmannMat θ = Matrix.of fun j k ↦
      if h : j < k then θ (boltzmannParamEquiv d (Sum.inr ⟨(j, k), h⟩)) else 0 := by rfl
@[simp, grind =] theorem boltzmannMat_apply {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) (j k : Fin d) : boltzmannMat θ j k =
      if h : j < k then θ (boltzmannParamEquiv d (Sum.inr ⟨(j, k), h⟩)) else 0 := by rfl

/-- Entries of `boltzmannMat θ` on or below the diagonal vanish. -/
theorem boltzmannMat_strictUpper {d : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim d)))
    (j k : Fin d) (h : ¬ j < k) : boltzmannMat θ j k = 0 := by
  rw [boltzmannMat_apply, dite_eq_right_iff]; exact fun h' ↦ absurd h' h

/-- Round-trip recovery `boltzmannTheta (boltzmannMat θ) (boltzmannBias θ) = θ`. -/
theorem boltzmannTheta_boltzmannMat_bias {d : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) :
    boltzmannTheta (boltzmannMat θ) (boltzmannBias θ) = θ := by
  ext r; rw [boltzmannTheta_apply]
  rcases h : (boltzmannParamEquiv d).symm r with j | ⟨⟨j, k⟩, hjk⟩
  · simpa [boltzmannBias_apply] using congrArg θ (by rw [← h, Equiv.apply_symm_apply])
  · simpa [boltzmannMat_apply, hjk] using congrArg θ (by rw [← h, Equiv.apply_symm_apply])

/-- Recovery `boltzmannMat (boltzmannTheta A b) = A` when `A` is strictly upper triangular. -/
theorem boltzmannMat_boltzmannTheta {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j k, ¬ j < k → A j k = 0) (b : Fin d → ℝ) :
    boltzmannMat (boltzmannTheta A b) = A := by
  ext j k; rw [boltzmannMat_apply]
  split_ifs with hjk <;> [simp [boltzmannTheta_apply]; exact (hA j k hjk).symm]

/-- Recovery `boltzmannBias (boltzmannTheta A b) = b`. -/
theorem boltzmannBias_boltzmannTheta {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    boltzmannBias (boltzmannTheta A b) = b := by
  ext j; rw [boltzmannBias_apply, boltzmannTheta_apply, Equiv.symm_apply_apply, Sum.elim_inl]

/-- Neighborhood feature map `φ_j(y) ∈ {-1, 0, 1}^{boltzmannDim d}`: `1` at bias index `j`,
`y l` at `(j, l)` (`j < l`), `y k` at `(k, j)` (`k < j`), and `0` elsewhere. -/
def boltzmannFeature (d : ℕ) (j : Fin d) (y : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (boltzmannDim d)) :=
  WithLp.toLp 2 fun r : Fin (boltzmannDim d) ↦ Sum.elim (fun k ↦ if k = j then (1 : ℝ) else 0)
    (fun p : {p : Fin d × Fin d // p.1 < p.2} ↦
      if p.1.1 = j then y p.1.2 else if p.1.2 = j then y p.1.1 else 0)
    ((boltzmannParamEquiv d).symm r)
theorem boltzmannFeature_def (d : ℕ) (j : Fin d) (y : Fin d → ℝ) :
    boltzmannFeature d j y = WithLp.toLp 2 fun r : Fin (boltzmannDim d) ↦
      Sum.elim (fun k ↦ if k = j then (1 : ℝ) else 0) (fun p : {p : Fin d × Fin d // p.1 < p.2} ↦
        if p.1.1 = j then y p.1.2 else if p.1.2 = j then y p.1.1 else 0)
      ((boltzmannParamEquiv d).symm r) := by rfl
@[simp, grind =] theorem boltzmannFeature_apply (d : ℕ) (j : Fin d) (y : Fin d → ℝ)
    (r : Fin (boltzmannDim d)) : boltzmannFeature d j y r =
      Sum.elim (fun k ↦ if k = j then (1 : ℝ) else 0) (fun p : {p : Fin d × Fin d // p.1 < p.2} ↦
        if p.1.1 = j then y p.1.2 else if p.1.2 = j then y p.1.1 else 0)
      ((boltzmannParamEquiv d).symm r) := by rfl

/-- When `y ∈ {-1, 1}^d`, every entry of `boltzmannFeature d j y` lies in `{-1, 0, 1}`. -/
theorem boltzmannFeature_mem_ternary {d : ℕ} (j : Fin d) {y : Fin d → ℝ}
    (hy : ∀ k, y k = -1 ∨ y k = 1) (r : Fin (boltzmannDim d)) :
    boltzmannFeature d j y r ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [boltzmannFeature_apply]; rcases (boltzmannParamEquiv d).symm r with k | p
  · simp only [Sum.elim_inl]; split_ifs <;> simp
  · simp only [Sum.elim_inr]; split_ifs <;>
      [rcases hy p.1.2 with h | h <;> simp [h]; rcases hy p.1.1 with h | h <;> simp [h]; simp]

/-- Componentwise bound `|boltzmannFeature d j y r| ≤ 1` for `y ∈ {-1, 1}^d`. -/
theorem abs_boltzmannFeature_apply_le {d : ℕ} (j : Fin d) {y : Fin d → ℝ}
    (hy : ∀ k, y k = -1 ∨ y k = 1) (r : Fin (boltzmannDim d)) :
    |boltzmannFeature d j y r| ≤ 1 := by
  rcases boltzmannFeature_mem_ternary j hy r with h | h | h <;> rw [h] <;> norm_num

/-- Euclidean norm bound `‖boltzmannFeature d j y‖ ≤ √(boltzmannDim d)` for `y ∈ {-1, 1}^d`. -/
theorem norm_boltzmannFeature_le {d : ℕ} (j : Fin d) {y : Fin d → ℝ}
    (hy : ∀ k, y k = -1 ∨ y k = 1) : ‖boltzmannFeature d j y‖ ≤ Real.sqrt (boltzmannDim d) := by
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt <|
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun r _ ↦ ?_).trans_eq (by simp)
  simpa [Real.norm_eq_abs, ← sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_boltzmannFeature_apply_le j hy r) 2

/-- `boltzmannFeature d j y` does not depend on the `j`-th coordinate `y j`. -/
theorem boltzmannFeature_update_self (d : ℕ) (j : Fin d) (y : Fin d → ℝ) (y' : ℝ) :
    boltzmannFeature d j (Function.update y j y') = boltzmannFeature d j y := by
  ext r; rw [boltzmannFeature_apply, boltzmannFeature_apply]
  rcases (boltzmannParamEquiv d).symm r with k | p
  · rfl
  · simp only [Sum.elim_inr]; split_ifs with h1 h2 <;>
      [rw [Function.update_of_ne (ne_of_gt (h1 ▸ p.2))];
       rw [Function.update_of_ne (ne_of_lt (h2 ▸ p.2))]; rfl]

/-- Measurability of `y ↦ boltzmannFeature d j y`. -/
theorem measurable_boltzmannFeature (d : ℕ) (j : Fin d) : Measurable (boltzmannFeature d j) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin (boltzmannDim d) ↦ ℝ).measurable.comp
    (Measurable.of_eval fun r ↦ ?_)
  rcases (boltzmannParamEquiv d).symm r with k | p
  · simp only [Sum.elim_inl]; exact measurable_const
  · simp only [Sum.elim_inr]
    split_ifs <;> [exact measurable_pi_apply p.1.2; exact measurable_pi_apply p.1.1;
      exact measurable_const]

/-- Exact inner-product identity `⟪θ, boltzmannFeature d j y⟫_ℝ =
((boltzmannMat θ)ᵀ *ᵥ y + boltzmannMat θ *ᵥ y + boltzmannBias θ) j`. -/
theorem inner_boltzmannTheta_feature {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) (j : Fin d) (y : Fin d → ℝ) :
    ⟪θ, boltzmannFeature d j y⟫_ℝ =
      ((boltzmannMat θ)ᵀ *ᵥ y + boltzmannMat θ *ᵥ y + boltzmannBias θ) j := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  rw [← Equiv.sum_comp (boltzmannParamEquiv d), Fintype.sum_sum_type]
  have h1 : (∑ k : Fin d, boltzmannFeature d j y (boltzmannParamEquiv d (Sum.inl k)) *
      θ (boltzmannParamEquiv d (Sum.inl k))) = boltzmannBias θ j := by
    simp [boltzmannFeature_apply, boltzmannBias_apply]
  let g : Fin d × Fin d → ℝ := fun p ↦ (if p.1 = j then boltzmannMat θ p.1 p.2 * y p.2 else 0) +
    (if p.2 = j then boltzmannMat θ p.1 p.2 * y p.1 else 0)
  have h2 : (∑ p : {p : Fin d × Fin d // p.1 < p.2}, boltzmannFeature d j y
      (boltzmannParamEquiv d (Sum.inr p)) * θ (boltzmannParamEquiv d (Sum.inr p))) =
      ((boltzmannMat θ)ᵀ *ᵥ y + boltzmannMat θ *ᵥ y) j := by
    trans ∑ p : {p : Fin d × Fin d // p.1 < p.2}, g p.1
    · refine Finset.sum_congr rfl fun ⟨⟨k, l⟩, hkl⟩ _ ↦ ?_
      simp only [boltzmannFeature_apply, Equiv.symm_apply_apply, Sum.elim_inr, g,
        boltzmannMat_apply, hkl, ↓reduceDIte]
      by_cases hk : k = j
      · simp [hk, ne_of_gt (hk ▸ hkl), mul_comm]
      · by_cases hl : l = j <;> simp [hk, hl, mul_comm]
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2)
        (fun _ ↦ by simp) g, Finset.sum_filter]
    trans ∑ p : Fin d × Fin d, g p
    · refine Finset.sum_congr rfl fun ⟨k, l⟩ _ ↦ ?_
      by_cases hkl : k < l <;> [simp [hkl]; simp [hkl, g]]
    rw [Fintype.sum_prod_type]; simp only [g, Finset.sum_add_distrib]
    have hcol : (∑ k : Fin d, ∑ l : Fin d, if l = j then boltzmannMat θ k l * y k else 0) =
        ((boltzmannMat θ)ᵀ *ᵥ y) j := by rw [Finset.sum_comm]; simp [Matrix.mulVec, dotProduct]
    rw [show (∑ k : Fin d, ∑ l : Fin d, if k = j then boltzmannMat θ k l * y l else 0) =
        (boltzmannMat θ *ᵥ y) j by simp [Matrix.mulVec, dotProduct], hcol, Pi.add_apply, add_comm]
  rw [h1, h2, add_comm]; rfl

/-! ### 2. Gibbs joint energy and conditional factorization (`equation:boltzmann`) -/

/-- Boltzmann energy `yᵀ A y + bᵀ y`. -/
def boltzmannEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (y : Fin d → ℝ) : ℝ := dotProduct y (A *ᵥ y) + dotProduct b y
theorem boltzmannEnergy_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (y : Fin d → ℝ) : boltzmannEnergy A b y = dotProduct y (A *ᵥ y) + dotProduct b y := by rfl
@[simp, grind =] theorem boltzmannEnergy_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (y : Fin d → ℝ) :
    boltzmannEnergy A b y = dotProduct y (A *ᵥ y) + dotProduct b y := by rfl

/-- Unnormalized Gibbs joint weight `exp (yᵀ A y + bᵀ y)`. -/
def boltzmannJointWeight {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (y : Fin d → ℝ) : ℝ := Real.exp (boltzmannEnergy A b y)
theorem boltzmannJointWeight_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (y : Fin d → ℝ) : boltzmannJointWeight A b y = Real.exp (boltzmannEnergy A b y) := by rfl
@[simp, grind =] theorem boltzmannJointWeight_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (y : Fin d → ℝ) :
    boltzmannJointWeight A b y = Real.exp (boltzmannEnergy A b y) := by rfl

private lemma boltzmannEnergy_update {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j k, ¬ j < k → A j k = 0) (b y : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    boltzmannEnergy A b (Function.update y j s) = boltzmannEnergy A b (Function.update y j 0) +
      s * ⟪boltzmannTheta A b, boltzmannFeature d j y⟫_ℝ := by
  let y₀ : Fin d → ℝ := Function.update y j 0; let e : Fin d → ℝ := Pi.single j s
  have hy_eq : Function.update y j s = y₀ + e :=
    funext fun k ↦ by by_cases hk : k = j <;> simp [y₀, e, hk]
  have hAjj : A j j = 0 := hA j j (lt_irrefl j)
  have he_mulVec : dotProduct e (A *ᵥ y₀) = s * (A *ᵥ y) j := by
    simp only [e, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = j <;> simp [y₀, hk, hAjj]
  have hy₀_mulVec : dotProduct y₀ (A *ᵥ e) = s * (Aᵀ *ᵥ y) j := by
    simp only [e, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : k = j <;> [simp [y₀, hk, hAjj]; (simp [y₀, hk]; ring)]
  have hee : dotProduct e (A *ᵥ e) = 0 := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply, hAjj]
  have hbe : dotProduct b e = s * b j := by simp [e, dotProduct, Pi.single_apply, mul_comm]
  rw [hy_eq, boltzmannEnergy_apply, boltzmannEnergy_apply, Matrix.mulVec_add, dotProduct_add,
    dotProduct_add, add_dotProduct, add_dotProduct, he_mulVec, hy₀_mulVec, hee, hbe,
    inner_boltzmannTheta_feature, boltzmannMat_boltzmannTheta hA, boltzmannBias_boltzmannTheta]
  simp only [Pi.add_apply]; ring

/-- Conditional Gibbs factorization (`equation:boltzmann`): for strictly upper-triangular `A` and
`y ∈ {-1, 1}^d`, the conditional distribution of `y_j` given `y_{-j}` equals
`isingCondProb (y j) ⟪boltzmannTheta A b, boltzmannFeature d j y⟫_ℝ`. -/
theorem boltzmann_condProb_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j k, ¬ j < k → A j k = 0) (b : Fin d → ℝ) {y : Fin d → ℝ}
    (hy : ∀ k, y k = -1 ∨ y k = 1) (j : Fin d) :
    boltzmannJointWeight A b y / (boltzmannJointWeight A b (Function.update y j (-1)) +
        boltzmannJointWeight A b (Function.update y j 1)) =
      isingCondProb (y j) ⟪boltzmannTheta A b, boltzmannFeature d j y⟫_ℝ := by
  set η := ⟪boltzmannTheta A b, boltzmannFeature d j y⟫_ℝ
  set C := boltzmannEnergy A b (Function.update y j 0)
  have hw (s : ℝ) : boltzmannJointWeight A b (Function.update y j s) =
      Real.exp C * Real.exp (s * η) := by
    rw [boltzmannJointWeight_apply, boltzmannEnergy_update hA b y j s, Real.exp_add]
  have hw0 : boltzmannJointWeight A b y = Real.exp C * Real.exp (y j * η) := by
    simpa only [Function.update_eq_self] using hw (y j)
  rw [hw0, hw (-1), hw 1, ← mul_add, mul_div_mul_left _ _ (Real.exp_pos C).ne', isingCondProb_def,
    Real.exp_sub, Real.exp_log (by positivity : 0 < Real.exp η + Real.exp (-η))]
  rcases hy j with hj | hj <;> rw [hj] <;> simp [add_comm]

/-- Equivalence of `boltzmann_condProb_eq` with `pseudolikDensity spinBaseMeasure id`. -/
theorem boltzmann_condProb_eq_pseudolikDensity {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j k, ¬ j < k → A j k = 0) (b : Fin d → ℝ) {y : Fin d → ℝ}
    (hy : ∀ k, y k = -1 ∨ y k = 1) (j : Fin d) :
    boltzmannJointWeight A b y / (boltzmannJointWeight A b (Function.update y j (-1)) +
        boltzmannJointWeight A b (Function.update y j 1)) = pseudolikDensity
      spinBaseMeasure id ⟪boltzmannTheta A b, boltzmannFeature d j y⟫_ℝ (y j) := by
  rw [boltzmann_condProb_eq hA b hy j, spin_pseudolikDensity_eq_isingCondProb]

/-! ### 3. Boltzmann pseudolikelihood losses and `theorem:boltzmann` -/

/-- Normalized empirical negative log-pseudolikelihood
`f_n(θ, ω) = -n⁻¹ ∑_{i < n} ∑_{j : Fin d} log q(Y_i(ω)_j | ⟪θ, φ_j(Y_i(ω))⟫_ℝ)`. -/
def boltzmannEmpiricalLoss {Ω : Type*} (d : ℕ) (Y : ℕ → Ω → (Fin d → ℝ)) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) (ω : Ω) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j : Fin d,
    Real.log (pseudolikDensity spinBaseMeasure id ⟪θ, boltzmannFeature d j (Y i ω)⟫_ℝ (Y i ω j))
theorem boltzmannEmpiricalLoss_def {Ω : Type*} (d : ℕ) (Y : ℕ → Ω → (Fin d → ℝ)) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) (ω : Ω) : boltzmannEmpiricalLoss d Y n θ ω =
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j : Fin d, Real.log (pseudolikDensity spinBaseMeasure
        id ⟪θ, boltzmannFeature d j (Y i ω)⟫_ℝ (Y i ω j)) := by rfl
@[simp, grind =] theorem boltzmannEmpiricalLoss_apply {Ω : Type*} (d : ℕ)
    (Y : ℕ → Ω → (Fin d → ℝ)) (n : ℕ) (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) (ω : Ω) :
    boltzmannEmpiricalLoss d Y n θ ω = -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j : Fin d, Real.log
      (pseudolikDensity spinBaseMeasure id ⟪θ, boltzmannFeature d j (Y i ω)⟫_ℝ (Y i ω j)) := by
  rfl

/-- Population negative log-pseudolikelihood
`f(θ) = -∑_{j : Fin d} ∫ log q(Y₀(ω)_j | ⟪θ, φ_j(Y₀(ω))⟫_ℝ) dP(ω)`. -/
def boltzmannPopulationLoss {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (Y₀ : Ω → (Fin d → ℝ)) (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) : ℝ := -∑ j : Fin d,
  ∫ ω, Real.log (pseudolikDensity spinBaseMeasure id ⟪θ, boltzmannFeature d j (Y₀ ω)⟫_ℝ
    (Y₀ ω j)) ∂P
theorem boltzmannPopulationLoss_def {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (Y₀ : Ω → (Fin d → ℝ)) (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) :
    boltzmannPopulationLoss d P Y₀ θ = -∑ j : Fin d, ∫ ω, Real.log (pseudolikDensity
      spinBaseMeasure id ⟪θ, boltzmannFeature d j (Y₀ ω)⟫_ℝ (Y₀ ω j)) ∂P := by rfl
@[simp, grind =] theorem boltzmannPopulationLoss_apply {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) (Y₀ : Ω → (Fin d → ℝ)) (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) :
    boltzmannPopulationLoss d P Y₀ θ = -∑ j : Fin d, ∫ ω, Real.log (pseudolikDensity
      spinBaseMeasure id ⟪θ, boltzmannFeature d j (Y₀ ω)⟫_ℝ (Y₀ ω j)) ∂P := by rfl

/-- Decomposition of `boltzmannEmpiricalLoss` as a node sum of `pseudolikSeqEmpiricalLoss`. -/
theorem boltzmannEmpiricalLoss_eq_sum {Ω : Type*} (d : ℕ) (Y : ℕ → Ω → (Fin d → ℝ)) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) (ω : Ω) :
    boltzmannEmpiricalLoss d Y n θ ω = ∑ j : Fin d, pseudolikSeqEmpiricalLoss spinBaseMeasure id
      (fun i ω' ↦ boltzmannFeature d j (Y i ω')) (fun i ω' ↦ Y i ω' j) n θ ω := by
  simp only [boltzmannEmpiricalLoss_apply, pseudolikSeqEmpiricalLoss_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Decomposition of `boltzmannPopulationLoss` as a node sum of `pseudolikSeqPopulationLoss`. -/
theorem boltzmannPopulationLoss_eq_sum {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (Y₀ : Ω → (Fin d → ℝ)) (θ : EuclideanSpace ℝ (Fin (boltzmannDim d))) :
    boltzmannPopulationLoss d P Y₀ θ = ∑ j : Fin d, pseudolikSeqPopulationLoss spinBaseMeasure
      id P (fun ω ↦ boltzmannFeature d j (Y₀ ω)) (fun ω ↦ Y₀ ω j) θ := by
  simp only [boltzmannPopulationLoss_apply, pseudolikSeqPopulationLoss_apply,
    Finset.sum_neg_distrib]

private lemma coordinateDeriv_sum {D : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)} (l : List (Fin D))
    (hf : ∀ j ∈ s, ContDiffAt ℝ l.length (f j) θ) :
    TauCeti.coordinateDeriv l (fun η ↦ ∑ j ∈ s, f j η) θ =
      ∑ j ∈ s, TauCeti.coordinateDeriv l (f j) θ := by
  rw [ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt l (ContDiffAt.sum hf),
    iteratedFDeriv_fun_sum_apply hf, sum_apply]
  exact Finset.sum_congr rfl fun j hj ↦
    (ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt l (hf j hj)).symm

private lemma convexOn_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ j ∈ t, ConvexOn ℝ s (g j)) : ConvexOn ℝ s (fun x ↦ ∑ j ∈ t, g j x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert j t hjt ih =>
      rw [show (fun x ↦ ∑ k ∈ insert j t, g k x) = g j + fun x ↦ ∑ k ∈ t, g k x from
        funext fun _ ↦ Finset.sum_insert hjt]
      exact (hg j (Finset.mem_insert_self j t)).add
        (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

/-- **Boltzmann machine theorem (`theorem:boltzmann`)**: for i.i.d. `{-1, 1}^d`-valued vectors
`Y_i` with `coordGradient f θ₀ = 0` and `Var(aᵀ Y₀) > 0` for all nonzero `a ∈ ℝ^d`, almost
surely the empirical and population Boltzmann pseudolikelihood losses satisfy all hypotheses of
`altogether_of_convex` on any open ball `E` containing `θ₀`. -/
theorem boltzmann_satisfies_altogether {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → (Fin d → ℝ)}
    {θ₀ : EuclideanSpace ℝ (Fin (boltzmannDim d))}
    {E : Set (EuclideanSpace ℝ (Fin (boltzmannDim d)))}
    (hY_mem : ∀ i ω j, Y i ω j = -1 ∨ Y i ω j = 1) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hgrad₀ : coordGradient (boltzmannPopulationLoss d P (Y 0)) θ₀ = 0)
    (hvar : ∀ a : EuclideanSpace ℝ (Fin d), a ≠ 0 →
      0 < ProbabilityTheory.variance (fun ω ↦ ⟪a, WithLp.toLp 2 (Y 0 ω)⟫_ℝ) P)
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin (boltzmannDim d)), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E) :
    let f_n := boltzmannEmpiricalLoss d Y
    let f := boltzmannPopulationLoss d P (Y 0)
    ∀ᵐ ω ∂P, (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Set.univ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧
      coordGradient f θ₀ = 0 ∧ (coordHessian f θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) ∧
      IsOpen E ∧ Bornology.IsBounded E ∧ θ₀ ∈ E := by
  rcases hE_ball with ⟨c_E, r_E, _, rfl⟩
  let X (j : Fin d) (i : ℕ) ω := boltzmannFeature d j (Y i ω)
  let S (j : Fin d) (i : ℕ) ω := Y i ω j
  let B : ℝ := Real.sqrt (boltzmannDim d); have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hX_meas (j : Fin d) i : Measurable (X j i) :=
    (measurable_boltzmannFeature d j).comp (hY_meas i)
  have hS_meas (j : Fin d) i : Measurable (S j i) := (measurable_pi_apply j).comp (hY_meas i)
  have hX_bdd (j : Fin d) i ω : ‖X j i ω‖ ≤ B := norm_boltzmannFeature_le j (hY_mem i ω)
  have hS_bdd (j : Fin d) i ω : |S j i ω| ≤ 1 := by rcases hY_mem i ω j with h | h <;> simp [S, h]
  have hℰ_open : IsOpen (pseudolikDomain spinBaseMeasure id) :=
    spin_pseudolikDomain.symm ▸ isOpen_univ
  have hΘ𝒳 θ (_ : θ ∈ Set.univ) (x : EuclideanSpace ℝ (Fin (boltzmannDim d)))
      (_ : x ∈ Set.univ) : ⟪θ, x⟫_ℝ ∈ pseudolikDomain spinBaseMeasure id :=
    spin_pseudolikDomain.symm ▸ Set.mem_univ _
  have hf_n_sum n ω : (fun θ ↦ boltzmannEmpiricalLoss d Y n θ ω) =
      fun θ ↦ ∑ j : Fin d, pseudolikSeqEmpiricalLoss spinBaseMeasure id (X j) (S j) n θ ω :=
    funext fun θ ↦ boltzmannEmpiricalLoss_eq_sum d Y n θ ω
  have hj_mc n ω (j : Fin d) := measurable_and_contDiffOn_pseudolikSeqEmpiricalLoss (X := X j)
    (Y := S j) (𝒳 := Set.univ) (Θ := Set.univ) (E := Metric.ball c_E r_E) measurable_id
    hℰ_open spin_pseudolikMeasure_injOn (fun _ _ ↦ Set.mem_univ _) hΘ𝒳 (Set.subset_univ _) n ω
  have hmeas_cd ω n : Measurable (fun θ ↦ boltzmannEmpiricalLoss d Y n θ ω) ∧
      ContDiffOn ℝ 3 (fun θ ↦ boltzmannEmpiricalLoss d Y n θ ω) (Metric.ball c_E r_E) := by
    rw [hf_n_sum]
    exact ⟨Finset.measurable_sum _ fun j _ ↦ (hj_mc n ω j).1,
      ContDiffOn.sum fun j _ ↦ (hj_mc n ω j).2⟩
  have hconv n ω : ConvexOn ℝ Set.univ (fun θ ↦ boltzmannEmpiricalLoss d Y n θ ω) := by
    rw [hf_n_sum]; exact convexOn_finset_sum convex_univ Finset.univ fun j _ ↦
      convexOn_pseudolikSeqEmpiricalLoss measurable_id (fun _ _ ↦ Set.mem_univ _) convex_univ
        hΘ𝒳 n ω
  have hf_pt : ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (boltzmannDim d)))), ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ boltzmannEmpiricalLoss d Y n θ ω) atTop
        (𝓝 (boltzmannPopulationLoss d P (Y 0) θ)) := fun θ _ ↦ by
    have hj_lim (j : Fin d) : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id (X j) (S j) n θ ω)
          atTop (𝓝 (pseudolikSeqPopulationLoss spinBaseMeasure id P (X j 0) (S j 0) θ)) := by
      let g : (Fin d → ℝ) → ℝ := fun y ↦ ⟪θ, boltzmannFeature d j y⟫_ℝ * y j -
        pseudolikCumulant spinBaseMeasure id ⟪θ, boltzmannFeature d j y⟫_ℝ
      have hin := (innerSL ℝ θ).continuous.measurable.comp (measurable_boltzmannFeature d j)
      have hg_m : Measurable g := (hin.mul (measurable_pi_apply j)).sub
        (contDiff_spin_cumulant.continuous.measurable.comp hin)
      have hg_i : Integrable (fun ω ↦ g (Y 0 ω)) P := (integrable_spinPseudolik_term P
        (hX_meas j 0) (hS_meas j 0) (hX_bdd j 0) (hS_bdd j 0) θ).neg.congr
        (Eventually.of_forall fun ω ↦ by simp only [Pi.neg_apply, g, S, X]; ring)
      filter_upwards [strong_law_ae (fun i ω ↦ g (Y i ω)) hg_i
        (fun _ _ hij ↦ (hindep.indepFun hij).comp hg_m hg_m)
        (fun i ↦ (hident i).comp hg_m)] with ω hω
      simpa only [pseudolikSeqEmpiricalLoss_apply, pseudolikSeqPopulationLoss_apply,
        log_pseudolikDensity, id, neg_mul, smul_eq_mul, X, S, g] using hω.neg
    filter_upwards [ae_all_iff.mpr hj_lim] with ω hω
    simp_rw [boltzmannEmpiricalLoss_eq_sum, boltzmannPopulationLoss_eq_sum]
    exact tendsto_finsetSum _ fun j _ ↦ hω j
  have hsimul := ae_forall_tendsto_of_convexOn_tendsto isOpen_univ convex_univ hconv hf_pt
  have hf3 (ω : Ω) : ∃ C : ℝ, ∀ n, ∀ θ ∈ Metric.ball c_E r_E,
      frobeniusNormThree (fun η ↦ boltzmannEmpiricalLoss d Y n η ω) θ ≤ C := by
    refine ⟨Real.sqrt (∑ _r : Fin (boltzmannDim d), ∑ _t : Fin (boltzmannDim d),
      ∑ _u : Fin (boltzmannDim d), (2 * (d : ℝ)) ^ 2), fun n θ hθ ↦ ?_⟩
    rw [frobeniusNormThree_apply]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦
      Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun u _ ↦ ?_)
    have hterm_le (j : Fin d) : |TauCeti.coordinateDeriv [r, t, u]
        (fun η ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id (X j) (S j) n η ω) θ| ≤ 2 := by
      rw [coordinateDeriv_three_pseudolikSeqEmpiricalLoss measurable_id hℰ_open
        spin_pseudolikMeasure_injOn (fun _ _ ↦ Set.mem_univ _) isOpen_univ hΘ𝒳 n ω
        (Set.mem_univ θ) r t u]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [abs_mul, abs_inv, abs_of_nonneg hn_pos.le, inv_mul_le_iff₀ hn_pos]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ))
          fun i _ ↦ ?_).trans_eq (by simp [nsmul_eq_mul]))
        simp only [abs_mul, X]; have hfb k := abs_boltzmannFeature_apply_le j (hY_mem i ω) k
        exact (mul_le_mul (mul_le_mul (mul_le_mul (abs_deriv_three_spin_cumulant_le _) (hfb r)
          (abs_nonneg _) (by norm_num)) (hfb t) (abs_nonneg _) (by positivity))
          (hfb u) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hbd : |TauCeti.coordinateDeriv [r, t, u] (fun η ↦ boltzmannEmpiricalLoss d Y n η ω) θ| ≤
        2 * (d : ℝ) := by
      rw [hf_n_sum, coordinateDeriv_sum Finset.univ [r, t, u] fun j _ ↦
        (hj_mc n ω j).2.contDiffAt (Metric.isOpen_ball.mem_nhds hθ)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ))
        fun j _ ↦ hterm_le j).trans_eq (by simp [mul_comm]))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hF_cd (j : Fin d) := contDiff_two_spinPseudolikPopulationLoss P hB (hX_meas j 0)
    (hS_meas j 0) (hX_bdd j 0) (hS_bdd j 0)
  have hf_eq_sum := funext (boltzmannPopulationLoss_eq_sum d P (Y 0))
  have hH_pd : (coordHessian (boltzmannPopulationLoss d P (Y 0)) θ₀).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_coordHessian (hf_eq_sum ▸ ContDiff.sum fun j _ ↦ hF_cd j).contDiffAt),
      fun x hx ↦ ?_⟩
    set θ : EuclideanSpace ℝ (Fin (boltzmannDim d)) := WithLp.toLp 2 x
    have hθ_ne : θ ≠ 0 := fun hθ0 ↦ hx (congrArg WithLp.ofLp hθ0)
    let M (j : Fin d) ω := Matrix.of fun r t ↦
      deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X j 0 ω⟫_ℝ * X j 0 ω r * X j 0 ω t
    have hM_spec (j : Fin d) := coordHessian_spinPseudolikPopulationLoss_of_bounded P hB
      (hX_meas j 0) (hS_meas j 0) (hX_bdd j 0) (hS_bdd j 0) θ₀
    have hH_sum : coordHessian (boltzmannPopulationLoss d P (Y 0)) θ₀ =
        ∑ j : Fin d, ∫ ω, M j ω ∂P := by
      ext r t; rw [coordHessian_apply, hf_eq_sum,
        coordinateDeriv_sum Finset.univ [r, t] (fun j _ ↦ (hF_cd j).contDiffAt), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← coordHessian_apply, (hM_spec j).2]
    let Q : Matrix (Fin (boltzmannDim d)) (Fin (boltzmannDim d)) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        ⟨⟨fun A ↦ star x ⬝ᵥ (A *ᵥ x), fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]⟩,
          fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]⟩
    let q (j : Fin d) ω :=
      deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X j 0 ω⟫_ℝ * (⟪θ, X j 0 ω⟫_ℝ) ^ 2
    have hq_pt (j : Fin d) ω : Q (M j ω) = q j ω := by
      change star x ⬝ᵥ (M j ω *ᵥ x) = q j ω
      simp only [M, q, dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, θ, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    have hq_j (j : Fin d) : star x ⬝ᵥ ((∫ ω, M j ω ∂P) *ᵥ x) = ∫ ω, q j ω ∂P := by
      change Q (∫ ω, M j ω ∂P) = ∫ ω, q j ω ∂P
      rw [← Q.integral_comp_comm (hM_spec j).1]
      exact integral_congr_ae (Eventually.of_forall (hq_pt j))
    have hterm_nn (j : Fin d) : 0 ≤ ∫ ω, q j ω ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (deriv_two_spin_cumulant_bounds _).1.le (sq_nonneg _)
    have hex_nz : ∃ j' : Fin d, ¬ (∀ᵐ ω ∂P, ⟪θ, X j' 0 ω⟫_ℝ = 0) := by
      let A := boltzmannMat θ; let b := boltzmannBias θ
      by_cases hA : A = 0
      · have hb : b ≠ 0 := fun hb0 ↦ hθ_ne <| (boltzmannTheta_boltzmannMat_bias θ).symm.trans
          (by ext r; cases h : (boltzmannParamEquiv d).symm r <;> simp [A, b, hA, hb0, h])
        obtain ⟨j', hj'⟩ := Function.ne_iff.mp hb
        refine ⟨j', fun hae ↦ hj' (hae.exists.elim fun ω hω ↦ by
          simpa [X, inner_boltzmannTheta_feature, A, b, hA] using hω)⟩
      · obtain ⟨r, s, hrs⟩ : ∃ r s : Fin d, A r s ≠ 0 := by
          by_contra h; exact hA (Matrix.ext fun r s ↦ by by_contra hrs; exact h ⟨r, s, hrs⟩)
        have hAsr : A s r = 0 := boltzmannMat_strictUpper θ s r
          (lt_asymm (by by_contra hn; exact hrs (boltzmannMat_strictUpper θ r s hn)))
        let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ A k r + A r k
        have ha_ne : a ≠ 0 := fun ha0 ↦ hrs <| by
          simpa [a, hAsr] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v s) ha0
        have hin_eq (ω : Ω) : ⟪θ, X r 0 ω⟫_ℝ = ⟪a, WithLp.toLp 2 (Y 0 ω)⟫_ℝ + b r := by
          rw [show ⟪θ, X r 0 ω⟫_ℝ = _ from inner_boltzmannTheta_feature θ r (Y 0 ω)]
          simp only [Pi.add_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, A, b, a, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hae_meas : AEStronglyMeasurable (fun ω ↦ ⟪a, WithLp.toLp 2 (Y 0 ω)⟫_ℝ) P :=
          ((innerSL ℝ a).continuous.measurable.comp ((PiLp.continuous_toLp 2
            fun _ : Fin d ↦ ℝ).measurable.comp (hY_meas 0))).aestronglyMeasurable
        refine ⟨r, fun hae ↦ (hvar a ha_ne).ne' ?_⟩
        have h0 : ProbabilityTheory.variance (fun ω ↦ ⟪θ, X r 0 ω⟫_ℝ) P = 0 := by
          rw [ProbabilityTheory.variance_congr hae]; exact ProbabilityTheory.variance_zero P
        simpa [hin_eq, ProbabilityTheory.variance_add_const hae_meas (b r)] using h0
    obtain ⟨j', hj'⟩ := hex_nz
    have hj'_pos : 0 < ∫ ω, q j' ω ∂P := by
      by_contra hle; refine hj' (((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦
        mul_nonneg (deriv_two_spin_cumulant_bounds _).1.le (sq_nonneg _))
        ((Q.integrable_comp (hM_spec j').1).congr
          (Eventually.of_forall (hq_pt j')))).mp (le_antisymm (not_lt.mp hle)
        (hterm_nn j'))).mono fun ω hω ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp hω).resolve_left
          (deriv_two_spin_cumulant_bounds _).1.ne'))
    rw [hH_sum, Matrix.sum_mulVec, dotProduct_sum]; simp_rw [hq_j]
    exact lt_of_lt_of_le hj'_pos
      (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ j'))
  filter_upwards [hsimul] with ω hω_lim
  exact ⟨fun n ↦ (hmeas_cd ω n).1, fun n ↦ (hmeas_cd ω n).2, fun n ↦ hconv n ω, hω_lim, hgrad₀,
    hH_pd, hf3 ω, Metric.isOpen_ball, Metric.isBounded_ball, hθ₀_E⟩

/-- **Boltzmann machine Bernstein–von Mises, Laplace, and concentration corollary**. -/
theorem boltzmann_bvm_laplace_and_concentration {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → (Fin d → ℝ)}
    {θ₀ : EuclideanSpace ℝ (Fin (boltzmannDim d))}
    {E : Set (EuclideanSpace ℝ (Fin (boltzmannDim d)))}
    {π : EuclideanSpace ℝ (Fin (boltzmannDim d)) → ℝ}
    (hY_mem : ∀ i ω j, Y i ω j = -1 ∨ Y i ω j = 1) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hgrad₀ : coordGradient (boltzmannPopulationLoss d P (Y 0)) θ₀ = 0)
    (hvar : ∀ a : EuclideanSpace ℝ (Fin d), a ≠ 0 →
      0 < ProbabilityTheory.variance (fun ω ↦ ⟪a, WithLp.toLp 2 (Y 0 ω)⟫_ℝ) P)
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin (boltzmannDim d)), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E) (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ boltzmannEmpiricalLoss d Y n θ ω) (boltzmannPopulationLoss d P (Y 0)) := by
  filter_upwards [boltzmann_satisfies_altogether hY_mem hY_meas hindep hident hgrad₀ hvar hE_ball
    hθ₀_E] with ω ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3, hE_open, hE_bdd, hθ₀'⟩
  exact altogether_of_convex MeasurableSet.univ (subset_univ _) hE_open hE_bdd hθ₀' hπ_meas
    (fun θ _ ↦ hπ_nn θ) (by simpa using hπ_int1) hπ_cont hπ_pos hmeas hcd hlim hpd hf3 hconv hgrad

/-! ### 4. Two-node i.i.d. Rademacher Boltzmann machine witness -/

/-- Two-node i.i.d. Rademacher Boltzmann machine witness inhabiting `hgrad₀`, `hvar`, and
`∀ᵐ ω, AltogetherAsymptotics ...` around `θ₀ = 0` on `Metric.ball 0 1` under standard Gaussian
prior (`boltzmannDim 2 = 3`). -/
theorem boltzmann_rademacher_witness :
    let P : Measure (ℕ → Fin 2 → Bool) :=
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ z1FairBoolMeasure
    let Y : ℕ → (ℕ → Fin 2 → Bool) → (Fin 2 → ℝ) := fun i ω j ↦ if ω i j then 1 else -1
    let θ₀ : EuclideanSpace ℝ (Fin (boltzmannDim 2)) := 0
    let E : Set (EuclideanSpace ℝ (Fin (boltzmannDim 2))) := Metric.ball 0 1
    let π : EuclideanSpace ℝ (Fin (boltzmannDim 2)) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal 0 1
    IsProbabilityMeasure P ∧ coordGradient (boltzmannPopulationLoss 2 P (Y 0)) θ₀ = 0 ∧
      (∀ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 →
        0 < ProbabilityTheory.variance (fun ω ↦ ⟪a, WithLp.toLp 2 (Y 0 ω)⟫_ℝ) P) ∧
      ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
        (fun n θ ↦ boltzmannEmpiricalLoss 2 Y n θ ω) (boltzmannPopulationLoss 2 P (Y 0)) := by
  intro P Y θ₀ E π
  let Q₀ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ z1FairBoolMeasure
  let toSpin : Bool → ℝ := fun b ↦ if b then 1 else -1
  let toVec : (Fin 2 → Bool) → (Fin 2 → ℝ) := fun x j ↦ toSpin (x j)
  have htoSpin : Measurable toSpin := measurable_of_finite _
  have hm (r : Fin 2) : Measurable (fun x : Fin 2 → Bool ↦ toSpin (x r)) :=
    htoSpin.comp (measurable_pi_apply r)
  have htoVec : Measurable toVec := Measurable.of_eval hm
  have hY_mem i ω (j : Fin 2) : Y i ω j = -1 ∨ Y i ω j = 1 := by dsimp [Y]; split_ifs <;> simp
  have hY_meas (i : ℕ) : Measurable (Y i) := htoVec.comp (measurable_pi_apply i)
  have hindep : iIndepFun Y P := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q₀)
    (X := fun _ (x : Fin 2 → Bool) ↦ x) (fun _ ↦ measurable_id)).comp
    (fun _ ↦ toVec) (fun _ ↦ htoVec)
  have hmap_eval i : P.map (fun ω ↦ ω i) = Q₀ := Measure.infinitePi_map_eval (fun _ ↦ Q₀) i
  have hident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P := ⟨(hY_meas i).aemeasurable,
    (hY_meas 0).aemeasurable, by
      change P.map (toVec ∘ fun ω ↦ ω i) = P.map (toVec ∘ fun ω ↦ ω 0)
      rw [← Measure.map_map htoVec (measurable_pi_apply i),
        ← Measure.map_map htoVec (measurable_pi_apply 0), hmap_eval i, hmap_eval 0]⟩
  have hspin_mean : ∫ b : Bool, toSpin b ∂z1FairBoolMeasure = 0 := by
    rw [z1FairBoolMeasure_def, integral_smul_measure, integral_fintype Integrable.of_finite]
    simp [toSpin, Measure.real_def]
  have hspin_var : ProbabilityTheory.variance toSpin z1FairBoolMeasure = 1 := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero htoSpin.aemeasurable hspin_mean,
      show (fun b : Bool ↦ toSpin b ^ 2) = fun _ ↦ (1 : ℝ) from funext fun b ↦ by
        cases b <;> norm_num [toSpin], integral_const, Measure.real_def, measure_univ]
    simp
  have hQ0_mean (r : Fin 2) : ∫ x : Fin 2 → Bool, toSpin (x r) ∂Q₀ = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ z1FairBoolMeasure) r
    have heq := integral_map (μ := Q₀) (φ := Function.eval r) (f := toSpin)
      hmp.measurable.aemeasurable (hmp.map_eq ▸ htoSpin.aestronglyMeasurable)
    rw [hmp.map_eq, hspin_mean] at heq; exact heq.symm
  have hint_map {f : (Fin 2 → Bool) → ℝ} (hf : Measurable f) :
      ∫ ω, f (ω 0) ∂P = ∫ x, f x ∂Q₀ := by
    simpa [hmap_eval 0] using (integral_map (μ := P) (φ := fun ω : ℕ → Fin 2 → Bool ↦ ω 0)
      (f := f) (measurable_pi_apply 0).aemeasurable
      (hmap_eval 0 ▸ hf.aestronglyMeasurable)).symm
  have hY0_mean (k : Fin 2) : ∫ ω, Y 0 ω k ∂P = 0 := (hint_map (hm k)).trans (hQ0_mean k)
  have hY0_prod (j k : Fin 2) (hjk : j ≠ k) : ∫ ω, Y 0 ω j * Y 0 ω k ∂P = 0 := by
    have hcoord_ind : iIndepFun (fun (r : Fin 2) (x : Fin 2 → Bool) ↦ toSpin (x r)) Q₀ :=
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ z1FairBoolMeasure) (X := fun _ b ↦ b)
        (fun _ ↦ measurable_id.aemeasurable)).comp (fun _ ↦ toSpin) (fun _ ↦ htoSpin)
    rw [show (fun ω ↦ Y 0 ω j * Y 0 ω k) = fun ω ↦ ((fun x : Fin 2 → Bool ↦ toSpin (x j)) *
        fun x : Fin 2 → Bool ↦ toSpin (x k)) (ω 0) from rfl, hint_map ((hm j).mul (hm k))]
    simpa [hQ0_mean] using (hcoord_ind.indepFun hjk).integral_fun_mul_eq_mul_integral
      (hm j).aestronglyMeasurable (hm k).aestronglyMeasurable
  have hgrad₀ : coordGradient (boltzmannPopulationLoss 2 P (Y 0)) θ₀ = 0 := by
    let B : ℝ := Real.sqrt (boltzmannDim 2); have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hXm (j : Fin 2) : Measurable (fun ω ↦ boltzmannFeature 2 j (Y 0 ω)) :=
      (measurable_boltzmannFeature 2 j).comp (hY_meas 0)
    have hSm (j : Fin 2) : Measurable (fun ω ↦ Y 0 ω j) :=
      (measurable_pi_apply j).comp (hY_meas 0)
    have hXb (j : Fin 2) ω := norm_boltzmannFeature_le j (hY_mem 0 ω)
    have hSb (j : Fin 2) ω : |Y 0 ω j| ≤ 1 := by rcases hY_mem 0 ω j with h | h <;> simp [Y, h]
    ext r; rw [PiLp.zero_apply, coordGradient_apply,
      funext (boltzmannPopulationLoss_eq_sum 2 P (Y 0)),
      coordinateDeriv_sum Finset.univ [r] fun j _ ↦ ((contDiff_two_spinPseudolikPopulationLoss P
        hB (hXm j) (hSm j) (hXb j) (hSb j)).of_le (by norm_num)).contDiffAt]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← coordGradient_apply, coordGradient_spinPseudolikPopulationLoss P hB (hXm j) (hSm j)
      (hXb j) (hSb j) θ₀ r]
    simp only [θ₀, inner_zero_left,
      (by rw [deriv_spin_cumulant_eq, mul_zero, logisticSigmoid_apply]; norm_num :
        deriv (pseudolikCumulant spinBaseMeasure id) 0 = 0),
      zero_sub, neg_mul, integral_neg, neg_eq_zero]
    simp_rw [boltzmannFeature_apply]; rcases (boltzmannParamEquiv 2).symm r with k | p
    · simp only [Sum.elim_inl]; split_ifs <;> simp [hY0_mean j]
    · simp only [Sum.elim_inr]; split_ifs with h1 h2 <;>
        [exact hY0_prod j p.1.2 (ne_of_lt (h1 ▸ p.2));
         exact hY0_prod j p.1.1 (ne_of_gt (h2 ▸ p.2)); simp]
  have hvar (a : EuclideanSpace ℝ (Fin 2)) (ha : a ≠ 0) :
      0 < ProbabilityTheory.variance (fun ω ↦ ⟪a, WithLp.toLp 2 (Y 0 ω)⟫_ℝ) P := by
    have hmem_j (j : Fin 2) : MemLp (fun b : Bool ↦ a j * toSpin b) 2 z1FairBoolMeasure :=
      MemLp.of_bound (measurable_const.mul htoSpin).aestronglyMeasurable |a j|
        (Eventually.of_forall fun b ↦ by
          rw [Real.norm_eq_abs, abs_mul]; cases b <;> simp [toSpin])
    have hvar_eq : ProbabilityTheory.variance (fun ω ↦ ⟪a, WithLp.toLp 2 (Y 0 ω)⟫_ℝ) P =
        ∑ j : Fin 2, (a j) ^ 2 := by
      let φ : (Fin 2 → Bool) → ℝ := fun x ↦ ∑ j : Fin 2, a j * toSpin (x j)
      rw [show (fun ω ↦ ⟪a, WithLp.toLp 2 (Y 0 ω)⟫_ℝ) = φ ∘ fun ω ↦ ω 0 from
          funext fun ω ↦ by simp [φ, PiLp.inner_apply, Y, toSpin, mul_comm],
        ← ProbabilityTheory.variance_map (X := φ) (by rw [hmap_eval 0]; exact
          (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hm j)).aemeasurable)
          (measurable_pi_apply 0).aemeasurable, hmap_eval 0]
      change ProbabilityTheory.variance (∑ j : Fin 2, fun x : Fin 2 → Bool ↦ a j * toSpin (x j))
        (Measure.pi fun _ : Fin 2 ↦ z1FairBoolMeasure) = _
      rw [ProbabilityTheory.variance_sum_pi hmem_j]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ProbabilityTheory.variance_const_mul, hspin_var, mul_one]
    rw [hvar_eq, Fin.sum_univ_two]; by_contra hle; apply ha
    ext j; fin_cases j <;> simp <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  obtain ⟨hπ_meas, hπ_nn, hπ_int1, hπ_cont, hπ_pos, _⟩ := stdGaussianPrior_props (boltzmannDim 2)
  exact ⟨inferInstance, hgrad₀, hvar,
    boltzmann_bvm_laplace_and_concentration hY_mem hY_meas hindep hident hgrad₀ hvar
      ⟨0, 1, zero_lt_one, rfl⟩ (Metric.mem_ball_self zero_lt_one) hπ_meas hπ_nn hπ_int1
      (hπ_cont θ₀) (hπ_pos θ₀)⟩

end Papers.arxiv_1907_09611
