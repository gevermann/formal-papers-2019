module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import Papers.arxiv_1911_05482.Model
public import Papers.arxiv_1911_05482.PrimitiveMatrices

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Gap of Social Learning Matrices and Vector Oscillation Contraction

This file formalizes the reachability and primitivity transfer from the structure matrix `Γ` to
the social learning matrix `Λ`, the uniform profile-independent entry lower bound `m_λ`, the
vector-valued pairwise oscillation seminorm `vecSpan` with its Dobrushin contraction bound, and
the quantitative spectral gap bound on eigenvalues `μ ≠ 1`.

## Main declarations

* `Papers.arxiv_1911_05482.socialLearningMatrix_hasAccess_or`,
  `Papers.arxiv_1911_05482.socialLearningMatrix_eigenvalue_one_of_hasAccess_or`: preservation
  of pairwise directed reachability from an entrywise nonnegative structure matrix `Γ` to
  `socialLearningMatrix Γ C` when `C > 0`, yielding simplicity of the eigenvalue `1`.
* `Papers.arxiv_1911_05482.isPrimitive_socialLearningMatrix_of_pos`,
  `Papers.arxiv_1911_05482.isPrimitive_socialLearningMatrix_credibility`: primitivity of
  `socialLearningMatrix Γ C` when `Γ` is primitive and `C > 0` (in particular for
  `credibilityMatrix` when `0 < c_min`).
* `Papers.arxiv_1911_05482.socialLearningLowerBound`,
  `Papers.arxiv_1911_05482.socialLearningLowerBound_le_socialLearningMatrix`: positive
  profile-independent lower bound on all entries of `socialLearningMatrix Γ (credibilityMatrix …)`
  when `Γ > 0` and `0 < c_min`.
* `Papers.arxiv_1911_05482.vecSpan`,
  `Papers.arxiv_1911_05482.vecSpan_sum_smul_le_dobrushinCoeff`,
  `Papers.arxiv_1911_05482.vecSpan_sum_smul_le`: vector-valued pairwise oscillation seminorm on
  `Fin N → E` and Dobrushin contraction by `1 - N * m_A` for row-stochastic matrices bounded below
  by `m_A`.
* `Papers.arxiv_1911_05482.norm_le_one_sub_natCast_mul_of_mem_spectrum`,
  `Papers.arxiv_1911_05482.secondEigenvalueAbs_le_one_sub_natCast_mul`,
  `Papers.arxiv_1911_05482.exists_universal_eigenvalue_upper_bound`: quantitative spectral gap
  bound `‖μ‖ ≤ 1 - N * mLam` (and universal `0 < MLam < 1`) for all eigenvalues `μ ≠ 1` of a
  row-stochastic matrix bounded below by `mLam > 0`.

## Source correspondence

Corresponds to Section 3.2 ("Eigenvalues of the matrix of influence `Λ`", including Proposition 3,
Lemma 1, Lemma 2, and Lemma 3) of `arXiv:1911.05482v1`.

## Formalization notes

* In Proposition 3 at the start of Section 3.2, Definition 3 allows signed real entries
  `γ_{ij} ∈ ℝ`; entrywise nonnegativity `∀ i j, 0 ≤ Γ i j` is required so a negative row sum
  cannot flip signs under row normalization (counterexample in `Errata.lean`).
* In the proof of Lemma 2 (Section 3.2), the printed denominator `N (1 - N m_γ)` is negative
  whenever `N m_γ > 1` (e.g. `Γ ≡ 1`); `Papers.arxiv_1911_05482.socialLearningLowerBound` uses the
  upper bounds `γ_max` and `max 1 c_min` from
  `Papers.arxiv_1911_05482.socialLearningMatrix_ge_of_bounds`.
-/

@[expose] public section

open scoped ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_1911_05482

/-! ### 1. Eigenvalues and primitivity of the social learning matrix `Λ` (Section 3.2) -/

section SocialLearningEigenvalues

/-- Every entry of `socialLearningMatrix Γ C` is nonnegative whenever `Γ` and `C` are entrywise
nonnegative (for any `N : ℕ`). -/
theorem socialLearningMatrix_nonneg {N : ℕ} {Γ C : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : ∀ i j, 0 ≤ Γ i j) (hC : ∀ i j, 0 ≤ C i j) (i j : Fin N) :
    0 ≤ socialLearningMatrix Γ C i j := by
  rw [socialLearningMatrix_apply]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg N)
  · exact div_nonneg (mul_nonneg (hΓ i j) (hC i j))
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hΓ i l) (hC i l))

/-- If `Γ` is entrywise nonnegative and `C` is entrywise strictly positive, every strictly positive
entry of `Γ` gives a strictly positive entry of `socialLearningMatrix Γ C`. -/
theorem socialLearningMatrix_pos_of_pos {N : ℕ} {Γ C : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : ∀ a b, 0 ≤ Γ a b) (hC : ∀ a b, 0 < C a b) {i j : Fin N} (hij : 0 < Γ i j) :
    0 < socialLearningMatrix Γ C i j := by
  have hs_pos : 0 < ∑ l : Fin N, Γ i l * C i l :=
    Finset.sum_pos' (fun l _ ↦ mul_nonneg (hΓ i l) (hC i l).le)
      ⟨j, Finset.mem_univ j, mul_pos hij (hC i j)⟩
  rw [socialLearningMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']
  exact div_pos (mul_pos hij (hC i j)) hs_pos

/-- Positive-product directed walks of length `k + 1` transfer from an entrywise nonnegative
structure matrix `Γ` to `socialLearningMatrix Γ C` whenever `C > 0`. -/
theorem hasPosPathChain_socialLearningMatrix_of_hasPosPathChain {N : ℕ}
    {Γ C : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ a b, 0 ≤ Γ a b) (hC : ∀ a b, 0 < C a b)
    {i j : Fin N} {k : ℕ} (hpath : hasPosPathChain Γ i j k) :
    hasPosPathChain (socialLearningMatrix Γ C) i j k := by
  rw [hasPosPathChain_def] at hpath ⊢
  obtain ⟨v, hv0, hvk, hprod⟩ := hpath
  refine ⟨v, hv0, hvk, Finset.prod_pos fun l _ ↦ ?_⟩
  refine socialLearningMatrix_pos_of_pos hΓ hC ?_
  by_contra hle
  have hzero : Γ (v l.castSucc) (v l.succ) = 0 :=
    le_antisymm (not_lt.mp hle) (hΓ (v l.castSucc) (v l.succ))
  have hp0 : ∏ m : Fin (k + 1), Γ (v m.castSucc) (v m.succ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ l) hzero
  exact hprod.ne' hp0

/-- Positive-product path reachability transfers from `Γ` (`0 ≤ Γ`) to `socialLearningMatrix Γ C`
whenever `C > 0`. -/
theorem reachesByPosPath_socialLearningMatrix_of_reachesByPosPath {N : ℕ}
    {Γ C : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ a b, 0 ≤ Γ a b) (hC : ∀ a b, 0 < C a b)
    {i j : Fin N} (hreach : reachesByPosPath Γ i j) :
    reachesByPosPath (socialLearningMatrix Γ C) i j := by
  rw [reachesByPosPath_def] at hreach ⊢
  obtain ⟨k, hk⟩ := hreach
  exact ⟨k, hasPosPathChain_socialLearningMatrix_of_hasPosPathChain hΓ hC hk⟩

/-- Directed access `Matrix.HasAccess` transfers from `Γ` (`0 ≤ Γ`) to `socialLearningMatrix Γ C`
whenever `C > 0`. -/
theorem hasAccess_socialLearningMatrix_of_hasAccess {N : ℕ}
    {Γ C : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ a b, 0 ≤ Γ a b) (hC : ∀ a b, 0 < C a b)
    {i j : Fin N} (hacc : Matrix.HasAccess Γ i j) :
    Matrix.HasAccess (socialLearningMatrix Γ C) i j := by
  have hΛ_nn : ∀ a b, 0 ≤ socialLearningMatrix Γ C a b :=
    socialLearningMatrix_nonneg hΓ (fun a b ↦ (hC a b).le)
  rw [← reachesByPosPath_iff_hasAccess hΛ_nn]
  exact reachesByPosPath_socialLearningMatrix_of_reachesByPosPath hΓ hC
    ((reachesByPosPath_iff_hasAccess hΓ i j).mpr hacc)

/-- Pairwise one-way positive-walk reachability transfers from an entrywise nonnegative structure
matrix `Γ` to `socialLearningMatrix Γ C` whenever `C > 0`. -/
theorem socialLearningMatrix_reachesByPosPath_or {N : ℕ}
    {Γ C : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 ≤ Γ i j) (hC : ∀ i j, 0 < C i j)
    (hconn : ∀ i j : Fin N, reachesByPosPath Γ i j ∨ reachesByPosPath Γ j i) (i j : Fin N) :
    reachesByPosPath (socialLearningMatrix Γ C) i j ∨
      reachesByPosPath (socialLearningMatrix Γ C) j i :=
  (hconn i j).imp (reachesByPosPath_socialLearningMatrix_of_reachesByPosPath hΓ hC)
    (reachesByPosPath_socialLearningMatrix_of_reachesByPosPath hΓ hC)

/-- Pairwise one-way `Matrix.HasAccess` reachability transfers from an entrywise nonnegative
structure matrix `Γ` to `socialLearningMatrix Γ C` whenever `C > 0`. -/
theorem socialLearningMatrix_hasAccess_or {N : ℕ}
    {Γ C : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 ≤ Γ i j) (hC : ∀ i j, 0 < C i j)
    (hconn : ∀ i j : Fin N, Matrix.HasAccess Γ i j ∨ Matrix.HasAccess Γ j i) (i j : Fin N) :
    Matrix.HasAccess (socialLearningMatrix Γ C) i j ∨
      Matrix.HasAccess (socialLearningMatrix Γ C) j i :=
  (hconn i j).imp (hasAccess_socialLearningMatrix_of_hasAccess hΓ hC)
    (hasAccess_socialLearningMatrix_of_hasAccess hΓ hC)

/-- If `0 < N`, `0 ≤ Γ`, `C > 0`, and every pair of individuals communicates in at least one
direction in `Γ`, then `1` is a simple eigenvalue (geometrically and algebraically of multiplicity
`1`) of `socialLearningMatrix Γ C`. -/
theorem socialLearningMatrix_eigenvalue_one_of_hasAccess_or {N : ℕ} (hN : 0 < N)
    {Γ C : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 ≤ Γ i j) (hC : ∀ i j, 0 < C i j)
    (hconn : ∀ i j : Fin N, Matrix.HasAccess Γ i j ∨ Matrix.HasAccess Γ j i) :
    (1 : ℝ) ∈ spectrum ℝ (socialLearningMatrix Γ C) ∧
      (1 : ℂ) ∈ spectrum ℂ ((socialLearningMatrix Γ C).map Complex.ofReal) ∧
      Module.finrank ℝ (Module.End.eigenspace (socialLearningMatrix Γ C).mulVecLin 1) = 1 ∧
      (socialLearningMatrix Γ C).charpoly.rootMultiplicity 1 = 1 ∧
      ((socialLearningMatrix Γ C).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 :=
  connected_stochastic_eigenvalue_one hN
    (socialLearningMatrix_mem_rowStochastic hN hΓ fun i j ↦ (hC i j).le)
    (socialLearningMatrix_hasAccess_or hΓ hC hconn)

/-- If `Γ` is primitive and `C` has strictly positive entries, then `socialLearningMatrix Γ C` is
primitive (`lemma:primitive`). -/
theorem isPrimitive_socialLearningMatrix_of_pos {N : ℕ} {Γ C : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : Γ.IsPrimitive) (hC : ∀ i j, 0 < C i j) :
    (socialLearningMatrix Γ C).IsPrimitive := by
  obtain ⟨hΓ_nn, k, hk_pos, hk_all⟩ := hΓ
  have hΛ_nn : ∀ i j, 0 ≤ socialLearningMatrix Γ C i j :=
    socialLearningMatrix_nonneg hΓ_nn fun i j ↦ (hC i j).le
  refine ⟨hΛ_nn, k, hk_pos, fun i j ↦ ?_⟩
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
  rw [hk_eq] at hk_all ⊢
  have hchainΓ : hasPosPathChain Γ i j (k - 1) :=
    (hasPosPathChain_iff_pow_pos hΓ_nn i j (k - 1)).mpr (hk_all i j)
  exact (hasPosPathChain_iff_pow_pos hΛ_nn i j (k - 1)).mp
    (hasPosPathChain_socialLearningMatrix_of_hasPosPathChain hΓ_nn hC hchainΓ)

/-- If `Γ` is primitive and the minimal credibility satisfies `0 < c_min`, then the social learning
matrix `socialLearningMatrix Γ (credibilityMatrix μ_E penalty L k c_min)` is primitive for every
population knowledge profile `k` (`lemma:primitive`). -/
theorem isPrimitive_socialLearningMatrix_credibility {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : Γ.IsPrimitive) {c_min : ℝ} (hc_min : 0 < c_min)
    (k : Fin N → ℰ → V) :
    (socialLearningMatrix Γ (credibilityMatrix μ_E penalty L k c_min)).IsPrimitive :=
  isPrimitive_socialLearningMatrix_of_pos hΓ fun i j ↦
    lt_of_lt_of_le hc_min (le_credibilityMatrix μ_E penalty L k c_min i j)

/-- Explicit uniform lower bound `m_λ` on the entries of `socialLearningMatrix Γ C` associated with
a structure matrix `Γ : Matrix (Fin N) (Fin N) ℝ` (`0 < N`) and minimal credibility `c_min`,
independent of the knowledge profile `k` and time `t`. -/
noncomputable def socialLearningLowerBound {N : ℕ} (hN : 0 < N)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (c_min : ℝ) : ℝ :=
  let univ_ne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  let γ_min := Finset.univ.inf' univ_ne (fun p ↦ Γ p.1 p.2)
  let γ_max := Finset.univ.sup' univ_ne (fun p ↦ Γ p.1 p.2)
  γ_min * c_min / ((N : ℝ) * (γ_max * max 1 c_min))

lemma socialLearningLowerBound_def {N : ℕ} (hN : 0 < N)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (c_min : ℝ) :
    socialLearningLowerBound hN Γ c_min =
      let univ_ne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
      (Finset.univ.inf' univ_ne (fun p ↦ Γ p.1 p.2)) * c_min /
        ((N : ℝ) * ((Finset.univ.sup' univ_ne (fun p ↦ Γ p.1 p.2)) * max 1 c_min)) :=
  rfl

/-- When `0 < N`, `Γ` has strictly positive entries, and `0 < c_min`,
`socialLearningLowerBound hN Γ c_min` is strictly positive. -/
theorem socialLearningLowerBound_pos {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : ∀ i j, 0 < Γ i j) {c_min : ℝ} (hc_min : 0 < c_min) :
    0 < socialLearningLowerBound hN Γ c_min := by
  rw [socialLearningLowerBound_def]
  set univ_ne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' univ_ne (fun p : Fin N × Fin N ↦ Γ p.1 p.2)
  have hγ_min : 0 < Finset.univ.inf' univ_ne (fun p ↦ Γ p.1 p.2) := by
    rw [hp]
    exact hΓ p.1 p.2
  have hγ_max : 0 < Finset.univ.sup' univ_ne (fun p ↦ Γ p.1 p.2) :=
    lt_of_lt_of_le (hΓ ⟨0, hN⟩ ⟨0, hN⟩)
      (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ Γ p.1 p.2)
        (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))
  have hc_max : 0 < max (1 : ℝ) c_min := lt_of_lt_of_le zero_lt_one (le_max_left 1 c_min)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity

/-- When `0 < N`, `Γ > 0`, and `0 < c_min`, `(N : ℝ) * socialLearningLowerBound hN Γ c_min ≤ 1`. -/
theorem natCast_mul_socialLearningLowerBound_le_one {N : ℕ} (hN : 0 < N)
    {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 < Γ i j) {c_min : ℝ} (hc_min : 0 < c_min) :
    (N : ℝ) * socialLearningLowerBound hN Γ c_min ≤ 1 := by
  rw [socialLearningLowerBound_def]
  set univ_ne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  set γ_min := Finset.univ.inf' univ_ne (fun p ↦ Γ p.1 p.2)
  set γ_max := Finset.univ.sup' univ_ne (fun p ↦ Γ p.1 p.2)
  have hγ_le : γ_min ≤ γ_max :=
    (Finset.inf'_le (f := fun p : Fin N × Fin N ↦ Γ p.1 p.2)
      (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩))).trans
      (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ Γ p.1 p.2)
        (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))
  have hγ_max_pos : 0 < γ_max :=
    lt_of_lt_of_le (hΓ ⟨0, hN⟩ ⟨0, hN⟩)
      (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ Γ p.1 p.2)
        (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))
  have hc_max_pos : 0 < max (1 : ℝ) c_min := lt_of_lt_of_le zero_lt_one (le_max_left 1 c_min)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * (γ_max * max 1 c_min) := by positivity
  rw [← mul_div_assoc, div_le_one hden_pos]
  refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
  exact mul_le_mul hγ_le (le_max_right 1 c_min) hc_min.le hγ_max_pos.le

/-- When `0 < N`, `Γ > 0`, and `0 < c_min`, `socialLearningLowerBound hN Γ c_min ≤ (N : ℝ)⁻¹`. -/
theorem socialLearningLowerBound_le_inv_natCast {N : ℕ} (hN : 0 < N)
    {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 < Γ i j) {c_min : ℝ} (hc_min : 0 < c_min) :
    socialLearningLowerBound hN Γ c_min ≤ (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← one_div, le_div_iff₀' hN_pos]
  exact natCast_mul_socialLearningLowerBound_le_one hN hΓ hc_min

/-- Uniform positive lower bound (`lemma:lambda>eps`): if `0 < N`, `Γ > 0`, and `0 < c_min`, every
entry of `socialLearningMatrix Γ (credibilityMatrix μ_E penalty L k c_min)` is bounded below by
`socialLearningLowerBound hN Γ c_min`, uniformly over all `μ_E`, `penalty`, `L`, and profiles
`k`. -/
theorem socialLearningLowerBound_le_socialLearningMatrix {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 < Γ i j)
    {c_min : ℝ} (hc_min : 0 < c_min) (k : Fin N → ℰ → V) (i j : Fin N) :
    socialLearningLowerBound hN Γ c_min ≤
      socialLearningMatrix Γ (credibilityMatrix μ_E penalty L k c_min) i j := by
  rw [socialLearningLowerBound_def]
  set univ_ne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' univ_ne (fun p : Fin N × Fin N ↦ Γ p.1 p.2)
  have hγ_min : 0 < Finset.univ.inf' univ_ne (fun p ↦ Γ p.1 p.2) := by
    rw [hp]
    exact hΓ p.1 p.2
  exact socialLearningMatrix_ge_of_bounds hN hγ_min hc_min
    (fun a b ↦ Finset.inf'_le (f := fun p : Fin N × Fin N ↦ Γ p.1 p.2) (Finset.mem_univ (a, b)))
    (fun a b ↦ Finset.le_sup' (f := fun p : Fin N × Fin N ↦ Γ p.1 p.2) (Finset.mem_univ (a, b)))
    (le_credibilityMatrix μ_E penalty L k c_min)
    (credibilityMatrix_le_max_one μ_E penalty L k c_min) i j

/-- Existential statement of `lemma:lambda>eps`: if `0 < N`, `Γ > 0`, and `0 < c_min`, there exists
`mLam > 0` independent of `k` bounding all entries of `socialLearningMatrix` from below. -/
theorem exists_pos_le_socialLearningMatrix_credibility {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 < Γ i j)
    {c_min : ℝ} (hc_min : 0 < c_min) :
    ∃ mLam > 0, ∀ (k : Fin N → ℰ → V) (i j : Fin N),
      mLam ≤ socialLearningMatrix Γ (credibilityMatrix μ_E penalty L k c_min) i j :=
  ⟨socialLearningLowerBound hN Γ c_min, socialLearningLowerBound_pos hN hΓ hc_min,
    socialLearningLowerBound_le_socialLearningMatrix μ_E penalty L hN hΓ hc_min⟩

end SocialLearningEigenvalues

/-! ### 2. Vector-valued oscillation seminorm and Dobrushin contraction -/

section VectorSpan

variable {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]

/-- Pairwise oscillation seminorm `max_{i, j} ‖u i - u j‖` of a tuple `u : Fin N → E` (equal to `0`
when `N = 0`). -/
noncomputable def vecSpan (u : Fin N → E) : ℝ :=
  if h : 0 < N then
    Finset.univ.sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩ (fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖)
  else 0

lemma vecSpan_def (u : Fin N → E) :
    vecSpan u =
      if h : 0 < N then
        Finset.univ.sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩
          (fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖)
      else 0 :=
  rfl

lemma vecSpan_of_pos (hN : 0 < N) (u : Fin N → E) :
    vecSpan u =
      Finset.univ.sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        (fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖) := by
  rw [vecSpan_def]
  split_ifs
  rfl

/-- Every pairwise norm difference `‖u i - u j‖` is bounded above by `vecSpan u`. -/
theorem norm_sub_le_vecSpan (u : Fin N → E) (i j : Fin N) : ‖u i - u j‖ ≤ vecSpan u := by
  rw [vecSpan_of_pos i.pos]
  exact Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖) (Finset.mem_univ (i, j))

/-- For `0 ≤ c`, `vecSpan u ≤ c` iff every pairwise norm difference satisfies `‖u i - u j‖ ≤ c`. -/
theorem vecSpan_le_iff {u : Fin N → E} {c : ℝ} (hc : 0 ≤ c) :
    vecSpan u ≤ c ↔ ∀ i j : Fin N, ‖u i - u j‖ ≤ c := by
  refine ⟨fun h i j ↦ (norm_sub_le_vecSpan u i j).trans h, fun h ↦ ?_⟩
  rw [vecSpan_def]
  split_ifs with hN
  · exact Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2
  · exact hc

/-- `vecSpan u` is always nonnegative. -/
theorem vecSpan_nonneg (u : Fin N → E) : 0 ≤ vecSpan u := by
  rw [vecSpan_def]
  split_ifs with hN
  · exact le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖)
        (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))
  · exact le_rfl

lemma vecSpan_const (v : E) : vecSpan (fun _ : Fin N ↦ v) = 0 :=
  le_antisymm ((vecSpan_le_iff le_rfl).mpr fun _ _ ↦ by simp) (vecSpan_nonneg _)

@[simp, grind =]
lemma vecSpan_zero : vecSpan (0 : Fin N → E) = 0 :=
  vecSpan_const 0

@[simp, grind =]
lemma vecSpan_neg (u : Fin N → E) : vecSpan (-u) = vecSpan u := by
  refine le_antisymm ((vecSpan_le_iff (vecSpan_nonneg u)).mpr fun i j ↦ ?_)
    ((vecSpan_le_iff (vecSpan_nonneg (-u))).mpr fun i j ↦ ?_)
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
    exact norm_sub_le_vecSpan u j i
  · have h := norm_sub_le_vecSpan (-u) j i
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg] at h
    exact h

@[simp, grind =]
lemma vecSpan_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (u : Fin N → E) :
    vecSpan (c • u) = ‖c‖ * vecSpan u := by
  refine le_antisymm ((vecSpan_le_iff (mul_nonneg (norm_nonneg c) (vecSpan_nonneg u))).mpr
    fun i j ↦ ?_) ?_
  · simp only [Pi.smul_apply, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_vecSpan u i j) (norm_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [vecSpan_def]
      split_ifs with hN
      · obtain ⟨p, _, hmax⟩ := Finset.exists_mem_eq_sup'
          ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖)
        rw [hmax]
        calc
          ‖c‖ * ‖u p.1 - u p.2‖ = ‖(c • u) p.1 - (c • u) p.2‖ := by
            simp only [Pi.smul_apply, ← smul_sub, norm_smul]
          _ ≤ vecSpan (c • u) := norm_sub_le_vecSpan (c • u) p.1 p.2
      · rw [mul_zero]
        exact vecSpan_nonneg (c • u)

/-- Triangle inequality for `vecSpan`. -/
theorem vecSpan_add_le (u v : Fin N → E) : vecSpan (u + v) ≤ vecSpan u + vecSpan v :=
  (vecSpan_le_iff (add_nonneg (vecSpan_nonneg u) (vecSpan_nonneg v))).mpr fun i j ↦ by
    have hsplit : (u + v) i - (u + v) j = (u i - u j) + (v i - v j) := by simp [add_sub_add_comm]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le_vecSpan u i j)
      (norm_sub_le_vecSpan v i j))

lemma vecSpan_sub_le (u v : Fin N → E) : vecSpan (u - v) ≤ vecSpan u + vecSpan v := by
  rw [sub_eq_add_neg]
  exact (vecSpan_add_le u (-v)).trans_eq (by rw [vecSpan_neg])

lemma vecSpan_sub_comm (u v : Fin N → E) : vecSpan (u - v) = vecSpan (v - u) := by
  rw [← vecSpan_neg, neg_sub]

lemma vecSpan_add_const (u : Fin N → E) (v : E) : vecSpan (fun i ↦ u i + v) = vecSpan u := by
  refine le_antisymm ((vecSpan_le_iff (vecSpan_nonneg u)).mpr fun i j ↦ ?_)
    ((vecSpan_le_iff (vecSpan_nonneg _)).mpr fun i j ↦ ?_)
  · simpa [add_sub_add_right_eq_sub] using norm_sub_le_vecSpan u i j
  · have h := norm_sub_le_vecSpan (fun k ↦ u k + v) i j
    simpa [add_sub_add_right_eq_sub] using h

lemma vecSpan_sub_const (u : Fin N → E) (v : E) : vecSpan (fun i ↦ u i - v) = vecSpan u := by
  simp_rw [sub_eq_add_neg]
  exact vecSpan_add_const u (-v)

lemma abs_vecSpan_sub_le (u v : Fin N → E) : |vecSpan u - vecSpan v| ≤ vecSpan (u - v) :=
  abs_sub_le_iff.mpr
    ⟨by linarith [sub_add_cancel u v ▸ vecSpan_add_le (u - v) v],
      by linarith [sub_add_cancel v u ▸ vecSpan_sub_comm u v ▸ vecSpan_add_le (v - u) u]⟩

lemma vecSpan_le_two_mul_norm (u : Fin N → E) : vecSpan u ≤ 2 * ‖u‖ :=
  (vecSpan_le_iff (by positivity)).mpr fun i j ↦ by
    calc
      ‖u i - u j‖ ≤ ‖u i‖ + ‖u j‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + ‖u‖ := add_le_add (norm_le_pi_norm u i) (norm_le_pi_norm u j)
      _ = 2 * ‖u‖ := by ring

/-- `vecSpan` is `2`-Lipschitz, hence continuous on `Fin N → E`. -/
theorem continuous_vecSpan : Continuous (vecSpan : (Fin N → E) → ℝ) :=
  LipschitzWith.continuous (K := 2) fun u v ↦ by
    rw [edist_dist, edist_dist]
    have hle : dist (vecSpan u) (vecSpan v) ≤ 2 * dist u v := by
      rw [Real.dist_eq, dist_eq_norm]
      exact (abs_vecSpan_sub_le u v).trans (vecSpan_le_two_mul_norm (u - v))
    simpa [ENNReal.coe_ofNat] using ENNReal.ofReal_le_ofReal hle

/-- In a normed group `E` (as opposed to a mere seminormed group), `vecSpan u = 0` iff `u` is
constant. -/
theorem vecSpan_eq_zero_iff {F : Type*} [NormedAddCommGroup F] {u : Fin N → F} :
    vecSpan u = 0 ↔ ∃ v : F, u = fun _ ↦ v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ vecSpan_const v⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨u ⟨0, hN⟩, funext fun i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ?_)⟩
    exact (norm_sub_le_vecSpan u i ⟨0, hN⟩).trans_eq h

/-- On real-valued vectors `u : Fin N → ℝ` (`[NeZero N]`), `vecSpan u` coincides with
`Matrix.spanSeminorm u`. -/
theorem vecSpan_eq_spanSeminorm [NeZero N] (u : Fin N → ℝ) :
    vecSpan u = Matrix.spanSeminorm u := by
  refine le_antisymm ((vecSpan_le_iff (Matrix.spanSeminorm_nonneg u)).mpr fun i j ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact Matrix.abs_sub_le_spanSeminorm u i j
  · rw [Matrix.spanSeminorm_le_iff]
    intro i j
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_sub_le_vecSpan u i j)

/-- If `A ∈ Matrix.rowStochastic ℝ (Fin N)` (`0 < N`) has all entries bounded below by `m_A`,
then `(N : ℝ) * m_A ≤ 1`. -/
theorem natCast_mul_le_one_of_mem_rowStochastic (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {m_A : ℝ} (hA_lo : ∀ i j, m_A ≤ A i j) :
    (N : ℝ) * m_A ≤ 1 := by
  calc
    (N : ℝ) * m_A = ∑ _j : Fin N, m_A := by simp [nsmul_eq_mul]
    _ ≤ ∑ j : Fin N, A ⟨0, hN⟩ j := Finset.sum_le_sum fun j _ ↦ hA_lo ⟨0, hN⟩ j
    _ = 1 := Matrix.sum_row_of_mem_rowStochastic hsto ⟨0, hN⟩

/-- If `A ∈ Matrix.rowStochastic ℝ (Fin N)` (`[NeZero N]`) has all entries bounded below by `m_A`,
then `Matrix.dobrushinCoeff A ≤ 1 - (N : ℝ) * m_A`. -/
theorem dobrushinCoeff_le_one_sub_natCast_mul [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ}
    {m_A : ℝ} (hA_lo : ∀ i j, m_A ≤ A i j) :
    Matrix.dobrushinCoeff A ≤ 1 - (N : ℝ) * m_A := by
  rw [Matrix.dobrushinCoeff_eq_sup']
  refine Finset.sup'_le _ _ fun xy _ ↦ sub_le_sub_left ?_ 1
  calc
    (N : ℝ) * m_A = ∑ _z : Fin N, m_A := by simp [nsmul_eq_mul]
    _ ≤ ∑ z : Fin N, min (A xy.1 z) (A xy.2 z) :=
        Finset.sum_le_sum fun z _ ↦ le_min (hA_lo xy.1 z) (hA_lo xy.2 z)

/-- **Vector-valued Dobrushin span contraction**: for any row-stochastic `A` on `Fin N`
(`[NeZero N]`) and any `u : Fin N → E` in a real normed space `E`,
`vecSpan (fun i ↦ ∑ j, A i j • u j) ≤ Matrix.dobrushinCoeff A * vecSpan u`. -/
theorem vecSpan_sum_smul_le_dobrushinCoeff [NormedSpace ℝ E] [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) (u : Fin N → E) :
    vecSpan (fun i ↦ ∑ j : Fin N, A i j • u j) ≤ Matrix.dobrushinCoeff A * vecSpan u := by
  refine (vecSpan_le_iff (mul_nonneg (Matrix.dobrushinCoeff_nonneg hsto)
    (vecSpan_nonneg u))).mpr fun i j ↦ ?_
  let w : Fin N → ℝ := fun k ↦ min (A i k) (A j k)
  have hw_i : ∀ k : Fin N, 0 ≤ A i k - w k := fun k ↦ sub_nonneg.mpr (min_le_left _ _)
  have hw_j : ∀ k : Fin N, 0 ≤ A j k - w k := fun k ↦ sub_nonneg.mpr (min_le_right _ _)
  set s : ℝ := 1 - ∑ k : Fin N, w k
  have hs_i : ∑ k : Fin N, (A i k - w k) = s := by
    rw [Finset.sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hsto i]
  have hs_j : ∑ k : Fin N, (A j k - w k) = s := by
    rw [Finset.sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hsto j]
  have hs_nn : 0 ≤ s := hs_i ▸ Finset.sum_nonneg fun k _ ↦ hw_i k
  have hs_dob : s ≤ Matrix.dobrushinCoeff A := by
    rw [Matrix.dobrushinCoeff_eq_sup']
    exact Finset.le_sup' (f := fun xy : Fin N × Fin N ↦ 1 - ∑ z : Fin N, min (A xy.1 z) (A xy.2 z))
      (Finset.mem_univ (i, j))
  have hdiff :
      (∑ k : Fin N, A i k • u k) - (∑ k : Fin N, A j k • u k) =
        (∑ k : Fin N, (A i k - w k) • u k) - (∑ k : Fin N, (A j k - w k) • u k) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hi0 : ∀ k : Fin N, A i k - w k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hw_i l).mp (hs_i.trans hs0.symm) k
        (Finset.mem_univ k)
    have hj0 : ∀ k : Fin N, A j k - w k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hw_j l).mp (hs_j.trans hs0.symm) k
        (Finset.mem_univ k)
    rw [hdiff]
    simp only [hi0, hj0, zero_smul, Finset.sum_const_zero, sub_self, norm_zero]
    exact mul_nonneg (Matrix.dobrushinCoeff_nonneg hsto) (vecSpan_nonneg u)
  · have hcouple :
        s • ((∑ k : Fin N, A i k • u k) - (∑ k : Fin N, A j k • u k)) =
          ∑ k : Fin N, ∑ l : Fin N, ((A i k - w k) * (A j l - w l)) • (u k - u l) := by
      rw [hdiff, smul_sub]
      nth_rw 1 [← hs_j]
      nth_rw 1 [← hs_i]
      have hterm1 :
          (∑ l : Fin N, (A j l - w l)) • (∑ k : Fin N, (A i k - w k) • u k) =
            ∑ k : Fin N, ∑ l : Fin N, ((A i k - w k) * (A j l - w l)) • u k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul, mul_comm]
      have hterm2 :
          (∑ k : Fin N, (A i k - w k)) • (∑ l : Fin N, (A j l - w l) • u l) =
            ∑ k : Fin N, ∑ l : Fin N, ((A i k - w k) * (A j l - w l)) • u l := by
        rw [Finset.smul_sum]
        simp_rw [Finset.sum_smul, smul_smul]
        exact Finset.sum_comm
      rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ (smul_sub _ _ _).symm
    have hnorm_couple :
        s * ‖(∑ k : Fin N, A i k • u k) - (∑ k : Fin N, A j k • u k)‖ ≤
          s * (s * vecSpan u) := by
      calc
        s * ‖(∑ k : Fin N, A i k • u k) - (∑ k : Fin N, A j k • u k)‖
          = ‖s • ((∑ k : Fin N, A i k • u k) - (∑ k : Fin N, A j k • u k))‖ := by
              rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        _ = ‖∑ k : Fin N, ∑ l : Fin N, ((A i k - w k) * (A j l - w l)) • (u k - u l)‖ := by
              rw [hcouple]
        _ ≤ ∑ k : Fin N, ∑ l : Fin N, ‖((A i k - w k) * (A j l - w l)) • (u k - u l)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _)
        _ ≤ ∑ k : Fin N, ∑ l : Fin N, ((A i k - w k) * (A j l - w l)) * vecSpan u := by
              refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hw_i k) (hw_j l))]
              exact mul_le_mul_of_nonneg_left (norm_sub_le_vecSpan u k l)
                (mul_nonneg (hw_i k) (hw_j l))
        _ = ∑ k : Fin N, (A i k - w k) * ((∑ l : Fin N, (A j l - w l)) * vecSpan u) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
        _ = s * (s * vecSpan u) := by
              rw [hs_j, ← Finset.sum_mul, hs_i]
    exact (le_of_mul_le_mul_left hnorm_couple hs_pos).trans
      (mul_le_mul_of_nonneg_right hs_dob (vecSpan_nonneg u))

/-- For any row-stochastic matrix `A` on `Fin N` (`0 < N`) with entries bounded below by `m_A`,
`vecSpan (fun i ↦ ∑ j, A i j • u j) ≤ (1 - (N : ℝ) * m_A) * vecSpan u`. -/
theorem vecSpan_sum_smul_le [NormedSpace ℝ E] (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    {m_A : ℝ} (hA_lo : ∀ i j, m_A ≤ A i j) (u : Fin N → E) :
    vecSpan (fun i ↦ ∑ j : Fin N, A i j • u j) ≤ (1 - (N : ℝ) * m_A) * vecSpan u := by
  have _ : NeZero N := ⟨hN.ne'⟩
  exact (vecSpan_sum_smul_le_dobrushinCoeff hsto u).trans
    (mul_le_mul_of_nonneg_right (dobrushinCoeff_le_one_sub_natCast_mul hA_lo)
      (vecSpan_nonneg u))

end VectorSpan

/-! ### 3. Quantitative spectral gap of positive row-stochastic matrices (`lemma:upperBound`) -/

section SpectralUpperBound

/-- Any matrix bounded below by a strictly positive constant `mLam > 0` is primitive (with power
`1`). -/
theorem isPrimitive_of_pos_le {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ} {mLam : ℝ} (hm : 0 < mLam)
    (hΛ_lo : ∀ i j, mLam ≤ Λ i j) : Λ.IsPrimitive :=
  ⟨fun i j ↦ hm.le.trans (hΛ_lo i j), 1, Nat.one_pos, fun i j ↦ by
    rw [pow_one]
    exact lt_of_lt_of_le hm (hΛ_lo i j)⟩

/-- Every complex eigenvalue `μ ≠ 1` of a row-stochastic matrix `Λ` on `Fin N` (`[NeZero N]`)
satisfies `‖μ‖ ≤ Matrix.dobrushinCoeff Λ`. -/
theorem norm_le_dobrushinCoeff_of_mem_spectrum {N : ℕ} [NeZero N]
    {Λ : Matrix (Fin N) (Fin N) ℝ} (hsto : Λ ∈ Matrix.rowStochastic ℝ (Fin N))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (Λ.map Complex.ofReal)) (hne : μ ≠ 1) :
    ‖μ‖ ≤ Matrix.dobrushinCoeff Λ := by
  have hN : 0 < N := NeZero.pos N
  obtain ⟨z, hz0, hz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hz_nonconst : 0 < vecSpan z := by
    refine lt_of_le_of_ne (vecSpan_nonneg z) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨c, hc⟩ := vecSpan_eq_zero_iff.mp h0
    have hc0 : c ≠ 0 := fun h ↦ hz0 (hc.trans (by subst h; rfl))
    have hi₀ := congrFun hz ⟨0, hN⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hc, ← Finset.sum_mul,
      ← Complex.ofReal_sum, Matrix.sum_row_of_mem_rowStochastic hsto ⟨0, hN⟩, Complex.ofReal_one,
      Pi.smul_apply, smul_eq_mul] at hi₀
    exact hne (mul_right_cancel₀ hc0 (by simpa using hi₀.symm))
  have hmul : (fun i : Fin N ↦ ∑ j : Fin N, Λ i j • z j) = μ • z := by
    rw [← hz]
    ext i
    simp [Matrix.mulVec, dotProduct, Complex.real_smul]
  have hspan := vecSpan_sum_smul_le_dobrushinCoeff hsto z
  rw [hmul, vecSpan_smul] at hspan
  exact le_of_mul_le_mul_right hspan hz_nonconst

/-- Every complex eigenvalue `μ ≠ 1` of a row-stochastic matrix `Λ` on `Fin N` (`0 < N`) with
entries `≥ mLam` satisfies `‖μ‖ ≤ 1 - (N : ℝ) * mLam` (`lemma:upperBound` / `alpha2<`). -/
theorem norm_le_one_sub_natCast_mul_of_mem_spectrum {N : ℕ} (hN : 0 < N)
    {Λ : Matrix (Fin N) (Fin N) ℝ} (hsto : Λ ∈ Matrix.rowStochastic ℝ (Fin N))
    {mLam : ℝ} (hΛ_lo : ∀ i j, mLam ≤ Λ i j)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (Λ.map Complex.ofReal)) (hne : μ ≠ 1) :
    ‖μ‖ ≤ 1 - (N : ℝ) * mLam := by
  have _ : NeZero N := ⟨hN.ne'⟩
  exact (norm_le_dobrushinCoeff_of_mem_spectrum hsto hμ hne).trans
    (dobrushinCoeff_le_one_sub_natCast_mul hΛ_lo)

/-- For a primitive row-stochastic matrix `Λ` on `Fin N` (`[NeZero N]`),
`Λ.secondEigenvalueAbs ≤ Matrix.dobrushinCoeff Λ`. -/
theorem secondEigenvalueAbs_le_dobrushinCoeff {N : ℕ} [NeZero N]
    {Λ : Matrix (Fin N) (Fin N) ℝ} (hsto : Λ ∈ Matrix.rowStochastic ℝ (Fin N))
    (hprim : Λ.IsPrimitive) :
    Λ.secondEigenvalueAbs ≤ Matrix.dobrushinCoeff Λ := by
  have hN : 0 < N := NeZero.pos N
  rw [Matrix.secondEigenvalueAbs_le_iff (Matrix.dobrushinCoeff_nonneg hsto)]
  rintro μ (⟨hne, hroot⟩ | ⟨rfl, hmult⟩)
  · exact norm_le_dobrushinCoeff_of_mem_spectrum hsto
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot) hne
  · have hrm : (Λ.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 :=
      charpoly_map_ofReal_rootMultiplicity_one_eq_one hN hsto
        (fun i j ↦ Or.inl (hasAccess_of_isPrimitive hprim i j))
    omega

/-- Sharp second-eigenvalue bound (`lemma:upperBound` / `alpha2<`): if `0 < N`, `0 < mLam`, and
`Λ` is row-stochastic with `∀ i j, mLam ≤ Λ i j`, then
`Λ.secondEigenvalueAbs ≤ 1 - (N : ℝ) * mLam`. -/
theorem secondEigenvalueAbs_le_one_sub_natCast_mul {N : ℕ} (hN : 0 < N)
    {Λ : Matrix (Fin N) (Fin N) ℝ} (hsto : Λ ∈ Matrix.rowStochastic ℝ (Fin N))
    {mLam : ℝ} (hm : 0 < mLam) (hΛ_lo : ∀ i j, mLam ≤ Λ i j) :
    Λ.secondEigenvalueAbs ≤ 1 - (N : ℝ) * mLam := by
  have _ : NeZero N := ⟨hN.ne'⟩
  exact (secondEigenvalueAbs_le_dobrushinCoeff hsto (isPrimitive_of_pos_le hm hΛ_lo)).trans
    (dobrushinCoeff_le_one_sub_natCast_mul hΛ_lo)

/-- Universal constant form of `lemma:upperBound` (`alpha2<`): for any `0 < N` and `0 < mLam`,
there exists a universal constant `MLam ∈ (0, 1)` (`MLam = min (N * mLam) (1 / 2)`) such that for
every row-stochastic matrix `Λ` of size `N` bounded below by `mLam`, `1` is a simple eigenvalue and
every other eigenvalue `μ` satisfies `‖μ‖ ≤ 1 - MLam` (`Λ.secondEigenvalueAbs ≤ 1 - MLam`). -/
theorem exists_universal_eigenvalue_upper_bound {N : ℕ} (hN : 0 < N) {mLam : ℝ} (hm : 0 < mLam) :
    ∃ MLam ∈ Set.Ioo (0 : ℝ) 1, ∀ Λ : Matrix (Fin N) (Fin N) ℝ,
      Λ ∈ Matrix.rowStochastic ℝ (Fin N) → (∀ i j, mLam ≤ Λ i j) →
        (Λ.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
        Λ.secondEigenvalueAbs ≤ 1 - MLam ∧
        ∀ μ ∈ spectrum ℂ (Λ.map Complex.ofReal), μ ≠ 1 → ‖μ‖ ≤ 1 - MLam := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨min ((N : ℝ) * mLam) (1 / 2), ⟨lt_min (mul_pos hN_pos hm) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun Λ hsto hΛ_lo ↦ ?_⟩
  have hprim := isPrimitive_of_pos_le hm hΛ_lo
  have hle : 1 - (N : ℝ) * mLam ≤ 1 - min ((N : ℝ) * mLam) (1 / 2) :=
    sub_le_sub_left (min_le_left _ _) 1
  exact ⟨charpoly_map_ofReal_rootMultiplicity_one_eq_one hN hsto
      (fun i j ↦ Or.inl (hasAccess_of_isPrimitive hprim i j)),
    (secondEigenvalueAbs_le_one_sub_natCast_mul hN hsto hm hΛ_lo).trans hle,
    fun μ hμ hne ↦ (norm_le_one_sub_natCast_mul_of_mem_spectrum hN hsto hΛ_lo hμ hne).trans hle⟩

end SpectralUpperBound

end Papers.arxiv_1911_05482
