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

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_1911_05482.SocialLearningSpectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Vector-Space Invariant Contraction and Cucker–Smale Counterexample

This file formalizes the invariant decomposition `ℝ^N = ℳ ⊕ 𝒲` for primitive positive
row-stochastic matrices, the split distance combining the `ℓ²` consensus projection with the
oscillation norm on `𝒲`, the finite-dimensional contraction lemma, and the `3 × 3` irreducible
zero-diagonal counterexample with non-real complex eigenvalues.

## Main declarations

* `Papers.arxiv_1911_05482.consensusSubspace`,
  `Papers.arxiv_1911_05482.disagreementSubspace`,
  `Papers.arxiv_1911_05482.stationaryVec`, `Papers.arxiv_1911_05482.finVecSplitDist`,
  `Papers.arxiv_1911_05482.primitive_stochastic_vector_contraction`: invariant decomposition
  `ℝ^N = ℳ ⊕ 𝒲`, oscillation norm on `𝒲`, split metric `d` on `ℝ^N`, and contraction of
  `d(A x, ℳ)`.
* `Papers.arxiv_1911_05482.cuckerSmaleCounterexampleMatrix`,
  `Papers.arxiv_1911_05482.cuckerSmaleCounterexampleMatrix_complex_eigenvalues`: the `3 × 3`
  irreducible row-stochastic matrix with zero diagonal having two non-real eigenvalues
  `-1 / 2 ± i √6 / 8`.

## Source correspondence

Corresponds to Lemma 4 and Remark 5 in Section 3.3 ("Contraction of a stochastic primitive
matrix") of `arXiv:1911.05482v1`.

## Formalization notes

In Lemma 4 (proof display in Section 3.3), `‖A x_𝒲‖ ≥ (1 - N m_A) ‖x_𝒲‖` is a typo for
`‖A x_𝒲‖ ≤ (1 - N m_A) ‖x_𝒲‖` matching the main contraction inequality.
-/

@[expose] public section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_1911_05482

/-! ### 4. Vector-space invariant decomposition, contraction (`lem:contraction`), and Cucker–Smale
counterexample (`rem:errorCuckerSmale`) -/

section VectorSpaceContraction

/-- Consensus subspace `ℳ = ℝ · 1` of constant vectors in `Fin N → ℝ`. -/
def consensusSubspace (N : ℕ) : Submodule ℝ (Fin N → ℝ) :=
  Submodule.span ℝ {(1 : Fin N → ℝ)}

lemma consensusSubspace_def (N : ℕ) :
    consensusSubspace N = Submodule.span ℝ {(1 : Fin N → ℝ)} :=
  rfl

@[simp, grind =]
lemma mem_consensusSubspace_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ consensusSubspace N ↔ ∃ c : ℝ, x = c • (1 : Fin N → ℝ) := by
  rw [consensusSubspace_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Disagreement hyperplane `𝒲 = {x | π ⬝ᵥ x = 0}` associated with a stationary weight `π`. -/
def disagreementSubspace {N : ℕ} (π : Fin N → ℝ) : Submodule ℝ (Fin N → ℝ) where
  carrier := {x | π ⬝ᵥ x = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, dotProduct_add] at ha hb ⊢
    linarith
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, dotProduct_smul, smul_eq_mul] at hx ⊢
    rw [hx, mul_zero]

@[simp, grind =]
lemma mem_disagreementSubspace_iff {N : ℕ} {π x : Fin N → ℝ} :
    x ∈ disagreementSubspace π ↔ π ⬝ᵥ x = 0 :=
  Iff.rfl

/-- Projection `x_ℳ = (π ⬝ᵥ x) • 1` onto `consensusSubspace N` along `disagreementSubspace π`. -/
def consensusProj {N : ℕ} (π x : Fin N → ℝ) : Fin N → ℝ :=
  (π ⬝ᵥ x) • (1 : Fin N → ℝ)

lemma consensusProj_def {N : ℕ} (π x : Fin N → ℝ) :
    consensusProj π x = (π ⬝ᵥ x) • (1 : Fin N → ℝ) :=
  rfl

/-- Complementary projection `x_𝒲 = x - (π ⬝ᵥ x) • 1` onto `disagreementSubspace π`. -/
def disagreementProj {N : ℕ} (π x : Fin N → ℝ) : Fin N → ℝ :=
  x - consensusProj π x

lemma disagreementProj_def {N : ℕ} (π x : Fin N → ℝ) :
    disagreementProj π x = x - consensusProj π x :=
  rfl

lemma consensusProj_mem {N : ℕ} (π x : Fin N → ℝ) :
    consensusProj π x ∈ consensusSubspace N :=
  mem_consensusSubspace_iff.mpr ⟨π ⬝ᵥ x, rfl⟩

lemma disagreementProj_mem {N : ℕ} {π : Fin N → ℝ} (hπ : ∑ i, π i = 1) (x : Fin N → ℝ) :
    disagreementProj π x ∈ disagreementSubspace π := by
  rw [mem_disagreementSubspace_iff, disagreementProj_def, consensusProj_def, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  have h1 : π ⬝ᵥ (1 : Fin N → ℝ) = 1 := by simpa [dotProduct] using hπ
  rw [h1, mul_one, sub_self]

@[simp, grind =]
lemma consensusProj_add_disagreementProj {N : ℕ} (π x : Fin N → ℝ) :
    consensusProj π x + disagreementProj π x = x :=
  add_sub_cancel _ _

lemma consensusProj_eq_self_of_mem {N : ℕ} {π : Fin N → ℝ} (hπ : ∑ i, π i = 1)
    {m : Fin N → ℝ} (hm : m ∈ consensusSubspace N) : consensusProj π m = m := by
  obtain ⟨c, rfl⟩ := mem_consensusSubspace_iff.mp hm
  have h1 : π ⬝ᵥ (1 : Fin N → ℝ) = 1 := by simpa [dotProduct] using hπ
  rw [consensusProj_def, dotProduct_smul, h1, smul_eq_mul, mul_one]

lemma disagreementProj_eq_zero_of_mem {N : ℕ} {π : Fin N → ℝ} (hπ : ∑ i, π i = 1)
    {m : Fin N → ℝ} (hm : m ∈ consensusSubspace N) : disagreementProj π m = 0 := by
  rw [disagreementProj_def, consensusProj_eq_self_of_mem hπ hm, sub_self]

lemma consensusProj_eq_zero_of_mem_disagreement {N : ℕ} {π w : Fin N → ℝ}
    (hw : w ∈ disagreementSubspace π) : consensusProj π w = 0 := by
  rw [consensusProj_def, mem_disagreementSubspace_iff.mp hw, zero_smul]

lemma disagreementProj_eq_self_of_mem {N : ℕ} {π w : Fin N → ℝ}
    (hw : w ∈ disagreementSubspace π) : disagreementProj π w = w := by
  rw [disagreementProj_def, consensusProj_eq_zero_of_mem_disagreement hw, sub_zero]

/-- Direct-sum decomposition `ℝ^N = ℳ ⊕ 𝒲` (`lem:contraction` (1)) for any `π` with
`∑ i, π i = 1`. -/
theorem isCompl_consensusSubspace_disagreementSubspace {N : ℕ} {π : Fin N → ℝ}
    (hπ : ∑ i, π i = 1) :
    IsCompl (consensusSubspace N) (disagreementSubspace π) := by
  have h1 : π ⬝ᵥ (1 : Fin N → ℝ) = 1 := by simpa [dotProduct] using hπ
  refine IsCompl.of_eq ?_ ?_
  · ext x
    simp only [Submodule.mem_inf, mem_consensusSubspace_iff, mem_disagreementSubspace_iff,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨c, hc⟩, h0⟩ ↦ ?_, fun hx ↦ ⟨⟨0, by simp [hx]⟩, by simp [hx]⟩⟩
    rw [hc, dotProduct_smul, h1, smul_eq_mul, mul_one] at h0
    rw [hc, h0, zero_smul]
  · ext x
    simp only [Submodule.mem_top, iff_true]
    rw [← consensusProj_add_disagreementProj π x]
    exact Submodule.add_mem_sup (consensusProj_mem π x) (disagreementProj_mem hπ x)

/-- Both `consensusSubspace N` and `disagreementSubspace π` are `A`-invariant whenever `A` is
row-stochastic and `π ᵥ* A = π` (`lem:contraction` (1)). -/
theorem consensus_and_disagreement_invariant {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {π : Fin N → ℝ} (hπA : π ᵥ* A = π) :
    Submodule.map A.mulVecLin (consensusSubspace N) ≤ consensusSubspace N ∧
      Submodule.map A.mulVecLin (disagreementSubspace π) ≤ disagreementSubspace π := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := mem_consensusSubspace_iff.mp hx
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.one_vecMul_of_mem_rowStochastic hsto]
    exact mem_consensusSubspace_iff.mpr ⟨c, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_disagreementSubspace_iff, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, hπA]
    exact mem_disagreementSubspace_iff.mp hw

lemma consensusProj_mulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {π : Fin N → ℝ}
    (hπA : π ᵥ* A = π) (x : Fin N → ℝ) :
    consensusProj π (A *ᵥ x) = consensusProj π x := by
  rw [consensusProj_def, consensusProj_def, Matrix.dotProduct_mulVec, hπA]

lemma disagreementProj_mulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {π : Fin N → ℝ} (hπA : π ᵥ* A = π)
    (x : Fin N → ℝ) :
    disagreementProj π (A *ᵥ x) = A *ᵥ disagreementProj π x := by
  rw [disagreementProj_def, consensusProj_mulVec hπA, disagreementProj_def, Matrix.mulVec_sub,
    consensusProj_def, Matrix.mulVec_smul, Matrix.one_vecMul_of_mem_rowStochastic hsto]

/-- Unique strictly positive left stationary distribution `π` of an irreducible row-stochastic
matrix `A` on `Fin N` (`[NeZero N]`). -/
noncomputable def stationaryVec {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) (hirr : A.IsIrreducible) : Fin N → ℝ :=
  (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hsto hirr).choose

lemma stationaryVec_spec {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) (hirr : A.IsIrreducible) :
    (∀ i, 0 < stationaryVec hsto hirr i) ∧
      (∑ i, stationaryVec hsto hirr i = 1) ∧
      stationaryVec hsto hirr ᵥ* A = stationaryVec hsto hirr :=
  (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hsto hirr).choose_spec.1

lemma stationaryVec_eq_iff {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) (hirr : A.IsIrreducible) (π : Fin N → ℝ) :
    stationaryVec hsto hirr = π ↔ (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* A = π := by
  have huniq := Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hsto hirr
  exact ⟨fun h ↦ h ▸ stationaryVec_spec hsto hirr, fun hπ ↦ (huniq.choose_spec.2 π hπ).symm⟩

/-- On `disagreementSubspace π` (`∑ i, π i = 1`, `[NeZero N]`), `Matrix.spanSeminorm` is positive
definite (`Matrix.spanSeminorm w = 0 ↔ w = 0`), hence defines a genuine norm on `𝒲`. -/
theorem spanSeminorm_eq_zero_iff_on_disagreementSubspace {N : ℕ} [NeZero N]
    {π : Fin N → ℝ} (hπ : ∑ i, π i = 1) {w : Fin N → ℝ} (hw : w ∈ disagreementSubspace π) :
    Matrix.spanSeminorm w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ Matrix.spanSeminorm_zero⟩
  obtain ⟨c, hc⟩ := Matrix.spanSeminorm_eq_zero_iff.mp h0
  have hw0 : π ⬝ᵥ w = 0 := mem_disagreementSubspace_iff.mp hw
  have hconst : w = c • (1 : Fin N → ℝ) := by ext i; simp [hc]
  have h1 : π ⬝ᵥ (1 : Fin N → ℝ) = 1 := by simpa [dotProduct] using hπ
  rw [hconst, dotProduct_smul, h1, smul_eq_mul, mul_one] at hw0
  rw [hconst, hw0, zero_smul]

/-- Split metric `d(x, y) = ‖x_ℳ - y_ℳ‖₂ + spanSeminorm (x_𝒲 - y_𝒲)` on `Fin N → ℝ` (`[NeZero N]`)
constructed in the proof of `lem:contraction`. -/
noncomputable def finVecSplitDist {N : ℕ} [NeZero N] (π x y : Fin N → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (consensusProj π x - consensusProj π y)‖ +
    Matrix.spanSeminorm (disagreementProj π x - disagreementProj π y)

lemma finVecSplitDist_def {N : ℕ} [NeZero N] (π x y : Fin N → ℝ) :
    finVecSplitDist π x y =
      ‖WithLp.toLp 2 (consensusProj π x - consensusProj π y)‖ +
        Matrix.spanSeminorm (disagreementProj π x - disagreementProj π y) :=
  rfl

lemma finVecSplitDist_nonneg {N : ℕ} [NeZero N] (π x y : Fin N → ℝ) :
    0 ≤ finVecSplitDist π x y := by
  rw [finVecSplitDist_def]
  exact add_nonneg (norm_nonneg _) (Matrix.spanSeminorm_nonneg _)

@[simp, grind =]
lemma finVecSplitDist_self {N : ℕ} [NeZero N] (π x : Fin N → ℝ) :
    finVecSplitDist π x x = 0 := by
  rw [finVecSplitDist_def]
  simp

lemma finVecSplitDist_comm {N : ℕ} [NeZero N] (π x y : Fin N → ℝ) :
    finVecSplitDist π x y = finVecSplitDist π y x := by
  have hneg : -(consensusProj π x - consensusProj π y) = consensusProj π y - consensusProj π x :=
    neg_sub _ _
  rw [finVecSplitDist_def, finVecSplitDist_def, ← hneg, WithLp.toLp_neg, norm_neg,
    Matrix.spanSeminorm_sub_comm]

lemma finVecSplitDist_triangle {N : ℕ} [NeZero N] (π x y z : Fin N → ℝ) :
    finVecSplitDist π x z ≤ finVecSplitDist π x y + finVecSplitDist π y z := by
  rw [finVecSplitDist_def, finVecSplitDist_def, finVecSplitDist_def]
  have h1 : ‖WithLp.toLp 2 (consensusProj π x - consensusProj π z)‖ ≤
      ‖WithLp.toLp 2 (consensusProj π x - consensusProj π y)‖ +
        ‖WithLp.toLp 2 (consensusProj π y - consensusProj π z)‖ := by
    have hsplit : consensusProj π x - consensusProj π z =
        (consensusProj π x - consensusProj π y) + (consensusProj π y - consensusProj π z) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hsplit, WithLp.toLp_add]
    exact norm_add_le _ _
  have h2 : Matrix.spanSeminorm (disagreementProj π x - disagreementProj π z) ≤
      Matrix.spanSeminorm (disagreementProj π x - disagreementProj π y) +
        Matrix.spanSeminorm (disagreementProj π y - disagreementProj π z) := by
    have hsplit : disagreementProj π x - disagreementProj π z =
        (disagreementProj π x - disagreementProj π y) +
          (disagreementProj π y - disagreementProj π z) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hsplit]
    exact Matrix.spanSeminorm_add_le _ _
  linarith

lemma finVecSplitDist_eq_zero_iff {N : ℕ} [NeZero N] {π : Fin N → ℝ} (hπ : ∑ i, π i = 1)
    (x y : Fin N → ℝ) : finVecSplitDist π x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ finVecSplitDist_self π x⟩
  rw [finVecSplitDist_def] at h0
  have hn1 : 0 ≤ ‖WithLp.toLp 2 (consensusProj π x - consensusProj π y)‖ := norm_nonneg _
  have hn2 : 0 ≤ Matrix.spanSeminorm (disagreementProj π x - disagreementProj π y) :=
    Matrix.spanSeminorm_nonneg _
  have hm : consensusProj π x = consensusProj π y := by
    have hnorm0 : ‖WithLp.toLp 2 (consensusProj π x - consensusProj π y)‖ = 0 := by linarith
    have h := congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0)
    rw [WithLp.ofLp_toLp, WithLp.ofLp_zero] at h
    exact sub_eq_zero.mp h
  have hw_mem : disagreementProj π x - disagreementProj π y ∈ disagreementSubspace π :=
    Submodule.sub_mem _ (disagreementProj_mem hπ x) (disagreementProj_mem hπ y)
  have hw : disagreementProj π x = disagreementProj π y :=
    sub_eq_zero.mp ((spanSeminorm_eq_zero_iff_on_disagreementSubspace hπ hw_mem).mp
      (by linarith))
  calc
    x = consensusProj π x + disagreementProj π x := (consensusProj_add_disagreementProj π x).symm
    _ = consensusProj π y + disagreementProj π y := by rw [hm, hw]
    _ = y := consensusProj_add_disagreementProj π y

/-- Exact formula for the metric distance from any `z : Fin N → ℝ` to `consensusSubspace N`:
`inf_{m ∈ ℳ} d(z, m) = spanSeminorm (disagreementProj π z) = spanSeminorm z`. -/
theorem sInf_finVecSplitDist_consensusSubspace {N : ℕ} [NeZero N] {π : Fin N → ℝ}
    (hπ : ∑ i, π i = 1) (z : Fin N → ℝ) :
    sInf (finVecSplitDist π z '' (consensusSubspace N : Set (Fin N → ℝ))) =
      Matrix.spanSeminorm (disagreementProj π z) := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨m, _, hr⟩ ↦ hr ▸ finVecSplitDist_nonneg π z m⟩
      ⟨consensusProj π z, consensusProj_mem π z, ?_⟩
    rw [finVecSplitDist_def, consensusProj_eq_self_of_mem hπ (consensusProj_mem π z),
      disagreementProj_eq_zero_of_mem hπ (consensusProj_mem π z), sub_self, sub_zero,
      WithLp.toLp_zero, norm_zero, zero_add]
  · refine le_csInf ⟨finVecSplitDist π z 0, 0, Submodule.zero_mem _, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    rw [finVecSplitDist_def, disagreementProj_eq_zero_of_mem hπ hm, sub_zero]
    linarith [norm_nonneg (WithLp.toLp 2 (consensusProj π z - consensusProj π m))]

lemma spanSeminorm_disagreementProj {N : ℕ} [NeZero N] (π z : Fin N → ℝ) :
    Matrix.spanSeminorm (disagreementProj π z) = Matrix.spanSeminorm z := by
  have h : disagreementProj π z = z + Function.const (Fin N) (-(π ⬝ᵥ z)) := by
    ext i
    simp [disagreementProj_def, consensusProj_def, sub_eq_add_neg]
  rw [h, Matrix.spanSeminorm_add_const]

/-- Complete statement of `lem:contraction`: for any row-stochastic `A` on `Fin N` (`[NeZero N]`)
with entries bounded below by `m_A > 0` and unique positive stationary vector `π`, `ℝ^N = ℳ ⊕ 𝒲`
is `A`-invariant, and for all `x_ℳ ∈ ℳ` and `x_𝒲 ∈ 𝒲`:
(1) `d(x_𝒲, ℳ) = spanSeminorm x_𝒲`,
(2) `d(x_ℳ + x_𝒲, ℳ) = d(x_𝒲, ℳ)`,
(3) `d(A *ᵥ (x_ℳ + x_𝒲), ℳ) ≤ (1 - N * m_A) * d(x_ℳ + x_𝒲, ℳ)`. -/
theorem primitive_stochastic_vector_contraction {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    {m_A : ℝ} (hm : 0 < m_A) (hA_lo : ∀ i j, m_A ≤ A i j) :
    let hirr := (isPrimitive_of_pos_le hm hA_lo).isIrreducible
    let π := stationaryVec hsto hirr
    let d_set := fun z ↦ sInf (finVecSplitDist π z '' (consensusSubspace N : Set (Fin N → ℝ)))
    IsCompl (consensusSubspace N) (disagreementSubspace π) ∧
      Submodule.map A.mulVecLin (consensusSubspace N) ≤ consensusSubspace N ∧
      Submodule.map A.mulVecLin (disagreementSubspace π) ≤ disagreementSubspace π ∧
      (∀ x_𝒲 ∈ disagreementSubspace π, d_set x_𝒲 = Matrix.spanSeminorm x_𝒲) ∧
      (∀ x_ℳ ∈ consensusSubspace N, ∀ x_𝒲 ∈ disagreementSubspace π,
        d_set (x_ℳ + x_𝒲) = d_set x_𝒲 ∧
          d_set (A *ᵥ (x_ℳ + x_𝒲)) ≤ (1 - (N : ℝ) * m_A) * d_set (x_ℳ + x_𝒲)) := by
  have hN : 0 < N := NeZero.pos N
  set hirr := (isPrimitive_of_pos_le hm hA_lo).isIrreducible
  set π := stationaryVec hsto hirr
  obtain ⟨_, hπ_sum, hπA⟩ := stationaryVec_spec hsto hirr
  obtain ⟨hinv_M, hinv_W⟩ := consensus_and_disagreement_invariant hsto hπA
  refine ⟨isCompl_consensusSubspace_disagreementSubspace hπ_sum, hinv_M, hinv_W, ?_, ?_⟩
  · intro x_𝒲 hx_𝒲
    dsimp only
    rw [sInf_finVecSplitDist_consensusSubspace hπ_sum, disagreementProj_eq_self_of_mem hx_𝒲]
  · intro x_ℳ hx_ℳ x_𝒲 hx_𝒲
    have hd_sum : disagreementProj π (x_ℳ + x_𝒲) = x_𝒲 := by
      have hlin : disagreementProj π (x_ℳ + x_𝒲) =
          disagreementProj π x_ℳ + disagreementProj π x_𝒲 := by
        ext i
        simp [disagreementProj_def, consensusProj_def, dotProduct_add, add_smul]
        ring
      rw [hlin, disagreementProj_eq_zero_of_mem hπ_sum hx_ℳ, zero_add,
        disagreementProj_eq_self_of_mem hx_𝒲]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [sInf_finVecSplitDist_consensusSubspace hπ_sum,
        sInf_finVecSplitDist_consensusSubspace hπ_sum, hd_sum,
        disagreementProj_eq_self_of_mem hx_𝒲]
    · dsimp only
      rw [sInf_finVecSplitDist_consensusSubspace hπ_sum,
        sInf_finVecSplitDist_consensusSubspace hπ_sum, spanSeminorm_disagreementProj,
        spanSeminorm_disagreementProj]
      exact (Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul hsto _).trans
        (mul_le_mul_of_nonneg_right (dobrushinCoeff_le_one_sub_natCast_mul hA_lo)
          (Matrix.spanSeminorm_nonneg _))

/-- The `3 × 3` row-stochastic zero-diagonal matrix `[[0, 1/2, 1/2], [3/4, 0, 1/4], [1/8, 7/8, 0]]`
from Remark `rem:errorCuckerSmale`. -/
noncomputable def cuckerSmaleCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1 / 2, 1 / 2], ![3 / 4, 0, 1 / 4], ![1 / 8, 7 / 8, 0]]

lemma cuckerSmaleCounterexampleMatrix_def :
    cuckerSmaleCounterexampleMatrix =
      Matrix.of ![![(0 : ℝ), 1 / 2, 1 / 2], ![3 / 4, 0, 1 / 4], ![1 / 8, 7 / 8, 0]] :=
  rfl

/-- `cuckerSmaleCounterexampleMatrix` is row-stochastic. -/
theorem cuckerSmaleCounterexampleMatrix_mem_rowStochastic :
    cuckerSmaleCounterexampleMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cuckerSmaleCounterexampleMatrix_def]
  · fin_cases i <;> norm_num [cuckerSmaleCounterexampleMatrix_def, Fin.sum_univ_three]

/-- `cuckerSmaleCounterexampleMatrix` is irreducible (its square has strictly positive entries), so
every pair of states communicates in both directions. -/
theorem isIrreducible_cuckerSmaleCounterexampleMatrix :
    cuckerSmaleCounterexampleMatrix.IsIrreducible := by
  have hnn : ∀ i j : Fin 3, 0 ≤ cuckerSmaleCounterexampleMatrix i j := fun i j ↦
    Matrix.nonneg_of_mem_rowStochastic cuckerSmaleCounterexampleMatrix_mem_rowStochastic
  refine (Matrix.isIrreducible_iff_forall_hasAccess hnn).mpr fun i j ↦ ⟨2, by omega, ?_⟩
  rw [sq]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [cuckerSmaleCounterexampleMatrix_def]

/-- Exact characteristic polynomial `(X - 1) * (X^2 + X + 11 / 32)` of
`cuckerSmaleCounterexampleMatrix`. -/
theorem cuckerSmaleCounterexampleMatrix_charpoly :
    cuckerSmaleCounterexampleMatrix.charpoly =
      (X - 1) * (X ^ 2 + X + Polynomial.C (11 / 32 : ℝ)) := by
  have h1 : (X - 1 : ℝ[X]) * (X ^ 2 + X + Polynomial.C (11 / 32 : ℝ)) =
      X ^ 3 + Polynomial.C (-21 / 32 : ℝ) * X - Polynomial.C (11 / 32 : ℝ) := by
    have hC : Polynomial.C (11 / 32 : ℝ) - 1 = Polynomial.C (-21 / 32 : ℝ) := by
      rw [← map_one Polynomial.C, ← map_sub]
      norm_num
    calc
      (X - 1 : ℝ[X]) * (X ^ 2 + X + Polynomial.C (11 / 32 : ℝ))
        = X ^ 3 + (Polynomial.C (11 / 32 : ℝ) - 1) * X - Polynomial.C (11 / 32 : ℝ) := by ring
      _ = X ^ 3 + Polynomial.C (-21 / 32 : ℝ) * X - Polynomial.C (11 / 32 : ℝ) := by rw [hC]
  rw [h1, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, cuckerSmaleCounterexampleMatrix_def, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_mul_C] <;>
    norm_num

/-- Verification of Remark `rem:errorCuckerSmale`: `cuckerSmaleCounterexampleMatrix` is
row-stochastic and irreducible (hence weakly irreducible), yet has two distinct non-real complex
eigenvalues `-1 / 2 ± i √6 / 8` and no real eigenvalues other than `1`. -/
theorem cuckerSmaleCounterexampleMatrix_complex_eigenvalues :
    cuckerSmaleCounterexampleMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      (∀ i j : Fin 3, Matrix.HasAccess cuckerSmaleCounterexampleMatrix i j) ∧
      (∃ μ₁ μ₂ : ℂ,
        μ₁ ∈ spectrum ℂ (cuckerSmaleCounterexampleMatrix.map Complex.ofReal) ∧
        μ₂ ∈ spectrum ℂ (cuckerSmaleCounterexampleMatrix.map Complex.ofReal) ∧
        μ₁ ≠ μ₂ ∧ μ₁.im ≠ 0 ∧ μ₂.im ≠ 0) ∧
      ∀ r : ℝ, r ∈ spectrum ℝ cuckerSmaleCounterexampleMatrix → r = 1 := by
  refine ⟨cuckerSmaleCounterexampleMatrix_mem_rowStochastic,
    fun i j ↦ isIrreducible_cuckerSmaleCounterexampleMatrix.hasAccess i j, ?_, ?_⟩
  · let μ₁ : ℂ := (-1 / 2 : ℂ) + ((Real.sqrt 6 / 8 : ℝ) : ℂ) * Complex.I
    let μ₂ : ℂ := (-1 / 2 : ℂ) - ((Real.sqrt 6 / 8 : ℝ) : ℂ) * Complex.I
    have hsq6 : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    have him_pos : 0 < Real.sqrt 6 / 8 := by positivity
    have hroot : ∀ μ : ℂ, μ ^ 2 + μ + (11 / 32 : ℂ) = 0 →
        μ ∈ spectrum ℂ (cuckerSmaleCounterexampleMatrix.map Complex.ofReal) := fun μ hq ↦ by
      have hmap : cuckerSmaleCounterexampleMatrix.map Complex.ofReal =
          cuckerSmaleCounterexampleMatrix.map Complex.ofRealHom := rfl
      rw [hmap, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
        Matrix.charpoly_map cuckerSmaleCounterexampleMatrix Complex.ofRealHom,
        cuckerSmaleCounterexampleMatrix_charpoly]
      simp [hq]
    have hq₁ : μ₁ ^ 2 + μ₁ + (11 / 32 : ℂ) = 0 := by
      dsimp [μ₁]
      push_cast
      have hid : ((-1 / 2 : ℂ) + (Real.sqrt 6 : ℂ) / 8 * Complex.I) ^ 2 +
          ((-1 / 2 : ℂ) + (Real.sqrt 6 : ℂ) / 8 * Complex.I) + (11 / 32 : ℂ) =
          (3 / 32 : ℂ) + (Real.sqrt 6 : ℂ) ^ 2 / 64 * Complex.I ^ 2 := by ring
      rw [hid, hsq6, Complex.I_sq]
      norm_num
    have hq₂ : μ₂ ^ 2 + μ₂ + (11 / 32 : ℂ) = 0 := by
      dsimp [μ₂]
      push_cast
      have hid : ((-1 / 2 : ℂ) - (Real.sqrt 6 : ℂ) / 8 * Complex.I) ^ 2 +
          ((-1 / 2 : ℂ) - (Real.sqrt 6 : ℂ) / 8 * Complex.I) + (11 / 32 : ℂ) =
          (3 / 32 : ℂ) + (Real.sqrt 6 : ℂ) ^ 2 / 64 * Complex.I ^ 2 := by ring
      rw [hid, hsq6, Complex.I_sq]
      norm_num
    have him₁ : μ₁.im = Real.sqrt 6 / 8 := by simp [μ₁]
    have him₂ : μ₂.im = -(Real.sqrt 6 / 8) := by simp [μ₂]
    refine ⟨μ₁, μ₂, hroot μ₁ hq₁, hroot μ₂ hq₂, ?_, ?_, ?_⟩
    · intro heq
      have h := congrArg Complex.im heq
      linarith [him₁, him₂]
    · linarith
    · linarith
  · intro r hr
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
      cuckerSmaleCounterexampleMatrix_charpoly] at hr
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow, eval_C,
      mul_eq_zero, sub_eq_zero] at hr
    rcases hr with rfl | hquad
    · rfl
    · exfalso
      nlinarith [sq_nonneg (r + 1 / 2)]

end VectorSpaceContraction

end Papers.arxiv_1911_05482
