module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Scott, Eric Mjolsness, "Novel
   diffusion-derived distance measures for graphs", arXiv:1909.04203 (v1),
   https://arxiv.org/abs/1909.04203. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Diffusion-Derived Distance Measures for Graphs: Core Definitions

Core definitions for C. B. Scott and E. Mjolsness,
*Novel diffusion-derived distance measures for graphs* (`arXiv:1909.04203v1`, `GDWEC.tex`),
built on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.lapMatrix`,
`SimpleGraph.boxProd`, `Combinatorics.Grid.rectGridGraph`, `SimpleGraph.pathGraph`,
`SimpleGraph.cycleGraph`, `completeGraph`, `NormedSpace.exp`, `Matrix.IsOrthonormalCols`,
`Matrix.stiefelMatrixSet`, and the Frobenius norm `Matrix.Norms.Frobenius`).

## Main declarations

* `Papers.arxiv_1909_04203.paperLaplacian`: negative combinatorial graph Laplacian
  `L(G) = A(G) - D(G) = -(G.lapMatrix ℝ)`.
* `Papers.arxiv_1909_04203.lapExpKernel`: Laplacian exponential kernel `exp(t • L(G))`.
* `Papers.arxiv_1909_04203.IsOrthoProlongation`,
  `Papers.arxiv_1909_04203.isOrthoProlongation_iff_isOrthonormalCols`,
  `Papers.arxiv_1909_04203.isOrthoProlongation_iff_mem_stiefelMatrixSet`,
  `Papers.arxiv_1909_04203.IsTransitiveConstraint`,
  `Papers.arxiv_1909_04203.entrySupportDegree`,
  `Papers.arxiv_1909_04203.IsSparseProlongation`: prolongation matrix constraints.
* `Papers.arxiv_1909_04203.expDiffObj`, `Papers.arxiv_1909_04203.expDiffDistSq`,
  `Papers.arxiv_1909_04203.expDiffDistSq_eq_sSup_nonneg`,
  `Papers.arxiv_1909_04203.expDiffDist`: exponential diffusion distance `D^2` and `D`
  (plus fixed-parameter restrictions `expDiffDistAtTimeAlpha`, `expDiffDistAtTime`,
  `expDiffDistAtAlpha`).
* `Papers.arxiv_1909_04203.linearDiffObj`, `Papers.arxiv_1909_04203.linearDiffDistSq`,
  `Papers.arxiv_1909_04203.linearDiffDist`: early-time linear diffusion distance `\tilde{D}^2`
  and `\tilde{D}`.
* `Papers.arxiv_1909_04203.tsgddObj`, `Papers.arxiv_1909_04203.tsgddSq`,
  `Papers.arxiv_1909_04203.tsgdd`: Time-Scaled Graph Diffusion Distance `\tilde{D}^2_r` and
  `\tilde{D}_r`.
* `Papers.arxiv_1909_04203.regExpDiffObj`, `Papers.arxiv_1909_04203.regExpDiffDist`,
  `Papers.arxiv_1909_04203.regExpDiffDist_eq_sSup_pos`,
  `Papers.arxiv_1909_04203.regLinearDiffObj`, `Papers.arxiv_1909_04203.regLinearDiffDist`:
  regularized diffusion distances `D_{\mathrm{reg}}` and `\tilde{D}_{\mathrm{reg}}`.
* `Papers.arxiv_1909_04203.IsPremetric`, `Papers.arxiv_1909_04203.IsPseudometric`,
  `Papers.arxiv_1909_04203.IsRhoInframetric`: generalized metric axioms.
* `Papers.arxiv_1909_04203.squareGridGraph`,
  `Papers.arxiv_1909_04203.squareGridGraph_eq_rectGridGraph`,
  `Papers.arxiv_1909_04203.multiBarbellGraph`,
  `Papers.arxiv_1909_04203.IsGraphLineage`: concrete graph families and graph lineages.

## Source correspondence

* `GDWEC.tex:254-264`, `GDWEC.tex:466-470`: `IsPremetric`, `IsPseudometric`, `IsRhoInframetric`.
* `GDWEC.tex:291-292`: `paperLaplacian` (`L(G) = A(G) - D(G)`), Frobenius norm `‖·‖`.
* `GDWEC.tex:306-318`, `GDWEC.tex:1181-1186`: `IsGraphLineage`, `squareGridGraph`,
  `squareGridGraph_eq_rectGridGraph`, `multiBarbellGraph`, `SimpleGraph.boxProd`.
* `GDWEC.tex:328-330`: `hammondDiffDistSq`.
* `GDWEC.tex:341-406`: `lapExpKernel`, `expDiffObj`, `expDiffDistSq`,
  `expDiffDistSq_eq_sSup_nonneg`, `expDiffDist`, `expDiffDistAtTimeAlpha`,
  `expDiffDistAtTime`, `expDiffDistAtAlpha`.
* `GDWEC.tex:364-376`: `linearDiffObj`, `linearDiffDistSq`, `linearDiffDist`,
  `linearDiffDistAtAlpha`.
* `GDWEC.tex:412-416`: `tsgddObj`, `tsgddSq`, `tsgdd`.
* `GDWEC.tex:425-454`: `IsOrthoProlongation`, `isOrthoProlongation_iff_isOrthonormalCols`,
  `isOrthoProlongation_iff_mem_stiefelMatrixSet`, `IsTransitiveConstraint`,
  `entrySupportDegree`, `IsSparseProlongation`, `isTransitiveConstraint_isOrthoProlongation`.
* `GDWEC.tex:1459-1463`, `GDWEC.tex:1529-1531`: `regExpDiffObj`, `regExpDiffDistAtTime`,
  `regExpDiffDist`, `regExpDiffDist_eq_sSup_pos`, `regLinearDiffObj`, `regLinearDiffDist`.

## Formalization notes

* In Section 2.1 (`eqn:D_limit_2`, `GDWEC.tex:394-397`), the authors assert
  `\lim_{t_c \to \infty} D^2(G_1, G_2 \mid t_c, \alpha = 1, P = [I; 0]) = 0` to deduce
  boundedness in `t`. When `n_1 < n_2` (e.g., `K_1` and `K_2`, where the limit is `1/2`, or
  `Pa_2` and `Pa_3`, where it is `1/3`), that limit is strictly positive, though
  `D^2(G_1, G_2 \mid t)` is nonetheless uniformly bounded above by `(√n_1 + √n_2)^2` for all
  `t \ge 0`.
* In Section 6 (`GDWEC.tex:1530`), the third term of `\tilde{D}_{\mathrm{reg}}` is typeset with
  `P L_2` (incompatible dimensions when `n_1 \neq n_2`) instead of `L_2 P`; `regLinearDiffObj`
  uses `L_2 * P` matching `regExpDiffObj` in `GDWEC.tex:1461-1462`.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_1909_04203

/-! ### 1. Generalized Metric Axioms -/

section MetricAxioms

/-- A symmetric non-negative bivariate function `d(x, y) ≥ 0` with `d(x, y) = d(y, x)`. -/
def IsPremetric {α : Type*} (d : α → α → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x)

/-- Definitional unfolding of `IsPremetric`. -/
theorem isPremetric_def {α : Type*} (d : α → α → ℝ) :
    IsPremetric d = ((∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x)) := by
  unfold IsPremetric
  rfl

/-- Characterization of `IsPremetric`. -/
@[simp, grind =]
theorem isPremetric_iff {α : Type*} {d : α → α → ℝ} :
    IsPremetric d ↔ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) := by
  rw [isPremetric_def]

/-- A pseudometric: a premetric satisfying the triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)`. -/
def IsPseudometric {α : Type*} (d : α → α → ℝ) : Prop :=
  IsPremetric d ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- Definitional unfolding of `IsPseudometric`. -/
theorem isPseudometric_def {α : Type*} (d : α → α → ℝ) :
    IsPseudometric d = (IsPremetric d ∧ ∀ x y z, d x z ≤ d x y + d y z) := by
  unfold IsPseudometric
  rfl

/-- Characterization of `IsPseudometric`. -/
@[simp, grind =]
theorem isPseudometric_iff {α : Type*} {d : α → α → ℝ} :
    IsPseudometric d ↔ IsPremetric d ∧ ∀ x y z, d x z ≤ d x y + d y z := by
  rw [isPseudometric_def]

/-- A `ρ`-inframetric: a premetric satisfying `d(x, z) ≤ ρ * (d(x, y) + d(y, z))` and
`d(x, y) = 0 ↔ x = y`. -/
def IsRhoInframetric {α : Type*} (ρ : ℝ) (d : α → α → ℝ) : Prop :=
  IsPremetric d ∧ (∀ x y z, d x z ≤ ρ * (d x y + d y z)) ∧ (∀ x y, d x y = 0 ↔ x = y)

/-- Definitional unfolding of `IsRhoInframetric`. -/
theorem isRhoInframetric_def {α : Type*} (ρ : ℝ) (d : α → α → ℝ) :
    IsRhoInframetric ρ d =
      (IsPremetric d ∧ (∀ x y z, d x z ≤ ρ * (d x y + d y z)) ∧ (∀ x y, d x y = 0 ↔ x = y)) := by
  unfold IsRhoInframetric
  rfl

/-- Characterization of `IsRhoInframetric`. -/
@[simp, grind =]
theorem isRhoInframetric_iff {α : Type*} {ρ : ℝ} {d : α → α → ℝ} :
    IsRhoInframetric ρ d ↔
      IsPremetric d ∧ (∀ x y z, d x z ≤ ρ * (d x y + d y z)) ∧ (∀ x y, d x y = 0 ↔ x = y) := by
  rw [isRhoInframetric_def]

end MetricAxioms

/-! ### 2. Graph Laplacian and Exponential Kernel -/

section GraphLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Negative combinatorial Laplacian `L(G) = A(G) - D(G) = -(G.lapMatrix ℝ)` (`GDWEC.tex:291`),
chosen so that `L(G)` is negative semidefinite and agrees with the continuum Laplacian sign
convention. -/
noncomputable def paperLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  -(G.lapMatrix ℝ)

/-- Definitional unfolding of `paperLaplacian`. -/
theorem paperLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    paperLaplacian G = -(G.lapMatrix ℝ) := by
  unfold paperLaplacian
  rfl

/-- Entrywise formula for `paperLaplacian G`. -/
@[simp, grind =]
theorem paperLaplacian_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    paperLaplacian G u v =
      if u = v then -(G.degree u : ℝ) else if G.Adj u v then 1 else 0 := by
  rw [paperLaplacian_def, Matrix.neg_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp [Matrix.diagonal_apply_eq]
  · simp [huv, Matrix.diagonal_apply_ne]

/-- `paperLaplacian G` is symmetric. -/
theorem isSymm_paperLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (paperLaplacian G).IsSymm := by
  rw [paperLaplacian_def]
  exact (SimpleGraph.isSymm_lapMatrix (G := G) (R := ℝ)).neg

/-- `paperLaplacian G` is Hermitian. -/
theorem isHermitian_paperLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (paperLaplacian G).IsHermitian := by
  rw [paperLaplacian_def]
  exact (SimpleGraph.isHermitian_lapMatrix (G := G) (R := ℝ)).neg

/-- `-(paperLaplacian G)` is positive semidefinite. -/
theorem posSemidef_neg_paperLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (-paperLaplacian G).PosSemidef := by
  rw [paperLaplacian_def, neg_neg]
  exact SimpleGraph.posSemidef_lapMatrix (G := G) (R := ℝ)

/-- The Laplacian exponential kernel `exp(t • L(G))` at diffusion time `t : ℝ`. -/
noncomputable def lapExpKernel (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    Matrix V V ℝ :=
  NormedSpace.exp (t • paperLaplacian G)

/-- Definitional unfolding of `lapExpKernel`. -/
theorem lapExpKernel_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    lapExpKernel G t = NormedSpace.exp (t • paperLaplacian G) := by
  unfold lapExpKernel
  rfl

/-- At `t = 0`, the Laplacian exponential kernel is the identity matrix. -/
@[simp]
theorem lapExpKernel_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapExpKernel G 0 = 1 := by
  rw [lapExpKernel_def, zero_smul, NormedSpace.exp_zero]

/-- `lapExpKernel G t` is symmetric for every `t : ℝ`. -/
theorem isSymm_lapExpKernel (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    (lapExpKernel G t).IsSymm := by
  rw [lapExpKernel_def]
  exact Matrix.IsSymm.exp ((isSymm_paperLaplacian G).smul t)

/-- `lapExpKernel G t` is Hermitian for every `t : ℝ`. -/
theorem isHermitian_lapExpKernel (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    (lapExpKernel G t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isSymm_lapExpKernel G t).eq

/-- Semigroup property `exp((s + t) • L(G)) = exp(s • L(G)) * exp(t • L(G))`. -/
theorem lapExpKernel_add (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℝ) :
    lapExpKernel G (s + t) = lapExpKernel G s * lapExpKernel G t := by
  rw [lapExpKernel_def, lapExpKernel_def, lapExpKernel_def, add_smul]
  exact NormedSpace.exp_add_of_commute
    (Commute.smul_left (Commute.smul_right (Commute.refl _) t) s)

end GraphLaplacian

/-! ### 3. Prolongation Constraints and Sparsity -/

section Constraints

/-- Column-orthonormality constraint `Pᵀ * P = 1` on a rectangular prolongation matrix
`P : Matrix V₂ V₁ ℝ` (`GDWEC.tex:350`, `434`). -/
def IsOrthoProlongation {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    (P : Matrix V₂ V₁ ℝ) : Prop :=
  P.transpose * P = 1

/-- Definitional unfolding of `IsOrthoProlongation`. -/
theorem isOrthoProlongation_def {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    (P : Matrix V₂ V₁ ℝ) :
    IsOrthoProlongation P = (P.transpose * P = 1) := by
  unfold IsOrthoProlongation
  rfl

/-- Characterization of `IsOrthoProlongation`. -/
@[simp, grind =]
theorem isOrthoProlongation_iff {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} :
    IsOrthoProlongation P ↔ P.transpose * P = 1 := by
  rw [isOrthoProlongation_def]

/-- Column-orthonormality `IsOrthoProlongation P` coincides with `P.IsOrthonormalCols`. -/
theorem isOrthoProlongation_iff_isOrthonormalCols {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} :
    IsOrthoProlongation P ↔ P.IsOrthonormalCols := by
  rw [isOrthoProlongation_iff, Matrix.isOrthonormalCols_iff]

/-- Column-orthonormality `IsOrthoProlongation P` coincides with membership in
`Matrix.stiefelMatrixSet V₂ V₁`. -/
theorem isOrthoProlongation_iff_mem_stiefelMatrixSet {V₁ V₂ : Type*} [Fintype V₂]
    [DecidableEq V₁] {P : Matrix V₂ V₁ ℝ} :
    IsOrthoProlongation P ↔ P ∈ Matrix.stiefelMatrixSet V₂ V₁ := by
  rw [Matrix.mem_stiefelMatrixSet_iff]
  exact isOrthoProlongation_iff_isOrthonormalCols

/-- Identity matrix satisfies `IsOrthoProlongation`. -/
theorem isOrthoProlongation_one (V : Type*) [Fintype V] [DecidableEq V] :
    IsOrthoProlongation (1 : Matrix V V ℝ) := by
  rw [isOrthoProlongation_iff, Matrix.transpose_one, Matrix.one_mul]

/-- Product of two column-orthonormal matrices is column-orthonormal. -/
theorem IsOrthoProlongation.mul {V₁ V₂ V₃ : Type*} [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] {P₃₂ : Matrix V₃ V₂ ℝ} {P₂₁ : Matrix V₂ V₁ ℝ}
    (h₃₂ : IsOrthoProlongation P₃₂) (h₂₁ : IsOrthoProlongation P₂₁) :
    IsOrthoProlongation (P₃₂ * P₂₁) := by
  rw [isOrthoProlongation_iff] at h₃₂ h₂₁ ⊢
  calc (P₃₂ * P₂₁).transpose * (P₃₂ * P₂₁)
      = P₂₁.transpose * (P₃₂.transpose * P₃₂) * P₂₁ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = P₂₁.transpose * (1 : Matrix V₂ V₂ ℝ) * P₂₁ := by rw [h₃₂]
    _ = P₂₁.transpose * P₂₁ := by rw [Matrix.mul_one]
    _ = 1 := h₂₁

/-- Standard zero-padded isometric embedding `Fin n₁ → Fin n₂` (`n₁ ≤ n₂`), sending `i` to
`Fin.castLE h i` (`[I_{n₁}; 0]` in `GDWEC.tex:381`). -/
def standardEmbeddingProlongation {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    Matrix (Fin n₂) (Fin n₁) ℝ :=
  Matrix.of fun i j ↦ if i = Fin.castLE h j then 1 else 0

/-- Entrywise formula for `standardEmbeddingProlongation`. -/
@[simp, grind =]
theorem standardEmbeddingProlongation_apply {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (i : Fin n₂) (j : Fin n₁) :
    standardEmbeddingProlongation h i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  unfold standardEmbeddingProlongation
  simp [Fin.ext_iff]

/-- `standardEmbeddingProlongation` satisfies `IsOrthoProlongation` whenever `n₁ ≤ n₂`. -/
theorem isOrthoProlongation_standardEmbedding {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    IsOrthoProlongation (standardEmbeddingProlongation h) := by
  rw [isOrthoProlongation_iff]
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ i : Fin n₂,
      (standardEmbeddingProlongation h).transpose j₁ i *
        standardEmbeddingProlongation h i j₂ =
          if (i : ℕ) = (j₁ : ℕ) ∧ (i : ℕ) = (j₂ : ℕ) then 1 else 0 := fun i ↦ by
    simp only [Matrix.transpose_apply, standardEmbeddingProlongation_apply]
    by_cases h1 : (i : ℕ) = (j₁ : ℕ) <;> by_cases h2 : (i : ℕ) = (j₂ : ℕ) <;> simp [h1, h2]
  simp_rw [hterm]
  by_cases hj : j₁ = j₂
  · subst hj
    have hj_lt : (j₁ : ℕ) < n₂ := lt_of_lt_of_le j₁.isLt h
    rw [ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim), Finset.sum_eq_single ⟨j₁, hj_lt⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ (j₁ : ℕ) := fun hval ↦ hi (Fin.ext hval)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr (fun heq ↦ (hj heq).elim), Finset.sum_eq_zero]
    intro i _
    have hne : ¬ ((i : ℕ) = (j₁ : ℕ) ∧ (i : ℕ) = (j₂ : ℕ)) := fun ⟨h1, h2⟩ ↦
      hj (Fin.ext (h1.symm.trans h2))
    exact ite_eq_right_iff.mpr (fun h12 ↦ (hne h12).elim)

/-- Transitivity of a family of prolongation constraints `C` indexed by pairs of finite vertex
types (`GDWEC.tex:429-432`): `C P₃₂ ∧ C P₂₁ → C (P₃₂ * P₂₁)`. -/
def IsTransitiveConstraint.{u}
    (C : ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂],
      Matrix V₂ V₁ ℝ → Prop) : Prop :=
  ∀ {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {P₃₂ : Matrix V₃ V₂ ℝ} {P₂₁ : Matrix V₂ V₁ ℝ},
    C P₃₂ → C P₂₁ → C (P₃₂ * P₂₁)

/-- Definitional unfolding of `IsTransitiveConstraint`. -/
theorem isTransitiveConstraint_def.{u}
    (C : ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂],
      Matrix V₂ V₁ ℝ → Prop) :
    IsTransitiveConstraint C =
      (∀ {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
        [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
        {P₃₂ : Matrix V₃ V₂ ℝ} {P₂₁ : Matrix V₂ V₁ ℝ},
        C P₃₂ → C P₂₁ → C (P₃₂ * P₂₁)) := by
  unfold IsTransitiveConstraint
  rfl

/-- Characterization of `IsTransitiveConstraint`. -/
@[simp, grind =]
theorem isTransitiveConstraint_iff.{u}
    {C : ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂],
      Matrix V₂ V₁ ℝ → Prop} :
    IsTransitiveConstraint C ↔
      (∀ {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
        [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
        {P₃₂ : Matrix V₃ V₂ ℝ} {P₂₁ : Matrix V₂ V₁ ℝ},
        C P₃₂ → C P₂₁ → C (P₃₂ * P₂₁)) := by
  rw [isTransitiveConstraint_def]

/-- `IsOrthoProlongation` is a transitive constraint. -/
theorem isTransitiveConstraint_isOrthoProlongation :
    IsTransitiveConstraint (fun P ↦ IsOrthoProlongation P) :=
  fun h₃₂ h₂₁ ↦ IsOrthoProlongation.mul h₃₂ h₂₁

/-- Entrywise fanout degree `\mathrm{degree}_{i,j}(M)` of a matrix `M : Matrix V₂ V₁ ℝ`,
counting nonzero entries in row `i` or column `j` (`GDWEC.tex:441`, `452`):
`#{(k, l) | M k l ≠ 0 ∧ (k = i ∨ l = j)}`. -/
noncomputable def entrySupportDegree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (M : Matrix V₂ V₁ ℝ) (i : V₂) (j : V₁) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V₂ × V₁ ↦ M p.1 p.2 ≠ 0 ∧ (p.1 = i ∨ p.2 = j)).card

/-- Definitional unfolding of `entrySupportDegree`. -/
theorem entrySupportDegree_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (M : Matrix V₂ V₁ ℝ) (i : V₂) (j : V₁) :
    entrySupportDegree M i j =
      (Finset.univ.filter fun p : V₂ × V₁ ↦ M p.1 p.2 ≠ 0 ∧ (p.1 = i ∨ p.2 = j)).card := by
  unfold entrySupportDegree
  congr

/-- Transitive power-law sparsity constraint (`GDWEC.tex:436-444`): `P` is column-orthonormal and
every `(i, j)` satisfies `\mathrm{degree}_{i,j}(P) ≤ (|V₂| / |V₁|)^s`. -/
def IsSparseProlongation (s : ℝ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (P : Matrix V₂ V₁ ℝ) : Prop :=
  IsOrthoProlongation P ∧
    ∀ (i : V₂) (j : V₁),
      (entrySupportDegree P i j : ℝ) ≤ ((Fintype.card V₂ : ℝ) / (Fintype.card V₁ : ℝ)) ^ s

/-- Definitional unfolding of `IsSparseProlongation`. -/
theorem isSparseProlongation_def (s : ℝ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (P : Matrix V₂ V₁ ℝ) :
    IsSparseProlongation s P =
      (IsOrthoProlongation P ∧
        ∀ (i : V₂) (j : V₁),
          (entrySupportDegree P i j : ℝ) ≤
            ((Fintype.card V₂ : ℝ) / (Fintype.card V₁ : ℝ)) ^ s) := by
  unfold IsSparseProlongation
  rfl

/-- Characterization of `IsSparseProlongation`. -/
@[simp, grind =]
theorem isSparseProlongation_iff (s : ℝ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] {P : Matrix V₂ V₁ ℝ} :
    IsSparseProlongation s P ↔
      IsOrthoProlongation P ∧
        ∀ (i : V₂) (j : V₁),
          (entrySupportDegree P i j : ℝ) ≤
            ((Fintype.card V₂ : ℝ) / (Fintype.card V₁ : ℝ)) ^ s := by
  rw [isSparseProlongation_def]

end Constraints

/-! ### 4. Graph Diffusion Distance Objectives and Variants -/

section DistanceDefinitions

/-- Hammond et al. (2013) squared diffusion distance between equal-sized graphs `G₁, G₂` on `V`
(`GDWEC.tex:328-330`): `\sup_{t > 0} ‖exp(t L₁) - exp(t L₂)‖_F^2`. -/
noncomputable def hammondDiffDistSq {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = ‖lapExpKernel G₁ t - lapExpKernel G₂ t‖ ^ 2}

/-- Definitional unfolding of `hammondDiffDistSq`. -/
theorem hammondDiffDistSq_def {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    hammondDiffDistSq G₁ G₂ =
      sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = ‖lapExpKernel G₁ t - lapExpKernel G₂ t‖ ^ 2} := by
  unfold hammondDiffDistSq
  rfl

/-- Squared exponential diffusion objective `‖P exp((t/α) L₁) - exp(α t L₂) P‖_F^2`
(`GDWEC.tex:343`). -/
noncomputable def expDiffObj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (P : Matrix V₂ V₁ ℝ) : ℝ :=
  ‖P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (α * t) * P‖ ^ 2

/-- Definitional unfolding of `expDiffObj`. -/
theorem expDiffObj_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    expDiffObj G₁ G₂ t α P =
      ‖P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (α * t) * P‖ ^ 2 := by
  unfold expDiffObj
  rfl

/-- `expDiffObj` is always non-negative. -/
theorem expDiffObj_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    0 ≤ expDiffObj G₁ G₂ t α P :=
  sq_nonneg _

/-- Squared exponential diffusion distance `D^2(G₁, G₂ | t, α)` at fixed `(t, α)` over
admissible prolongation matrices `P` (`C P`). -/
noncomputable def expDiffDistAtTimeAlpha {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ r = expDiffObj G₁ G₂ t α P}

/-- Definitional unfolding of `expDiffDistAtTimeAlpha`. -/
theorem expDiffDistAtTimeAlpha_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) :
    expDiffDistAtTimeAlpha C G₁ G₂ t α =
      sInf {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ r = expDiffObj G₁ G₂ t α P} := by
  unfold expDiffDistAtTimeAlpha
  rfl

/-- Squared exponential diffusion distance `D^2(G₁, G₂ | t)` at fixed `t`
(`\inf_{α > 0} \inf_{P|C}`). -/
noncomputable def expDiffDistAtTime {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ t α}

/-- Definitional unfolding of `expDiffDistAtTime`. -/
theorem expDiffDistAtTime_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t : ℝ) :
    expDiffDistAtTime C G₁ G₂ t =
      sInf {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ t α} := by
  unfold expDiffDistAtTime
  rfl

/-- Squared exponential diffusion distance `D^2(G₁, G₂ | α)` at fixed `α`
(`\sup_{t > 0} D^2(·|t, α)`). -/
noncomputable def expDiffDistAtAlpha {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ t α}

/-- Definitional unfolding of `expDiffDistAtAlpha`. -/
theorem expDiffDistAtAlpha_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) :
    expDiffDistAtAlpha C G₁ G₂ α =
      sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ t α} := by
  unfold expDiffDistAtAlpha
  rfl

/-- Squared exponential diffusion distance `D^2(G₁, G₂)` (`GDWEC.tex:343`):
`\sup_{t > 0} \inf_{α > 0} \inf_{P | C(P)} ‖P exp((t/α) L₁) - exp(α t L₂) P‖_F^2`. -/
noncomputable def expDiffDistSq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffDistAtTime C G₁ G₂ t}

/-- Definitional unfolding of `expDiffDistSq`. -/
theorem expDiffDistSq_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    expDiffDistSq C G₁ G₂ =
      sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffDistAtTime C G₁ G₂ t} := by
  unfold expDiffDistSq
  rfl

private theorem sSup_pos_eq_sSup_nonneg_of_zero {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ t : ℝ, 0 ≤ f t) :
    sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t} =
      sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = f t} := by
  let S_pos := {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t}
  let S_nonneg := {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = f t}
  have hne_pos : S_pos.Nonempty := ⟨f 1, 1, zero_lt_one, rfl⟩
  have hne_nonneg : S_nonneg.Nonempty := ⟨f 0, 0, le_rfl, rfl⟩
  have hbdd_iff : BddAbove S_pos ↔ BddAbove S_nonneg := by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, fun _ ⟨t, ht, hr⟩ ↦ hu ⟨t, ht.le, hr⟩⟩⟩
    have hu0 : 0 ≤ u := le_trans (hf_nn 1) (hu ⟨1, zero_lt_one, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hf0]; exact hu0
    · exact hu ⟨t, ht_pos, rfl⟩
  by_cases hbdd : BddAbove S_pos
  · have hbdd' : BddAbove S_nonneg := hbdd_iff.mp hbdd
    refine le_antisymm
      (csSup_le_csSup hbdd' hne_pos fun _ ⟨t, ht, hr⟩ ↦ ⟨t, ht.le, hr⟩)
      (csSup_le hne_nonneg ?_)
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hf0]; exact le_trans (hf_nn 1) (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
    · exact le_csSup hbdd ⟨t, ht_pos, rfl⟩
  · have hbdd' : ¬ BddAbove S_nonneg := mt hbdd_iff.mpr hbdd
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd']

/-- For any nonempty prolongation constraint `C`, `expDiffDistSq C G₁ G₂` equals the supremum over
`0 ≤ t` (`expDiffDistAtTime C G₁ G₂ 0 = 0`). -/
theorem expDiffDistSq_eq_sSup_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hC : ∃ P : Matrix V₂ V₁ ℝ, C P) :
    expDiffDistSq C G₁ G₂ =
      sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = expDiffDistAtTime C G₁ G₂ t} := by
  rw [expDiffDistSq_def]
  have ht_nn : ∀ t : ℝ, 0 ≤ expDiffDistAtTime C G₁ G₂ t := fun t ↦ by
    rw [expDiffDistAtTime_def]
    refine Real.sInf_nonneg fun _ ⟨α, _, hr⟩ ↦ hr ▸ ?_
    rw [expDiffDistAtTimeAlpha_def]
    exact Real.sInf_nonneg fun _ ⟨P, _, hr'⟩ ↦ hr' ▸ expDiffObj_nonneg G₁ G₂ t α P
  have ht0 : expDiffDistAtTime C G₁ G₂ 0 = 0 := by
    obtain ⟨P₀, hP₀⟩ := hC
    refine le_antisymm ?_ (ht_nn 0)
    rw [expDiffDistAtTime_def]
    have hbdd_α : BddBelow {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ 0 α} :=
      ⟨0, fun _ ⟨α, _, hr⟩ ↦ hr ▸ by
        rw [expDiffDistAtTimeAlpha_def]
        exact Real.sInf_nonneg fun _ ⟨P, _, hr'⟩ ↦ hr' ▸ expDiffObj_nonneg G₁ G₂ 0 α P⟩
    refine le_trans (csInf_le hbdd_α ⟨1, zero_lt_one, rfl⟩) ?_
    rw [expDiffDistAtTimeAlpha_def]
    have hbdd_P : BddBelow {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ r = expDiffObj G₁ G₂ 0 1 P} :=
      ⟨0, fun _ ⟨P, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁ G₂ 0 1 P⟩
    refine le_trans (csInf_le hbdd_P ⟨P₀, hP₀, rfl⟩) ?_
    rw [expDiffObj_def, zero_div, mul_zero, lapExpKernel_zero, lapExpKernel_zero,
      Matrix.mul_one, Matrix.one_mul, sub_self, norm_zero, sq, mul_zero]
  exact sSup_pos_eq_sSup_nonneg_of_zero ht0 ht_nn

/-- Exponential diffusion distance `D(G₁, G₂) = √(D^2(G₁, G₂))` (`GDWEC.tex:343`, `461`). -/
noncomputable def expDiffDist {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  Real.sqrt (expDiffDistSq C G₁ G₂)

/-- Definitional unfolding of `expDiffDist`. -/
theorem expDiffDist_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    expDiffDist C G₁ G₂ = Real.sqrt (expDiffDistSq C G₁ G₂) := by
  unfold expDiffDist
  rfl

/-- Squared early-time ("linear") diffusion objective `‖(1/α) P L₁ - α L₂ P‖_F^2`
(`GDWEC.tex:366`). -/
noncomputable def linearDiffObj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) : ℝ :=
  ‖(1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)‖ ^ 2

/-- Definitional unfolding of `linearDiffObj`. -/
theorem linearDiffObj_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    linearDiffObj G₁ G₂ α P =
      ‖(1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)‖ ^ 2 := by
  unfold linearDiffObj
  rfl

/-- `linearDiffObj` is always non-negative. -/
theorem linearDiffObj_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    0 ≤ linearDiffObj G₁ G₂ α P :=
  sq_nonneg _

/-- Early-time `t`-scaling identity (`GDWEC.tex:373-375`):
`‖(t/α) P L₁ - (α t) L₂ P‖_F^2 = t^2 ‖(1/α) P L₁ - α L₂ P‖_F^2`. -/
theorem norm_sq_linear_time_scale {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    ‖(t / α) • (P * paperLaplacian G₁) - (α * t) • (paperLaplacian G₂ * P)‖ ^ 2 =
      t ^ 2 * linearDiffObj G₁ G₂ α P := by
  have hmat :
      (t / α) • (P * paperLaplacian G₁) - (α * t) • (paperLaplacian G₂ * P) =
        t • ((1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)) := by
    rw [smul_sub, smul_smul, smul_smul]
    have h1 : t * (1 / α) = t / α := by ring
    have h2 : t * α = α * t := mul_comm t α
    rw [h1, h2]
  rw [hmat, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, linearDiffObj_def]

/-- Squared linear diffusion distance `\tilde{D}^2(G₁, G₂ | α)` at fixed `α`. -/
noncomputable def linearDiffDistAtAlpha {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ r = linearDiffObj G₁ G₂ α P}

/-- Definitional unfolding of `linearDiffDistAtAlpha`. -/
theorem linearDiffDistAtAlpha_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) :
    linearDiffDistAtAlpha C G₁ G₂ α =
      sInf {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ r = linearDiffObj G₁ G₂ α P} := by
  unfold linearDiffDistAtAlpha
  rfl

/-- Squared linear diffusion distance `\tilde{D}^2(G₁, G₂)` (`GDWEC.tex:366`). -/
noncomputable def linearDiffDistSq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  sInf {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = linearDiffDistAtAlpha C G₁ G₂ α}

/-- Definitional unfolding of `linearDiffDistSq`. -/
theorem linearDiffDistSq_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    linearDiffDistSq C G₁ G₂ =
      sInf {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = linearDiffDistAtAlpha C G₁ G₂ α} := by
  unfold linearDiffDistSq
  rfl

/-- Linear diffusion distance `\tilde{D}(G₁, G₂) = √(\tilde{D}^2(G₁, G₂))`. -/
noncomputable def linearDiffDist {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  Real.sqrt (linearDiffDistSq C G₁ G₂)

/-- Definitional unfolding of `linearDiffDist`. -/
theorem linearDiffDist_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    linearDiffDist C G₁ G₂ = Real.sqrt (linearDiffDistSq C G₁ G₂) := by
  unfold linearDiffDist
  rfl

/-- Time-Scaled Graph Diffusion Distance (TSGDD) squared objective (`GDWEC.tex:414-415`, `615-616`):
`(n₁ * n₂)^(-2r) * ‖(n₁ / n₂)^(-r) P L₁ - (n₁ / n₂)^r L₂ P‖_F^2`. -/
noncomputable def tsgddObj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (r : ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (P : Matrix V₂ V₁ ℝ) : ℝ :=
  (((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ^ (-2 * r)) *
    linearDiffObj G₁ G₂ (((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) P

/-- Definitional unfolding of `tsgddObj`. -/
theorem tsgddObj_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (r : ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (P : Matrix V₂ V₁ ℝ) :
    tsgddObj r G₁ G₂ P =
      (((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ^ (-2 * r)) *
        linearDiffObj G₁ G₂ (((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) P := by
  unfold tsgddObj
  rfl

/-- Squared Time-Scaled Graph Diffusion Distance `\tilde{D}^2_r(G₁, G₂)` (`GDWEC.tex:414`). -/
noncomputable def tsgddSq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop) (r : ℝ)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  sInf {v : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ v = tsgddObj r G₁ G₂ P}

/-- Definitional unfolding of `tsgddSq`. -/
theorem tsgddSq_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop) (r : ℝ)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    tsgddSq C r G₁ G₂ =
      sInf {v : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ v = tsgddObj r G₁ G₂ P} := by
  unfold tsgddSq
  rfl

/-- Time-Scaled Graph Diffusion Distance `\tilde{D}_r(G₁, G₂) = √(\tilde{D}^2_r(G₁, G₂))`. -/
noncomputable def tsgdd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop) (r : ℝ)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  Real.sqrt (tsgddSq C r G₁ G₂)

/-- Definitional unfolding of `tsgdd`. -/
theorem tsgdd_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop) (r : ℝ)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    tsgdd C r G₁ G₂ = Real.sqrt (tsgddSq C r G₁ G₂) := by
  unfold tsgdd
  rfl

/-- Regularized exponential diffusion objective (`GDWEC.tex:1461-1462`):
`‖P exp((t/α) L₁) - exp(t α L₂) P‖_F + ‖exp((t/α) L₁) - exp(t L₁)‖_F +
‖exp(t L₂) P - exp(t α L₂) P‖_F`. -/
noncomputable def regExpDiffObj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (P : Matrix V₂ V₁ ℝ) : ℝ :=
  ‖P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (t * α) * P‖ +
    ‖lapExpKernel G₁ (t / α) - lapExpKernel G₁ t‖ +
    ‖lapExpKernel G₂ t * P - lapExpKernel G₂ (t * α) * P‖

/-- Definitional unfolding of `regExpDiffObj`. -/
theorem regExpDiffObj_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    regExpDiffObj G₁ G₂ t α P =
      ‖P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (t * α) * P‖ +
        ‖lapExpKernel G₁ (t / α) - lapExpKernel G₁ t‖ +
        ‖lapExpKernel G₂ t * P - lapExpKernel G₂ (t * α) * P‖ := by
  unfold regExpDiffObj
  rfl

/-- Fixed-time regularized exponential diffusion distance `D_{\mathrm{reg}}(G₁, G₂ | t)`. -/
noncomputable def regExpDiffDistAtTime {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (P : Matrix V₂ V₁ ℝ) (α : ℝ), C P ∧ 0 < α ∧ r = regExpDiffObj G₁ G₂ t α P}

/-- Definitional unfolding of `regExpDiffDistAtTime`. -/
theorem regExpDiffDistAtTime_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t : ℝ) :
    regExpDiffDistAtTime C G₁ G₂ t =
      sInf {r : ℝ | ∃ (P : Matrix V₂ V₁ ℝ) (α : ℝ),
        C P ∧ 0 < α ∧ r = regExpDiffObj G₁ G₂ t α P} := by
  unfold regExpDiffDistAtTime
  rfl

/-- Regularized exponential diffusion distance `D_{\mathrm{reg}}(G₁, G₂)` (`GDWEC.tex:1461`). -/
noncomputable def regExpDiffDist {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = regExpDiffDistAtTime C G₁ G₂ t}

/-- Definitional unfolding of `regExpDiffDist`. -/
theorem regExpDiffDist_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    regExpDiffDist C G₁ G₂ =
      sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = regExpDiffDistAtTime C G₁ G₂ t} := by
  unfold regExpDiffDist
  rfl

/-- For any nonempty prolongation constraint `C`, `regExpDiffDist C G₁ G₂` equals the supremum over
`0 < t` (`regExpDiffDistAtTime C G₁ G₂ 0 = 0`). -/
theorem regExpDiffDist_eq_sSup_pos {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hC : ∃ P : Matrix V₂ V₁ ℝ, C P) :
    regExpDiffDist C G₁ G₂ =
      sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = regExpDiffDistAtTime C G₁ G₂ t} := by
  rw [regExpDiffDist_def]
  have ht_nn : ∀ t : ℝ, 0 ≤ regExpDiffDistAtTime C G₁ G₂ t := fun t ↦ by
    rw [regExpDiffDistAtTime_def]
    refine Real.sInf_nonneg fun _ ⟨P, α, _, _, hr⟩ ↦ hr ▸ ?_
    rw [regExpDiffObj_def]
    positivity
  have ht0 : regExpDiffDistAtTime C G₁ G₂ 0 = 0 := by
    obtain ⟨P₀, hP₀⟩ := hC
    refine le_antisymm ?_ (ht_nn 0)
    rw [regExpDiffDistAtTime_def]
    have hbdd : BddBelow
        {r : ℝ | ∃ (P : Matrix V₂ V₁ ℝ) (α : ℝ),
          C P ∧ 0 < α ∧ r = regExpDiffObj G₁ G₂ 0 α P} :=
      ⟨0, fun _ ⟨P, α, _, _, hr⟩ ↦ hr ▸ by rw [regExpDiffObj_def]; positivity⟩
    refine le_trans (csInf_le hbdd ⟨P₀, 1, hP₀, zero_lt_one, rfl⟩) ?_
    simp [regExpDiffObj_def]
  exact (sSup_pos_eq_sSup_nonneg_of_zero ht0 ht_nn).symm

/-- Regularized linear diffusion objective `\tilde{D}_{\mathrm{reg}}` (`GDWEC.tex:1530`),
with `L₂ * P` in the third term so dimensions `V₂ × V₁` match. -/
noncomputable def regLinearDiffObj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) : ℝ :=
  ‖(1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)‖ +
    ‖(1 / α) • paperLaplacian G₁ - paperLaplacian G₁‖ +
    ‖paperLaplacian G₂ * P - α • (paperLaplacian G₂ * P)‖

/-- Definitional unfolding of `regLinearDiffObj`. -/
theorem regLinearDiffObj_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    regLinearDiffObj G₁ G₂ α P =
      ‖(1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)‖ +
        ‖(1 / α) • paperLaplacian G₁ - paperLaplacian G₁‖ +
        ‖paperLaplacian G₂ * P - α • (paperLaplacian G₂ * P)‖ := by
  unfold regLinearDiffObj
  rfl

/-- `regLinearDiffObj` is always non-negative. -/
theorem regLinearDiffObj_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    0 ≤ regLinearDiffObj G₁ G₂ α P := by
  rw [regLinearDiffObj_def]
  positivity

/-- Regularized linear diffusion distance `\tilde{D}_{\mathrm{reg}}(G₁, G₂)`
(`GDWEC.tex:1530`). -/
noncomputable def regLinearDiffDist {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℝ :=
  sInf {r : ℝ | ∃ (P : Matrix V₂ V₁ ℝ) (α : ℝ), C P ∧ 0 < α ∧ r = regLinearDiffObj G₁ G₂ α P}

/-- Definitional unfolding of `regLinearDiffDist`. -/
theorem regLinearDiffDist_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    regLinearDiffDist C G₁ G₂ =
      sInf {r : ℝ | ∃ (P : Matrix V₂ V₁ ℝ) (α : ℝ),
        C P ∧ 0 < α ∧ r = regLinearDiffObj G₁ G₂ α P} := by
  unfold regLinearDiffDist
  rfl

/-- `regLinearDiffDist` is non-negative (`GDWEC.tex:1530`). -/
theorem regLinearDiffDist_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    0 ≤ regLinearDiffDist C G₁ G₂ := by
  rw [regLinearDiffDist_def]
  exact Real.sInf_nonneg fun _ ⟨P, α, _, _, hr⟩ ↦ hr ▸ regLinearDiffObj_nonneg G₁ G₂ α P

end DistanceDefinitions

/-! ### 5. Graph Lineages and Benchmark Families -/

section GraphFamilies

/-- Square grid graph `\mathrm{Sq}_n = \mathrm{Pa}_n \Box \mathrm{Pa}_n`
(`GDWEC.tex:789`, `1184`). -/
def squareGridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n

/-- Definitional unfolding of `squareGridGraph`. -/
theorem squareGridGraph_def (n : ℕ) :
    squareGridGraph n = SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n := by
  unfold squareGridGraph
  rfl

/-- `squareGridGraph n` coincides with `Combinatorics.Grid.rectGridGraph n n`. -/
theorem squareGridGraph_eq_rectGridGraph (n : ℕ) :
    squareGridGraph n = Combinatorics.Grid.rectGridGraph n n := by
  rw [squareGridGraph_def, Combinatorics.Grid.rectGridGraph_eq_boxProd]

/-- Multi-barbell graph `\mathrm{Ba}_n = \mathrm{Cy}_n \Box K_n` (`GDWEC.tex:1185`). -/
def multiBarbellGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.cycleGraph n □ SimpleGraph.completeGraph (Fin n)

/-- Definitional unfolding of `multiBarbellGraph`. -/
theorem multiBarbellGraph_def (n : ℕ) :
    multiBarbellGraph n = SimpleGraph.cycleGraph n □ SimpleGraph.completeGraph (Fin n) := by
  unfold multiBarbellGraph
  rfl

/-- A graph lineage (`GDWEC.tex:307-311`): a sequence of finite graphs `G_l` on `V_l` with
`G_0 = ⊥` (`|V_0| = 1`) and sub-superexponential growth `|V_l| ≤ C * b^(l^(1 + ε))` for every
`ε > 0`. -/
def IsGraphLineage {V : ℕ → Type*} [∀ l, Fintype (V l)]
    (G : ∀ l, SimpleGraph (V l)) : Prop :=
  G 0 = ⊥ ∧ Fintype.card (V 0) = 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ (b C : ℝ), 1 < b ∧ 0 < C ∧
      ∀ l : ℕ, (Fintype.card (V l) : ℝ) ≤ C * b ^ ((l : ℝ) ^ (1 + ε))

/-- Definitional unfolding of `IsGraphLineage`. -/
theorem isGraphLineage_def {V : ℕ → Type*} [∀ l, Fintype (V l)]
    (G : ∀ l, SimpleGraph (V l)) :
    IsGraphLineage G =
      (G 0 = ⊥ ∧ Fintype.card (V 0) = 1 ∧
        ∀ ε : ℝ, 0 < ε → ∃ (b C : ℝ), 1 < b ∧ 0 < C ∧
          ∀ l : ℕ, (Fintype.card (V l) : ℝ) ≤ C * b ^ ((l : ℝ) ^ (1 + ε))) := by
  unfold IsGraphLineage
  rfl

/-- Characterization of `IsGraphLineage`. -/
@[simp, grind =]
theorem isGraphLineage_iff {V : ℕ → Type*} [∀ l, Fintype (V l)]
    {G : ∀ l, SimpleGraph (V l)} :
    IsGraphLineage G ↔
      G 0 = ⊥ ∧ Fintype.card (V 0) = 1 ∧
        ∀ ε : ℝ, 0 < ε → ∃ (b C : ℝ), 1 < b ∧ 0 < C ∧
          ∀ l : ℕ, (Fintype.card (V l) : ℝ) ≤ C * b ^ ((l : ℝ) ^ (1 + ε)) := by
  rw [isGraphLineage_def]

end GraphFamilies

end Papers.arxiv_1909_04203
