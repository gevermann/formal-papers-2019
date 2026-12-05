module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Westenbroek, David Fridovich-Keil,
   Eric Mazumdar, Shreyas Arora, Valmik Prabhu, S. Shankar Sastry, Claire J. Tomlin, "Feedback
   Linearization for Unknown Systems via Reinforcement Learning", arXiv:1910.13272,
   https://arxiv.org/abs/1910.13272. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FeedbackLinearization.Basic
public import PaperLib.Optimization.FeedbackLinearization.Brunovsky
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# MIMO Feedback Linearization and Vector Relative Degree

Formalization of Section 2 of:
Tyler Westenbroek, David Fridovich-Keil, Eric Mazumdar, Shreyas Arora, Valmik Prabhu,
S. Shankar Sastry, and Claire J. Tomlin,
*Feedback Linearization for Unknown Systems via Reinforcement Learning*, `arXiv:1910.13272`.

Develops differential-geometric input–output linearization for square multiple-input
multiple-output (MIMO) control-affine systems
$\dot{x} = f(x) + \sum_{i=0}^{q-1} g_i(x) u_i$, $y = h(x) \in \mathbb{R}^q$
on real normed vector spaces:

1. **MIMO control-affine trajectory chain rule
   (`Papers.arxiv_1910_13272.hasDerivAt_comp_of_hasDerivAt_add_sum_smul`)**: time derivative of
   $\varphi(x(t))$ along $\dot{x}(t) = f(x(t)) + \sum_i u_i g_i(x(t))$.
2. **Decoupling matrix, normal drift, and vector relative degree
   (`mimoDecouplingMatrix`, `mimoNormalDrift`, `HasVectorRelativeDegreeOn`)**: $q \times q$
   decoupling matrix $A(x)_{j,i} = L_{g_i} L_f^{\gamma_j - 1} h_j(x)$, vector relative degree
   $\gamma \in (\mathbb{N}_{>0})^q$, domain monotonicity, and uniqueness on nonempty domains via
   row-vanishing determinants (`HasVectorRelativeDegreeOn.unique`).
3. **MIMO feedback-linearizing control (`mimoFeedbackLinearizingInput`)**:
   state-feedback law $u_{\mathrm{lin}}(x, \nu) = A(x)^{-1}(-a(x) + \nu)$ and exact
   decoupling cancellation identities (`mimoFeedbackLinearizingInput_identity`,
   `mimoFeedbackLinearizingInput_identity_apply`).
4. **MIMO normal coordinates and block-diagonal Brunovsky canonical system
   (`mimoNormalOutputCoord`, `mimoBrunovskyA`, `mimoBrunovskyB`, `mimoBrunovskyC`)**:
   indexed by $\Sigma j : \mathrm{Fin}\, q, \mathrm{Fin}\,(\gamma_j)$, with block-diagonal
   shift, input, and output actions matching `Matrix.brunovskyA`, `Matrix.brunovskyB`, and
   `Matrix.brunovskyC`.
5. **Exact trajectory linearization and higher-order output time derivatives**:
   coordinatewise and block-vector Brunovsky ODEs (`hasDerivAt_mimoNormalOutputCoord_lt`,
   `hasDerivAt_mimoNormalOutputCoord_last`,
   `hasDerivAt_mimoNormalOutputCoord_feedbackLinearizing`,
   `hasDerivAt_mimoNormalOutputCoord_vec_feedbackLinearizing`) and iterated time derivatives along
   trajectories in open domains
   (`iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn`,
   `iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn`,
   `iteratedDeriv_comp_feedbackLinearizing_of_hasVectorRelativeDegreeOn`).
6. **Concrete coupled `Fin 4 → ℝ` (`q = 2`) witnesses**:
   a nonlinearly coupled vector-relative-degree `(2, 2)` system with non-diagonal decoupling matrix
   `!![1, 0; x 0, 1]` and explicit closed-loop trajectory, plus a negative `(1, 2)` sharpness
   witness failing `(2, 2)`.

## Main declarations

* `Papers.arxiv_1910_13272.hasDerivAt_comp_of_hasDerivAt_add_sum_smul`.
* `mimoDecouplingMatrix`, `mimoDecouplingMatrix_def`, `mimoDecouplingMatrix_apply`,
  `mimoNormalDrift`, `mimoNormalDrift_def`, `mimoNormalDrift_apply`.
* `HasVectorRelativeDegreeOn`, `hasVectorRelativeDegreeOn_def`, `hasVectorRelativeDegreeOn_iff`,
  `HasVectorRelativeDegreeOn.pos`, `HasVectorRelativeDegreeOn.lieDeriv_g_eq_zero`,
  `HasVectorRelativeDegreeOn.decoupling_det_ne_zero`,
  `HasVectorRelativeDegreeOn.isUnit_decouplingMatrix`, `HasVectorRelativeDegreeOn.mono`,
  `HasVectorRelativeDegreeOn.unique`.
* `mimoFeedbackLinearizingInput`, `mimoFeedbackLinearizingInput_def`,
  `mimoFeedbackLinearizingInput_identity`, `mimoFeedbackLinearizingInput_identity_apply`.
* `mimoNormalOutputCoord`, `mimoNormalOutputCoord_def`, `mimoNormalOutputCoord_apply`,
  `mimoNormalOutputCoord_zero`, `mimoBrunovskyA`, `mimoBrunovskyA_def`, `mimoBrunovskyA_apply`,
  `mimoBrunovskyB`, `mimoBrunovskyB_def`, `mimoBrunovskyB_apply`, `mimoBrunovskyC`,
  `mimoBrunovskyC_def`, `mimoBrunovskyC_apply`, `mimoBrunovskyA_mulVec`,
  `mimoBrunovskyB_mulVec`, `mimoBrunovskyC_mulVec`,
  `mimoBrunovskyC_mulVec_mimoNormalOutputCoord`.
* `hasDerivAt_mimoNormalOutputCoord_lt`, `hasDerivAt_mimoNormalOutputCoord_last`,
  `hasDerivAt_mimoNormalOutputCoord_feedbackLinearizing`,
  `hasDerivAt_mimoNormalOutputCoord_vec_feedbackLinearizing`,
  `iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn`,
  `iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn`,
  `iteratedDeriv_comp_feedbackLinearizing_of_hasVectorRelativeDegreeOn`.
* `witnessMimoDrift`, `witnessMimoDrift_def`, `witnessMimoDrift_contDiff`,
  `witnessMimoInput`, `witnessMimoInput_def`, `witnessMimoInput_contDiff`, `witnessMimoOutput`,
  `witnessMimoOutput_def`, `witnessMimoOutput_contDiff`, `witnessMimo_decouplingMatrix`,
  `witnessMimo_hasVectorRelativeDegreeOn`, `witnessMimo_linearizes`, `witnessSharpMimoDrift`,
  `witnessSharpMimoDrift_def`, `witnessSharpMimoInput`, `witnessSharpMimoInput_def`,
  `witnessSharpMimo_hasVectorRelativeDegree`,
  `witnessSharpMimo_not_hasVectorRelativeDegree_two_two`.

## Source correspondence

* `main.tex` (Section 2, ):
  - MIMO control-affine system (`\eqref{eq:mimo}`):
    `hasDerivAt_comp_of_hasDerivAt_add_sum_smul`.
  - Decoupling matrix, drift term, and vector relative degree (`\eqref{eq:first_A_b}`):
    `mimoDecouplingMatrix`, `mimoNormalDrift`, `HasVectorRelativeDegreeOn`,
    `HasVectorRelativeDegreeOn.unique`.
  - MIMO feedback-linearizing controller and decoupled system (`\eqref{eq:mimo_controller}`,
    `\eqref{eq:decoupled_sys}`): `mimoFeedbackLinearizingInput`,
    `mimoFeedbackLinearizingInput_identity`,
    `iteratedDeriv_comp_feedbackLinearizing_of_hasVectorRelativeDegreeOn`.
  - Brunovsky reference model (`\eqref{eq:reference}`): `mimoNormalOutputCoord`,
    `mimoBrunovskyA`, `mimoBrunovskyB`, `mimoBrunovskyC`,
    `hasDerivAt_mimoNormalOutputCoord_vec_feedbackLinearizing`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_1910_13272

open Dynamics

/-! ### 1. MIMO Control-Affine Trajectory Chain Rule -/

section MimoChainRule

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- MIMO control-affine trajectory chain rule: if `x` satisfies
`x'(t) = f(x t) + ∑ i, u i • g i (x t)` and `φ` is differentiable at `x t`, then `s ↦ φ (x s)`
has derivative `lieDeriv f φ (x t) + ∑ i, u i • lieDeriv (g i) φ (x t)` at `t`. -/
theorem hasDerivAt_comp_of_hasDerivAt_add_sum_smul
    {ι : Type*} [Fintype ι] {f : E → E} {g : ι → E → E} {φ : E → F}
    {x : ℝ → E} {u : ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x (f (x t) + ∑ i : ι, u i • g i (x t)) t)
    (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivAt (fun s ↦ φ (x s))
      (lieDeriv f φ (x t) + ∑ i : ι, u i • lieDeriv (g i) φ (x t)) t := by
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, lieDeriv_def, map_add, map_sum, map_smul] using hcomp

end MimoChainRule

/-! ### 2. Decoupling Matrix, Normal Drift, and Vector Relative Degree -/

section VectorRelativeDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `q × q` decoupling matrix $A(x)$ of a square MIMO control-affine system $(f, g, h)$ at
candidate vector relative degree $\gamma : \mathrm{Fin}\, q \to \mathbb{N}$, with $(j, i)$-entry
$L_{g_i} L_f^{\gamma_j - 1} h_j(x)$. -/
noncomputable def mimoDecouplingMatrix {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun j i ↦ lieDeriv (g i) (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) x

/-- Definitional unfolding of `mimoDecouplingMatrix`. -/
theorem mimoDecouplingMatrix_def {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) :
    mimoDecouplingMatrix f g h γ x =
      Matrix.of fun j i ↦
        lieDeriv (g i) (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) x := rfl

/-- Entrywise evaluation of `mimoDecouplingMatrix`. -/
@[simp, grind =]
theorem mimoDecouplingMatrix_apply {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) (j i : Fin q) :
    mimoDecouplingMatrix f g h γ x j i =
      lieDeriv (g i) (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) x := rfl

/-- The MIMO normal drift vector $a(x) \in \mathbb{R}^q$ at vector relative degree $\gamma$,
given at component $j$ by $L_f^{\gamma_j} h_j(x)$. -/
noncomputable def mimoNormalDrift {q : ℕ} (f : E → E) (h : E → Fin q → ℝ)
    (γ : Fin q → ℕ) (x : E) (j : Fin q) : ℝ :=
  iteratedLieDeriv f (γ j) (fun y ↦ h y j) x

/-- Definitional unfolding of `mimoNormalDrift`. -/
theorem mimoNormalDrift_def {q : ℕ} (f : E → E) (h : E → Fin q → ℝ)
    (γ : Fin q → ℕ) (x : E) :
    mimoNormalDrift f h γ x = fun j ↦ iteratedLieDeriv f (γ j) (fun y ↦ h y j) x := rfl

/-- Componentwise evaluation of `mimoNormalDrift`. -/
@[simp, grind =]
theorem mimoNormalDrift_apply {q : ℕ} (f : E → E) (h : E → Fin q → ℝ)
    (γ : Fin q → ℕ) (x : E) (j : Fin q) :
    mimoNormalDrift f h γ x j = iteratedLieDeriv f (γ j) (fun y ↦ h y j) x := rfl

/-- A square MIMO control-affine system $\dot{x} = f(x) + \sum_{i=0}^{q-1} g_i(x) u_i$,
$y = h(x) \in \mathbb{R}^q$ has **vector relative degree**
$\gamma : \mathrm{Fin}\, q \to \mathbb{N}$ on $U \subseteq E$ if $\gamma_j > 0$ for all $j$,
$L_{g_i} L_f^k h_j(x) = 0$ on $U$ for all $k < \gamma_j - 1$ and all $i$, and the decoupling
matrix `mimoDecouplingMatrix f g h γ x` is nonsingular everywhere on $U$. -/
def HasVectorRelativeDegreeOn {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (U : Set E) (γ : Fin q → ℕ) : Prop :=
  (∀ j : Fin q, 0 < γ j) ∧
    (∀ j : Fin q, ∀ k < γ j - 1, ∀ i : Fin q, ∀ x ∈ U,
      lieDeriv (g i) (iteratedLieDeriv f k (fun y ↦ h y j)) x = 0) ∧
    (∀ x ∈ U, (mimoDecouplingMatrix f g h γ x).det ≠ 0)

/-- Definitional unfolding of `HasVectorRelativeDegreeOn`. -/
theorem hasVectorRelativeDegreeOn_def {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (U : Set E) (γ : Fin q → ℕ) :
    HasVectorRelativeDegreeOn f g h U γ =
      ((∀ j : Fin q, 0 < γ j) ∧
        (∀ j : Fin q, ∀ k < γ j - 1, ∀ i : Fin q, ∀ x ∈ U,
          lieDeriv (g i) (iteratedLieDeriv f k (fun y ↦ h y j)) x = 0) ∧
        (∀ x ∈ U, (mimoDecouplingMatrix f g h γ x).det ≠ 0)) := rfl

/-- Characterization of `HasVectorRelativeDegreeOn`. -/
@[simp, grind =]
theorem hasVectorRelativeDegreeOn_iff {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (U : Set E) (γ : Fin q → ℕ) :
    HasVectorRelativeDegreeOn f g h U γ ↔
      (∀ j : Fin q, 0 < γ j) ∧
        (∀ j : Fin q, ∀ k < γ j - 1, ∀ i : Fin q, ∀ x ∈ U,
          lieDeriv (g i) (iteratedLieDeriv f k (fun y ↦ h y j)) x = 0) ∧
        (∀ x ∈ U, (mimoDecouplingMatrix f g h γ x).det ≠ 0) := Iff.rfl

/-- Every component of a vector relative degree is strictly positive. -/
theorem HasVectorRelativeDegreeOn.pos
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) (j : Fin q) : 0 < γ j :=
  hγ.1 j

/-- Vanishing of `lieDeriv (g i) (iteratedLieDeriv f k (fun y ↦ h y j))` on `U` for all
`k < γ j - 1` and all inputs `i`. -/
theorem HasVectorRelativeDegreeOn.lieDeriv_g_eq_zero
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) {j : Fin q} {k : ℕ} (hk : k < γ j - 1)
    {i : Fin q} {x : E} (hx : x ∈ U) :
    lieDeriv (g i) (iteratedLieDeriv f k (fun y ↦ h y j)) x = 0 :=
  hγ.2.1 j k hk i x hx

/-- Nonvanishing of the decoupling determinant `(mimoDecouplingMatrix f g h γ x).det` on `U`. -/
theorem HasVectorRelativeDegreeOn.decoupling_det_ne_zero
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) {x : E} (hx : x ∈ U) :
    (mimoDecouplingMatrix f g h γ x).det ≠ 0 :=
  hγ.2.2 x hx

/-- Invertibility of the decoupling matrix `mimoDecouplingMatrix f g h γ x` on `U`. -/
theorem HasVectorRelativeDegreeOn.isUnit_decouplingMatrix
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) {x : E} (hx : x ∈ U) :
    IsUnit (mimoDecouplingMatrix f g h γ x) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hγ.decoupling_det_ne_zero hx))

/-- Vector relative degree restricts to any subset `V ⊆ U`. -/
theorem HasVectorRelativeDegreeOn.mono
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {U V : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) (hVU : V ⊆ U) :
    HasVectorRelativeDegreeOn f g h V γ :=
  ⟨hγ.pos, fun _ _ hk _ _ hx ↦ hγ.lieDeriv_g_eq_zero hk (hVU hx),
    fun _ hx ↦ hγ.decoupling_det_ne_zero (hVU hx)⟩

/-- Uniqueness of vector relative degree on any nonempty domain `U`. -/
theorem HasVectorRelativeDegreeOn.unique
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {U : Set E}
    {γ₁ γ₂ : Fin q → ℕ}
    (hγ₁ : HasVectorRelativeDegreeOn f g h U γ₁)
    (hγ₂ : HasVectorRelativeDegreeOn f g h U γ₂) (hU : U.Nonempty) :
    γ₁ = γ₂ := by
  obtain ⟨x, hx⟩ := hU
  funext j
  rcases lt_trichotomy (γ₁ j) (γ₂ j) with hlt | heq | hgt
  · have h1pos := hγ₁.pos j
    have hrow : mimoDecouplingMatrix f g h γ₁ x j = 0 := by
      ext i
      exact hγ₂.lieDeriv_g_eq_zero (j := j) (by omega) hx
    exact absurd (Matrix.det_eq_zero_of_row_eq_zero j fun i ↦ congrFun hrow i)
      (hγ₁.decoupling_det_ne_zero hx)
  · exact heq
  · have h2pos := hγ₂.pos j
    have hrow : mimoDecouplingMatrix f g h γ₂ x j = 0 := by
      ext i
      exact hγ₁.lieDeriv_g_eq_zero (j := j) (by omega) hx
    exact absurd (Matrix.det_eq_zero_of_row_eq_zero j fun i ↦ congrFun hrow i)
      (hγ₂.decoupling_det_ne_zero hx)

end VectorRelativeDegree

/-! ### 3. MIMO Feedback-Linearizing Input and Decoupling Cancellation -/

section MimoFeedbackInput

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The MIMO feedback-linearizing state-feedback control law at vector relative degree `γ`:
$u_{\mathrm{lin}}(x, \nu) := A(x)^{-1}(-a(x) + \nu)$. -/
noncomputable def mimoFeedbackLinearizingInput {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) (ν : Fin q → ℝ) : Fin q → ℝ :=
  (mimoDecouplingMatrix f g h γ x)⁻¹ *ᵥ (-mimoNormalDrift f h γ x + ν)

/-- Definitional unfolding of `mimoFeedbackLinearizingInput`. -/
theorem mimoFeedbackLinearizingInput_def {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) (ν : Fin q → ℝ) :
    mimoFeedbackLinearizingInput f g h γ x ν =
      (mimoDecouplingMatrix f g h γ x)⁻¹ *ᵥ (-mimoNormalDrift f h γ x + ν) := rfl

/-- Exact matrix-vector cancellation identity for `mimoFeedbackLinearizingInput` whenever
the decoupling matrix has nonzero determinant. -/
@[simp, grind =]
theorem mimoFeedbackLinearizingInput_identity
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {γ : Fin q → ℕ}
    {x : E} {ν : Fin q → ℝ}
    (hdet : (mimoDecouplingMatrix f g h γ x).det ≠ 0) :
    mimoNormalDrift f h γ x +
        mimoDecouplingMatrix f g h γ x *ᵥ mimoFeedbackLinearizingInput f g h γ x ν =
      ν := by
  rw [mimoFeedbackLinearizingInput_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  abel

/-- Coordinatewise cancellation identity for `mimoFeedbackLinearizingInput` whenever the
decoupling matrix has nonzero determinant. -/
@[simp]
theorem mimoFeedbackLinearizingInput_identity_apply
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {γ : Fin q → ℕ}
    {x : E} {ν : Fin q → ℝ}
    (hdet : (mimoDecouplingMatrix f g h γ x).det ≠ 0) (j : Fin q) :
    iteratedLieDeriv f (γ j) (fun y ↦ h y j) x +
        ∑ i : Fin q,
          mimoFeedbackLinearizingInput f g h γ x ν i *
            lieDeriv (g i) (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) x =
      ν j := by
  have h := congrFun (mimoFeedbackLinearizingInput_identity (ν := ν) hdet) j
  simp only [Pi.add_apply, mimoNormalDrift_apply, Matrix.mulVec, dotProduct,
    mimoDecouplingMatrix_apply] at h
  simpa only [mul_comm] using h

end MimoFeedbackInput

/-! ### 4. MIMO Normal Output Coordinates and Block-Diagonal Brunovsky System -/

section MimoBrunovsky

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The MIMO normal output-derivative coordinate map, indexed by `Σ j : Fin q, Fin (γ j)`,
assembling the `q` scalar integrator chains `normalOutputCoord f (fun y ↦ h y j) (γ j) x`. -/
noncomputable def mimoNormalOutputCoord {q : ℕ} (f : E → E) (h : E → Fin q → ℝ)
    (γ : Fin q → ℕ) (x : E) : (Σ j : Fin q, Fin (γ j)) → ℝ :=
  fun ⟨j, i⟩ ↦ normalOutputCoord f (fun y ↦ h y j) (γ j) x i

/-- Definitional unfolding of `mimoNormalOutputCoord`. -/
theorem mimoNormalOutputCoord_def {q : ℕ} (f : E → E) (h : E → Fin q → ℝ)
    (γ : Fin q → ℕ) (x : E) :
    mimoNormalOutputCoord f h γ x =
      fun ⟨j, i⟩ ↦ normalOutputCoord f (fun y ↦ h y j) (γ j) x i := rfl

/-- Coordinate evaluation of `mimoNormalOutputCoord`. -/
@[simp, grind =]
theorem mimoNormalOutputCoord_apply {q : ℕ} (f : E → E) (h : E → Fin q → ℝ)
    (γ : Fin q → ℕ) (x : E) (j : Fin q) (i : Fin (γ j)) :
    mimoNormalOutputCoord f h γ x ⟨j, i⟩ =
      normalOutputCoord f (fun y ↦ h y j) (γ j) x i := rfl

/-- Evaluation of `mimoNormalOutputCoord` at index `0` of channel `j` recovers `h x j`. -/
theorem mimoNormalOutputCoord_zero {q : ℕ} (f : E → E) (h : E → Fin q → ℝ)
    (γ : Fin q → ℕ) (x : E) (j : Fin q) [NeZero (γ j)] :
    mimoNormalOutputCoord f h γ x ⟨j, 0⟩ = h x j := by
  rw [mimoNormalOutputCoord_apply, normalOutputCoord_zero]

/-- Block-diagonal MIMO Brunovsky state matrix
`Matrix.blockDiagonal' (fun j ↦ Matrix.brunovskyA (γ j))`. -/
def mimoBrunovskyA {q : ℕ} (γ : Fin q → ℕ) :
    Matrix (Σ j : Fin q, Fin (γ j)) (Σ j : Fin q, Fin (γ j)) ℝ :=
  Matrix.blockDiagonal' (fun j ↦ Matrix.brunovskyA (γ j))

/-- Definitional unfolding of `mimoBrunovskyA`. -/
theorem mimoBrunovskyA_def {q : ℕ} (γ : Fin q → ℕ) :
    mimoBrunovskyA γ = Matrix.blockDiagonal' (fun j ↦ Matrix.brunovskyA (γ j)) := rfl

/-- Entrywise evaluation of `mimoBrunovskyA`. -/
@[simp, grind =]
theorem mimoBrunovskyA_apply {q : ℕ} (γ : Fin q → ℕ) (p₁ p₂ : Σ j : Fin q, Fin (γ j)) :
    mimoBrunovskyA γ p₁ p₂ =
      if p₁.1 = p₂.1 ∧ p₁.2.1 + 1 = p₂.2.1 then 1 else 0 := by
  rcases p₁ with ⟨j₁, i₁⟩
  rcases p₂ with ⟨j₂, i₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    simp [mimoBrunovskyA]
  · rw [mimoBrunovskyA_def,
      Matrix.blockDiagonal'_apply_ne (fun j ↦ Matrix.brunovskyA (γ j)) i₁ i₂ hj]
    simp [hj]

/-- Block-diagonal MIMO Brunovsky input matrix placing `Matrix.brunovskyB (γ j)` in column `j`. -/
def mimoBrunovskyB {q : ℕ} (γ : Fin q → ℕ) :
    Matrix (Σ j : Fin q, Fin (γ j)) (Fin q) ℝ :=
  Matrix.of fun ⟨j, i⟩ k ↦ if j = k then Matrix.brunovskyB (γ j) i else 0

/-- Definitional unfolding of `mimoBrunovskyB`. -/
theorem mimoBrunovskyB_def {q : ℕ} (γ : Fin q → ℕ) :
    mimoBrunovskyB γ =
      Matrix.of fun ⟨j, i⟩ k ↦ if j = k then Matrix.brunovskyB (γ j) i else 0 := rfl

/-- Entrywise evaluation of `mimoBrunovskyB`. -/
@[simp, grind =]
theorem mimoBrunovskyB_apply {q : ℕ} (γ : Fin q → ℕ) (p : Σ j : Fin q, Fin (γ j)) (k : Fin q) :
    mimoBrunovskyB γ p k = if p.1 = k ∧ p.2.1 + 1 = γ p.1 then 1 else 0 := by
  rcases p with ⟨j, i⟩
  change (if j = k then Matrix.brunovskyB (γ j) i else 0) = _
  by_cases hjk : j = k <;> by_cases hi : i.1 + 1 = γ j <;>
    simp [hjk, hi, Matrix.brunovskyB_apply]

/-- Block-diagonal MIMO Brunovsky output matrix placing `Matrix.brunovskyC (γ j)` in row `j`. -/
def mimoBrunovskyC {q : ℕ} (γ : Fin q → ℕ) :
    Matrix (Fin q) (Σ j : Fin q, Fin (γ j)) ℝ :=
  Matrix.of fun k ⟨j, i⟩ ↦ if k = j then Matrix.brunovskyC (γ j) i else 0

/-- Definitional unfolding of `mimoBrunovskyC`. -/
theorem mimoBrunovskyC_def {q : ℕ} (γ : Fin q → ℕ) :
    mimoBrunovskyC γ =
      Matrix.of fun k ⟨j, i⟩ ↦ if k = j then Matrix.brunovskyC (γ j) i else 0 := rfl

/-- Entrywise evaluation of `mimoBrunovskyC`. -/
@[simp, grind =]
theorem mimoBrunovskyC_apply {q : ℕ} (γ : Fin q → ℕ) (k : Fin q) (p : Σ j : Fin q, Fin (γ j)) :
    mimoBrunovskyC γ k p = if k = p.1 ∧ p.2.1 = 0 then 1 else 0 := by
  rcases p with ⟨j, i⟩
  change (if k = j then Matrix.brunovskyC (γ j) i else 0) = _
  by_cases hkj : k = j <;> by_cases hi : i.1 = 0 <;>
    simp [hkj, hi, Matrix.brunovskyC_apply]

/-- Action of `mimoBrunovskyA γ` on a state vector `z`: each channel shifts upward and
each channel's terminal coordinate maps to `0`. -/
theorem mimoBrunovskyA_mulVec {q : ℕ} (γ : Fin q → ℕ)
    (z : (Σ j : Fin q, Fin (γ j)) → ℝ) :
    mimoBrunovskyA γ *ᵥ z =
      fun p ↦ if h : p.2.1 + 1 < γ p.1 then z ⟨p.1, ⟨p.2.1 + 1, h⟩⟩ else 0 := by
  ext ⟨j, i⟩
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.1 + 1 < γ j
  · rw [dite_eq_left hi, Finset.sum_eq_single (⟨j, ⟨i.1 + 1, hi⟩⟩ : Σ j, Fin (γ j))]
    · simp [mimoBrunovskyA_apply]
    · intro p _ hp
      have hne : ¬ (j = p.1 ∧ i.1 + 1 = p.2.1) := by
        intro ⟨hj, hi'⟩
        rcases p with ⟨j', i'⟩
        dsimp at hj hi'
        subst hj
        exact hp (Sigma.ext rfl (heq_of_eq (Fin.ext hi'.symm)))
      simp [mimoBrunovskyA_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : ¬ (j = p.1 ∧ i.1 + 1 = p.2.1) := by
      intro ⟨hj, hi'⟩
      rcases p with ⟨j', i'⟩
      dsimp at hj hi'
      subst hj
      exact hi (hi' ▸ i'.2)
    simp [mimoBrunovskyA_apply, hne]

/-- Action of `mimoBrunovskyB γ` on an input vector `v : Fin q → ℝ`: places `v j` at
the top coordinate `i.1 + 1 = γ j` of channel `j` and `0` elsewhere. -/
theorem mimoBrunovskyB_mulVec {q : ℕ} (γ : Fin q → ℕ) (v : Fin q → ℝ) :
    mimoBrunovskyB γ *ᵥ v = fun p ↦ if p.2.1 + 1 = γ p.1 then v p.1 else 0 := by
  ext ⟨j, i⟩
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.1 + 1 = γ j
  · rw [ite_eq_left hi, Finset.sum_eq_single j]
    · simp [mimoBrunovskyB_apply, hi]
    · intro k _ hk
      simp [mimoBrunovskyB_apply, hk.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [mimoBrunovskyB_apply, hi]

/-- Action of `mimoBrunovskyC γ` on a state vector `z`: extracts the bottom coordinate
`⟨k, ⟨0, _⟩⟩` of each channel `k` (or `0` when `γ k = 0`). -/
theorem mimoBrunovskyC_mulVec {q : ℕ} (γ : Fin q → ℕ)
    (z : (Σ j : Fin q, Fin (γ j)) → ℝ) :
    mimoBrunovskyC γ *ᵥ z = fun k ↦ if h : 0 < γ k then z ⟨k, ⟨0, h⟩⟩ else 0 := by
  ext k
  rw [Matrix.mulVec, dotProduct]
  by_cases hk : 0 < γ k
  · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, ⟨0, hk⟩⟩ : Σ j, Fin (γ j))]
    · simp [mimoBrunovskyC_apply]
    · intro p _ hp
      have hne : ¬ (k = p.1 ∧ p.2.1 = 0) := by
        intro ⟨hk', hp0⟩
        rcases p with ⟨j', i'⟩
        dsimp at hk' hp0
        subst hk'
        exact hp (Sigma.ext rfl (heq_of_eq (Fin.ext hp0)))
      simp [mimoBrunovskyC_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : ¬ (k = p.1 ∧ p.2.1 = 0) := by
      intro ⟨hk', _⟩
      have hlt : 0 < γ p.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.2
      rw [← hk'] at hlt
      exact hk hlt
    simp [mimoBrunovskyC_apply, hne]

/-- Applying `mimoBrunovskyC γ` to `mimoNormalOutputCoord f h γ x` recovers `h x`
whenever `∀ j, 0 < γ j`. -/
theorem mimoBrunovskyC_mulVec_mimoNormalOutputCoord {q : ℕ} (f : E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (hpos : ∀ j : Fin q, 0 < γ j) (x : E) :
    mimoBrunovskyC γ *ᵥ mimoNormalOutputCoord f h γ x = h x := by
  rw [mimoBrunovskyC_mulVec]
  ext k
  rw [dite_eq_left (hpos k), mimoNormalOutputCoord_apply, normalOutputCoord_mk,
    iteratedLieDeriv_zero]

end MimoBrunovsky

/-! ### 5. MIMO Trajectory Linearization and Higher-Order Output Derivatives -/

section MimoLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trajectory derivative of the MIMO normal coordinate `z_{j,i}(t) = L_f^i h_j(x(t))` for
`i + 1 < γ j`: under vector relative degree `γ` on `U`, `z_{j,i}'(t) = z_{j,i+1}(t)` regardless
of the input `u`. -/
theorem hasDerivAt_mimoNormalOutputCoord_lt
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ}
    {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ)
    {x : ℝ → E} {u : Fin q → ℝ} {t : ℝ}
    (hxU : x t ∈ U)
    (hx : HasDerivAt x (f (x t) + ∑ k : Fin q, u k • g k (x t)) t)
    {j : Fin q} {i : Fin (γ j)} (hi : i.1 + 1 < γ j)
    (hdiff : DifferentiableAt ℝ (iteratedLieDeriv f i.1 (fun y ↦ h y j)) (x t)) :
    HasDerivAt (fun s ↦ mimoNormalOutputCoord f h γ (x s) ⟨j, i⟩)
      (mimoNormalOutputCoord f h γ (x t) ⟨j, ⟨i.1 + 1, hi⟩⟩) t := by
  have hcomp := hasDerivAt_comp_of_hasDerivAt_add_sum_smul hx hdiff
  have hg0 : ∀ k : Fin q, lieDeriv (g k) (iteratedLieDeriv f i.1 (fun y ↦ h y j)) (x t) = 0 :=
    fun k ↦ hγ.lieDeriv_g_eq_zero (by omega) hxU
  simpa only [mimoNormalOutputCoord_apply, normalOutputCoord_def, hg0, smul_zero,
    Finset.sum_const_zero, add_zero, iteratedLieDeriv_succ] using hcomp

/-- Trajectory derivative of the top MIMO normal coordinate `z_{j, γ j - 1}(t)`:
`z_{j, γ j - 1}'(t) = L_f^{γ j} h_j(x(t)) + ∑ k, u k * L_{g_k} L_f^{γ j - 1} h_j(x(t))`. -/
theorem hasDerivAt_mimoNormalOutputCoord_last
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ} {γ : Fin q → ℕ}
    {x : ℝ → E} {u : Fin q → ℝ} {t : ℝ}
    (hx : HasDerivAt x (f (x t) + ∑ k : Fin q, u k • g k (x t)) t)
    {j : Fin q} {i : Fin (γ j)} (hi : i.1 + 1 = γ j)
    (hdiff : DifferentiableAt ℝ (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) (x t)) :
    HasDerivAt (fun s ↦ mimoNormalOutputCoord f h γ (x s) ⟨j, i⟩)
      (iteratedLieDeriv f (γ j) (fun y ↦ h y j) (x t) +
        ∑ k : Fin q,
          u k * lieDeriv (g k) (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) (x t)) t := by
  have hij : i.1 = γ j - 1 := by omega
  have hj_eq : (γ j - 1) + 1 = γ j := by omega
  have hdiff_i : DifferentiableAt ℝ (iteratedLieDeriv f i.1 (fun y ↦ h y j)) (x t) :=
    hij ▸ hdiff
  have hcomp := hasDerivAt_comp_of_hasDerivAt_add_sum_smul hx hdiff_i
  simpa only [mimoNormalOutputCoord_apply, normalOutputCoord_def, hij, ← iteratedLieDeriv_succ,
    hj_eq, smul_eq_mul] using hcomp

/-- Under `mimoFeedbackLinearizingInput f g h γ (x t) ν`, the top normal coordinate of channel `j`
satisfies `z_{j, γ j - 1}'(t) = ν j`. -/
theorem hasDerivAt_mimoNormalOutputCoord_feedbackLinearizing
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ}
    {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ)
    {x : ℝ → E} {t : ℝ} {ν : Fin q → ℝ}
    (hxU : x t ∈ U)
    (hx : HasDerivAt x
      (f (x t) + ∑ k : Fin q, mimoFeedbackLinearizingInput f g h γ (x t) ν k • g k (x t)) t)
    {j : Fin q} {i : Fin (γ j)} (hi : i.1 + 1 = γ j)
    (hdiff : DifferentiableAt ℝ (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) (x t)) :
    HasDerivAt (fun s ↦ mimoNormalOutputCoord f h γ (x s) ⟨j, i⟩) (ν j) t := by
  have hlast := hasDerivAt_mimoNormalOutputCoord_last hx hi hdiff
  rwa [mimoFeedbackLinearizingInput_identity_apply (hγ.decoupling_det_ne_zero hxU) j] at hlast

/-- Full vector-form Brunovsky linearization: under `mimoFeedbackLinearizingInput f g h γ (x t) ν`,
the stacked normal coordinate vector `z(s) = mimoNormalOutputCoord f h γ (x s)` satisfies
`z'(t) = mimoBrunovskyA γ *ᵥ z(t) + mimoBrunovskyB γ *ᵥ ν`. -/
theorem hasDerivAt_mimoNormalOutputCoord_vec_feedbackLinearizing
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ}
    {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ)
    {x : ℝ → E} {t : ℝ} {ν : Fin q → ℝ}
    (hxU : x t ∈ U)
    (hx : HasDerivAt x
      (f (x t) + ∑ k : Fin q, mimoFeedbackLinearizingInput f g h γ (x t) ν k • g k (x t)) t)
    (hdiff : ∀ (j : Fin q) (i : Fin (γ j)),
      DifferentiableAt ℝ (iteratedLieDeriv f i.1 (fun y ↦ h y j)) (x t)) :
    HasDerivAt (fun s ↦ mimoNormalOutputCoord f h γ (x s))
      (mimoBrunovskyA γ *ᵥ mimoNormalOutputCoord f h γ (x t) + mimoBrunovskyB γ *ᵥ ν) t := by
  rw [hasDerivAt_pi]
  intro ⟨j, i⟩
  rw [Pi.add_apply, mimoBrunovskyA_mulVec, mimoBrunovskyB_mulVec]
  by_cases hi : i.1 + 1 < γ j
  · have hlt := hasDerivAt_mimoNormalOutputCoord_lt hγ hxU hx hi (hdiff j i)
    have hne : i.1 + 1 ≠ γ j := hi.ne
    simpa only [dite_eq_left hi, ite_eq_right hne, add_zero] using hlt
  · have hlast_eq : i.1 + 1 = γ j := by omega
    have hir : i.1 = γ j - 1 := by omega
    have hlast := hasDerivAt_mimoNormalOutputCoord_feedbackLinearizing hγ hxU hx hlast_eq
      (hir ▸ hdiff j i)
    simpa only [dite_eq_right hi, ite_eq_left hlast_eq, zero_add] using hlast

private lemma iteratedDeriv_comp_eq_iteratedLieDeriv_mimo_aux
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ}
    {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → Fin q → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + ∑ i : Fin q, u τ i • g i (x τ)) τ)
    (j : Fin q) :
    ∀ k : ℕ, k < γ j → (1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV) → (k ≠ 0 → (k : ℕ∞ω) ≤ nφ) →
      ∀ τ ∈ I, iteratedDeriv k (fun s ↦ h (x s) j) τ =
        iteratedLieDeriv f k (fun y ↦ h y j) (x τ)
  | 0, _, _, _, _, _ => by simp
  | k + 1, hkγ, hkf, hkh, τ, hτ => by
    have hk_lt : k < γ j := Nat.lt_of_succ_lt hkγ
    have hk_V : 1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV := fun hk1 ↦
      le_trans (by exact_mod_cast (by omega : k - 1 ≤ k)) (hkf (by omega))
    have hk_h : k ≠ 0 → (k : ℕ∞ω) ≤ nφ := fun hk0 ↦
      le_trans (by exact_mod_cast (by omega : k ≤ k + 1)) (hkh (Nat.succ_ne_zero k))
    have hprev : Set.EqOn (iteratedDeriv k (fun s ↦ h (x s) j))
        (fun s ↦ iteratedLieDeriv f k (fun y ↦ h y j) (x s)) I := fun s hs ↦
      iteratedDeriv_comp_eq_iteratedLieDeriv_mimo_aux hγ hU hf hh hI hxU hx j k hk_lt hk_V
        hk_h s hs
    have hev : iteratedDeriv k (fun s ↦ h (x s) j) =ᶠ[𝓝 τ]
        fun s ↦ iteratedLieDeriv f k (fun y ↦ h y j) (x s) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hτ) hprev
    have hdiff_k : DifferentiableAt ℝ (iteratedLieDeriv f k (fun y ↦ h y j)) (x τ) := by
      refine differentiableAt_iteratedLieDeriv_of_contDiffOn hU (hxU τ hτ) hf
        (contDiffOn_pi.1 hh j) k ?_ ?_
      · intro hk0
        exact hkf (by omega)
      · exact hkh (Nat.succ_ne_zero k)
    have hcomp := hasDerivAt_comp_of_hasDerivAt_add_sum_smul (hx τ hτ) hdiff_k
    have hg0 : ∀ i : Fin q,
        lieDeriv (g i) (iteratedLieDeriv f k (fun y ↦ h y j)) (x τ) = 0 :=
      fun i ↦ hγ.lieDeriv_g_eq_zero (by omega) (hxU τ hτ)
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv]
    simp only [hg0, smul_zero, Finset.sum_const_zero, add_zero, iteratedLieDeriv_succ]

/-- Along any MIMO control-affine trajectory remaining in `U` over an open time set `I`, the
`k`-th time derivative of output channel `j` equals $L_f^k h_j(x(t))$ for every `k < γ j`,
independent of the control inputs `u`. -/
theorem iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ}
    {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → Fin q → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + ∑ i : Fin q, u τ i • g i (x τ)) τ)
    {j : Fin q} {k : ℕ} (hkγ : k < γ j)
    (hkf : 1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV) (hkh : k ≠ 0 → (k : ℕ∞ω) ≤ nφ)
    {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv k (fun s ↦ h (x s) j) t = iteratedLieDeriv f k (fun y ↦ h y j) (x t) :=
  iteratedDeriv_comp_eq_iteratedLieDeriv_mimo_aux hγ hU hf hh hI hxU hx j k hkγ hkf hkh t ht

/-- At channel relative degree `γ j`, the `(γ j)`-th time derivative of output channel `j` along
any MIMO control-affine trajectory in `U` equals
$L_f^{\gamma_j} h_j(x(t)) + \sum_i u_i(t) L_{g_i} L_f^{\gamma_j - 1} h_j(x(t))$. -/
theorem iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ}
    {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → Fin q → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + ∑ i : Fin q, u τ i • g i (x τ)) τ)
    {j : Fin q} (hjf : 1 < γ j → ((γ j - 1 : ℕ) : ℕ∞ω) ≤ nV)
    (hjh : (γ j : ℕ∞ω) ≤ nφ) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv (γ j) (fun s ↦ h (x s) j) t =
      iteratedLieDeriv f (γ j) (fun y ↦ h y j) (x t) +
        ∑ i : Fin q,
          u t i * lieDeriv (g i) (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) (x t) := by
  have hjpos := hγ.pos j
  have hprev : Set.EqOn (iteratedDeriv (γ j - 1) (fun s ↦ h (x s) j))
      (fun s ↦ iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j) (x s)) I := fun s hs ↦
    iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasVectorRelativeDegreeOn hγ hU hf hh hI hxU hx
      (Nat.sub_lt hjpos zero_lt_one)
      (fun hj1 ↦ le_trans (by exact_mod_cast (by omega : γ j - 1 - 1 ≤ γ j - 1)) (hjf (by omega)))
      (fun _ ↦ le_trans (by exact_mod_cast (by omega : γ j - 1 ≤ γ j)) hjh) hs
  have hev : iteratedDeriv (γ j - 1) (fun s ↦ h (x s) j) =ᶠ[𝓝 t]
      fun s ↦ iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j) (x s) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hprev
  have hdiff : DifferentiableAt ℝ (iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j)) (x t) := by
    refine differentiableAt_iteratedLieDeriv_of_contDiffOn hU (hxU t ht) hf
      (contDiffOn_pi.1 hh j) (γ j - 1) ?_ ?_
    · intro hj1
      exact hjf (by omega)
    · have hj_eq : ((γ j - 1 + 1 : ℕ) : ℕ∞ω) = (γ j : ℕ∞ω) := by
        exact_mod_cast Nat.sub_add_cancel hjpos
      rw [hj_eq]
      exact hjh
  have hcomp := hasDerivAt_comp_of_hasDerivAt_add_sum_smul (hx t ht) hdiff
  have hj_eq : (γ j - 1) + 1 = γ j := Nat.sub_add_cancel hjpos
  rw [← hj_eq, iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, ← iteratedLieDeriv_succ, hj_eq]
  simp only [smul_eq_mul]

/-- Under the MIMO feedback-linearizing input
`u τ = mimoFeedbackLinearizingInput f g h γ (x τ) (ν τ)`, the `(γ j)`-th time derivative of
output channel `j` equals `ν t j`. -/
theorem iteratedDeriv_comp_feedbackLinearizing_of_hasVectorRelativeDegreeOn
    {q : ℕ} {f : E → E} {g : Fin q → E → E} {h : E → Fin q → ℝ}
    {U : Set E} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f g h U γ) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {ν : ℝ → Fin q → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I,
      HasDerivAt x
        (f (x τ) + ∑ i : Fin q, mimoFeedbackLinearizingInput f g h γ (x τ) (ν τ) i • g i (x τ))
        τ)
    {j : Fin q} (hjf : 1 < γ j → ((γ j - 1 : ℕ) : ℕ∞ω) ≤ nV)
    (hjh : (γ j : ℕ∞ω) ≤ nφ) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv (γ j) (fun s ↦ h (x s) j) t = ν t j := by
  rw [iteratedDeriv_comp_last_of_hasVectorRelativeDegreeOn hγ hU hf hh hI hxU hx hjf hjh ht]
  exact mimoFeedbackLinearizingInput_identity_apply (hγ.decoupling_det_ne_zero (hxU t ht)) j

end MimoLinearization

/-! ### 6. Concrete Coupled MIMO Witnesses on `Fin 4 → ℝ` -/

section FinFourWitnesses

/-- Drift vector field of the coupled MIMO witness on `Fin 4 → ℝ`:
`f(x₀, x₁, x₂, x₃) = (x₁ + x₂², 0, x₃ + x₀², 0)`. -/
def witnessMimoDrift (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 1 + x 2 ^ 2, 0, x 3 + x 0 ^ 2, 0]

/-- Input vector fields of the coupled MIMO witness on `Fin 4 → ℝ`:
`g₀(x) = (0, 1, 0, x₀)` and `g₁(x) = (0, 0, 0, 1)`. -/
def witnessMimoInput : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  ![fun x ↦ ![0, 1, 0, x 0], fun _ ↦ ![0, 0, 0, 1]]

/-- Output function of the MIMO witnesses on `Fin 4 → ℝ`: `h(x) = (x₀, x₂)`. -/
def witnessMimoOutput (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![x 0, x 2]

/-- Definitional unfolding of `witnessMimoDrift`. -/
theorem witnessMimoDrift_def (x : Fin 4 → ℝ) :
    witnessMimoDrift x = ![x 1 + x 2 ^ 2, 0, x 3 + x 0 ^ 2, 0] := rfl

/-- Definitional unfolding of `witnessMimoInput`. -/
theorem witnessMimoInput_def :
    witnessMimoInput = ![fun x : Fin 4 → ℝ ↦ ![0, 1, 0, x 0], fun _ ↦ ![0, 0, 0, 1]] := rfl

/-- Definitional unfolding of `witnessMimoOutput`. -/
theorem witnessMimoOutput_def (x : Fin 4 → ℝ) :
    witnessMimoOutput x = ![x 0, x 2] := rfl

/-- Smoothness (`C^∞`) of `witnessMimoDrift`. -/
theorem witnessMimoDrift_contDiff : ContDiff ℝ ⊤ witnessMimoDrift := by
  have hproj : ∀ i : Fin 4, ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x i) := fun i ↦
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i
  rw [contDiff_pi]
  intro i
  fin_cases i <;>
    first | exact (hproj 1).add ((hproj 2).pow 2) | exact (hproj 3).add ((hproj 0).pow 2) |
      exact contDiff_const

/-- Smoothness (`C^∞`) of `witnessMimoInput`. -/
theorem witnessMimoInput_contDiff : ∀ i : Fin 2, ContDiff ℝ ⊤ (witnessMimoInput i) := fun i ↦ by
  have hproj0 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 0) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0
  fin_cases i <;> rw [contDiff_pi] <;> intro j <;> fin_cases j <;>
    first | exact contDiff_const | exact hproj0

/-- Smoothness (`C^∞`) of `witnessMimoOutput`. -/
theorem witnessMimoOutput_contDiff : ContDiff ℝ ⊤ witnessMimoOutput := by
  have hproj : ∀ i : Fin 4, ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x i) := fun i ↦
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i
  rw [contDiff_pi]
  intro j
  fin_cases j <;> [exact hproj 0; exact hproj 2]

private lemma differentiableAt_proj_finFour (i : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).differentiableAt

private lemma witnessMimo_lieDeriv_drift_zero (x : Fin 4 → ℝ) :
    iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 0) x = x 1 + x 2 ^ 2 := by
  rw [iteratedLieDeriv_one]
  change lieDeriv witnessMimoDrift (fun y : Fin 4 → ℝ ↦ y 0) x = _
  rw [lieDeriv_apply, witnessMimoDrift, Matrix.cons_val_zero]

private lemma witnessMimo_lieDeriv_drift_zero_fun :
    iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 0) =
      fun y : Fin 4 → ℝ ↦ y 1 + y 2 ^ 2 :=
  funext witnessMimo_lieDeriv_drift_zero

private lemma witnessMimo_lieDeriv_drift_one (x : Fin 4 → ℝ) :
    iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 1) x = x 3 + x 0 ^ 2 := by
  rw [iteratedLieDeriv_one]
  change lieDeriv witnessMimoDrift (fun y : Fin 4 → ℝ ↦ y 2) x = _
  rw [lieDeriv_apply, witnessMimoDrift]
  simp

private lemma witnessMimo_lieDeriv_drift_one_fun :
    iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 1) =
      fun y : Fin 4 → ℝ ↦ y 3 + y 0 ^ 2 :=
  funext witnessMimo_lieDeriv_drift_one

private lemma lieDeriv_proj_add_sq (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (a b : Fin 4)
    (x : Fin 4 → ℝ) :
    lieDeriv V (fun y : Fin 4 → ℝ ↦ y a + y b ^ 2) x = V x a + 2 * x b * V x b := by
  have hd : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y b ^ 2) x :=
    (differentiableAt_proj_finFour b x).pow 2
  rw [lieDeriv_fun_add (differentiableAt_proj_finFour a x) hd,
    lieDeriv_pow 2 (differentiableAt_proj_finFour b x), lieDeriv_apply, lieDeriv_apply]
  simp

private lemma witnessMimo_lieDeriv_two_zero (x : Fin 4 → ℝ) :
    iteratedLieDeriv witnessMimoDrift 2 (fun y ↦ witnessMimoOutput y 0) x =
      2 * x 2 * (x 3 + x 0 ^ 2) := by
  change lieDeriv witnessMimoDrift
    (iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 0)) x = _
  rw [witnessMimo_lieDeriv_drift_zero_fun, lieDeriv_proj_add_sq]
  simp [witnessMimoDrift]

private lemma witnessMimo_lieDeriv_two_one (x : Fin 4 → ℝ) :
    iteratedLieDeriv witnessMimoDrift 2 (fun y ↦ witnessMimoOutput y 1) x =
      2 * x 0 * (x 1 + x 2 ^ 2) := by
  change lieDeriv witnessMimoDrift
    (iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 1)) x = _
  rw [witnessMimo_lieDeriv_drift_one_fun, lieDeriv_proj_add_sq]
  simp [witnessMimoDrift]

/-- The coupled `Fin 4 → ℝ` system has the genuinely non-diagonal lower-triangular decoupling
matrix `!![1, 0; x 0, 1]` at candidate vector relative degree `![2, 2]`. -/
theorem witnessMimo_decouplingMatrix (x : Fin 4 → ℝ) :
    mimoDecouplingMatrix witnessMimoDrift witnessMimoInput witnessMimoOutput ![2, 2] x =
      !![1, 0; x 0, 1] := by
  ext j i
  fin_cases j <;> fin_cases i
  · change lieDeriv (witnessMimoInput 0)
      (iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 0)) x = 1
    rw [witnessMimo_lieDeriv_drift_zero_fun, lieDeriv_proj_add_sq]
    simp [witnessMimoInput]
  · change lieDeriv (witnessMimoInput 1)
      (iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 0)) x = 0
    rw [witnessMimo_lieDeriv_drift_zero_fun, lieDeriv_proj_add_sq]
    simp [witnessMimoInput]
  · change lieDeriv (witnessMimoInput 0)
      (iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 1)) x = x 0
    rw [witnessMimo_lieDeriv_drift_one_fun, lieDeriv_proj_add_sq]
    simp [witnessMimoInput]
  · change lieDeriv (witnessMimoInput 1)
      (iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 1)) x = 1
    rw [witnessMimo_lieDeriv_drift_one_fun, lieDeriv_proj_add_sq]
    simp [witnessMimoInput]

/-- The coupled MIMO system on `Fin 4 → ℝ` has global vector relative degree `![2, 2]` on
`Set.univ`. -/
theorem witnessMimo_hasVectorRelativeDegreeOn :
    HasVectorRelativeDegreeOn witnessMimoDrift witnessMimoInput witnessMimoOutput
      Set.univ ![2, 2] := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j k hk i x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hk0 : k = 0 := by fin_cases j <;> (dsimp at hk; omega)
    subst hk0
    rw [iteratedLieDeriv_zero]
    fin_cases j <;> fin_cases i
    · change lieDeriv (witnessMimoInput 0) (fun y : Fin 4 → ℝ ↦ y 0) x = 0
      rw [lieDeriv_apply, witnessMimoInput]; simp
    · change lieDeriv (witnessMimoInput 1) (fun y : Fin 4 → ℝ ↦ y 0) x = 0
      rw [lieDeriv_apply, witnessMimoInput]; simp
    · change lieDeriv (witnessMimoInput 0) (fun y : Fin 4 → ℝ ↦ y 2) x = 0
      rw [lieDeriv_apply, witnessMimoInput]; simp
    · change lieDeriv (witnessMimoInput 1) (fun y : Fin 4 → ℝ ↦ y 2) x = 0
      rw [lieDeriv_apply, witnessMimoInput]; simp
  · rw [witnessMimo_decouplingMatrix, Matrix.det_fin_two]
    norm_num

/-- Positive coupled MIMO feedback-linearization witness on `Fin 4 → ℝ`:
1. Normal coordinates equal `(x₀, x₁ + x₂², x₂, x₃ + x₀²)`.
2. Linearizing control equals
   `![-2 x₂ (x₃ + x₀²) + ν₀, 2 x₀ x₂ (x₃ + x₀²) - 2 x₀ (x₁ + x₂²) - x₀ ν₀ + ν₁]`.
3. Every closed-loop trajectory linearizes to the block-diagonal Brunovsky system
   `mimoBrunovskyA ![2, 2] *ᵥ z + mimoBrunovskyB ![2, 2] *ᵥ ν`.
4. For `ν = 0`, the explicit curve `x(t) = ![t, 1 - 4 t², 2 t, 2 - t²]` solves the closed-loop
   ODE for all `t : ℝ`. -/
theorem witnessMimo_linearizes :
    (∀ x : Fin 4 → ℝ,
      mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] x ⟨0, ⟨0, by decide⟩⟩ =
        x 0 ∧
      mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] x ⟨0, ⟨1, by decide⟩⟩ =
        x 1 + x 2 ^ 2 ∧
      mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] x ⟨1, ⟨0, by decide⟩⟩ =
        x 2 ∧
      mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] x ⟨1, ⟨1, by decide⟩⟩ =
        x 3 + x 0 ^ 2) ∧
    (∀ (x : Fin 4 → ℝ) (ν : Fin 2 → ℝ),
      mimoFeedbackLinearizingInput witnessMimoDrift witnessMimoInput witnessMimoOutput
          ![2, 2] x ν =
        ![-2 * x 2 * (x 3 + x 0 ^ 2) + ν 0,
          2 * x 0 * x 2 * (x 3 + x 0 ^ 2) - 2 * x 0 * (x 1 + x 2 ^ 2) - x 0 * ν 0 + ν 1]) ∧
    (∀ (x : ℝ → Fin 4 → ℝ) (t : ℝ) (ν : Fin 2 → ℝ),
      HasDerivAt x
        (witnessMimoDrift (x t) +
          ∑ i : Fin 2,
            mimoFeedbackLinearizingInput witnessMimoDrift witnessMimoInput
              witnessMimoOutput ![2, 2] (x t) ν i • witnessMimoInput i (x t)) t →
      HasDerivAt (fun s ↦ mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] (x s))
        (mimoBrunovskyA ![2, 2] *ᵥ
            mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] (x t) +
          mimoBrunovskyB ![2, 2] *ᵥ ν) t) ∧
    (∃ x : ℝ → Fin 4 → ℝ, ∀ t : ℝ,
      HasDerivAt x
        (witnessMimoDrift (x t) +
          ∑ i : Fin 2,
            mimoFeedbackLinearizingInput witnessMimoDrift witnessMimoInput
              witnessMimoOutput ![2, 2] (x t) 0 i • witnessMimoInput i (x t)) t) := by
  have hnorm : ∀ x : Fin 4 → ℝ,
      mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] x ⟨0, ⟨0, by decide⟩⟩ =
        x 0 ∧
      mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] x ⟨0, ⟨1, by decide⟩⟩ =
        x 1 + x 2 ^ 2 ∧
      mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] x ⟨1, ⟨0, by decide⟩⟩ =
        x 2 ∧
      mimoNormalOutputCoord witnessMimoDrift witnessMimoOutput ![2, 2] x ⟨1, ⟨1, by decide⟩⟩ =
        x 3 + x 0 ^ 2 := fun x ↦ by
    refine ⟨?_, witnessMimo_lieDeriv_drift_zero x, ?_, witnessMimo_lieDeriv_drift_one x⟩
    · rw [mimoNormalOutputCoord_apply, normalOutputCoord_mk, iteratedLieDeriv_zero,
        witnessMimoOutput_def, Matrix.cons_val_zero]
    · rw [mimoNormalOutputCoord_apply, normalOutputCoord_mk, iteratedLieDeriv_zero,
        witnessMimoOutput_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hctrl : ∀ (x : Fin 4 → ℝ) (ν : Fin 2 → ℝ),
      mimoFeedbackLinearizingInput witnessMimoDrift witnessMimoInput witnessMimoOutput
          ![2, 2] x ν =
        ![-2 * x 2 * (x 3 + x 0 ^ 2) + ν 0,
          2 * x 0 * x 2 * (x 3 + x 0 ^ 2) - 2 * x 0 * (x 1 + x 2 ^ 2) -
            x 0 * ν 0 + ν 1] := by
    intro x ν
    let A := mimoDecouplingMatrix witnessMimoDrift witnessMimoInput witnessMimoOutput ![2, 2] x
    let u₀ : Fin 2 → ℝ :=
      ![-2 * x 2 * (x 3 + x 0 ^ 2) + ν 0,
        2 * x 0 * x 2 * (x 3 + x 0 ^ 2) - 2 * x 0 * (x 1 + x 2 ^ 2) - x 0 * ν 0 + ν 1]
    have hdet : IsUnit A.det :=
      isUnit_iff_ne_zero.mpr (witnessMimo_hasVectorRelativeDegreeOn.decoupling_det_ne_zero
        (Set.mem_univ x))
    have hmul : A *ᵥ u₀ = -mimoNormalDrift witnessMimoDrift witnessMimoOutput ![2, 2] x + ν := by
      ext j
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hA : A = !![1, 0; x 0, 1] := witnessMimo_decouplingMatrix x
      fin_cases j
      · simp [hA, u₀, witnessMimo_lieDeriv_two_zero]
      · simp [hA, u₀, witnessMimo_lieDeriv_two_one]
        ring
    rw [mimoFeedbackLinearizingInput_def, ← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  refine ⟨hnorm, hctrl, fun x t ν hx ↦ ?_, ?_⟩
  · refine hasDerivAt_mimoNormalOutputCoord_vec_feedbackLinearizing
      witnessMimo_hasVectorRelativeDegreeOn (Set.mem_univ _) hx fun j i ↦ ?_
    fin_cases j <;> fin_cases i
    · exact differentiableAt_proj_finFour 0 (x t)
    · change DifferentiableAt ℝ
        (iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 0)) (x t)
      rw [witnessMimo_lieDeriv_drift_zero_fun]
      exact (differentiableAt_proj_finFour 1 (x t)).add
        ((differentiableAt_proj_finFour 2 (x t)).pow 2)
    · exact differentiableAt_proj_finFour 2 (x t)
    · change DifferentiableAt ℝ
        (iteratedLieDeriv witnessMimoDrift 1 (fun y ↦ witnessMimoOutput y 1)) (x t)
      rw [witnessMimo_lieDeriv_drift_one_fun]
      exact (differentiableAt_proj_finFour 3 (x t)).add
        ((differentiableAt_proj_finFour 0 (x t)).pow 2)
  · refine ⟨fun t ↦ ![t, 1 - 4 * t ^ 2, 2 * t, 2 - t ^ 2], fun t ↦ ?_⟩
    have h0 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 4 * s ^ 2) (-8 * t) t :=
      (((hasDerivAt_pow 2 t).const_mul (4 : ℝ)).const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 - s ^ 2) (-2 * t) t := by
      simpa [mul_comm] using HasDerivAt.const_sub (2 : ℝ) (hasDerivAt_pow 2 t)
    have hpi : HasDerivAt (fun s : ℝ ↦ (![s, 1 - 4 * s ^ 2, 2 * s, 2 - s ^ 2] : Fin 4 → ℝ))
        ![1, -8 * t, 2, -2 * t] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
    refine hpi.congr_deriv ?_
    rw [Fin.sum_univ_two, hctrl]
    ext k
    fin_cases k <;>
      simp [witnessMimoDrift, witnessMimoInput] <;>
      ring

/-- Drift vector field of the negative sharpness witness on `Fin 4 → ℝ`:
`f₂(x₀, x₁, x₂, x₃) = (x₁, 0, x₃, 0)`. -/
def witnessSharpMimoDrift (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 1, 0, x 3, 0]

/-- Definitional unfolding of `witnessSharpMimoDrift`. -/
theorem witnessSharpMimoDrift_def (x : Fin 4 → ℝ) :
    witnessSharpMimoDrift x = ![x 1, 0, x 3, 0] := rfl

/-- Input vector fields of the negative sharpness witness on `Fin 4 → ℝ`:
`g₂,₀(x) = (1, 1, 0, 0)` and `g₂,₁(x) = (0, 0, 0, 1)`. -/
def witnessSharpMimoInput : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  ![fun _ ↦ ![1, 1, 0, 0], fun _ ↦ ![0, 0, 0, 1]]

/-- Definitional unfolding of `witnessSharpMimoInput`. -/
theorem witnessSharpMimoInput_def :
    witnessSharpMimoInput = ![fun _ : Fin 4 → ℝ ↦ ![1, 1, 0, 0], fun _ ↦ ![0, 0, 0, 1]] := rfl

/-- Negative sharpness witness: `(witnessSharpMimoDrift, witnessSharpMimoInput, witnessMimoOutput)`
has vector relative degree `![1, 2]` on `Set.univ`. -/
theorem witnessSharpMimo_hasVectorRelativeDegree :
    HasVectorRelativeDegreeOn witnessSharpMimoDrift witnessSharpMimoInput witnessMimoOutput
      Set.univ ![1, 2] := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j k hk i x _ ↦ ?_, fun x _ ↦ ?_⟩
  · fin_cases j
    · simp at hk
    · have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      rw [iteratedLieDeriv_zero]
      fin_cases i
      · change lieDeriv (witnessSharpMimoInput 0) (fun y : Fin 4 → ℝ ↦ y 2) x = 0
        rw [lieDeriv_apply, witnessSharpMimoInput]; simp
      · change lieDeriv (witnessSharpMimoInput 1) (fun y : Fin 4 → ℝ ↦ y 2) x = 0
        rw [lieDeriv_apply, witnessSharpMimoInput]; simp
  · have hmat : mimoDecouplingMatrix witnessSharpMimoDrift witnessSharpMimoInput
        witnessMimoOutput ![1, 2] x = !![1, 0; 0, 1] := by
      have h1 : iteratedLieDeriv witnessSharpMimoDrift 1 (fun y ↦ witnessMimoOutput y 1) =
          fun y : Fin 4 → ℝ ↦ y 3 := by
        funext y
        rw [iteratedLieDeriv_one]
        change lieDeriv witnessSharpMimoDrift (fun z : Fin 4 → ℝ ↦ z 2) y = y 3
        rw [lieDeriv_apply, witnessSharpMimoDrift]; simp
      ext j i
      fin_cases j <;> fin_cases i
      · change lieDeriv (witnessSharpMimoInput 0) (fun y : Fin 4 → ℝ ↦ y 0) x = 1
        rw [lieDeriv_apply, witnessSharpMimoInput]; simp
      · change lieDeriv (witnessSharpMimoInput 1) (fun y : Fin 4 → ℝ ↦ y 0) x = 0
        rw [lieDeriv_apply, witnessSharpMimoInput]; simp
      · change lieDeriv (witnessSharpMimoInput 0)
          (iteratedLieDeriv witnessSharpMimoDrift 1 (fun y ↦ witnessMimoOutput y 1)) x = 0
        rw [h1, lieDeriv_apply, witnessSharpMimoInput]; simp
      · change lieDeriv (witnessSharpMimoInput 1)
          (iteratedLieDeriv witnessSharpMimoDrift 1 (fun y ↦ witnessMimoOutput y 1)) x = 1
        rw [h1, lieDeriv_apply, witnessSharpMimoInput]; simp
    rw [hmat, Matrix.det_fin_two]
    norm_num

/-- Negative sharpness witness: `(witnessSharpMimoDrift, witnessSharpMimoInput, witnessMimoOutput)`
does not have vector relative degree `![2, 2]` on `Set.univ`. -/
theorem witnessSharpMimo_not_hasVectorRelativeDegree_two_two :
    ¬ HasVectorRelativeDegreeOn witnessSharpMimoDrift witnessSharpMimoInput witnessMimoOutput
        Set.univ ![2, 2] := by
  intro h22
  have heq : (![1, 2] : Fin 2 → ℕ) = ![2, 2] :=
    witnessSharpMimo_hasVectorRelativeDegree.unique h22 ⟨0, Set.mem_univ 0⟩
  have h0 := congrFun heq 0
  norm_num at h0

end FinFourWitnesses


end Papers.arxiv_1910_13272
