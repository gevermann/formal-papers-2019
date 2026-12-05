module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Claudio Arancibia-Ibarra, "The Basins of Attraction in a Modified May-Holling-Tanner Predator-Prey
Model with Allee Effect", arXiv:1901.01118v1 (submitted 2018-12-28, 2019),
https://arxiv.org/abs/1901.01118. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Bifurcation.PlanarHopf
public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Papers.arxiv_1901_01118.LocalStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Saddle-Node, Hopf, and Bogdanov–Takens Bifurcations

Codimension-one saddle-node bifurcation (Theorem 3.2), planar Poincaré–Andronov–Hopf periodic-orbit
bifurcation at `S = S₁` (Section 4), and codimension-two Bogdanov–Takens bifurcation at the
coalesced interior equilibrium `(E, E + C)` when `Δ = 0`, `S = S₂`, and `2Q - 1 - M ≠ 0`
(`arXiv:1901.01118v1`, Subsection 3.2, Theorems 3.2 and 3.3), together with explicit counterexamples
to the printed left-eigenvector formula in Theorem 3.2 and to the codimension-3 degeneracy locus
`2Q = 1 + M` in Theorem 3.3.

## Main declarations

* `Papers.arxiv_1901_01118.rightNullVecDouble`, `Papers.arxiv_1901_01118.leftNullVecDouble`:
  right and left zero eigenvectors `U = (1, 1)` and `W = (-S / (Q * E), 1)` of `J(E, E + C)` when
  `Δ = 0`.
* `Papers.arxiv_1901_01118.sotomayor_saddleNode_conditions`: Sotomayor transversality and
  quadratic nondegeneracy conditions at `(E, E + C)` for `Δ = 0`, `1 + M - Q > 0`, and `S ≠ S₂`
  (Theorem 3.2).
* `Papers.arxiv_1901_01118.exists_saddleNode_nullcline_curve`: `C^∞` local fold curve
  `QCurve(u)` at `(Q, E)` via `Bifurcation.exists_saddleNode_subcritical` (Theorem 3.2).
* `Papers.arxiv_1901_01118.paperLeftVec_counterexample`: explicit parameter tuple with `Δ = 0`
  and `1 + M - Q > 0` where `3 + 3M - 5Q = 0` and the printed `W` is singular while
  `leftNullVecDouble p` is a genuine left null vector of `J(E, E + C)`.
* `Papers.arxiv_1901_01118.eqTwo_planarHopf_bifurcation`: genuine planar Hopf periodic-orbit
  bifurcation (`Bifurcation.HasPlanarHopfBifurcationAt`) at `P₂` as `S` crosses `S₁ > 0`.
* `Papers.arxiv_1901_01118.btJordanMatrix`, `Papers.arxiv_1901_01118.bogdanovTakens_jordanForm`,
  `Papers.arxiv_1901_01118.bogdanovTakens_quadratic_coeffs`,
  `Papers.arxiv_1901_01118.bogdanovTakens_param_transversality`,
  `Papers.arxiv_1901_01118.bogdanovTakens_bifurcation_curves`: nilpotent Jordan normal form,
  full `Y₁`/`Y₂` quadratic normal-form coefficients (`a = -S₂ E < 0`, `b = 2Q - 1 - M ≠ 0`),
  `(Q, S)`-parameter transversality (`det D(F, tr J, det J) = -2 S₂² E² (E + C) ≠ 0`), and
  tangential intersection of the local saddle-node curve and genuine periodic-orbit Hopf
  bifurcation curve at `(Q, S₂)` (Theorem 3.3).
* `Papers.arxiv_1901_01118.btDegenerate_counterexample`: codimension-3 degeneracy witness
  `(M, S, Q, C) = (0, 1/8, 1/2, 1/8)` where `Δ = 0`, `S = S₂`, yet `2Q - 1 - M = 0`.

## Source correspondence

* `MHT1_A_F_preprint.tex` (Subsection 3.2 "Bifurcation Analysis", Section 4 "Basins of Attraction"):
  - Theorem 3.2: `rightNullVecDouble`, `leftNullVecDouble`, `sotomayor_saddleNode_conditions`,
    `exists_saddleNode_nullcline_curve`, `paperLeftVec_counterexample`.
  - Section 4 Hopf bifurcation at `S = S₁`: `eqTwo_planarHopf_bifurcation`.
  - Theorem 3.3: `btJordanMatrix`, `bogdanovTakens_jordanForm`, `bogdanovTakens_quadratic_coeffs`,
    `bogdanovTakens_param_transversality`, `bogdanovTakens_bifurcation_curves`,
    `btDegenerate_counterexample`.

## Formalization notes

* In Theorem 3.2, `1 + M - Q > 0` (for `E > 0`) and `S ≠ S₂` (for a simple zero eigenvalue) are
  stated explicitly. In the proof, the source prints the left null vector as
  `W = (4S / ((3 + 3M - 5Q)(1 + M - Q)), 1)^T` and `D²F(E, E + C)(U, U)` with a nonzero second
  component; in fact `J(E, E + C) = !![Q E, -Q E; S, -S]`, `W_true = (-S / (Q E), 1)^T`, and
  `D²F(E, E + C)(U, U) = (-2E, 0)^T`, giving `W_true · D²F(E, E + C)(U, U) = 2S / Q > 0` without
  any singularity on `3 + 3M - 5Q = 0` (`paperLeftVec_counterexample`).
* In Theorem 3.3, codimension-2 Bogdanov–Takens nondegeneracy additionally requires `1 + M - Q > 0`
  and `2Q - 1 - M ≠ 0` (so the quadratic normal-form coefficient `b = b₁₁ + 2 a₂₀ = 2Q - 1 - M` is
  nonzero and the Hopf curve parameterization is regular at `(Q, S₂)`; see
  `btDegenerate_counterexample`).
-/

@[expose] public section

open Filter Matrix PaperLib Set Topology
open scoped ContDiff

namespace Papers.arxiv_1901_01118

/-! ### 1. Saddle-Node Bifurcation at `(E, E + C)` (Theorem 3.2) -/

/-- Right zero eigenvector `U = (1, 1)` of `J(E, E + C)` when `Δ = 0`. -/
def rightNullVecDouble : Fin 2 → ℝ := ![1, 1]

/-- True left zero eigenvector `W = (-S / (Q * E), 1)` of `J(E, E + C)` when `Δ = 0`. -/
noncomputable def leftNullVecDouble (p : Params) : Fin 2 → ℝ :=
  ![-p.S / (p.Q * midRoot p), 1]

/-- Parameter-dependent vector field `F(u, v; q)` of (5) for varying predation `q`. -/
noncomputable def mhtFieldParamQ (M S q C : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * ((1 - z.1) * (z.1 - M) - q * z.2),
   S * z.2 / (z.1 + C) * (z.1 - z.2 + C))

@[simp]
theorem mhtFieldParamQ_eq (p : Params) (z : ℝ × ℝ) :
    mhtFieldParamQ p.M p.S p.Q p.C z = mhtField p z := by
  rw [mhtFieldParamQ, mhtField_def]

/-- Reduced 1D interior equilibrium function `f(q, u) = (1 - u)(u - M) - q(u + C)`. -/
def nullclineRedFn (M C : ℝ) (qu : ℝ × ℝ) : ℝ :=
  (1 - qu.2) * (qu.2 - M) - qu.1 * (qu.2 + C)

@[simp]
theorem nullclineRedFn_eq_neg_nullclinePoly (p : Params) (u : ℝ) :
    nullclineRedFn p.M p.C (p.Q, u) = -nullclinePoly p u := by
  simp only [nullclineRedFn, nullclinePoly_def]; ring

/-- Exact Jacobian matrix `J(E, E + C) = !![Q * E, -Q * E; S, -S]` at the coalesced equilibrium
`(E, E + C)` when `Δ = 0` and `1 + M - Q > 0`. -/
theorem mhtJacobian_eqDouble {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0) :
    mhtJacobian p (midRoot p) (midRoot p + p.C) =
      !![p.Q * midRoot p, -p.Q * midRoot p;
         p.S, -p.S] := by
  have hE : 0 < midRoot p := by simp only [midRoot_def]; linarith
  have hEC : midRoot p + p.C ≠ 0 := (add_pos hE p.C_pos).ne'
  have hpoly : nullclinePoly p (midRoot p) = 0 := by
    rw [nullclinePoly_midRoot, hΔ]; ring
  rw [mhtJacobian_on_nullcline hEC hpoly]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [midRoot_def]; ring

/-- Verification that `U = (1, 1)` is a right null vector and `W = (-S / (Q * E), 1)` is a left
null vector of `J(E, E + C)` when `Δ = 0` and `1 + M - Q > 0`. -/
theorem nullVecs_mhtJacobian_eqDouble {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0) :
    mhtJacobian p (midRoot p) (midRoot p + p.C) *ᵥ rightNullVecDouble = 0 ∧
      leftNullVecDouble p ᵥ* mhtJacobian p (midRoot p) (midRoot p + p.C) = 0 := by
  have hE : 0 < midRoot p := by simp only [midRoot_def]; linarith
  have hQE : p.Q * midRoot p ≠ 0 := (mul_pos p.Q_pos hE).ne'
  rw [mhtJacobian_eqDouble hsum hΔ]
  constructor
  · ext i
    fin_cases i <;> simp [rightNullVecDouble, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext j
    fin_cases j
    · simp [leftNullVecDouble, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      field_simp [hQE, p.Q_pos.ne']; ring
    · simp [leftNullVecDouble, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      field_simp [hQE, p.Q_pos.ne']; ring

/-- **Theorem 3.2 (Sotomayor conditions)**: when `Δ = 0`, `1 + M - Q > 0`, and `S ≠ S₂`, the
equilibrium `(E, E + C)` has a simple zero eigenvalue (`det J = 0`, `tr J = S₂ - S ≠ 0`),
parameter derivative `∂_Q F(E, E + C) = (-E(E + C), 0)`, second directional derivative
`D²F(E, E + C)(U, U) = (-2E, 0)` along `U = (1, 1)`, and strictly positive Sotomayor inner
products `W · ∂_Q F(E, E + C) = S(E + C)/Q > 0` and `W · D²F(E, E + C)(U, U) = 2S/Q > 0`. -/
theorem sotomayor_saddleNode_conditions {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0)
    (hS : p.S ≠ hopfThresholdDouble p) :
    (mhtJacobian p (midRoot p) (midRoot p + p.C)).det = 0 ∧
      (mhtJacobian p (midRoot p) (midRoot p + p.C)).trace ≠ 0 ∧
      deriv (fun q ↦ (mhtFieldParamQ p.M p.S q p.C
        (midRoot p, midRoot p + p.C)).1) p.Q = -midRoot p * (midRoot p + p.C) ∧
      deriv (fun q ↦ (mhtFieldParamQ p.M p.S q p.C
        (midRoot p, midRoot p + p.C)).2) p.Q = 0 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (mhtField p (midRoot p + t, midRoot p + p.C + t)).1) 0 =
        -2 * midRoot p ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (mhtField p (midRoot p + t, midRoot p + p.C + t)).2) 0 = 0 ∧
      leftNullVecDouble p 0 * (-midRoot p * (midRoot p + p.C)) + leftNullVecDouble p 1 * 0 =
        p.S * (midRoot p + p.C) / p.Q ∧
      leftNullVecDouble p 0 * (-2 * midRoot p) + leftNullVecDouble p 1 * 0 = 2 * p.S / p.Q := by
  obtain ⟨hdet, htr_eq⟩ := det_and_trace_eqDouble hsum hΔ
  have hE : 0 < midRoot p := by simp only [midRoot_def]; linarith
  have hQE : p.Q * midRoot p ≠ 0 := (mul_pos p.Q_pos hE).ne'
  have hQ : p.Q ≠ 0 := p.Q_pos.ne'
  have hpoly : nullclinePoly p (midRoot p) = 0 := by
    rw [nullclinePoly_midRoot, hΔ]; ring
  refine ⟨hdet, by rw [htr_eq]; exact sub_ne_zero.mpr (Ne.symm hS), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfn : (fun q ↦ (mhtFieldParamQ p.M p.S q p.C (midRoot p, midRoot p + p.C)).1) =
        fun q ↦ midRoot p * ((1 - midRoot p) * (midRoot p - p.M)) -
          (midRoot p * (midRoot p + p.C)) * q := by
      ext q; simp only [mhtFieldParamQ]; ring
    rw [hfn, deriv_const_sub, deriv_const_mul_field]
    simp
  · have hfn : (fun q ↦ (mhtFieldParamQ p.M p.S q p.C (midRoot p, midRoot p + p.C)).2) =
        fun _ ↦ 0 := by
      ext q; simp only [mhtFieldParamQ]; ring
    rw [hfn, deriv_const']
  · have hfn : (fun t : ℝ ↦ (mhtField p (midRoot p + t, midRoot p + p.C + t)).1) =
        fun t : ℝ ↦ -midRoot p * t ^ 2 - t ^ 3 := by
      ext t
      rw [mhtField_def]
      have h0 : (1 - midRoot p) * (midRoot p - p.M) - p.Q * (midRoot p + p.C) = 0 := by
        simp only [nullclinePoly_def] at hpoly; linarith
      have hlin : 1 + p.M - 2 * midRoot p - p.Q = 0 := by
        simp only [midRoot_def]; ring
      linear_combination (midRoot p + t) * h0 + (midRoot p + t) * t * hlin
    rw [hfn, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ ↦ -midRoot p * t ^ 2 - t ^ 3) =
        fun t : ℝ ↦ -2 * midRoot p * t - 3 * t ^ 2 := by
      ext t
      have h1 : HasDerivAt (fun x : ℝ ↦ -midRoot p * x ^ 2) (-midRoot p * (2 * t ^ 1)) t :=
        (hasDerivAt_pow 2 t).const_mul (-midRoot p)
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := hasDerivAt_pow 3 t
      refine (h1.sub h2).deriv.trans ?_; ring
    rw [hd1]
    have hd2 : HasDerivAt (fun t : ℝ ↦ -2 * midRoot p * t - 3 * t ^ 2) (-2 * midRoot p) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * midRoot p * t) (-2 * midRoot p * 1) 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * midRoot p)
      have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * (0 : ℝ) ^ 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul 3
      refine (h1.sub h2).congr_deriv ?_; ring
    exact hd2.deriv
  · have hfn : (fun t : ℝ ↦ (mhtField p (midRoot p + t, midRoot p + p.C + t)).2) =
        fun _ : ℝ ↦ 0 := by
      ext t; rw [mhtField_def]; ring
    rw [hfn, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  · simp only [leftNullVecDouble, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hQE, hQ]; ring
  · simp only [leftNullVecDouble, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hQE, hQ]; ring

/-- **Theorem 3.2 (local fold bifurcation curve)**: at `Δ = 0` and `1 + M - Q > 0`, the reduced
interior equilibrium equation `f(Q, u) = (1 - u)(u - M) - Q(u + C) = 0` has a subcritical
(left-opening) `C^∞` fold curve `QCurve(u)` through `(p.Q, E)` with `QCurve'(E) = 0`,
`QCurve''(E) < 0`, zero equilibria for `Q > p.Q`, a unique double equilibrium `{E}` at `Q = p.Q`,
and two equilibria `u₁ < E < u₂` for `Q < p.Q`. -/
theorem exists_saddleNode_nullcline_curve {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0) :
    let E := midRoot p
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ∃ QCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) QCurve (Ioo (E - ε) (E + ε)) ∧
        QCurve E = p.Q ∧
        deriv QCurve E = 0 ∧
        deriv (deriv QCurve) E < 0 ∧
        (∀ u ∈ Ioo (E - ε) (E + ε), u ≠ E → QCurve u < p.Q) ∧
        (∀ q ∈ Ioo p.Q (p.Q + η), ∀ u ∈ Ioo (E - ε) (E + ε),
          nullclineRedFn p.M p.C (q, u) ≠ 0) ∧
        {u ∈ Ioo (E - ε) (E + ε) | nullclineRedFn p.M p.C (p.Q, u) = 0} = {E} ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ q ∈ Ioo (p.Q - η₀) p.Q,
          ∃ u₁ ∈ Ioo (E - ε) E, ∃ u₂ ∈ Ioo E (E + ε),
            {u ∈ Ioo (E - ε) (E + ε) | nullclineRedFn p.M p.C (q, u) = 0} = {u₁, u₂}) := by
  intro E
  have hE : 0 < E := by simp only [E, midRoot_def]; linarith
  have hEC : 0 < E + p.C := add_pos hE p.C_pos
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (nullclineRedFn p.M p.C) univ := by
    unfold nullclineRedFn
    fun_prop
  have hf0 : nullclineRedFn p.M p.C (p.Q, E) = 0 := by
    rw [nullclineRedFn_eq_neg_nullclinePoly, show E = midRoot p from rfl, nullclinePoly_midRoot, hΔ]
    ring
  have hfu_deriv : deriv (fun u ↦ nullclineRedFn p.M p.C (p.Q, u)) =
      fun u : ℝ ↦ 1 + p.M - p.Q - 2 * u := by
    ext u
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * (x - p.M)) ((-1) * (u - p.M) + (1 - u) * 1) u :=
      ((hasDerivAt_id' u).const_sub 1).mul ((hasDerivAt_id' u).sub_const p.M)
    have h2 : HasDerivAt (fun x : ℝ ↦ p.Q * (x + p.C)) (p.Q * 1) u :=
      ((hasDerivAt_id' u).add_const p.C).const_mul p.Q
    refine (h1.sub h2).deriv.trans ?_; ring
  have hfu0 : deriv (fun u ↦ nullclineRedFn p.M p.C (p.Q, u)) E = 0 := by
    rw [hfu_deriv]; simp only [E, midRoot_def]; ring
  have hfq0 : deriv (fun q ↦ nullclineRedFn p.M p.C (q, E)) p.Q = -(E + p.C) := by
    have hfn : (fun q ↦ nullclineRedFn p.M p.C (q, E)) =
        fun q ↦ (1 - E) * (E - p.M) - (E + p.C) * q := by
      ext q; simp only [nullclineRedFn]; ring
    rw [hfn, deriv_const_sub, deriv_const_mul_field]
    simp
  have hfuu0 : deriv (deriv (fun u ↦ nullclineRedFn p.M p.C (p.Q, u))) E = -2 := by
    rw [hfu_deriv]
    have hd : HasDerivAt (fun u : ℝ ↦ 1 + p.M - p.Q - 2 * u) (-2) E := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) (2 * 1) E := (hasDerivAt_id' E).const_mul 2
      refine ((hasDerivAt_const E (1 + p.M - p.Q)).sub h1).congr_deriv ?_; ring
    exact hd.deriv
  have hturn : -deriv (deriv (fun u ↦ nullclineRedFn p.M p.C (p.Q, u))) E /
      deriv (fun q ↦ nullclineRedFn p.M p.C (q, E)) p.Q < 0 := by
    rw [hfuu0, hfq0]
    have heq : -(-2 : ℝ) / -(E + p.C) = -(2 / (E + p.C)) := by field_simp [hEC.ne']
    rw [heq]
    exact neg_lt_zero.mpr (div_pos two_pos hEC)
  obtain ⟨ε, hε, η, hη, _, QCurve, hQC, hQC0, hd1, hd2, hlt_Q, hno_gt, huniq_eq, htwo_lt, _⟩ :=
    Bifurcation.exists_saddleNode_subcritical isOpen_univ (mem_univ _) le_top hf_smooth
      hf0 hfu0 (by rw [hfq0]; exact neg_ne_zero.mpr hEC.ne') hturn
  exact ⟨ε, hε, η, hη, QCurve, hQC, hQC0, hd1, hd2, hlt_Q, hno_gt, huniq_eq, htwo_lt⟩

/-- **Counterexample to the printed left-eigenvector formula in Theorem 3.2**: for
`(M, S, Q, C) = (0, 1, 3/5, 1/15)`, all hypotheses `Δ = 0` and `1 + M - Q = 2/5 > 0` hold,
yet the denominator factor `3 + 3M - 5Q = 0` vanishes, whereas `leftNullVecDouble p = (-25/3, 1)`
is a genuine left null vector of `J(E, E + C)`. -/
theorem paperLeftVec_counterexample :
    ∃ p : Params,
      0 < 1 + p.M - p.Q ∧
      discriminant p = 0 ∧
      3 + 3 * p.M - 5 * p.Q = 0 ∧
      leftNullVecDouble p ᵥ* mhtJacobian p (midRoot p) (midRoot p + p.C) = 0 := by
  refine ⟨{
    M := 0
    S := 1
    Q := 3 / 5
    C := 1 / 15
    neg_one_lt_M := by norm_num
    M_lt_one := by norm_num
    S_pos := by norm_num
    Q_pos := by norm_num
    C_pos := by norm_num
  }, ?_, ?_, ?_, ?_⟩
  · norm_num
  · simp only [discriminant_def]; norm_num
  · norm_num
  · exact (nullVecs_mhtJacobian_eqDouble (by norm_num) (by simp [discriminant_def]; norm_num)).2

/-! ### 2. Two-Parameter Family and Planar Hopf Bifurcation at `S = S₁` -/

/-- Two-parameter vector field `F(u, v; q, s)` of (5) for varying `(q, s)`. -/
noncomputable def mhtFieldParamQS (M C q s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * ((1 - z.1) * (z.1 - M) - q * z.2),
   s * z.2 / (z.1 + C) * (z.1 - z.2 + C))

@[simp]
theorem mhtFieldParamQS_eq (p : Params) (z : ℝ × ℝ) :
    mhtFieldParamQS p.M p.C p.Q p.S z = mhtField p z := by
  rw [mhtFieldParamQS, mhtField_def]

@[simp]
theorem mhtFieldParamQS_eq_paramQ (M S q C : ℝ) (z : ℝ × ℝ) :
    mhtFieldParamQS M C q S z = mhtFieldParamQ M S q C z := rfl

/-- Two-parameter Jacobian matrix `J(u, v; q, s)` of `mhtFieldParamQS`. -/
noncomputable def mhtJacobianParamQS (M C q s u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - u) * (u - M) - q * v + u * (1 + M - 2 * u), -q * u;
     s * v ^ 2 / (u + C) ^ 2, s * (u + C - 2 * v) / (u + C)]

@[simp]
theorem mhtJacobianParamQS_eq (p : Params) (u v : ℝ) :
    mhtJacobianParamQS p.M p.C p.Q p.S u v = mhtJacobian p u v := rfl

/-- Fréchet derivative of `mhtFieldParamQS M C q s` at `(u, v)` whenever `u + C ≠ 0`. -/
theorem hasFDerivAt_mhtFieldParamQS (M C q s : ℝ) {u v : ℝ} (huc : u + C ≠ 0) :
    HasFDerivAt (mhtFieldParamQS M C q s)
      (ODE.prodMatrixCLM (mhtJacobianParamQS M C q s u v)) (u, v) := by
  have hfst_clm : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
    ContinuousLinearMap.fst ℝ ℝ ℝ |>.hasFDerivAt
  have hsnd_clm : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    ContinuousLinearMap.snd ℝ ℝ ℝ |>.hasFDerivAt
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * ((1 - z.1) * (z.1 - M) - q * z.2))
      (mhtJacobianParamQS M C q s u v 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       mhtJacobianParamQS M C q s u v 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    have h1a : HasFDerivAt (fun z : ℝ × ℝ ↦ 1 - z.1)
        ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
      refine (hfst_clm.const_sub (1 : ℝ)).congr_fderiv ?_
      ext <;> simp
    have h1b : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - M)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
      refine (hfst_clm.sub_const M).congr_fderiv ?_
      ext <;> simp
    have h1c : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 - z.1) * (z.1 - M) - q * z.2)
        (((1 - u) * 1 + (u - M) * (-1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      refine ((h1a.mul h1b).sub (hsnd_clm.const_mul q)).congr_fderiv ?_
      ext <;> simp
    refine (hfst_clm.mul h1c).congr_fderiv ?_
    ext <;> simp [mhtJacobianParamQS] <;> ring
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ s * z.2 / (z.1 + C) * (z.1 - z.2 + C))
      (mhtJacobianParamQS M C q s u v 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       mhtJacobianParamQS M C q s u v 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    have hnum1 : HasFDerivAt (fun z : ℝ × ℝ ↦ s * z.2)
        (s • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
      hsnd_clm.const_mul s
    have hden1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 + C)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
      refine (hfst_clm.add_const C).congr_fderiv ?_
      ext <;> simp
    have hquot : HasFDerivAt (fun z : ℝ × ℝ ↦ s * z.2 / (z.1 + C))
        (((-s * v) / (u + C) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (s / (u + C)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      refine (hnum1.mul ((hasDerivAt_inv huc).hasFDerivAt.comp (u, v) hden1)).congr_fderiv ?_
      ext <;> simp <;> ring
    have hfac : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - z.2 + C)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      refine ((hfst_clm.sub hsnd_clm).add_const C).congr_fderiv ?_
      ext <;> simp
    refine (hquot.mul hfac).congr_fderiv ?_
    ext
    · simp [mhtJacobianParamQS]; field_simp [huc]; ring
    · simp [mhtJacobianParamQS]; field_simp [huc]; ring
  rw [ODE.prodMatrixCLM_def]
  exact h1.prodMk h2

/-- Identification of `Dynamics.planarDerivMatrix` with `mhtJacobianParamQS`. -/
theorem planarDerivMatrix_mhtFieldParamQS (M C q s : ℝ) {u v : ℝ} (huc : u + C ≠ 0) :
    Dynamics.planarDerivMatrix (mhtFieldParamQS M C q s) (u, v) =
      mhtJacobianParamQS M C q s u v := by
  rw [Dynamics.planarDerivMatrix_def, (hasFDerivAt_mhtFieldParamQS M C q s huc).fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ODE.prodMatrixCLM_apply, mhtJacobianParamQS]

private theorem contDiffOn_mhtFieldParamQS (M C q : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × (ℝ × ℝ) ↦ mhtFieldParamQS M C q w.1 w.2)
      (univ ×ˢ {z : ℝ × ℝ | -C < z.1}) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ × (ℝ × ℝ) ↦ w.2.1 * ((1 - w.2.1) * (w.2.1 - M) - q * w.2.2))
      (univ ×ˢ {z : ℝ × ℝ | -C < z.1}) := by fun_prop
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × (ℝ × ℝ) ↦ w.1 * w.2.2)
      (univ ×ˢ {z : ℝ × ℝ | -C < z.1}) := by fun_prop
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × (ℝ × ℝ) ↦ w.2.1 + C)
      (univ ×ˢ {z : ℝ × ℝ | -C < z.1}) := by fun_prop
  have hfac : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × (ℝ × ℝ) ↦ w.2.1 - w.2.2 + C)
      (univ ×ˢ {z : ℝ × ℝ | -C < z.1}) := by fun_prop
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ × (ℝ × ℝ) ↦ w.1 * w.2.2 / (w.2.1 + C) * (w.2.1 - w.2.2 + C))
      (univ ×ˢ {z : ℝ × ℝ | -C < z.1}) :=
    (hnum.div hden fun w hw ↦ by
      have hlt : -C < w.2.1 := hw.2
      linarith).mul hfac
  exact h1.prodMk h2

/-- **Planar Poincaré–Andronov–Hopf bifurcation at `P₂` (`S = S₁`)**: whenever `Δ > 0`, `u₂ > 0`,
and `S₁ = hopfThresholdTwo p > 0`, varying the predator growth parameter `s` across `S₁` yields a
genuine family of nonconstant periodic orbits bifurcating from `P₂` in `validHalfPlane p`. -/
theorem eqTwo_planarHopf_bifurcation {p : Params}
    (hΔ : 0 < discriminant p) (hu₂ : 0 < rootTwo p) (hS1 : 0 < hopfThresholdTwo p) :
    Bifurcation.HasPlanarHopfBifurcationAt
      (fun s z ↦ mhtFieldParamQS p.M p.C p.Q s z)
      (validHalfPlane p) (fun _ ↦ eqTwo p) (hopfThresholdTwo p) := by
  have hu₂C : rootTwo p + p.C ≠ 0 := (add_pos hu₂ p.C_pos).ne'
  have hmemV : eqTwo p ∈ validHalfPlane p := by
    simp only [validHalfPlane_def, eqTwo_def, Set.mem_ofPred_eq]; linarith [hu₂, p.C_pos]
  have hpoly : nullclinePoly p (rootTwo p) = 0 := by
    rw [nullclinePoly_eq_factored hΔ.le]; simp
  let p1 : Params :=
    ⟨p.M, hopfThresholdTwo p, p.Q, p.C, p.neg_one_lt_M, p.M_lt_one, hS1, p.Q_pos, p.C_pos⟩
  have hdet_tr : 0 < (mhtJacobianParamQS p.M p.C p.Q (hopfThresholdTwo p)
        (rootTwo p) (rootTwo p + p.C)).det ∧
      (mhtJacobianParamQS p.M p.C p.Q (hopfThresholdTwo p)
        (rootTwo p) (rootTwo p + p.C)).trace = 0 := by
    have hdt := det_and_trace_eqTwo (p := p1) hΔ hu₂
    refine ⟨hdt.1, ?_⟩
    change (mhtJacobian p1 (rootTwo p1) (rootTwo p1 + p1.C)).trace = 0
    have heqS : hopfThresholdTwo p1 = p1.S := rfl
    linarith [hdt.2]
  have htrace_fn : (fun s : ℝ ↦
      (Dynamics.planarDerivMatrix (mhtFieldParamQS p.M p.C p.Q s) (eqTwo p)).trace) =
      fun s : ℝ ↦ hopfThresholdTwo p - s := by
    ext s
    rw [eqTwo_def, planarDerivMatrix_mhtFieldParamQS p.M p.C p.Q s hu₂C, Matrix.trace_fin_two]
    simp only [mhtJacobianParamQS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : (1 - rootTwo p) * (rootTwo p - p.M) - p.Q * (rootTwo p + p.C) = 0 := by
      simp only [nullclinePoly_def] at hpoly; linarith
    have htr0 : rootTwo p * (1 + p.M - 2 * rootTwo p) = hopfThresholdTwo p := by
      rw [rootTwo_def, hopfThresholdTwo_def]; ring
    have h2 : s * (rootTwo p + p.C - 2 * (rootTwo p + p.C)) / (rootTwo p + p.C) = -s := by
      field_simp [hu₂C]; ring
    rw [h2]; linear_combination h0 + htr0
  refine Bifurcation.exists_planarHopf_branch (k := (1 : ℕ∞)) le_rfl isOpen_univ (mem_univ _)
    (isOpen_validHalfPlane p) hmemV
    ((contDiffOn_mhtFieldParamQS p.M p.C p.Q).of_le (by simp))
    continuousAt_const ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    refine Prod.ext ?_ ?_
    · simp only [mhtFieldParamQS, eqTwo_def, Prod.fst_zero]
      simp only [nullclinePoly_def] at hpoly
      linear_combination -rootTwo p * hpoly
    · simp only [mhtFieldParamQS, eqTwo_def, Prod.snd_zero]; ring
  · rw [eqTwo_def, planarDerivMatrix_mhtFieldParamQS p.M p.C p.Q (hopfThresholdTwo p) hu₂C]
    exact hdet_tr.1
  · rw [eqTwo_def, planarDerivMatrix_mhtFieldParamQS p.M p.C p.Q (hopfThresholdTwo p) hu₂C]
    exact hdet_tr.2
  · rw [htrace_fn]
    have hd : HasDerivAt (fun s : ℝ ↦ hopfThresholdTwo p - s) (-1) (hopfThresholdTwo p) := by
      simpa using (hasDerivAt_id' (hopfThresholdTwo p)).const_sub (hopfThresholdTwo p)
    rw [hd.deriv]
    norm_num

/-! ### 3. Bogdanov–Takens Bifurcation at `(E, E + C)` (Theorem 3.3) -/

/-- Jordan basis matrix `Υ = !![1, 1; 1, 0]` (`ψ¹ = (1, 1)^T`, `ψ² = (1, 0)^T`) from the proof of
Theorem 3.3. -/
def btJordanMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1;
     1, 0]

/-- Explicit inverse `Υ⁻¹ = !![0, 1; 1, -1]` of `btJordanMatrix`. -/
def btJordanMatrixInv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1;
     1, -1]

theorem det_btJordanMatrix : btJordanMatrix.det = -1 := by
  rw [btJordanMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem btJordanMatrixInv_mul_self : btJordanMatrixInv * btJordanMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [btJordanMatrixInv, btJordanMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem btJordanMatrix_mul_inv : btJordanMatrix * btJordanMatrixInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [btJordanMatrixInv, btJordanMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Theorem 3.3 (nilpotent Jordan block)**: when `Δ = 0`, `1 + M - Q > 0`, and
`S = S₂ = Q(1 + M - Q)/2`, the Jacobian at `(E, E + C)` is nilpotent of index `2` with
`J(E, E + C) = S₂ * !![1, -1; 1, -1]` and `Υ⁻¹ * J(E, E + C) * Υ = S₂ * !![0, 1; 0, 0]`.
(Generic codimension-2 Bogdanov–Takens nondegeneracy additionally requires `2Q - 1 - M ≠ 0`; see
`bogdanovTakens_quadratic_coeffs` and `bogdanovTakens_bifurcation_curves`.) -/
theorem bogdanovTakens_jordanForm {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0)
    (hS : p.S = hopfThresholdDouble p) :
    mhtJacobian p (midRoot p) (midRoot p + p.C) =
        hopfThresholdDouble p • !![(1 : ℝ), -1; 1, -1] ∧
      mhtJacobian p (midRoot p) (midRoot p + p.C) ≠ 0 ∧
      btJordanMatrixInv * mhtJacobian p (midRoot p) (midRoot p + p.C) * btJordanMatrix =
        hopfThresholdDouble p • !![(0 : ℝ), 1; 0, 0] := by
  have hS2_pos : 0 < hopfThresholdDouble p :=
    div_pos (mul_pos p.Q_pos hsum) two_pos
  have hJ : mhtJacobian p (midRoot p) (midRoot p + p.C) =
      hopfThresholdDouble p • !![(1 : ℝ), -1; 1, -1] := by
    rw [mhtJacobian_eqDouble hsum hΔ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [midRoot_def, hopfThresholdDouble_def, hS] <;> ring
  refine ⟨hJ, ?_, ?_⟩
  · intro hzero
    have h00 := congr_fun (congr_fun hzero 0) 0
    rw [hJ] at h00
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, smul_eq_mul, mul_one, Matrix.zero_apply] at h00
    linarith
  · rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [btJordanMatrixInv, btJordanMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Theorem 3.3 (full 2-jet and codimension-2 Bogdanov–Takens quadratic normal-form
coefficients)**: in Jordan coordinates `(u, v) = (E + y₁ + y₂, E + C + y₁)` at `Δ = 0`,
`1 + M - Q > 0`, `S = S₂ = Q E`, and codimension-2 nondegeneracy `2Q - 1 - M ≠ 0`, the transformed
vector field `Y = (Y₁, Y₂) = Υ⁻¹ F(E + y₁ + y₂, E + C + y₁)` satisfies:
- `Y₁(0, 0) = 0`, `∂_{y₁} Y₁(0, 0) = 0`, `∂_{y₂} Y₁(0, 0) = S₂`, `∂²_{y₁} Y₁(0, 0) = 0`,
  and `∂_{y₁} ∂_{y₂} Y₁(0, 0) = 0`;
- `Y₂(0, 0) = 0`, `∂_{y₁} Y₂(0, 0) = 0`, `∂_{y₂} Y₂(0, 0) = 0`,
  `∂²_{y₁} Y₂(0, 0) = -2E < 0`, and `∂_{y₁} ∂_{y₂} Y₂(0, 0) = 2Q - 1 - M`;
- in canonical unit-nilpotent coordinates `(x₁, x₂) = (y₁, S₂ y₂)`, the Bogdanov–Takens normal-form
  quadratic coefficients are `a = b₂₀ = -S₂ E < 0` and
  `b = b₁₁ + 2 a₂₀ = 2Q - 1 - M ≠ 0`. -/
theorem bogdanovTakens_quadratic_coeffs {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0)
    (hS : p.S = hopfThresholdDouble p) (hbt : 2 * p.Q - 1 - p.M ≠ 0) :
    let E := midRoot p
    let S₂ := hopfThresholdDouble p
    let Y₁ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦
      (mhtField p (E + y₁ + y₂, E + p.C + y₁)).2
    let Y₂ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦
      (mhtField p (E + y₁ + y₂, E + p.C + y₁)).1 -
        (mhtField p (E + y₁ + y₂, E + p.C + y₁)).2
    (Y₁ 0 0 = 0 ∧
      deriv (fun y₁ : ℝ ↦ Y₁ y₁ 0) 0 = 0 ∧
      deriv (fun y₂ : ℝ ↦ Y₁ 0 y₂) 0 = S₂ ∧
      iteratedDeriv 2 (fun y₁ : ℝ ↦ Y₁ y₁ 0) 0 = 0 ∧
      deriv (fun y₁ : ℝ ↦ deriv (fun y₂ : ℝ ↦ Y₁ y₁ y₂) 0) 0 = 0) ∧
    (Y₂ 0 0 = 0 ∧
      deriv (fun y₁ : ℝ ↦ Y₂ y₁ 0) 0 = 0 ∧
      deriv (fun y₂ : ℝ ↦ Y₂ 0 y₂) 0 = 0 ∧
      iteratedDeriv 2 (fun y₁ : ℝ ↦ Y₂ y₁ 0) 0 = -2 * E ∧
      iteratedDeriv 2 (fun y₁ : ℝ ↦ Y₂ y₁ 0) 0 < 0 ∧
      deriv (fun y₁ : ℝ ↦ deriv (fun y₂ : ℝ ↦ Y₂ y₁ y₂) 0) 0 = 2 * p.Q - 1 - p.M) ∧
    (iteratedDeriv 2 (fun x₁ : ℝ ↦ S₂ * Y₂ x₁ 0) 0 / 2 = -S₂ * E ∧
      iteratedDeriv 2 (fun x₁ : ℝ ↦ S₂ * Y₂ x₁ 0) 0 / 2 < 0 ∧
      deriv (fun x₁ : ℝ ↦ deriv (fun x₂ : ℝ ↦ S₂ * Y₂ x₁ (x₂ / S₂)) 0) 0 +
        iteratedDeriv 2 (fun x₁ : ℝ ↦ Y₁ x₁ 0) 0 = 2 * p.Q - 1 - p.M ∧
      deriv (fun x₁ : ℝ ↦ deriv (fun x₂ : ℝ ↦ S₂ * Y₂ x₁ (x₂ / S₂)) 0) 0 +
        iteratedDeriv 2 (fun x₁ : ℝ ↦ Y₁ x₁ 0) 0 ≠ 0) := by
  intro E S₂ Y₁ Y₂
  have hE : 0 < E := by simp only [E, midRoot_def]; linarith
  have hS2_pos : 0 < S₂ := div_pos (mul_pos p.Q_pos hsum) two_pos
  have hEC : E + p.C ≠ 0 := (add_pos hE p.C_pos).ne'
  have hpoly : nullclinePoly p E = 0 := by
    rw [show E = midRoot p from rfl, nullclinePoly_midRoot, hΔ]; ring
  have hY₁_zero : (fun y₁ : ℝ ↦ Y₁ y₁ 0) = fun _ : ℝ ↦ 0 := by
    ext y₁; dsimp [Y₁]; ring
  have hY₁_hasDeriv_y₂ : ∀ y₁ : ℝ, E + p.C + y₁ ≠ 0 →
      HasDerivAt (fun y₂ : ℝ ↦ Y₁ y₁ y₂) S₂ 0 := by
    intro y₁ hy₁C
    have hfn : (fun y₂ : ℝ ↦ Y₁ y₁ y₂) =
        fun y₂ : ℝ ↦ p.S * (E + p.C + y₁) * y₂ / (E + p.C + y₁ + y₂) := by
      ext y₂; dsimp [Y₁]; ring
    rw [hfn]
    have hn : HasDerivAt (fun y₂ : ℝ ↦ p.S * (E + p.C + y₁) * y₂)
        (p.S * (E + p.C + y₁) * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_mul (p.S * (E + p.C + y₁))
    have hd : HasDerivAt (fun y₂ : ℝ ↦ E + p.C + y₁ + y₂) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (E + p.C + y₁)
    refine (hn.div hd (by simpa using hy₁C)).congr_deriv ?_
    rw [hS]
    field_simp [hy₁C]; ring
  have hY₂_zero : (fun y₁ : ℝ ↦ Y₂ y₁ 0) = fun y₁ : ℝ ↦ -E * y₁ ^ 2 - y₁ ^ 3 := by
    ext y₁
    dsimp [Y₂]
    have h0 : (1 - E) * (E - p.M) - p.Q * (E + p.C) = 0 := by
      simp only [nullclinePoly_def] at hpoly; linarith
    have hlin : 1 + p.M - 2 * E - p.Q = 0 := by
      simp only [E, midRoot_def]; ring
    have hu_part : (E + y₁ + 0) * ((1 - (E + y₁ + 0)) * ((E + y₁ + 0) - p.M) -
        p.Q * (E + p.C + y₁)) = -E * y₁ ^ 2 - y₁ ^ 3 := by
      linear_combination (E + y₁) * h0 + (E + y₁) * y₁ * hlin
    have hv_part : p.S * (E + p.C + y₁) / (E + y₁ + 0 + p.C) *
        (E + y₁ + 0 - (E + p.C + y₁) + p.C) = 0 := by ring
    linarith
  have hY₂_hasDeriv_y₂ : ∀ y₁ : ℝ, E + p.C + y₁ ≠ 0 →
      HasDerivAt (fun y₂ : ℝ ↦ Y₂ y₁ y₂)
        ((E + y₁) * p.Q - 2 * E * y₁ - 3 * y₁ ^ 2 - p.S) 0 := by
    intro y₁ hy₁C
    have h0 : (1 - E) * (E - p.M) - p.Q * (E + p.C) = 0 := by
      simp only [nullclinePoly_def] at hpoly; linarith
    have hlin : 1 + p.M - 2 * E - p.Q = 0 := by
      simp only [E, midRoot_def]; ring
    have hpoly_pt : ∀ y₂ : ℝ,
        (E + y₁ + y₂) * ((1 - (E + y₁ + y₂)) * ((E + y₁ + y₂) - p.M) - p.Q * (E + p.C + y₁)) =
          (E + y₁ + y₂) * (p.Q * y₂ - (y₁ + y₂) ^ 2) := fun y₂ ↦ by
      linear_combination (E + y₁ + y₂) * h0 + (E + y₁ + y₂) * (y₁ + y₂) * hlin
    have hfn : (fun y₂ : ℝ ↦ Y₂ y₁ y₂) = fun y₂ : ℝ ↦
        (E + y₁ + y₂) * (p.Q * y₂ - (y₁ + y₂) ^ 2) - Y₁ y₁ y₂ := by
      ext y₂; dsimp [Y₁, Y₂]; rw [← hpoly_pt y₂]
    rw [hfn]
    have hd1 : HasDerivAt (fun y₂ : ℝ ↦ (E + y₁ + y₂) * (p.Q * y₂ - (y₁ + y₂) ^ 2))
        (1 * (p.Q * 0 - (y₁ + 0) ^ 2) + (E + y₁ + 0) * (p.Q * 1 - 2 * (y₁ + 0) ^ 1 * 1)) 0 := by
      have ha : HasDerivAt (fun y₂ : ℝ ↦ E + y₁ + y₂) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (E + y₁)
      have hb : HasDerivAt (fun y₂ : ℝ ↦ p.Q * y₂ - (y₁ + y₂) ^ 2)
          (p.Q * 1 - 2 * (y₁ + 0) ^ 1 * 1) 0 := by
        have hb1 : HasDerivAt (fun y₂ : ℝ ↦ p.Q * y₂) (p.Q * 1) 0 :=
          (hasDerivAt_id' (0 : ℝ)).const_mul p.Q
        have hb2 : HasDerivAt (fun y₂ : ℝ ↦ (y₁ + y₂) ^ 2) (2 * (y₁ + 0) ^ 1 * 1) 0 := by
          simpa [Function.comp_def] using (hasDerivAt_pow 2 (y₁ + (0 : ℝ))).comp (0 : ℝ)
            ((hasDerivAt_id' (0 : ℝ)).const_add y₁)
        exact hb1.sub hb2
      exact ha.mul hb
    refine (hd1.sub (hY₁_hasDeriv_y₂ y₁ hy₁C)).congr_deriv ?_
    rw [hS]; ring
  have hY₂_d1 : deriv (fun y₁ : ℝ ↦ Y₂ y₁ 0) = fun y₁ : ℝ ↦ -2 * E * y₁ - 3 * y₁ ^ 2 := by
    rw [hY₂_zero]
    ext y₁
    have h1 : HasDerivAt (fun x : ℝ ↦ -E * x ^ 2) (-E * (2 * y₁ ^ 1)) y₁ :=
      (hasDerivAt_pow 2 y₁).const_mul (-E)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * y₁ ^ 2) y₁ := hasDerivAt_pow 3 y₁
    refine (h1.sub h2).deriv.trans ?_; ring
  have hY₂_d2 : iteratedDeriv 2 (fun y₁ : ℝ ↦ Y₂ y₁ 0) 0 = -2 * E := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hY₂_d1]
    have hd2 : HasDerivAt (fun y₁ : ℝ ↦ -2 * E * y₁ - 3 * y₁ ^ 2) (-2 * E) 0 := by
      have h1 : HasDerivAt (fun y₁ : ℝ ↦ -2 * E * y₁) (-2 * E * 1) 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * E)
      have h2 : HasDerivAt (fun y₁ : ℝ ↦ 3 * y₁ ^ 2) (3 * (2 * (0 : ℝ) ^ 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul 3
      refine (h1.sub h2).congr_deriv ?_; ring
    exact hd2.deriv
  have hY₂_mixed : deriv (fun y₁ : ℝ ↦ deriv (fun y₂ : ℝ ↦ Y₂ y₁ y₂) 0) 0 = 2 * p.Q - 1 - p.M := by
    have hev : (fun y₁ : ℝ ↦ deriv (fun y₂ : ℝ ↦ Y₂ y₁ y₂) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun y₁ : ℝ ↦ (E + y₁) * p.Q - 2 * E * y₁ - 3 * y₁ ^ 2 - p.S := by
      filter_upwards [IsOpen.mem_nhds (isOpen_ne (x := -(E + p.C)))
        (by intro h; apply hEC; linarith)] with y₁ hy₁
      exact (hY₂_hasDeriv_y₂ y₁ (by intro h0; apply hy₁; linarith)).deriv
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun y₁ : ℝ ↦ (E + y₁) * p.Q - 2 * E * y₁ - 3 * y₁ ^ 2 - p.S)
        (1 * p.Q - 2 * E * 1 - 3 * (2 * (0 : ℝ) ^ 1)) 0 := by
      have h1 : HasDerivAt (fun y₁ : ℝ ↦ (E + y₁) * p.Q) (1 * p.Q) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add E).mul_const p.Q
      have h2 : HasDerivAt (fun y₁ : ℝ ↦ 2 * E * y₁) (2 * E * 1) 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_mul (2 * E)
      have h3 : HasDerivAt (fun y₁ : ℝ ↦ 3 * y₁ ^ 2) (3 * (2 * (0 : ℝ) ^ 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul 3
      exact (((h1.sub h2).sub h3).sub_const p.S)
    refine hd.deriv.trans ?_
    simp only [E, midRoot_def]; ring
  have hY₁_d2 : iteratedDeriv 2 (fun y₁ : ℝ ↦ Y₁ y₁ 0) 0 = 0 := by
    rw [hY₁_zero, iteratedDeriv_succ, iteratedDeriv_one]; simp
  have hX₂_a : iteratedDeriv 2 (fun x₁ : ℝ ↦ S₂ * Y₂ x₁ 0) 0 / 2 = -S₂ * E := by
    have hfn : (fun x₁ : ℝ ↦ S₂ * Y₂ x₁ 0) = fun x₁ : ℝ ↦ -(S₂ * E) * x₁ ^ 2 - S₂ * x₁ ^ 3 := by
      ext x₁; rw [congr_fun hY₂_zero x₁]; ring
    rw [hfn, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun x₁ : ℝ ↦ -(S₂ * E) * x₁ ^ 2 - S₂ * x₁ ^ 3) =
        fun x₁ : ℝ ↦ -2 * S₂ * E * x₁ - 3 * S₂ * x₁ ^ 2 := by
      ext x₁
      have h1 : HasDerivAt (fun x : ℝ ↦ -(S₂ * E) * x ^ 2) (-(S₂ * E) * (2 * x₁ ^ 1)) x₁ :=
        (hasDerivAt_pow 2 x₁).const_mul (-(S₂ * E))
      have h2 : HasDerivAt (fun x : ℝ ↦ S₂ * x ^ 3) (S₂ * (3 * x₁ ^ 2)) x₁ :=
        (hasDerivAt_pow 3 x₁).const_mul S₂
      refine (h1.sub h2).deriv.trans ?_; ring
    rw [hd1]
    have hd2 : HasDerivAt (fun x₁ : ℝ ↦ -2 * S₂ * E * x₁ - 3 * S₂ * x₁ ^ 2) (-2 * S₂ * E) 0 := by
      have h1 : HasDerivAt (fun x₁ : ℝ ↦ -2 * S₂ * E * x₁) (-2 * S₂ * E * 1) 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * S₂ * E)
      have h2 : HasDerivAt (fun x₁ : ℝ ↦ 3 * S₂ * x₁ ^ 2) (3 * S₂ * (2 * (0 : ℝ) ^ 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * S₂)
      refine (h1.sub h2).congr_deriv ?_; ring
    rw [hd2.deriv]; ring
  have hX₂_mixed :
      deriv (fun x₁ : ℝ ↦ deriv (fun x₂ : ℝ ↦ S₂ * Y₂ x₁ (x₂ / S₂)) 0) 0 = 2 * p.Q - 1 - p.M := by
    have hev : (fun x₁ : ℝ ↦ deriv (fun x₂ : ℝ ↦ S₂ * Y₂ x₁ (x₂ / S₂)) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun y₁ : ℝ ↦ deriv (fun y₂ : ℝ ↦ Y₂ y₁ y₂) 0 := by
      filter_upwards [IsOpen.mem_nhds (isOpen_ne (x := -(E + p.C)))
        (by intro h; apply hEC; linarith)] with x₁ hx₁
      have hx₁C : E + p.C + x₁ ≠ 0 := by intro h0; apply hx₁; linarith
      have hd := hY₂_hasDeriv_y₂ x₁ hx₁C
      have hdiv : HasDerivAt (fun x₂ : ℝ ↦ x₂ / S₂) (1 / S₂) 0 :=
        (hasDerivAt_id' (0 : ℝ)).div_const S₂
      have hd0 : HasDerivAt (fun y₂ : ℝ ↦ Y₂ x₁ y₂)
          ((E + x₁) * p.Q - 2 * E * x₁ - 3 * x₁ ^ 2 - p.S) ((0 : ℝ) / S₂) := by
        simpa [zero_div] using hd
      have hcomp : HasDerivAt (fun x₂ : ℝ ↦ Y₂ x₁ (x₂ / S₂))
          (((E + x₁) * p.Q - 2 * E * x₁ - 3 * x₁ ^ 2 - p.S) * (1 / S₂)) 0 := by
        simpa [Function.comp_def] using hd0.comp (0 : ℝ) hdiv
      have hmul := (hcomp.const_mul S₂).deriv
      rw [hd.deriv, hmul]
      field_simp [hS2_pos.ne']
    rw [hev.deriv_eq, hY₂_mixed]
  refine ⟨⟨?_, ?_, ?_, hY₁_d2, ?_⟩, ⟨?_, ?_, ?_, hY₂_d2, by linarith, hY₂_mixed⟩,
    ⟨hX₂_a, by rw [hX₂_a]; nlinarith, by rw [hX₂_mixed, hY₁_d2, add_zero],
      by rw [hX₂_mixed, hY₁_d2, add_zero]; exact hbt⟩⟩
  · exact congr_fun hY₁_zero 0
  · rw [hY₁_zero, deriv_const']
  · exact (hY₁_hasDeriv_y₂ 0 (by simpa using hEC)).deriv
  · have hev : (fun y₁ : ℝ ↦ deriv (fun y₂ : ℝ ↦ Y₁ y₁ y₂) 0) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ S₂ := by
      filter_upwards [IsOpen.mem_nhds (isOpen_ne (x := -(E + p.C)))
        (by intro h; apply hEC; linarith)] with y₁ hy₁
      exact (hY₁_hasDeriv_y₂ y₁ (by intro h0; apply hy₁; linarith)).deriv
    rw [hev.deriv_eq, deriv_const']
  · rw [congr_fun hY₂_zero 0]; ring
  · rw [congr_fun hY₂_d1 0]; ring
  · rw [(hY₂_hasDeriv_y₂ 0 (by simpa using hEC)).deriv]
    simp only [E, midRoot_def, hopfThresholdDouble_def, hS]; ring

/-- Four-dimensional Bogdanov–Takens regularity map `(u, v, q, s) ↦ (F₁, F₂, tr J, det J)` for
fixed `(M, C)`. -/
noncomputable def btRegularityMap (M C : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let f := mhtFieldParamQS M C (w 2) (w 3) (w 0, w 1)
  let J := mhtJacobianParamQS M C (w 2) (w 3) (w 0) (w 1)
  ![f.1, f.2, J.trace, J.det]

/-- Exact `4 × 4` Jacobian matrix of `btRegularityMap p.M p.C` at `![E, E + C, Q, S₂]`. -/
noncomputable def btRegularityJacobian (p : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  let E := midRoot p
  let S₂ := hopfThresholdDouble p
  Matrix.of ![
    ![S₂, -S₂, -E * (E + p.C), 0],
    ![S₂, -S₂, 0, 0],
    ![2 * p.Q - 2 * E + 2 * S₂ / (E + p.C), -p.Q - 2 * S₂ / (E + p.C), -(E + p.C), -1],
    ![S₂ * (2 * E - p.Q), S₂ * p.Q, S₂ * (2 * E + p.C), 0]
  ]

/-- Continuous linear map on `Fin 4 → ℝ` represented by a `4 × 4` matrix. -/
def finFourMatrixCLM (A : Matrix (Fin 4) (Fin 4) ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 4, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j

/-- **Theorem 3.3 (`(Q, S)`-parameter transversality)**: at `Δ = 0`, `1 + M - Q > 0`, and
`S = S₂`, the four-dimensional Bogdanov–Takens regularity map
`(u, v, q, s) ↦ (F₁, F₂, tr J, det J)` has Fréchet derivative `btRegularityJacobian p` at
`![E, E + C, Q, S₂]` with nonzero determinant `-2 S₂² E² (E + C) < 0`; moreover, the `(q, s)`
unfolding map `(q, s) ↦ (F₁(E, E + C; q, s), tr J(E, E + C; q, s))` has invertible `2 × 2`
Jacobian `!![-E(E + C), 0; -(E + C), -1]` with determinant `E(E + C) > 0`. -/
theorem bogdanovTakens_param_transversality {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0)
    (hS : p.S = hopfThresholdDouble p) :
    let E := midRoot p
    let S₂ := hopfThresholdDouble p
    HasFDerivAt (btRegularityMap p.M p.C) (finFourMatrixCLM (btRegularityJacobian p))
        ![E, E + p.C, p.Q, p.S] ∧
      (btRegularityJacobian p).det = -2 * S₂ ^ 2 * E ^ 2 * (E + p.C) ∧
      (btRegularityJacobian p).det ≠ 0 ∧
      HasFDerivAt
        (fun qs : ℝ × ℝ ↦
          ((mhtFieldParamQS p.M p.C qs.1 qs.2 (E, E + p.C)).1,
           (mhtJacobianParamQS p.M p.C qs.1 qs.2 E (E + p.C)).trace))
        (ODE.prodMatrixCLM !![-E * (E + p.C), 0; -(E + p.C), -1]) (p.Q, p.S) ∧
      (!![-E * (E + p.C), (0 : ℝ); -(E + p.C), -1]).det = E * (E + p.C) ∧
      0 < (!![-E * (E + p.C), (0 : ℝ); -(E + p.C), -1]).det := by
  intro E S₂
  have hE : 0 < E := by simp only [E, midRoot_def]; linarith
  have hS2_pos : 0 < S₂ := div_pos (mul_pos p.Q_pos hsum) two_pos
  have hEC_pos : 0 < E + p.C := add_pos hE p.C_pos
  have hEC : E + p.C ≠ 0 := hEC_pos.ne'
  have hpoly : nullclinePoly p E = 0 := by
    rw [show E = midRoot p from rfl, nullclinePoly_midRoot, hΔ]; ring
  have h0 : (1 - E) * (E - p.M) - p.Q * (E + p.C) = 0 := by
    simp only [nullclinePoly_def] at hpoly; linarith
  have hQE : p.Q * E = S₂ := by simp only [E, S₂, midRoot_def, hopfThresholdDouble_def]; ring
  have h2E : 1 + p.M - 2 * E = p.Q := by simp only [E, midRoot_def]; ring
  let w₀ : Fin 4 → ℝ := ![E, E + p.C, p.Q, p.S]
  let e : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j
  have he : ∀ j : Fin 4, HasFDerivAt (fun w : Fin 4 → ℝ ↦ w j) (e j) w₀ :=
    fun j ↦ (e j).hasFDerivAt
  have hrow_eq : ∀ (r : Fin 4 → ℝ),
      (∑ j : Fin 4, r j • e j) =
        r 0 • e 0 + r 1 • e 1 + r 2 • e 2 + r 3 • e 3 := fun r ↦ by
    rw [Fin.sum_univ_four]
  have hw0 : w₀ 0 = E := rfl
  have hw1 : w₀ 1 = E + p.C := rfl
  have hw2 : w₀ 2 = p.Q := rfl
  have hw3 : w₀ 3 = p.S := rfl
  have hden0 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 0 + p.C) (e 0) w₀ := (he 0).add_const p.C
  have hinv0 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ (w 0 + p.C)⁻¹)
      ((-((E + p.C) ^ 2)⁻¹) • e 0) w₀ := by
    have := (hasDerivAt_inv hEC).comp_hasFDerivAt w₀ hden0
    refine this.congr_fderiv ?_; ext v; simp [e]
  have hf1 : HasFDerivAt
      (fun w : Fin 4 → ℝ ↦ (mhtFieldParamQS p.M p.C (w 2) (w 3) (w 0, w 1)).1)
      (S₂ • e 0 + (-S₂) • e 1 + (-E * (E + p.C)) • e 2 + (0 : ℝ) • e 3) w₀ := by
    have h1a : HasFDerivAt (fun w : Fin 4 → ℝ ↦ 1 - w 0) ((-1 : ℝ) • e 0) w₀ := by
      refine ((he 0).const_sub (1 : ℝ)).congr_fderiv ?_; ext v; simp [e]
    have h1c : HasFDerivAt (fun w : Fin 4 → ℝ ↦ (1 - w 0) * (w 0 - p.M) - w 2 * w 1)
        ((1 - E) • e 0 + (E - p.M) • ((-1 : ℝ) • e 0) - (p.Q • e 1 + (E + p.C) • e 2)) w₀ := by
      refine ((h1a.mul ((he 0).sub_const p.M)).sub ((he 2).mul (he 1))).congr_fderiv ?_
      ext v; simp [e, hw0, hw1, hw2]
    refine ((he 0).mul h1c).congr_fderiv ?_
    ext v; simp [e, hw0, hw1, hw2]
    linear_combination v 0 * h0 + v 0 * E * h2E + (v 0 - v 1) * hQE
  have hf2 : HasFDerivAt
      (fun w : Fin 4 → ℝ ↦ (mhtFieldParamQS p.M p.C (w 2) (w 3) (w 0, w 1)).2)
      (S₂ • e 0 + (-S₂) • e 1 + (0 : ℝ) • e 2 + (0 : ℝ) • e 3) w₀ := by
    have hnum : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 3 * w 1)
        (p.S • e 1 + (E + p.C) • e 3) w₀ := by
      refine ((he 3).mul (he 1)).congr_fderiv ?_; ext v; simp [e, hw1, hw3]
    have hq : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 3 * w 1 / (w 0 + p.C))
        ((p.S * (E + p.C)) • ((-((E + p.C) ^ 2)⁻¹) • e 0) +
          (E + p.C)⁻¹ • (p.S • e 1 + (E + p.C) • e 3)) w₀ := by
      refine (hnum.mul hinv0).congr_fderiv ?_; ext v; simp [e, hw0, hw1, hw3]
    have hfac : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 0 - w 1 + p.C) (e 0 - e 1) w₀ :=
      ((he 0).sub (he 1)).add_const p.C
    refine (hq.mul hfac).congr_fderiv ?_
    ext v; simp [e, hw0, hw1, hw3, hS]; field_simp [hEC]; ring
  have hJ11 : HasFDerivAt
      (fun w : Fin 4 → ℝ ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 0 0)
      ((2 * p.Q - 2 * E) • e 0 + (-p.Q) • e 1 + (-(E + p.C)) • e 2) w₀ := by
    have hfn : (fun w : Fin 4 → ℝ ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 0 0) =
        fun w ↦ -3 * (w 0 * w 0) + 2 * (1 + p.M) * w 0 - p.M - w 2 * w 1 := by
      ext w; simp only [mhtJacobianParamQS, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one]; ring
    rw [hfn]
    have hsq : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 0 * w 0) ((2 * E) • e 0) w₀ := by
      refine ((he 0).mul (he 0)).congr_fderiv ?_; ext v; simp [e, hw0]; ring
    have h1 := ((hsq.const_mul (-3)).add ((he 0).const_mul (2 * (1 + p.M)))).sub_const p.M
    refine (h1.sub ((he 2).mul (he 1))).congr_fderiv ?_
    ext v; simp [e, hw1, hw2]; linear_combination 2 * v 0 * h2E
  have hJ12 : HasFDerivAt
      (fun w : Fin 4 → ℝ ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 0 1)
      ((-p.Q) • e 0 + (-E) • e 2) w₀ := by
    have hfn : (fun w : Fin 4 → ℝ ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 0 1) =
        fun w ↦ -(w 2 * w 0) := by ext w; simp [mhtJacobianParamQS]
    rw [hfn]
    refine (((he 2).mul (he 0)).neg).congr_fderiv ?_; ext v; simp [e, hw0, hw2]; ring
  have hJ21 : HasFDerivAt
      (fun w : Fin 4 → ℝ ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 1 0)
      ((-2 * S₂ / (E + p.C)) • e 0 + (2 * S₂ / (E + p.C)) • e 1 + e 3) w₀ := by
    have hfn : (fun w : Fin 4 → ℝ ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 1 0) =
        fun w ↦ w 3 * (w 1 * w 1) * ((w 0 + p.C)⁻¹ * (w 0 + p.C)⁻¹) := by
      ext w; simp [mhtJacobianParamQS, div_eq_mul_inv, sq]
    rw [hfn]
    have hvsq : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 1 * w 1) ((2 * (E + p.C)) • e 1) w₀ := by
      refine ((he 1).mul (he 1)).congr_fderiv ?_; ext v; simp [e, hw1]; ring
    have hnum := (he 3).mul hvsq
    have hdeninv := hinv0.mul hinv0
    refine (hnum.mul hdeninv).congr_fderiv ?_
    ext v; simp [e, hw0, hw1, hw3, hS]; field_simp [hEC]; ring
  have hJ22 : HasFDerivAt
      (fun w : Fin 4 → ℝ ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 1 1)
      ((2 * S₂ / (E + p.C)) • e 0 + (-2 * S₂ / (E + p.C)) • e 1 + (-1 : ℝ) • e 3) w₀ := by
    have hfn : (fun w : Fin 4 → ℝ ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 1 1) =
        fun w ↦ w 3 * (w 0 + p.C - 2 * w 1) * (w 0 + p.C)⁻¹ := by
      ext w; simp [mhtJacobianParamQS, div_eq_mul_inv]
    rw [hfn]
    have hfac := ((he 0).add_const p.C).sub ((he 1).const_mul 2)
    refine (((he 3).mul hfac).mul hinv0).congr_fderiv ?_
    ext v; simp [e, hw0, hw1, hw3, hS]; field_simp [hEC]; ring
  have htr_fd : HasFDerivAt
      (fun w : Fin 4 → ℝ ↦ (mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1)).trace)
      ((2 * p.Q - 2 * E + 2 * S₂ / (E + p.C)) • e 0 + (-p.Q - 2 * S₂ / (E + p.C)) • e 1 +
        (-(E + p.C)) • e 2 + (-1 : ℝ) • e 3) w₀ := by
    have hfn : (fun w : Fin 4 → ℝ ↦ (mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1)).trace) =
        fun w ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 0 0 +
          mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 1 1 := funext fun w ↦
      Matrix.trace_fin_two _
    rw [hfn]
    refine (hJ11.add hJ22).congr_fderiv ?_; ext v; simp [e]; ring
  have hdet_fd : HasFDerivAt
      (fun w : Fin 4 → ℝ ↦ (mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1)).det)
      ((S₂ * (2 * E - p.Q)) • e 0 + (S₂ * p.Q) • e 1 + (S₂ * (2 * E + p.C)) • e 2 +
        (0 : ℝ) • e 3) w₀ := by
    have hfn : (fun w : Fin 4 → ℝ ↦ (mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1)).det) =
        fun w ↦ mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 0 0 *
          mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 1 1 -
          mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 0 1 *
          mhtJacobianParamQS p.M p.C (w 2) (w 3) (w 0) (w 1) 1 0 := funext fun w ↦
      Matrix.det_fin_two _
    rw [hfn]
    have hJw₀ : mhtJacobianParamQS p.M p.C p.Q p.S E (E + p.C) = S₂ • !![(1 : ℝ), -1; 1, -1] := by
      rw [mhtJacobianParamQS_eq]; exact (bogdanovTakens_jordanForm hsum hΔ hS).1
    have hv00 : mhtJacobianParamQS p.M p.C (w₀ 2) (w₀ 3) (w₀ 0) (w₀ 1) 0 0 = S₂ := by
      rw [hw0, hw1, hw2, hw3, hJw₀]; simp
    have hv01 : mhtJacobianParamQS p.M p.C (w₀ 2) (w₀ 3) (w₀ 0) (w₀ 1) 0 1 = -S₂ := by
      rw [hw0, hw1, hw2, hw3, hJw₀]; simp
    have hv10 : mhtJacobianParamQS p.M p.C (w₀ 2) (w₀ 3) (w₀ 0) (w₀ 1) 1 0 = S₂ := by
      rw [hw0, hw1, hw2, hw3, hJw₀]; simp
    have hv11 : mhtJacobianParamQS p.M p.C (w₀ 2) (w₀ 3) (w₀ 0) (w₀ 1) 1 1 = -S₂ := by
      rw [hw0, hw1, hw2, hw3, hJw₀]; simp
    refine ((hJ11.mul hJ22).sub (hJ12.mul hJ21)).congr_fderiv ?_
    ext v; simp [hv00, hv01, hv10, hv11, e]; ring
  have hpi : HasFDerivAt (btRegularityMap p.M p.C)
      (finFourMatrixCLM (btRegularityJacobian p)) w₀ := by
    change HasFDerivAt (fun w i ↦ btRegularityMap p.M p.C w i)
      (ContinuousLinearMap.pi fun i ↦ ∑ j : Fin 4, btRegularityJacobian p i j • e j) w₀
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · refine hf1.congr_fderiv ?_; simp [btRegularityJacobian, hrow_eq, E, S₂, e]
    · refine hf2.congr_fderiv ?_; simp [btRegularityJacobian, hrow_eq, S₂, e]
    · refine htr_fd.congr_fderiv ?_; simp [btRegularityJacobian, hrow_eq, E, S₂, e]
    · refine hdet_fd.congr_fderiv ?_; simp [btRegularityJacobian, hrow_eq, E, S₂, e]
  have hdet4 : (btRegularityJacobian p).det = -2 * S₂ ^ 2 * E ^ 2 * (E + p.C) := by
    rw [Matrix.det_succ_column (btRegularityJacobian p) (3 : Fin 4), Fin.sum_univ_four]
    simp only [btRegularityJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    norm_num [E, S₂]
    ring
  have hdet4_ne : (btRegularityJacobian p).det ≠ 0 := by
    rw [hdet4]
    have hpos : 0 < 2 * S₂ ^ 2 * E ^ 2 * (E + p.C) := by positivity
    linarith
  have h2d : HasFDerivAt
      (fun qs : ℝ × ℝ ↦
        ((mhtFieldParamQS p.M p.C qs.1 qs.2 (E, E + p.C)).1,
         (mhtJacobianParamQS p.M p.C qs.1 qs.2 E (E + p.C)).trace))
      (ODE.prodMatrixCLM !![-E * (E + p.C), 0; -(E + p.C), -1]) (p.Q, p.S) := by
    have hfst_clm := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (p.Q, p.S))
    have hsnd_clm := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (p.Q, p.S))
    have ha : HasFDerivAt (fun qs : ℝ × ℝ ↦ (mhtFieldParamQS p.M p.C qs.1 qs.2 (E, E + p.C)).1)
        ((-E * (E + p.C)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p.Q, p.S) := by
      have hfn : (fun qs : ℝ × ℝ ↦ (mhtFieldParamQS p.M p.C qs.1 qs.2 (E, E + p.C)).1) =
          fun qs ↦ E * ((1 - E) * (E - p.M)) - (E * (E + p.C)) * qs.1 := by
        ext qs; simp only [mhtFieldParamQS]; ring
      rw [hfn]
      refine ((hfst_clm.const_mul (E * (E + p.C))).const_sub _).congr_fderiv ?_
      ext <;> simp
    have hb : HasFDerivAt
        (fun qs : ℝ × ℝ ↦ (mhtJacobianParamQS p.M p.C qs.1 qs.2 E (E + p.C)).trace)
        ((-(E + p.C)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p.Q, p.S) := by
      have hfn : (fun qs : ℝ × ℝ ↦ (mhtJacobianParamQS p.M p.C qs.1 qs.2 E (E + p.C)).trace) =
          fun qs ↦ (1 - E) * (E - p.M) + E * (1 + p.M - 2 * E) - (E + p.C) * qs.1 - qs.2 := by
        ext qs
        rw [Matrix.trace_fin_two]
        simp only [mhtJacobianParamQS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hEC]; ring
      rw [hfn]
      refine (((hfst_clm.const_mul (E + p.C)).const_sub _).sub hsnd_clm).congr_fderiv ?_
      ext <;> simp
    rw [ODE.prodMatrixCLM_def]
    simpa using ha.prodMk hb
  have hdet2 : (!![-E * (E + p.C), (0 : ℝ); -(E + p.C), -1]).det = E * (E + p.C) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  exact ⟨hpi, hdet4, hdet4_ne, h2d, hdet2, by rw [hdet2]; exact mul_pos hE hEC_pos⟩

/-- Explicit equilibrium-fold / Hopf curve `q(u) = (1 - u)(u - M) / (u + C)` in `Q`. -/
noncomputable def btQCurve (p : Params) (u : ℝ) : ℝ :=
  (1 - u) * (u - p.M) / (u + p.C)

/-- Explicit Hopf trace-zero curve `s(u) = u (1 + M - 2 u)` in `S`. -/
def btSCurve (p : Params) (u : ℝ) : ℝ :=
  u * (1 + p.M - 2 * u)

private theorem btQCurve_sub_Q {p : Params} (hΔ : discriminant p = 0) {u : ℝ}
    (huC : u + p.C ≠ 0) :
    btQCurve p u - p.Q = -((u - midRoot p) ^ 2 / (u + p.C)) := by
  have hpoly : nullclinePoly p u = (u - midRoot p) ^ 2 := by
    rw [nullclinePoly_eq_factored (by linarith)]
    simp only [rootOne_def, rootTwo_def, midRoot_def, hΔ, Real.sqrt_zero]; ring
  rw [btQCurve]
  have hd : (1 - u) * (u - p.M) - p.Q * (u + p.C) = -(u - midRoot p) ^ 2 := by
    rw [← hpoly, nullclinePoly_def]; ring
  field_simp [huC]
  linarith

private theorem btSCurve_sub_S {p : Params} (hS : p.S = hopfThresholdDouble p) (u : ℝ) :
    btSCurve p u - p.S =
      (2 * p.Q - 1 - p.M) * (u - midRoot p) - 2 * (u - midRoot p) ^ 2 := by
  simp only [btSCurve, hS, hopfThresholdDouble_def, midRoot_def]
  ring

private theorem btQCurve_hasDerivAt {p : Params} (hΔ : discriminant p = 0) {u : ℝ}
    (huC : u + p.C ≠ 0) :
    HasDerivAt (btQCurve p)
      (-((2 * (u - midRoot p) * (u + p.C) - (u - midRoot p) ^ 2) / (u + p.C) ^ 2)) u := by
  let E := midRoot p
  have hev : btQCurve p =ᶠ[𝓝 u] fun x ↦ p.Q - (x - E) ^ 2 / (x + p.C) := by
    filter_upwards [IsOpen.mem_nhds (isOpen_ne (x := -p.C))
      (by intro h; apply huC; linarith)] with x hx
    have hxC : x + p.C ≠ 0 := by intro h0; apply hx; linarith
    have hsub : btQCurve p x - p.Q = -((x - E) ^ 2 / (x + p.C)) := btQCurve_sub_Q hΔ hxC
    linarith
  have hnum : HasDerivAt (fun x : ℝ ↦ (x - E) ^ 2) (2 * (u - E)) u := by
    refine (((hasDerivAt_id' u).sub_const E).pow 2).congr_deriv ?_; ring
  have hden : HasDerivAt (fun x : ℝ ↦ x + p.C) 1 u := by
    simpa using (hasDerivAt_id' u).add_const p.C
  have hd : HasDerivAt (fun x ↦ p.Q - (x - E) ^ 2 / (x + p.C))
      (-((2 * (u - E) * (u + p.C) - (u - E) ^ 2) / (u + p.C) ^ 2)) u := by
    refine ((hnum.div hden huC).const_sub p.Q).congr_deriv ?_; ring
  exact hd.congr_of_eventuallyEq hev

private theorem bt_hopfCurve_pointwise {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0)
    (hS : p.S = hopfThresholdDouble p) {ε u : ℝ}
    (hε_b : ε ≤ |2 * p.Q - 1 - p.M| / 4) (hε_1 : ε ≤ 1)
    (hε_S : ε ≤ p.S / (2 * (|2 * p.Q - 1 - p.M| + 3)))
    (hε_Q : ε ≤ p.Q * (midRoot p + p.C) / 2)
    (hu : u ∈ Ioo (midRoot p) (midRoot p + ε)) :
    let b := 2 * p.Q - 1 - p.M
    ∃ hqu : 0 < btQCurve p u, ∃ hsu : 0 < btSCurve p u,
      let pu : Params :=
        ⟨p.M, btSCurve p u, btQCurve p u, p.C,
          p.neg_one_lt_M, p.M_lt_one, hsu, hqu, p.C_pos⟩
      btQCurve p u < p.Q ∧
      (0 < b → p.S < btSCurve p u) ∧
      (b < 0 → btSCurve p u < p.S) ∧
      0 < discriminant pu ∧
      rootTwo pu = u ∧
      hopfThresholdTwo pu = btSCurve p u ∧
      Bifurcation.HasPlanarHopfBifurcationAt
        (fun s z ↦ mhtFieldParamQS p.M p.C (btQCurve p u) s z)
        (validHalfPlane p) (fun _ ↦ (u, u + p.C)) (btSCurve p u) := by
  intro b
  let E := midRoot p
  have hE : 0 < E := by simp only [E, midRoot_def]; linarith
  have hEC_pos : 0 < E + p.C := add_pos hE p.C_pos
  have ht_pos : 0 < u - E := sub_pos.mpr hu.1
  have ht_lt : u - E < ε := by linarith [hu.2]
  have hu_pos : 0 < u := hE.trans hu.1
  have huC_pos : 0 < u + p.C := add_pos hu_pos p.C_pos
  have huC : u + p.C ≠ 0 := huC_pos.ne'
  have hQ_sub : btQCurve p u - p.Q = -((u - E) ^ 2 / (u + p.C)) := btQCurve_sub_Q hΔ huC
  have hQ_lt : btQCurve p u < p.Q := by
    have hpos : 0 < (u - E) ^ 2 / (u + p.C) := div_pos (sq_pos_of_pos ht_pos) huC_pos
    linarith
  have hqu : 0 < btQCurve p u := by
    have ht_le1 : u - E ≤ 1 := ht_lt.le.trans hε_1
    have hsq_le : (u - E) ^ 2 ≤ u - E := by nlinarith
    have hdiv_lt : (u - E) ^ 2 / (u + p.C) < p.Q / 2 := by
      rw [div_lt_iff₀ huC_pos]
      have h1 : (u - E) ^ 2 < p.Q * (E + p.C) / 2 := lt_of_le_of_lt hsq_le (ht_lt.trans_le hε_Q)
      have h2 : p.Q * (E + p.C) / 2 < p.Q / 2 * (u + p.C) := by nlinarith [p.Q_pos, hu.1]
      linarith
    linarith
  have hS_sub : btSCurve p u - p.S = b * (u - E) - 2 * (u - E) ^ 2 := btSCurve_sub_S hS u
  have hsu : 0 < btSCurve p u := by
    have ht_le1 : u - E ≤ 1 := ht_lt.le.trans hε_1
    have h1 : |b * (u - E) - 2 * (u - E) ^ 2| ≤ (|b| + 2) * (u - E) := by
      calc |b * (u - E) - 2 * (u - E) ^ 2|
          ≤ |b * (u - E)| + |2 * (u - E) ^ 2| := abs_sub _ _
        _ = |b| * (u - E) + 2 * (u - E) ^ 2 := by
            rw [abs_mul, abs_of_pos ht_pos, abs_of_pos (by positivity : 0 < 2 * (u - E) ^ 2)]
        _ ≤ (|b| + 2) * (u - E) := by nlinarith
    have h2 : (|b| + 2) * (u - E) < p.S / 2 := by
      have h3 : (|b| + 2) * (u - E) ≤ (|b| + 3) * (u - E) := by nlinarith
      have h4 : u - E < p.S / (2 * (|b| + 3)) := ht_lt.trans_le hε_S
      have h5 : 0 < 2 * (|b| + 3) := by positivity
      have h6 : (u - E) * (2 * (|b| + 3)) < p.S := (lt_div_iff₀ h5).mp h4
      linarith
    linarith [neg_le_of_abs_le h1, p.S_pos]
  let pu : Params :=
    ⟨p.M, btSCurve p u, btQCurve p u, p.C, p.neg_one_lt_M, p.M_lt_one, hsu, hqu, p.C_pos⟩
  have hpoly_u : nullclinePoly pu u = 0 := by
    simp only [nullclinePoly_def, pu, btQCurve]; field_simp [huC]; ring
  have hmid_lt : midRoot pu < u := by
    have h1 : midRoot pu = E + (u - E) ^ 2 / (2 * (u + p.C)) := by
      have hq : p.Q - btQCurve p u = (u - E) ^ 2 / (u + p.C) := by linarith
      have hdiv2 : (p.Q - btQCurve p u) / 2 = (u - E) ^ 2 / (2 * (u + p.C)) := by
        rw [hq]; field_simp [huC]
      have hmid : midRoot pu - E = (p.Q - btQCurve p u) / 2 := by
        simp only [midRoot_def, E, pu]; ring
      linarith
    have h2 : (u - E) ^ 2 / (2 * (u + p.C)) < u - E := by
      rw [div_lt_iff₀ (by positivity : 0 < 2 * (u + p.C))]
      nlinarith [ht_pos, hEC_pos]
    linarith
  have hΔ_eq : discriminant pu = 4 * (u - midRoot pu) ^ 2 := by
    have h1 : nullclinePoly pu u = (u - midRoot pu) ^ 2 - discriminant pu / 4 := by
      simp only [nullclinePoly_def, midRoot_def, discriminant_def]; ring
    linarith
  have hΔ_pos : 0 < discriminant pu := by
    rw [hΔ_eq]; exact mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hmid_lt))
  have hsqrt_u : Real.sqrt (discriminant pu) = 2 * (u - midRoot pu) := by
    rw [hΔ_eq, show (4 : ℝ) * (u - midRoot pu) ^ 2 = (2 * (u - midRoot pu)) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hrootTwo_u : rootTwo pu = u := by
    simp only [rootTwo_def, hsqrt_u, midRoot_def]; ring
  have hhopf_u : hopfThresholdTwo pu = btSCurve p u := by
    have h1 : hopfThresholdTwo pu = rootTwo pu * (1 + pu.M - 2 * rootTwo pu) := by
      simp only [hopfThresholdTwo_def, rootTwo_def]; ring
    rw [h1, hrootTwo_u]; rfl
  have hhopf_bif : Bifurcation.HasPlanarHopfBifurcationAt
      (fun s z ↦ mhtFieldParamQS p.M p.C (btQCurve p u) s z)
      (validHalfPlane p) (fun _ ↦ (u, u + p.C)) (btSCurve p u) := by
    have hbif := eqTwo_planarHopf_bifurcation (p := pu) hΔ_pos (by rw [hrootTwo_u]; exact hu_pos)
      (by rw [hhopf_u]; exact hsu)
    rw [eqTwo_def, hrootTwo_u, hhopf_u] at hbif
    exact hbif
  refine ⟨hqu, hsu, hQ_lt, ?_, ?_, hΔ_pos, hrootTwo_u, hhopf_u, hhopf_bif⟩
  · intro hb_gt
    have h2t : 2 * (u - E) < b := by
      have := ht_lt.trans_le hε_b
      rw [abs_of_pos hb_gt] at this; linarith
    have hmul : 0 < (u - E) * (b - 2 * (u - E)) := mul_pos ht_pos (sub_pos.mpr h2t)
    linarith [show b * (u - E) - 2 * (u - E) ^ 2 = (u - E) * (b - 2 * (u - E)) by ring]
  · intro hb_lt
    have h2t : b < -2 * (u - E) := by
      have := ht_lt.trans_le hε_b
      rw [abs_of_neg hb_lt] at this; linarith
    have hmul : (u - E) * (b - 2 * (u - E)) < 0 :=
      mul_neg_of_pos_of_neg ht_pos (by linarith)
    linarith [show b * (u - E) - 2 * (u - E) ^ 2 = (u - E) * (b - 2 * (u - E)) by ring]

private theorem bt_hopfGraph_exists {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0)
    (hS : p.S = hopfThresholdDouble p) (hbt : 2 * p.Q - 1 - p.M ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hε_C : ε ≤ (midRoot p + p.C) / 2)
    (hQ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (btQCurve p) (Ioo (midRoot p - ε) (midRoot p + ε)))
    (hQE : btQCurve p (midRoot p) = p.Q)
    (hQd1_E : deriv (btQCurve p) (midRoot p) = 0)
    (hQd2_E : deriv (deriv (btQCurve p)) (midRoot p) = -2 / (midRoot p + p.C)) :
    let E := midRoot p
    let b := 2 * p.Q - 1 - p.M
    ∃ δ > (0 : ℝ), ∃ qH : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) qH (Ioo (p.S - δ) (p.S + δ)) ∧
      qH p.S = p.Q ∧
      deriv qH p.S = 0 ∧
      deriv (deriv qH) p.S = -2 / ((E + p.C) * b ^ 2) ∧
      deriv (deriv qH) p.S < 0 ∧
      ∀ s : ℝ, 0 < b * (s - p.S) → |s - p.S| < δ →
        ∃ u ∈ Ioo E (E + ε), btSCurve p u = s ∧ btQCurve p u = qH s := by
  intro E b
  have hE : 0 < E := by simp only [E, midRoot_def]; linarith
  have hEC_pos : 0 < E + p.C := add_pos hE p.C_pos
  have hEC : E + p.C ≠ 0 := hEC_pos.ne'
  have hb_pos : 0 < |b| := abs_pos.mpr hbt
  let D : ℝ → ℝ := fun s ↦ (1 + p.M) ^ 2 - 8 * s
  have hD_S : D p.S = b ^ 2 := by simp only [D, hS, hopfThresholdDouble_def, b]; ring
  let δ : ℝ := min (b ^ 2 / 16) (|b| * ε / 4)
  have hδ : 0 < δ := lt_min (div_pos (sq_pos_of_ne_zero hbt) (by norm_num))
    (div_pos (mul_pos hb_pos hε) (by norm_num))
  let uH : ℝ → ℝ := fun s ↦
    if 0 < b then ((1 + p.M) - Real.sqrt (D s)) / 4
    else ((1 + p.M) + Real.sqrt (D s)) / 4
  let qH : ℝ → ℝ := fun s ↦ btQCurve p (uH s)
  have hD_pos : ∀ s ∈ Ioo (p.S - δ) (p.S + δ), b ^ 2 / 2 < D s := fun s hs ↦ by
    have h1 : |s - p.S| < b ^ 2 / 16 := by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, min_le_left (b ^ 2 / 16) (|b| * ε / 4)]
    have h2 : D s = b ^ 2 - 8 * (s - p.S) := by have := hD_S; dsimp [D] at this ⊢; linarith
    rw [h2]; linarith [(abs_lt.mp h1).2]
  have huH_E : uH p.S = E := by
    by_cases hb : 0 < b
    · simp only [uH, hb, ↓reduceIte, hD_S, Real.sqrt_sq hb.le, b, E, midRoot_def]; ring
    · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hbt
      have hsq : Real.sqrt (b ^ 2) = -b := by
        rw [show b ^ 2 = (-b) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      simp only [uH, hb, ↓reduceIte, hD_S, hsq, b, E, midRoot_def]; ring
  have huH_mem : ∀ s ∈ Ioo (p.S - δ) (p.S + δ), uH s ∈ Ioo (E - ε) (E + ε) := fun s hs ↦ by
    have hDs : 0 < D s := lt_trans (div_pos (sq_pos_of_ne_zero hbt) two_pos) (hD_pos s hs)
    have hdiff_abs : |uH s - E| = |(Real.sqrt (D s) - |b|)| / 4 := by
      by_cases hb : 0 < b
      · have heq : uH s - E = -(Real.sqrt (D s) - |b|) / 4 := by
          simp only [uH, hb, ↓reduceIte, abs_of_pos hb, b, E, midRoot_def]; ring
        rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hbt
        have heq : uH s - E = (Real.sqrt (D s) - |b|) / 4 := by
          simp only [uH, hb, ↓reduceIte, abs_of_neg hbn, b, E, midRoot_def]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hrat : |(Real.sqrt (D s) - |b|)| * (Real.sqrt (D s) + |b|) = 8 * |s - p.S| := by
      have hpos_sum : 0 < Real.sqrt (D s) + |b| := add_pos (Real.sqrt_pos.mpr hDs) hb_pos
      rw [← abs_of_pos hpos_sum, ← abs_mul]
      have hsq : (Real.sqrt (D s) - |b|) * (Real.sqrt (D s) + |b|) = -8 * (s - p.S) := by
        have h1 : Real.sqrt (D s) ^ 2 = D s := Real.sq_sqrt hDs.le
        have h2 : |b| ^ 2 = b ^ 2 := sq_abs b
        have h3 : D s = b ^ 2 - 8 * (s - p.S) := by have := hD_S; dsimp [D] at this ⊢; linarith
        nlinarith [h1, h2, h3]
      rw [hsq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hbd : |uH s - E| < ε := by
      have h1 : |s - p.S| < |b| * ε / 4 := by
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2, min_le_right (b ^ 2 / 16) (|b| * ε / 4)]
      have h2 : |(Real.sqrt (D s) - |b|)| * |b| ≤ 8 * |s - p.S| := by
        nlinarith [Real.sqrt_nonneg (D s), abs_nonneg (Real.sqrt (D s) - |b|), hrat]
      rw [hdiff_abs]
      have h3 : |(Real.sqrt (D s) - |b|)| * |b| < 2 * |b| * ε := by linarith
      have h4 : |(Real.sqrt (D s) - |b|)| < 2 * ε := by nlinarith [hb_pos, h3]
      linarith
    exact ⟨by linarith [(abs_lt.mp hbd).1], by linarith [(abs_lt.mp hbd).2]⟩
  have hD_smooth : ContDiffOn ℝ (⊤ : ℕ∞) D (Ioo (p.S - δ) (p.S + δ)) := by unfold D; fun_prop
  have hsqrt_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun s ↦ Real.sqrt (D s))
      (Ioo (p.S - δ) (p.S + δ)) :=
    hD_smooth.sqrt fun s hs ↦
      (lt_trans (div_pos (sq_pos_of_ne_zero hbt) two_pos) (hD_pos s hs)).ne'
  have huH_smooth : ContDiffOn ℝ (⊤ : ℕ∞) uH (Ioo (p.S - δ) (p.S + δ)) := by
    by_cases hb : 0 < b
    · have heq : uH = fun s ↦ ((1 + p.M) - Real.sqrt (D s)) / 4 := by ext s; simp [uH, hb]
      rw [heq]; exact (contDiffOn_const.sub hsqrt_smooth).div_const 4
    · have heq : uH = fun s ↦ ((1 + p.M) + Real.sqrt (D s)) / 4 := by ext s; simp [uH, hb]
      rw [heq]; exact (contDiffOn_const.add hsqrt_smooth).div_const 4
  have hqH_smooth : ContDiffOn ℝ (⊤ : ℕ∞) qH (Ioo (p.S - δ) (p.S + δ)) :=
    hQ_smooth.comp huH_smooth fun s hs ↦ huH_mem s hs
  have huH_hasDeriv : ∀ s ∈ Ioo (p.S - δ) (p.S + δ),
      HasDerivAt uH (if 0 < b then 1 / Real.sqrt (D s) else -(1 / Real.sqrt (D s))) s := by
    intro s hs
    have hDs : 0 < D s := lt_trans (div_pos (sq_pos_of_ne_zero hbt) two_pos) (hD_pos s hs)
    have hD_hd : HasDerivAt D (-8) s := by
      refine ((hasDerivAt_const s ((1 + p.M) ^ 2)).sub
        ((hasDerivAt_id' s).const_mul 8)).congr_deriv ?_; ring
    have hsq_hd : HasDerivAt (fun x ↦ Real.sqrt (D x)) (-4 / Real.sqrt (D s)) s := by
      have h1 := (Real.hasDerivAt_sqrt hDs.ne').comp s hD_hd
      refine h1.congr_deriv ?_; field_simp [Real.sqrt_ne_zero'.mpr hDs]; ring
    by_cases hb : 0 < b
    · have heq : uH = fun x ↦ ((1 + p.M) - Real.sqrt (D x)) / 4 := by ext x; simp [uH, hb]
      rw [heq]; simp only [hb, ↓reduceIte]
      refine (((hasDerivAt_const s (1 + p.M)).sub hsq_hd).div_const 4).congr_deriv ?_; ring
    · have heq : uH = fun x ↦ ((1 + p.M) + Real.sqrt (D x)) / 4 := by ext x; simp [uH, hb]
      rw [heq]; simp only [hb, ↓reduceIte]
      refine (((hasDerivAt_const s (1 + p.M)).add hsq_hd).div_const 4).congr_deriv ?_; ring
  have hS_mem : p.S ∈ Ioo (p.S - δ) (p.S + δ) := ⟨by linarith, by linarith⟩
  have huH_d1_S : HasDerivAt uH (1 / b) p.S := by
    refine (huH_hasDeriv p.S hS_mem).congr_deriv ?_
    by_cases hb : 0 < b
    · simp only [hb, ↓reduceIte, hD_S, Real.sqrt_sq hb.le]
    · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hbt
      have hsq : Real.sqrt (b ^ 2) = -b := by
        rw [show b ^ 2 = (-b) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      simp only [hb, ↓reduceIte, hD_S, hsq]; field_simp [hbt]
  have hqH_d1_ev : ∀ s ∈ Ioo (p.S - δ) (p.S + δ),
      HasDerivAt qH (deriv (btQCurve p) (uH s) * deriv uH s) s := by
    intro s hs
    have hu_mem := huH_mem s hs
    have huC : uH s + p.C ≠ 0 := by linarith [hu_mem.1, hε_C, hEC_pos]
    have hQd := btQCurve_hasDerivAt hΔ huC
    have huHd := huH_hasDeriv s hs
    have hcomp := hQd.comp s huHd
    rw [hQd.deriv, huHd.deriv]
    exact hcomp
  have hqH_d1_S : deriv qH p.S = 0 := by
    rw [(hqH_d1_ev p.S hS_mem).deriv, huH_E, hQd1_E, zero_mul]
  have hqH_d2_S : deriv (deriv qH) p.S = -2 / ((E + p.C) * b ^ 2) := by
    have hev : deriv qH =ᶠ[𝓝 p.S] fun s ↦ deriv (btQCurve p) (uH s) * deriv uH s := by
      filter_upwards [isOpen_Ioo.mem_nhds hS_mem] with s hs
      exact (hqH_d1_ev s hs).deriv
    rw [hev.deriv_eq]
    have hQd1_hd : HasDerivAt (deriv (btQCurve p)) (-2 / (E + p.C)) E := by
      have h1 : DifferentiableAt ℝ (deriv (btQCurve p)) E := by
        have hev_d : deriv (btQCurve p) =ᶠ[𝓝 E]
            fun u ↦ -((2 * (u - E) * (u + p.C) - (u - E) ^ 2) / (u + p.C) ^ 2) := by
          filter_upwards [IsOpen.mem_nhds (isOpen_ne (x := -p.C))
            (by intro h; apply hEC; linarith)] with u hu
          exact (btQCurve_hasDerivAt hΔ (by intro h0; apply hu; linarith)).deriv
        have hopen : IsOpen {u : ℝ | u + p.C ≠ 0} := isOpen_ne.preimage (by fun_prop)
        have hco : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun u ↦ -((2 * (u - E) * (u + p.C) - (u - E) ^ 2) / (u + p.C) ^ 2))
            {u : ℝ | u + p.C ≠ 0} :=
          (ContDiffOn.div (by fun_prop) (by fun_prop) fun u hu ↦ pow_ne_zero 2 hu).neg
        exact ((hco.contDiffAt (hopen.mem_nhds hEC)).congr_of_eventuallyEq hev_d).differentiableAt
          (by simp)
      have h2 := h1.hasDerivAt
      rwa [hQd2_E] at h2
    have hcomp_d : HasDerivAt (fun s ↦ deriv (btQCurve p) (uH s))
        ((-2 / (E + p.C)) * (1 / b)) p.S := by
      have hQd1_hd' : HasDerivAt (deriv (btQCurve p)) (-2 / (E + p.C)) (uH p.S) :=
        huH_E.symm ▸ hQd1_hd
      simpa [Function.comp_def] using hQd1_hd'.comp p.S huH_d1_S
    have huHd_diff : DifferentiableAt ℝ (deriv uH) p.S := by
      have hev_u : deriv uH =ᶠ[𝓝 p.S]
          fun s ↦ if 0 < b then 1 / Real.sqrt (D s) else -(1 / Real.sqrt (D s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hS_mem] with s hs
        exact (huH_hasDeriv s hs).deriv
      have hcs : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ 1 / Real.sqrt (D s)) p.S :=
        (contDiffOn_const.div hsqrt_smooth fun s hs ↦
          (Real.sqrt_pos.mpr (lt_trans (div_pos (sq_pos_of_ne_zero hbt) two_pos)
            (hD_pos s hs))).ne').contDiffAt (isOpen_Ioo.mem_nhds hS_mem)
      by_cases hb : 0 < b
      · have hev' : deriv uH =ᶠ[𝓝 p.S] fun s ↦ 1 / Real.sqrt (D s) := by
          filter_upwards [hev_u] with s hs; simpa [hb] using hs
        exact (hcs.congr_of_eventuallyEq hev').differentiableAt (by simp)
      · have hev' : deriv uH =ᶠ[𝓝 p.S] fun s ↦ -(1 / Real.sqrt (D s)) := by
          filter_upwards [hev_u] with s hs; simpa [hb] using hs
        exact (hcs.neg.congr_of_eventuallyEq hev').differentiableAt (by simp)
    have hprod := hcomp_d.mul huHd_diff.hasDerivAt
    refine hprod.deriv.trans ?_
    rw [huH_E, hQd1_E, huH_d1_S.deriv]
    field_simp [hEC, hbt]; ring
  refine ⟨δ, hδ, qH, hqH_smooth, ?_, hqH_d1_S, hqH_d2_S, ?_, ?_⟩
  · change btQCurve p (uH p.S) = p.Q; rw [huH_E]; exact hQE
  · rw [hqH_d2_S]
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hEC_pos (sq_pos_of_ne_zero hbt))
  · intro s hbs hs_abs
    have hs_mem : s ∈ Ioo (p.S - δ) (p.S + δ) :=
      ⟨by linarith [(abs_lt.mp hs_abs).1], by linarith [(abs_lt.mp hs_abs).2]⟩
    have hDs : 0 < D s := lt_trans (div_pos (sq_pos_of_ne_zero hbt) two_pos) (hD_pos s hs_mem)
    have hu_lt_hi : uH s < E + ε := (huH_mem s hs_mem).2
    have hE_lt_u : E < uH s := by
      have h2 : D s = b ^ 2 - 8 * (s - p.S) := by have := hD_S; dsimp [D] at this ⊢; linarith
      by_cases hb : 0 < b
      · have hs_gt : p.S < s := by nlinarith [hbs, hb]
        have hsq_lt : Real.sqrt (D s) < b := by
          rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_lt_sqrt hDs.le (by linarith)
        simp only [uH, hb, ↓reduceIte]
        have : E = ((1 + p.M) - b) / 4 := by simp only [E, b, midRoot_def]; ring
        linarith
      · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hbt
        have hs_lt : s < p.S := by nlinarith [hbs, hbn]
        have hsq_gt : -b < Real.sqrt (D s) := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ -b)]
          exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [h2, hs_lt])
        simp only [uH, hb, ↓reduceIte]
        have : E = ((1 + p.M) + (-b)) / 4 := by simp only [E, b, midRoot_def]; ring
        linarith
    refine ⟨uH s, ⟨hE_lt_u, hu_lt_hi⟩, ?_, rfl⟩
    have hsq : Real.sqrt (D s) ^ 2 = D s := Real.sq_sqrt hDs.le
    have hD_def : D s = (1 + p.M) ^ 2 - 8 * s := rfl
    by_cases hb : 0 < b
    · simp only [btSCurve, uH, hb, ↓reduceIte]
      linear_combination -(1 / 8 : ℝ) * hsq - (1 / 8 : ℝ) * hD_def
    · simp only [btSCurve, uH, hb, ↓reduceIte]
      linear_combination -(1 / 8 : ℝ) * hsq - (1 / 8 : ℝ) * hD_def

/-- **Theorem 3.3 (local saddle-node and Hopf bifurcation curves intersecting tangentially at
`(Q, S₂)`)**: when `Δ = 0`, `1 + M - Q > 0`, `S = S₂`, and `2Q - 1 - M ≠ 0`:
1. Along the vertical saddle-node line `SN = {(p.Q, s) | s > 0}`, every point with `s ≠ p.S`
   satisfies Sotomayor's saddle-node conditions (`det J = 0`, `tr J = p.S - s ≠ 0`, switching
   stability across `s = p.S`).
2. The smooth Hopf curve `H = {(btQCurve p u, btSCurve p u) | u ∈ Ioo E (E + ε)}` emerges from
   `(p.Q, p.S)` at `u = E`, lies strictly on the two-equilibrium side `btQCurve p u < p.Q`, meets
   `SN` tangentially (`deriv (btQCurve p) E = 0`, `deriv² (btQCurve p) E = -2 / (E + C) < 0`) with
   regular speed `deriv (btSCurve p) E = 2Q - 1 - M ≠ 0`, and at every point `u ∈ Ioo E (E + ε)`
   system (5) undergoes a genuine planar Poincaré–Andronov–Hopf periodic-orbit bifurcation
   (`Bifurcation.HasPlanarHopfBifurcationAt`) at `P₂ = (u, u + C)`.
3. Near `s = p.S`, `H` is represented by an explicit `C^∞` graph `q = qH(s)` with `qH(p.S) = p.Q`,
   `qH'(p.S) = 0`, and `qH''(p.S) = -2 / ((E + C)(2Q - 1 - M)²) < 0`. -/
theorem bogdanovTakens_bifurcation_curves {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0)
    (hS : p.S = hopfThresholdDouble p) (hbt : 2 * p.Q - 1 - p.M ≠ 0) :
    let E := midRoot p
    let b := 2 * p.Q - 1 - p.M
    (∀ s : ℝ, ∀ hs : 0 < s, s ≠ p.S →
      let ps : Params :=
        ⟨p.M, s, p.Q, p.C, p.neg_one_lt_M, p.M_lt_one, hs, p.Q_pos, p.C_pos⟩
      0 < 1 + ps.M - ps.Q ∧ discriminant ps = 0 ∧ ps.S ≠ hopfThresholdDouble ps ∧
        (mhtJacobian ps E (E + ps.C)).det = 0 ∧
        (mhtJacobian ps E (E + ps.C)).trace = p.S - s) ∧
    ∃ ε > (0 : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (btQCurve p) (Ioo (E - ε) (E + ε)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (btSCurve p) ∧
      btQCurve p E = p.Q ∧
      btSCurve p E = p.S ∧
      deriv (btQCurve p) E = 0 ∧
      deriv (deriv (btQCurve p)) E = -2 / (E + p.C) ∧
      deriv (btSCurve p) E = b ∧
      (∀ u ∈ Ioo E (E + ε),
        ∃ hqu : 0 < btQCurve p u, ∃ hsu : 0 < btSCurve p u,
          let pu : Params :=
            ⟨p.M, btSCurve p u, btQCurve p u, p.C,
              p.neg_one_lt_M, p.M_lt_one, hsu, hqu, p.C_pos⟩
          btQCurve p u < p.Q ∧
          (0 < b → p.S < btSCurve p u) ∧
          (b < 0 → btSCurve p u < p.S) ∧
          0 < discriminant pu ∧
          rootTwo pu = u ∧
          hopfThresholdTwo pu = btSCurve p u ∧
          Bifurcation.HasPlanarHopfBifurcationAt
            (fun s z ↦ mhtFieldParamQS p.M p.C (btQCurve p u) s z)
            (validHalfPlane p) (fun _ ↦ (u, u + p.C)) (btSCurve p u)) ∧
      (∃ δ > (0 : ℝ), ∃ qH : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) qH (Ioo (p.S - δ) (p.S + δ)) ∧
        qH p.S = p.Q ∧
        deriv qH p.S = 0 ∧
        deriv (deriv qH) p.S = -2 / ((E + p.C) * b ^ 2) ∧
        deriv (deriv qH) p.S < 0 ∧
        ∀ s : ℝ, 0 < b * (s - p.S) → |s - p.S| < δ →
          ∃ u ∈ Ioo E (E + ε), btSCurve p u = s ∧ btQCurve p u = qH s) := by
  intro E b
  have hE : 0 < E := by simp only [E, midRoot_def]; linarith
  have hEC_pos : 0 < E + p.C := add_pos hE p.C_pos
  have hEC : E + p.C ≠ 0 := hEC_pos.ne'
  have hb_pos : 0 < |b| := abs_pos.mpr hbt
  refine ⟨fun s hs hne ↦ ?_, ?_⟩
  · let ps : Params :=
      ⟨p.M, s, p.Q, p.C, p.neg_one_lt_M, p.M_lt_one, hs, p.Q_pos, p.C_pos⟩
    have hdt := det_and_trace_eqDouble (p := ps) hsum hΔ
    refine ⟨hsum, hΔ, by change s ≠ hopfThresholdDouble p; rwa [← hS], hdt.1,
      hdt.2.trans (by rw [hS]; rfl)⟩
  let ε : ℝ := min ((E + p.C) / 2)
    (min (|b| / 4) (min (min 1 (p.S / (2 * (|b| + 3)))) (p.Q * (E + p.C) / 2)))
  have hε : 0 < ε := lt_min (half_pos hEC_pos)
    (lt_min (div_pos hb_pos (by norm_num))
      (lt_min (lt_min one_pos (div_pos p.S_pos (by linarith)))
        (div_pos (mul_pos p.Q_pos hEC_pos) two_pos)))
  have hε_C : ε ≤ (E + p.C) / 2 := min_le_left _ _
  have hε_b : ε ≤ |b| / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_1 : ε ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε_S : ε ≤ p.S / (2 * (|b| + 3)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε_Q : ε ≤ p.Q * (E + p.C) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hQ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (btQCurve p) (Ioo (E - ε) (E + ε)) := by
    unfold btQCurve
    refine ContDiffOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    exact (by linarith [hu.1, hε_C, hEC_pos] : 0 < u + p.C).ne'
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) (btSCurve p) := by unfold btSCurve; fun_prop
  have hQE : btQCurve p E = p.Q := by
    have hsub : btQCurve p E - p.Q = -((E - E) ^ 2 / (E + p.C)) := btQCurve_sub_Q hΔ hEC
    simp only [sub_self, sq, mul_zero, zero_div, neg_zero] at hsub; linarith
  have hSE : btSCurve p E = p.S := by
    have hsub : btSCurve p E - p.S = b * (E - E) - 2 * (E - E) ^ 2 := btSCurve_sub_S hS E
    simp only [sub_self, mul_zero, sq] at hsub; linarith
  have hQd1_E : deriv (btQCurve p) E = 0 := by rw [(btQCurve_hasDerivAt hΔ hEC).deriv]; ring
  have hQd2_E : deriv (deriv (btQCurve p)) E = -2 / (E + p.C) := by
    have hev : deriv (btQCurve p) =ᶠ[𝓝 E]
        fun u ↦ -((2 * (u - E) * (u + p.C) - (u - E) ^ 2) / (u + p.C) ^ 2) := by
      filter_upwards [IsOpen.mem_nhds (isOpen_ne (x := -p.C))
        (by intro h; apply hEC; linarith)] with u hu
      exact (btQCurve_hasDerivAt hΔ (by intro h0; apply hu; linarith)).deriv
    rw [hev.deriv_eq]
    have hsubE : HasDerivAt (fun u : ℝ ↦ u - E) 1 E := (hasDerivAt_id' E).sub_const E
    have hnum : HasDerivAt (fun u : ℝ ↦ 2 * (u - E) * (u + p.C) - (u - E) ^ 2)
        (2 * (E + p.C)) E := by
      have ha : HasDerivAt (fun u : ℝ ↦ 2 * (u - E)) 2 E := by simpa using hsubE.const_mul 2
      have hb : HasDerivAt (fun u : ℝ ↦ u + p.C) 1 E := by
        simpa using (hasDerivAt_id' E).add_const p.C
      have hc : HasDerivAt (fun u : ℝ ↦ (u - E) ^ 2) 0 E := by
        refine (hsubE.pow 2).congr_deriv ?_; ring
      refine ((ha.mul hb).sub hc).congr_deriv ?_; ring
    have hden : HasDerivAt (fun u : ℝ ↦ (u + p.C) ^ 2) (2 * (E + p.C)) E := by
      refine (((hasDerivAt_id' E).add_const p.C).pow 2).congr_deriv ?_; ring
    refine ((hnum.div hden (pow_ne_zero 2 hEC)).neg).deriv.trans ?_
    field_simp [hEC]; ring
  have hSd1_E : deriv (btSCurve p) E = b := by
    have hfn : btSCurve p = fun u ↦ p.S + b * (u - E) - 2 * (u - E) ^ 2 := by
      ext u; linarith [btSCurve_sub_S hS u]
    rw [hfn]
    have hsubE : HasDerivAt (fun u : ℝ ↦ u - E) 1 E := (hasDerivAt_id' E).sub_const E
    have h1 : HasDerivAt (fun u : ℝ ↦ p.S + b * (u - E)) b E := by
      simpa using (hsubE.const_mul b).const_add p.S
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * (u - E) ^ 2) 0 E := by
      refine ((hsubE.pow 2).const_mul 2).congr_deriv ?_; ring
    refine (h1.sub h2).deriv.trans ?_; ring
  exact ⟨ε, hε, hQ_smooth, hS_smooth, hQE, hSE, hQd1_E, hQd2_E, hSd1_E,
    fun u hu ↦ bt_hopfCurve_pointwise hsum hΔ hS hε_b hε_1 hε_S hε_Q hu,
    bt_hopfGraph_exists hsum hΔ hS hbt hε hε_C hQ_smooth hQE hQd1_E hQd2_E⟩

/-- **Codimension-3 degeneracy counterexample for Theorem 3.3**: at
`(M, S, Q, C) = (0, 1/8, 1/2, 1/8)`, all literal hypotheses of Theorem 3.3 (`Δ = 0`,
`1 + M - Q > 0`, `S = S₂ = 1/8`) hold and the Jacobian is nilpotent of index `2`, yet the
codimension-2 Bogdanov–Takens quadratic coefficient `b = 2Q - 1 - M = 0` and Hopf-curve slope
`S'(E) = 0` both vanish, placing this point on the codimension-3 degenerate locus `2Q = 1 + M`. -/
theorem btDegenerate_counterexample :
    ∃ p : Params,
      0 < 1 + p.M - p.Q ∧
      discriminant p = 0 ∧
      p.S = hopfThresholdDouble p ∧
      btJordanMatrixInv * mhtJacobian p (midRoot p) (midRoot p + p.C) * btJordanMatrix =
        hopfThresholdDouble p • !![(0 : ℝ), 1; 0, 0] ∧
      2 * p.Q - 1 - p.M = 0 ∧
      deriv (btSCurve p) (midRoot p) = 0 := by
  let p : Params :=
    ⟨0, 1 / 8, 1 / 2, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hsum : 0 < 1 + p.M - p.Q := by dsimp [p]; norm_num
  have hΔ : discriminant p = 0 := by simp [discriminant_def, p]; norm_num
  have hS : p.S = hopfThresholdDouble p := by simp [hopfThresholdDouble_def, p]; norm_num
  have hJ := (bogdanovTakens_jordanForm hsum hΔ hS).2.2
  have hSd : deriv (btSCurve p) (midRoot p) = 0 := by
    have hfn : btSCurve p = fun u : ℝ ↦ u - 2 * u ^ 2 := by
      ext u; simp [btSCurve, p]; ring
    rw [hfn]
    have hE : midRoot p = 1 / 4 := by simp [midRoot_def, p]; norm_num
    rw [hE]
    have hd : HasDerivAt (fun u : ℝ ↦ u - 2 * u ^ 2) (1 - 2 * (2 * (1 / 4 : ℝ) ^ 1)) (1 / 4) :=
      (hasDerivAt_id' (1 / 4 : ℝ)).sub ((hasDerivAt_pow 2 (1 / 4 : ℝ)).const_mul 2)
    refine hd.deriv.trans ?_; norm_num
  exact ⟨p, hsum, hΔ, hS, hJ, by dsimp [p]; norm_num, hSd⟩

end Papers.arxiv_1901_01118
