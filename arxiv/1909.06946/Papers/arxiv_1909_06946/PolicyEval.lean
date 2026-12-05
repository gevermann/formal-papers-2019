module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Cheng Chen, Yujun Li, Guangzeng
   Xie, Zhihua Zhang, "A Stochastic Proximal Point Algorithm for Saddle-Point Problems",
   arXiv:1909.06946 (v1), https://arxiv.org/abs/1909.06946v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1909_06946.Convergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Policy Evaluation (EM-MSPBE) and Closed-Form Point-SAGA Proximal Operator

Formalizes Section `\ref{sec:experiments}` (`\eqref{prob:primal}`–`\eqref{prob:saddle}`) and
Appendix `\ref{appendix:proximal}` of Luo, Chen, Li, Xie, and Zhang (`arXiv:1909.06946v1`):

1. **EM-MSPBE Primal and Saddle-Point Equivalence (`\eqref{prob:primal}`, `\eqref{prob:saddle}`)**:
   Regularized empirical mean squared projected Bellman error `emMspbePrimalObj`, finite-sum
   saddle-point component `emMspbeSaddleComp`, rank-one policy-evaluation specialization
   `emMspbeRankOneComp`, positive definiteness of regularized sample covariance matrices
   (`emMspbe_rankOne_add_smul_one_posDef`, `emMspbe_avg_cov_add_smul_one_posDef`), exact
   finite-sum averaging (`emMspbe_saddleAvgObj_eq`), completing-the-square duality identity
   (`emMspbe_saddleComp_eq_primalObj_sub`), and global saddle-point / primal-minimizer equivalence
   (`emMspbe_isSaddlePointOn_iff_isMinOn`).
2. **Smoothness, Strong Convexity-Concavity, and Point-SAGA Linear Convergence**:
   Partial gradients `emMspbeGradX` and `emMspbeGradY` (`emMspbeSaddleComp_hasGradientAt_fst`,
   `emMspbeSaddleComp_hasGradientAt_snd`), `ρ`-strong convexity in `x`
   (`emMspbeSaddleComp_strongConvexOn`), `λ`-strong concavity in `y`
   (`emMspbeSaddleComp_strongConcaveOn`), Lipschitz continuity of `saddleGradOp`
   (`emMspbeSaddleComp_gradOp_lipschitz`), and linear convergence of Point-SAGA on EM-MSPBE
   (`emMspbe_pointSaga_cor_main`).
3. **Closed-Form Proximal Operator (`appendix.tex:433-462`), Woodbury Identity, and Erratum**:
   Repaired closed-form proximal map `emMspbeProxClosedForm` and exact equality with `saddleProx`
   (`emMspbeProxClosedForm_eq_saddleProx`), rank-two Woodbury matrix inversion identity
   (`emMspbe_woodbury_identity`, `emMspbe_rankTwo_factor_eq`), and a concrete `d = 2`
   counterexample (`emMspbe_prox_appendix_counterexample`) refuting the printed formula in
   `appendix.tex:448-450`.

## Main declarations

- `Papers.arxiv_1909_06946.emMspbePrimalObj`,
  `Papers.arxiv_1909_06946.emMspbeSaddleComp`,
  `Papers.arxiv_1909_06946.emMspbeRankOneComp`.
- `Papers.arxiv_1909_06946.emMspbe_rankOne_add_smul_one_posDef`,
  `Papers.arxiv_1909_06946.emMspbe_avg_cov_add_smul_one_posDef`,
  `Papers.arxiv_1909_06946.emMspbe_saddleAvgObj_eq`,
  `Papers.arxiv_1909_06946.emMspbe_isSaddlePointOn_iff_isMinOn`.
- `Papers.arxiv_1909_06946.emMspbeGradX`,
  `Papers.arxiv_1909_06946.emMspbeGradY`,
  `Papers.arxiv_1909_06946.emMspbeSaddleComp_hasGradientAt_fst`,
  `Papers.arxiv_1909_06946.emMspbeSaddleComp_hasGradientAt_snd`,
  `Papers.arxiv_1909_06946.emMspbeSaddleComp_strongConvexOn`,
  `Papers.arxiv_1909_06946.emMspbeSaddleComp_strongConcaveOn`,
  `Papers.arxiv_1909_06946.emMspbeSaddleComp_gradOp_lipschitz`,
  `Papers.arxiv_1909_06946.emMspbe_pointSaga_cor_main`.
- `Papers.arxiv_1909_06946.emMspbeProxClosedForm`,
  `Papers.arxiv_1909_06946.emMspbeProxClosedForm_eq_saddleProx`,
  `Papers.arxiv_1909_06946.emMspbe_woodbury_identity`,
  `Papers.arxiv_1909_06946.emMspbe_rankTwo_factor_eq`,
  `Papers.arxiv_1909_06946.emMspbeProxAppendixPrinted`,
  `Papers.arxiv_1909_06946.emMspbe_prox_appendix_counterexample`.

## Source correspondence

Corresponds to `psaga.tex` (Section ,
equations `\eqref{prob:primal}` and `\eqref{prob:saddle}`, lines 490–523) and
`appendix.tex` (Appendix ,
lines 421–462).

## Formalization Notes

In `appendix.tex` (lines 448–450 and 453–454), the closed-form
proximal update for `A_i = z_i (z'_i)^⊤` swaps `z` and `z'`, writing
`u = (γ * ρ + 1)⁻¹ * (γ * (z * (z')^⊤) * v + x)` and
`w = b + γ⁻¹ * y - (γ * ρ + 1)⁻¹ * (z^⊤ * x) * z'` instead of
`u = (γ * ρ + 1)⁻¹ * (γ * (z' * z^⊤) * v + x)` and
`w = b + γ⁻¹ * y - (γ * ρ + 1)⁻¹ * ((z')^⊤ * x) * z`. Disproved on a concrete `d = 2` instance
in `emMspbe_prox_appendix_counterexample` and repaired in `emMspbeProxClosedForm` and
`emMspbeProxClosedForm_eq_saddleProx`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix Set
open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_1909_06946

/-! ### Part 1: EM-MSPBE Primal and Saddle-Point Formulation -/

section PrimalSaddleEquiv

/-- Regularized EM-MSPBE primal objective `\eqref{prob:primal}`:
`ℓ(x) = (1 / 2) * ⟪Ahat *ᵥ x - bhat, (Chat + lam • 1)⁻¹ *ᵥ (Ahat *ᵥ x - bhat)⟫_ℝ +
(ρ / 2) * ‖x‖ ^ 2`. -/
def emMspbePrimalObj {n d : ℕ} (ρ lam : ℝ)
    (A C : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let Ahat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  let Chat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, C i
  let bhat : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
  let r : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Ahat *ᵥ x.ofLp) - bhat
  (1 / 2 : ℝ) * ⟪r, WithLp.toLp 2 ((Chat + lam • 1)⁻¹ *ᵥ r.ofLp)⟫_ℝ + (ρ / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `emMspbePrimalObj`. -/
theorem emMspbePrimalObj_def {n d : ℕ} (ρ lam : ℝ)
    (A C : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    emMspbePrimalObj ρ lam A C b x =
      let Ahat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
      let Chat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, C i
      let bhat : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
      let r : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Ahat *ᵥ x.ofLp) - bhat
      (1 / 2 : ℝ) * ⟪r, WithLp.toLp 2 ((Chat + lam • 1)⁻¹ *ᵥ r.ofLp)⟫_ℝ + (ρ / 2) * ‖x‖ ^ 2 := by
  rfl

/-- Component function `f_i(x, y)` of the EM-MSPBE saddle-point reformulation `\eqref{prob:saddle}`:
`(ρ / 2) * ‖x‖ ^ 2 - ⟪y, A_i *ᵥ x⟫_ℝ - (1 / 2) * ⟪y, (C_i + lam • 1) *ᵥ y⟫_ℝ + ⟪y, b_i⟫_ℝ`. -/
def emMspbeSaddleComp {d : ℕ} (ρ lam : ℝ)
    (Ai Ci : Matrix (Fin d) (Fin d) ℝ) (bi : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ρ / 2) * ‖x‖ ^ 2 - ⟪y, WithLp.toLp 2 (Ai *ᵥ x.ofLp)⟫_ℝ -
    (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y.ofLp)⟫_ℝ + ⟪y, bi⟫_ℝ

/-- Definitional unfolding of `emMspbeSaddleComp`. -/
theorem emMspbeSaddleComp_def {d : ℕ} (ρ lam : ℝ)
    (Ai Ci : Matrix (Fin d) (Fin d) ℝ) (bi : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeSaddleComp ρ lam Ai Ci bi x y =
      (ρ / 2) * ‖x‖ ^ 2 - ⟪y, WithLp.toLp 2 (Ai *ᵥ x.ofLp)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y.ofLp)⟫_ℝ + ⟪y, bi⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `emMspbeSaddleComp`. -/
@[simp, grind =]
theorem emMspbeSaddleComp_apply {d : ℕ} (ρ lam : ℝ)
    (Ai Ci : Matrix (Fin d) (Fin d) ℝ) (bi : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeSaddleComp ρ lam Ai Ci bi x y =
      (ρ / 2) * ‖x‖ ^ 2 - ⟪y, WithLp.toLp 2 (Ai *ᵥ x.ofLp)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y.ofLp)⟫_ℝ + ⟪y, bi⟫_ℝ := by
  rfl

/-- Rank-one EM-MSPBE saddle-point component (`appendix.tex:429-431`) with `A_i = z z'ᵀ` and
`C_i = z zᵀ`. -/
def emMspbeRankOneComp {d : ℕ} (ρ lam : ℝ)
    (z z' b : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  emMspbeSaddleComp ρ lam
    (Matrix.vecMulVec z.ofLp z'.ofLp) (Matrix.vecMulVec z.ofLp z.ofLp) b

/-- Definitional unfolding of `emMspbeRankOneComp`. -/
theorem emMspbeRankOneComp_def {d : ℕ} (ρ lam : ℝ)
    (z z' b x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeRankOneComp ρ lam z z' b x y =
      emMspbeSaddleComp ρ lam
        (Matrix.vecMulVec z.ofLp z'.ofLp) (Matrix.vecMulVec z.ofLp z.ofLp) b x y := by
  rfl

/-- Pointwise evaluation of `emMspbeRankOneComp`. -/
@[simp, grind =]
theorem emMspbeRankOneComp_apply {d : ℕ} (ρ lam : ℝ)
    (z z' b x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeRankOneComp ρ lam z z' b x y =
      emMspbeSaddleComp ρ lam
        (Matrix.vecMulVec z.ofLp z'.ofLp) (Matrix.vecMulVec z.ofLp z.ofLp) b x y := by
  rfl

private lemma inner_toLp_eq_dotProduct {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    ⟪u, WithLp.toLp 2 v⟫_ℝ = u.ofLp ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma posDef_dotProduct_mulVec_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (M *ᵥ v) := by
  simpa [star_trivial] using hM.dotProduct_mulVec_pos hv

private lemma posDef_dotProduct_mulVec_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (posDef_dotProduct_mulVec_pos hM hv).le

private lemma posSemidef_dotProduct_mulVec_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa [star_trivial] using hM.dotProduct_mulVec_nonneg v

/-- Positive definiteness of a single rank-one covariance plus `lam • 1` when `0 < lam`. -/
theorem emMspbe_rankOne_add_smul_one_posDef {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (z : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec z.ofLp z.ofLp + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have h := (Matrix.PosDef.one (n := Fin d) (R := ℝ) |>.smul hlam).add_vecMulVec_self_star z.ofLp
  rwa [add_comm, star_trivial] at h

/-- Positive definiteness of the sample covariance average `(n : ℝ)⁻¹ • ∑ i, z_i z_iᵀ + lam • 1`
for `0 < n` and `0 < lam`. -/
theorem emMspbe_avg_cov_add_smul_one_posDef {n d : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp +
      lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hsum : (∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun i _ ↦ ?_
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (z i).ofLp
  have havg : ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp).PosSemidef :=
    hsum.smul (by positivity)
  rw [add_comm]
  exact (Matrix.PosDef.one (n := Fin d) (R := ℝ) |>.smul hlam).add_posSemidef havg

/-- Uniform finite-sum average of `emMspbeSaddleComp` equals `emMspbeSaddleComp` evaluated at
the sample averages `Ahat`, `Chat`, and `bhat`. -/
theorem emMspbe_saddleAvgObj_eq {n d : ℕ} (hn : 0 < n) (ρ lam : ℝ)
    (A C : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    saddleAvgObj (fun i ↦ emMspbeSaddleComp ρ lam (A i) (C i) (b i)) x y =
      emMspbeSaddleComp ρ lam
        ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, C i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, b i) x y := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [saddleAvgObj_apply, emMspbeSaddleComp_apply]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hA : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪y, WithLp.toLp 2 (A i *ᵥ x.ofLp)⟫_ℝ =
      ⟪y, WithLp.toLp 2 (((n : ℝ)⁻¹ • ∑ i : Fin n, A i) *ᵥ x.ofLp)⟫_ℝ := by
    simp only [inner_toLp_eq_dotProduct, Matrix.sum_mulVec, Matrix.smul_mulVec,
      dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hC : (n : ℝ)⁻¹ * ∑ i : Fin n,
      (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 ((C i + lam • 1) *ᵥ y.ofLp)⟫_ℝ =
      (1 / 2 : ℝ) *
        ⟪y, WithLp.toLp 2 ((((n : ℝ)⁻¹ • ∑ i : Fin n, C i) + lam • 1) *ᵥ y.ofLp)⟫_ℝ := by
    simp only [inner_toLp_eq_dotProduct, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
    rw [← Finset.sum_div]
    field_simp
  have hb : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪y, b i⟫_ℝ =
      ⟪y, (n : ℝ)⁻¹ • ∑ i : Fin n, b i⟫_ℝ := by
    rw [inner_smul_right, inner_sum]
  rw [mul_add, mul_sub, mul_sub, hA, hC, hb]
  have hquad : (n : ℝ)⁻¹ * ((n : ℝ) * ((ρ / 2) * ‖x‖ ^ 2)) = (ρ / 2) * ‖x‖ ^ 2 := by
    field_simp [hn_ne]
  linarith

/-- Exact completing-the-square identity linking the averaged EM-MSPBE saddle function to the
primal objective `\eqref{prob:primal}`:
`f(x, y) = ℓ(x) - (1 / 2) * ⟪y - y*(x), M *ᵥ (y - y*(x))⟫_ℝ` where
`M = Chat + lam • 1` and `y*(x) = -M⁻¹ *ᵥ (Ahat *ᵥ x - bhat)`. -/
theorem emMspbe_saddleComp_eq_primalObj_sub {n d : ℕ} (ρ lam : ℝ)
    (A C : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    (hM : (((n : ℝ)⁻¹ • ∑ i : Fin n, C i) + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef)
    (x y : EuclideanSpace ℝ (Fin d)) :
    let Ahat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
    let Chat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, C i
    let bhat : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
    let M : Matrix (Fin d) (Fin d) ℝ := Chat + lam • 1
    let r : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Ahat *ᵥ x.ofLp) - bhat
    let yStarX : EuclideanSpace ℝ (Fin d) := -WithLp.toLp 2 (M⁻¹ *ᵥ r.ofLp)
    emMspbeSaddleComp ρ lam Ahat Chat bhat x y =
      emMspbePrimalObj ρ lam A C b x -
        (1 / 2 : ℝ) * ⟪y - yStarX, WithLp.toLp 2 (M *ᵥ (y - yStarX).ofLp)⟫_ℝ := by
  intro Ahat Chat bhat M r yStarX
  have hMsym : Mᵀ = M := hM.isHermitian.eq
  have hMdet : IsUnit M.det := by
    rcases hM.isUnit with ⟨u, hu⟩
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ one_ne_zero (α := ℝ) ?_
    have h1 : ((u * u⁻¹ : Matrix (Fin d) (Fin d) ℝ)).det = 1 := by simp
    rw [hu, Matrix.det_mul, h0, zero_mul] at h1
    exact h1.symm
  have hMy : M *ᵥ yStarX.ofLp = -r.ofLp := by
    change M *ᵥ (-(M⁻¹ *ᵥ r.ofLp)) = -r.ofLp
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet,
      Matrix.one_mulVec]
  have hy_sub : (y - yStarX).ofLp = y.ofLp - yStarX.ofLp := rfl
  have hr_ofLp : r.ofLp = Ahat *ᵥ x.ofLp - bhat.ofLp := rfl
  have hcross : yStarX.ofLp ⬝ᵥ (M *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (M *ᵥ yStarX.ofLp) := by
    calc yStarX.ofLp ⬝ᵥ (M *ᵥ y.ofLp)
        = (yStarX.ofLp ᵥ* M) ⬝ᵥ y.ofLp := Matrix.dotProduct_mulVec yStarX.ofLp M y.ofLp
      _ = (Mᵀ *ᵥ yStarX.ofLp) ⬝ᵥ y.ofLp := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ yStarX.ofLp) ⬝ᵥ y.ofLp := by rw [hMsym]
      _ = y.ofLp ⬝ᵥ (M *ᵥ yStarX.ofLp) := dotProduct_comm _ _
  have hquad : (y - yStarX).ofLp ⬝ᵥ (M *ᵥ (y - yStarX).ofLp) =
      y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) + 2 * (y.ofLp ⬝ᵥ r.ofLp) + r.ofLp ⬝ᵥ (M⁻¹ *ᵥ r.ofLp) := by
    rw [hy_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, hMy,
      dotProduct_neg]
    have hdiag : yStarX.ofLp ⬝ᵥ (-r.ofLp) = r.ofLp ⬝ᵥ (M⁻¹ *ᵥ r.ofLp) := by
      change (-(M⁻¹ *ᵥ r.ofLp)) ⬝ᵥ (-r.ofLp) = r.ofLp ⬝ᵥ (M⁻¹ *ᵥ r.ofLp)
      rw [neg_dotProduct_neg, dotProduct_comm]
    rw [hdiag]
    ring
  have hb_dot : ⟪y, bhat⟫_ℝ = y.ofLp ⬝ᵥ bhat.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simp only [emMspbeSaddleComp_apply, emMspbePrimalObj_def, inner_toLp_eq_dotProduct, hb_dot]
  change (ρ / 2) * ‖x‖ ^ 2 - y.ofLp ⬝ᵥ (Ahat *ᵥ x.ofLp) -
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) + y.ofLp ⬝ᵥ bhat.ofLp =
    (1 / 2 : ℝ) * (r.ofLp ⬝ᵥ (M⁻¹ *ᵥ r.ofLp)) + (ρ / 2) * ‖x‖ ^ 2 -
      (1 / 2 : ℝ) * ((y - yStarX).ofLp ⬝ᵥ (M *ᵥ (y - yStarX).ofLp))
  rw [hquad, hr_ofLp, dotProduct_sub]
  ring

/-- Primal-dual equivalence between the regularized EM-MSPBE problem `\eqref{prob:primal}` and
the saddle-point problem `\eqref{prob:saddle}` (`psaga.tex:499-515`):
`(xStar, yStar)` is a global saddle point of the averaged saddle objective if and only if
`xStar` globally minimizes `emMspbePrimalObj ρ lam A C b` and
`yStar = -(Chat + lam • 1)⁻¹ *ᵥ (Ahat *ᵥ xStar - bhat)`. -/
theorem emMspbe_isSaddlePointOn_iff_isMinOn {n d : ℕ} (hn : 0 < n) {ρ lam : ℝ} (hρ : 0 ≤ ρ)
    (A C : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    (hM : (((n : ℝ)⁻¹ • ∑ i : Fin n, C i) + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef)
    (xStar yStar : EuclideanSpace ℝ (Fin d)) :
    let Ahat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
    let Chat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, C i
    let bhat : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, b i
    let rStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Ahat *ᵥ xStar.ofLp) - bhat
    IsSaddlePointOn Set.univ Set.univ
        (saddleAvgObj (fun i ↦ emMspbeSaddleComp ρ lam (A i) (C i) (b i))) xStar yStar ↔
      IsMinOn (emMspbePrimalObj ρ lam A C b) Set.univ xStar ∧
        yStar = -WithLp.toLp 2 ((Chat + lam • 1)⁻¹ *ᵥ rStar.ofLp) := by
  intro Ahat Chat bhat rStar
  let M : Matrix (Fin d) (Fin d) ℝ := Chat + lam • 1
  let yOpt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    -WithLp.toLp 2 (M⁻¹ *ᵥ (WithLp.toLp 2 (Ahat *ᵥ x.ofLp) - bhat).ofLp)
  have havg : saddleAvgObj (fun i ↦ emMspbeSaddleComp ρ lam (A i) (C i) (b i)) =
      emMspbeSaddleComp ρ lam Ahat Chat bhat := by
    ext x y
    exact emMspbe_saddleAvgObj_eq hn ρ lam A C b x y
  rw [havg, isSaddlePointOn_univ_iff, isMinOn_univ_iff, isMaxOn_univ_iff, isMinOn_univ_iff]
  have hmax_iff : (∀ y : EuclideanSpace ℝ (Fin d),
      emMspbeSaddleComp ρ lam Ahat Chat bhat xStar y ≤
        emMspbeSaddleComp ρ lam Ahat Chat bhat xStar yStar) ↔ yStar = yOpt xStar := by
    constructor
    · intro hmax
      have hle := hmax (yOpt xStar)
      rw [emMspbe_saddleComp_eq_primalObj_sub ρ lam A C b hM xStar (yOpt xStar),
        emMspbe_saddleComp_eq_primalObj_sub ρ lam A C b hM xStar yStar] at hle
      dsimp only [Ahat, Chat, bhat, M, rStar, yOpt] at hle
      simp only [sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
        sub_zero, inner_toLp_eq_dotProduct] at hle
      by_contra hne
      have hv_ne : (yStar - yOpt xStar).ofLp ≠ 0 := by
        intro hzero
        exact hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 hzero))
      have hpos := posDef_dotProduct_mulVec_pos hM hv_ne
      linarith
    · intro hy y
      rw [hy, emMspbe_saddleComp_eq_primalObj_sub ρ lam A C b hM xStar y,
        emMspbe_saddleComp_eq_primalObj_sub ρ lam A C b hM xStar (yOpt xStar)]
      dsimp only [Ahat, Chat, bhat, M, rStar, yOpt]
      simp only [sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
        sub_zero, inner_toLp_eq_dotProduct]
      have hnn := posDef_dotProduct_mulVec_nonneg hM (y - yOpt xStar).ofLp
      linarith
  constructor
  · rintro ⟨hmin_x, hmax_y⟩
    have hyStar : yStar = yOpt xStar := hmax_iff.mp hmax_y
    refine ⟨fun x ↦ ?_, hyStar⟩
    have h1 := hmin_x x
    rw [hyStar, emMspbe_saddleComp_eq_primalObj_sub ρ lam A C b hM xStar (yOpt xStar),
      emMspbe_saddleComp_eq_primalObj_sub ρ lam A C b hM x (yOpt xStar)] at h1
    dsimp only [Ahat, Chat, bhat, M, rStar, yOpt] at h1
    simp only [sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
      sub_zero, inner_toLp_eq_dotProduct] at h1
    have hnn := posDef_dotProduct_mulVec_nonneg hM (yOpt xStar - yOpt x).ofLp
    linarith
  · rintro ⟨hmin_l, hyStar⟩
    refine ⟨fun x ↦ ?_, hmax_iff.mpr hyStar⟩
    have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := hM.inv.isHermitian.eq
    set dx : EuclideanSpace ℝ (Fin d) := x - xStar
    have h_quad_expand : ∀ t : ℝ,
        emMspbePrimalObj ρ lam A C b (xStar + t • dx) - emMspbePrimalObj ρ lam A C b xStar =
          t * (ρ * ⟪xStar, dx⟫_ℝ - ⟪yStar, WithLp.toLp 2 (Ahat *ᵥ dx.ofLp)⟫_ℝ) +
            t ^ 2 * ((1 / 2 : ℝ) * ((Ahat *ᵥ dx.ofLp) ⬝ᵥ (M⁻¹ *ᵥ (Ahat *ᵥ dx.ofLp))) +
              (ρ / 2) * ‖dx‖ ^ 2) := by
      intro t
      have hr_t : (WithLp.toLp 2 (Ahat *ᵥ (xStar + t • dx).ofLp) - bhat).ofLp =
          rStar.ofLp + t • (Ahat *ᵥ dx.ofLp) := by
        change Ahat *ᵥ (xStar.ofLp + t • dx.ofLp) - bhat.ofLp =
          (Ahat *ᵥ xStar.ofLp - bhat.ofLp) + t • (Ahat *ᵥ dx.ofLp)
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        abel
      have hcross_r : (Ahat *ᵥ dx.ofLp) ⬝ᵥ (M⁻¹ *ᵥ rStar.ofLp) =
          rStar.ofLp ⬝ᵥ (M⁻¹ *ᵥ (Ahat *ᵥ dx.ofLp)) := by
        calc (Ahat *ᵥ dx.ofLp) ⬝ᵥ (M⁻¹ *ᵥ rStar.ofLp)
            = ((Ahat *ᵥ dx.ofLp) ᵥ* M⁻¹) ⬝ᵥ rStar.ofLp :=
                Matrix.dotProduct_mulVec _ _ _
          _ = ((M⁻¹)ᵀ *ᵥ (Ahat *ᵥ dx.ofLp)) ⬝ᵥ rStar.ofLp := by rw [Matrix.mulVec_transpose]
          _ = (M⁻¹ *ᵥ (Ahat *ᵥ dx.ofLp)) ⬝ᵥ rStar.ofLp := by rw [hMinv_sym]
          _ = rStar.ofLp ⬝ᵥ (M⁻¹ *ᵥ (Ahat *ᵥ dx.ofLp)) := dotProduct_comm _ _
      have hy_inner : ⟪yStar, WithLp.toLp 2 (Ahat *ᵥ dx.ofLp)⟫_ℝ =
          -((Ahat *ᵥ dx.ofLp) ⬝ᵥ (M⁻¹ *ᵥ rStar.ofLp)) := by
        rw [hyStar, inner_neg_left, inner_toLp_eq_dotProduct, dotProduct_comm]
      have hnorm_t : ‖xStar + t • dx‖ ^ 2 =
          ‖xStar‖ ^ 2 + 2 * t * ⟪xStar, dx⟫_ℝ + t ^ 2 * ‖dx‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
        ring
      simp only [inner_toLp_eq_dotProduct] at hy_inner
      simp only [emMspbePrimalObj_def, inner_toLp_eq_dotProduct]
      dsimp only [Ahat, Chat, bhat, M, rStar] at hr_t hcross_r hy_inner ⊢
      rw [hr_t]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross_r, hy_inner, hnorm_t]
      ring
    set L₁ : ℝ := ρ * ⟪xStar, dx⟫_ℝ - ⟪yStar, WithLp.toLp 2 (Ahat *ᵥ dx.ofLp)⟫_ℝ
    set Q₂ : ℝ := (1 / 2 : ℝ) * ((Ahat *ᵥ dx.ofLp) ⬝ᵥ (M⁻¹ *ᵥ (Ahat *ᵥ dx.ofLp))) +
      (ρ / 2) * ‖dx‖ ^ 2
    have hL1_zero : L₁ = 0 := by
      by_contra hne
      have hQ2_nn : 0 ≤ Q₂ := by
        have h1 := posDef_dotProduct_mulVec_nonneg hM.inv (Ahat *ᵥ dx.ofLp)
        have h2 : 0 ≤ (ρ / 2) * ‖dx‖ ^ 2 := by positivity
        dsimp only [Q₂]
        linarith
      by_cases hL1_pos : 0 < L₁
      · set t : ℝ := -L₁ / (2 * (Q₂ + 1))
        have hmin_t := hmin_l (xStar + t • dx)
        have hexp := h_quad_expand t
        have hquad_neg : t * L₁ + t ^ 2 * Q₂ < 0 := by
          have h1 : t * L₁ + t ^ 2 * (Q₂ + 1) = -L₁ ^ 2 / (4 * (Q₂ + 1)) := by
            dsimp only [t]
            field_simp [show Q₂ + 1 ≠ 0 by linarith]
            ring
          rw [neg_div] at h1
          have h2 : 0 < L₁ ^ 2 / (4 * (Q₂ + 1)) := div_pos (sq_pos_of_pos hL1_pos) (by linarith)
          have h3 : t * L₁ + t ^ 2 * (Q₂ + 1) = (t * L₁ + t ^ 2 * Q₂) + t ^ 2 := by ring
          have h4 : 0 ≤ t ^ 2 := sq_nonneg t
          linarith
        linarith
      · have hL1_neg : L₁ < 0 := lt_of_le_of_ne (not_lt.mp hL1_pos) hne
        set t : ℝ := -L₁ / (2 * (Q₂ + 1))
        have hmin_t := hmin_l (xStar + t • dx)
        have hexp := h_quad_expand t
        have hquad_neg : t * L₁ + t ^ 2 * Q₂ < 0 := by
          have h1 : t * L₁ + t ^ 2 * (Q₂ + 1) = -L₁ ^ 2 / (4 * (Q₂ + 1)) := by
            dsimp only [t]
            field_simp [show Q₂ + 1 ≠ 0 by linarith]
            ring
          rw [neg_div] at h1
          have h2 : 0 < L₁ ^ 2 / (4 * (Q₂ + 1)) := div_pos (sq_pos_of_neg hL1_neg) (by linarith)
          have h3 : t * L₁ + t ^ 2 * (Q₂ + 1) = (t * L₁ + t ^ 2 * Q₂) + t ^ 2 := by ring
          have h4 : 0 ≤ t ^ 2 := sq_nonneg t
          linarith
        linarith
    have hx_eq : x = xStar + dx := by dsimp only [dx]; abel
    have hdiff_x : emMspbeSaddleComp ρ lam Ahat Chat bhat x yStar -
        emMspbeSaddleComp ρ lam Ahat Chat bhat xStar yStar =
        L₁ + (ρ / 2) * ‖dx‖ ^ 2 := by
      rw [hx_eq]
      simp only [emMspbeSaddleComp_apply]
      have hnorm_1 : ‖xStar + dx‖ ^ 2 = ‖xStar‖ ^ 2 + 2 * ⟪xStar, dx⟫_ℝ + ‖dx‖ ^ 2 :=
        norm_add_sq_real xStar dx
      have hlin_1 : ⟪yStar, WithLp.toLp 2 (Ahat *ᵥ (xStar + dx).ofLp)⟫_ℝ =
          ⟪yStar, WithLp.toLp 2 (Ahat *ᵥ xStar.ofLp)⟫_ℝ +
            ⟪yStar, WithLp.toLp 2 (Ahat *ᵥ dx.ofLp)⟫_ℝ := by
        rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add, inner_add_right]
      rw [hnorm_1, hlin_1]
      dsimp only [L₁]
      ring
    have hnn : 0 ≤ (ρ / 2) * ‖dx‖ ^ 2 := by positivity
    linarith

end PrimalSaddleEquiv

/-! ### Part 2: Partial Gradients, Strong Convexity-Concavity, and Point-SAGA Convergence -/

section RegularityAndConvergence

/-- Partial gradient `∇_x f_i(x, y) = ρ • x - A_iᵀ *ᵥ y` of `emMspbeSaddleComp`. -/
def emMspbeGradX {d : ℕ} (ρ : ℝ) (Ai : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ρ • x - WithLp.toLp 2 (Aiᵀ *ᵥ y.ofLp)

/-- Definitional unfolding of `emMspbeGradX`. -/
theorem emMspbeGradX_def {d : ℕ} (ρ : ℝ) (Ai : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeGradX ρ Ai x y = ρ • x - WithLp.toLp 2 (Aiᵀ *ᵥ y.ofLp) := by rfl

/-- Pointwise evaluation of `emMspbeGradX`. -/
@[simp, grind =]
theorem emMspbeGradX_apply {d : ℕ} (ρ : ℝ) (Ai : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeGradX ρ Ai x y = ρ • x - WithLp.toLp 2 (Aiᵀ *ᵥ y.ofLp) := by rfl

/-- Partial gradient `∇_y f_i(x, y) = -A_i *ᵥ x - (C_i + lam • 1) *ᵥ y + b_i` of
`emMspbeSaddleComp` (for symmetric `C_i`). -/
def emMspbeGradY {d : ℕ} (lam : ℝ) (Ai Ci : Matrix (Fin d) (Fin d) ℝ)
    (bi : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -WithLp.toLp 2 (Ai *ᵥ x.ofLp) - WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y.ofLp) + bi

/-- Definitional unfolding of `emMspbeGradY`. -/
theorem emMspbeGradY_def {d : ℕ} (lam : ℝ) (Ai Ci : Matrix (Fin d) (Fin d) ℝ)
    (bi : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeGradY lam Ai Ci bi x y =
      -WithLp.toLp 2 (Ai *ᵥ x.ofLp) - WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y.ofLp) + bi := by rfl

/-- Pointwise evaluation of `emMspbeGradY`. -/
@[simp, grind =]
theorem emMspbeGradY_apply {d : ℕ} (lam : ℝ) (Ai Ci : Matrix (Fin d) (Fin d) ℝ)
    (bi : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeGradY lam Ai Ci bi x y =
      -WithLp.toLp 2 (Ai *ᵥ x.ofLp) - WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y.ofLp) + bi := by rfl

private def mulVecCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
      map_add' := fun u v ↦ by
        simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by
        simp [Matrix.mulVec_smul] }

@[simp]
private lemma mulVecCLM_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    mulVecCLM M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl

private lemma hasFDerivAt_norm_sq_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ dx : E, ‖x + dx‖ ^ 2 - ‖x‖ ^ 2 - (2 • innerSL ℝ x) dx = ‖dx‖ ^ 2 := by
    intro dx
    rw [norm_add_sq_real, smul_apply, innerSL_apply_apply, nsmul_eq_mul]
    push_cast
    ring
  simp_rw [hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c, hc, fun dx hdx ↦ ?_⟩
  rw [dist_zero_right] at hdx
  rw [Real.norm_eq_abs, abs_sq, sq]
  exact mul_le_mul_of_nonneg_right hdx.le (norm_nonneg dx)

private lemma hasFDerivAt_quad_form_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E)
    (hTsym : ∀ u v : E, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ) (y : E) :
    HasFDerivAt (fun y' : E ↦ (1 / 2 : ℝ) * ⟪y', T y'⟫_ℝ) (innerSL ℝ (T y)) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ dy : E,
      (1 / 2 : ℝ) * ⟪y + dy, T (y + dy)⟫_ℝ - (1 / 2 : ℝ) * ⟪y, T y⟫_ℝ -
        (innerSL ℝ (T y)) dy = (1 / 2 : ℝ) * ⟪dy, T dy⟫_ℝ := by
    intro dy
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hTsym y dy,
      innerSL_apply_apply]
    rw [real_inner_comm dy (T y)]
    ring
  simp_rw [hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hT : ‖T‖ = 0
  · filter_upwards with dy
    have h1 : ‖(1 / 2 : ℝ) * ⟪dy, T dy⟫_ℝ‖ ≤ (1 / 2 : ℝ) * (‖dy‖ * (‖T‖ * ‖dy‖)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (abs_real_inner_le_norm dy (T dy)).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm dy) (norm_nonneg dy))
    rw [hT] at h1
    have hnn : 0 ≤ c * ‖dy‖ := mul_nonneg hc.le (norm_nonneg dy)
    linarith
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    rw [Metric.eventually_nhds_iff]
    refine ⟨2 * c / ‖T‖, by positivity, fun dy hdy ↦ ?_⟩
    rw [dist_zero_right] at hdy
    have h1 : ‖(1 / 2 : ℝ) * ⟪dy, T dy⟫_ℝ‖ ≤ (1 / 2 : ℝ) * ‖T‖ * ‖dy‖ * ‖dy‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h2 := (abs_real_inner_le_norm dy (T dy)).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm dy) (norm_nonneg dy))
      nlinarith [norm_nonneg dy]
    have h3 : (1 / 2 : ℝ) * ‖T‖ * ‖dy‖ ≤ c := by
      have h4 := mul_le_mul_of_nonneg_left hdy.le (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖T‖)
      have h5 : (1 / 2 : ℝ) * ‖T‖ * (2 * c / ‖T‖) = c := by field_simp [hT]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg dy))

/-- `emMspbeGradX ρ Ai x y` is the exact Fréchet/Hilbert gradient of
`x' ↦ emMspbeSaddleComp ... x' y`. -/
theorem emMspbeSaddleComp_hasGradientAt_fst {d : ℕ} (ρ lam : ℝ)
    (Ai Ci : Matrix (Fin d) (Fin d) ℝ) (bi : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun x' ↦ emMspbeSaddleComp ρ lam Ai Ci bi x' y)
      (emMspbeGradX ρ Ai x y) x := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hnorm : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ (ρ / 2) * ‖x'‖ ^ 2)
      ((ρ / 2) • (2 • innerSL ℝ x)) x :=
    (hasFDerivAt_norm_sq_hilbert x).const_smul (ρ / 2)
  have hlin : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ ⟪y, mulVecCLM Ai x'⟫_ℝ)
      ((innerSL ℝ y).comp (mulVecCLM Ai)) x :=
    ((innerSL ℝ y).comp (mulVecCLM Ai)).hasFDerivAt
  have hconst : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y.ofLp)⟫_ℝ) 0 x :=
    hasFDerivAt_const (𝕜 := ℝ) _ x
  have hconst2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ ⟪y, bi⟫_ℝ) 0 x :=
    hasFDerivAt_const (𝕜 := ℝ) _ x
  have htot := ((hnorm.sub hlin).sub hconst).add hconst2
  refine htot.congr_fderiv ?_
  ext dx
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    mulVecCLM_apply, smul_eq_mul, nsmul_eq_mul, sub_zero, add_zero, emMspbeGradX_apply]
  push_cast
  rw [inner_sub_left, real_inner_smul_left]
  simp only [real_inner_comm (x := dx), inner_toLp_eq_dotProduct]
  have hadj : y.ofLp ⬝ᵥ (Ai *ᵥ dx.ofLp) = dx.ofLp ⬝ᵥ (Aiᵀ *ᵥ y.ofLp) := by
    calc y.ofLp ⬝ᵥ (Ai *ᵥ dx.ofLp)
        = (y.ofLp ᵥ* Ai) ⬝ᵥ dx.ofLp := Matrix.dotProduct_mulVec y.ofLp Ai dx.ofLp
      _ = (Aiᵀ *ᵥ y.ofLp) ⬝ᵥ dx.ofLp := by rw [Matrix.mulVec_transpose]
      _ = dx.ofLp ⬝ᵥ (Aiᵀ *ᵥ y.ofLp) := dotProduct_comm _ _
  rw [hadj]
  ring

/-- `emMspbeGradY lam Ai Ci bi x y` is the exact Hilbert gradient of
`y' ↦ emMspbeSaddleComp ... x y'` whenever `Ciᵀ = Ci`. -/
theorem emMspbeSaddleComp_hasGradientAt_snd {d : ℕ} (ρ lam : ℝ)
    {Ai Ci : Matrix (Fin d) (Fin d) ℝ} (hCi : Ciᵀ = Ci) (bi : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y' ↦ emMspbeSaddleComp ρ lam Ai Ci bi x y')
      (emMspbeGradY lam Ai Ci bi x y) y := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  let M : Matrix (Fin d) (Fin d) ℝ := Ci + lam • 1
  have hMsym : Mᵀ = M := by
    dsimp only [M]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hCi]
  have hTsym : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪u, mulVecCLM M v⟫_ℝ = ⟪mulVecCLM M u, v⟫_ℝ := by
    intro u v
    simp only [mulVecCLM_apply, inner_toLp_eq_dotProduct]
    calc u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)
        = (u.ofLp ᵥ* M) ⬝ᵥ v.ofLp := Matrix.dotProduct_mulVec u.ofLp M v.ofLp
      _ = (Mᵀ *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [hMsym]
      _ = v.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := dotProduct_comm _ _
  have hc1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ (ρ / 2) * ‖x‖ ^ 2) 0 y :=
    hasFDerivAt_const (𝕜 := ℝ) _ y
  have hlin1 : HasFDerivAt
      (fun y' : EuclideanSpace ℝ (Fin d) ↦ ⟪y', WithLp.toLp 2 (Ai *ᵥ x.ofLp)⟫_ℝ)
      (innerSL ℝ (WithLp.toLp 2 (Ai *ᵥ x.ofLp))) y := by
    have h1 : (fun y' : EuclideanSpace ℝ (Fin d) ↦ ⟪y', WithLp.toLp 2 (Ai *ᵥ x.ofLp)⟫_ℝ) =
        ⇑(innerSL ℝ (WithLp.toLp 2 (Ai *ᵥ x.ofLp))) := by
      ext y'
      simp [real_inner_comm]
    rw [h1]
    exact (innerSL ℝ (WithLp.toLp 2 (Ai *ᵥ x.ofLp))).hasFDerivAt
  have hquad : HasFDerivAt
      (fun y' : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪y', mulVecCLM M y'⟫_ℝ)
      (innerSL ℝ (mulVecCLM M y)) y :=
    hasFDerivAt_quad_form_hilbert (mulVecCLM M) hTsym y
  have hlin2 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ ⟪y', bi⟫_ℝ) (innerSL ℝ bi) y := by
    have h1 : (fun y' : EuclideanSpace ℝ (Fin d) ↦ ⟪y', bi⟫_ℝ) = ⇑(innerSL ℝ bi) := by
      ext y'
      simp [real_inner_comm]
    rw [h1]
    exact (innerSL ℝ bi).hasFDerivAt
  have htot := ((hc1.sub hlin1).sub hquad).add hlin2
  refine htot.congr_fderiv ?_
  ext dy
  simp only [add_apply, sub_apply, neg_apply, innerSL_apply_apply, mulVecCLM_apply,
    zero_sub, emMspbeGradY_apply]
  rw [inner_add_left, inner_sub_left, inner_neg_left]

/-- `emMspbeSaddleComp ρ lam Ai Ci bi` is `ρ`-strongly convex in `x` on `Set.univ`. -/
theorem emMspbeSaddleComp_strongConvexOn {d : ℕ} (ρ lam : ℝ)
    (Ai Ci : Matrix (Fin d) (Fin d) ℝ) (bi : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ ρ (fun x ↦ emMspbeSaddleComp ρ lam Ai Ci bi x y) := by
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt
    (f' := fun x ↦ innerSL ℝ (emMspbeGradX ρ Ai x y)) convex_univ
    (fun x _ ↦
      (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (emMspbeSaddleComp_hasGradientAt_fst ρ lam Ai Ci bi x y)).hasFDerivWithinAt)]
  intro x₁ _ x₂ _
  simp only [sub_apply, innerSL_apply_apply, emMspbeGradX_apply]
  rw [← inner_sub_left]
  have hsub : (ρ • x₁ - WithLp.toLp 2 (Aiᵀ *ᵥ y.ofLp)) -
      (ρ • x₂ - WithLp.toLp 2 (Aiᵀ *ᵥ y.ofLp)) = ρ • (x₁ - x₂) := by
    module
  rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- `emMspbeSaddleComp ρ lam Ai Ci bi` is `lam`-strongly concave in `y` on `Set.univ` whenever
`Ci` is positive semidefinite. -/
theorem emMspbeSaddleComp_strongConcaveOn {d : ℕ} (ρ lam : ℝ)
    (Ai : Matrix (Fin d) (Fin d) ℝ) {Ci : Matrix (Fin d) (Fin d) ℝ} (hCi : Ci.PosSemidef)
    (bi : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    StrongConcaveOn Set.univ lam (fun y ↦ emMspbeSaddleComp ρ lam Ai Ci bi x y) := by
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg,
    strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt
      (f' := fun y ↦ innerSL ℝ (-emMspbeGradY lam Ai Ci bi x y)) convex_univ]
  · intro y₁ _ y₂ _
    simp only [sub_apply, innerSL_apply_apply, emMspbeGradY_apply]
    rw [← inner_sub_left]
    have hsub : (-(-WithLp.toLp 2 (Ai *ᵥ x.ofLp) -
          WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y₁.ofLp) + bi)) -
        (-(-WithLp.toLp 2 (Ai *ᵥ x.ofLp) -
          WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y₂.ofLp) + bi)) =
        WithLp.toLp 2 ((Ci + lam • 1) *ᵥ (y₁ - y₂).ofLp) := by
      have hlin : WithLp.toLp 2 ((Ci + lam • 1) *ᵥ (y₁ - y₂).ofLp) =
          WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y₁.ofLp) -
            WithLp.toLp 2 ((Ci + lam • 1) *ᵥ y₂.ofLp) := by
        rw [WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]
      rw [hlin]
      module
    rw [hsub, inner_toLp_eq_dotProduct, WithLp.ofLp_toLp, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (Ci *ᵥ (y₁ - y₂).ofLp) (y₁ - y₂).ofLp]
    have hinner_sq : (y₁ - y₂).ofLp ⬝ᵥ (y₁ - y₂).ofLp = ‖y₁ - y₂‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    have hnn := posSemidef_dotProduct_mulVec_nonneg hCi (y₁ - y₂).ofLp
    rw [hinner_sq]
    linarith
  · intro y _
    have hn : HasFDerivAt (fun y' ↦ -emMspbeSaddleComp ρ lam Ai Ci bi x y')
        (-innerSL ℝ (emMspbeGradY lam Ai Ci bi x y)) y :=
      (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (emMspbeSaddleComp_hasGradientAt_snd ρ lam hCi.isHermitian.eq bi x y)).neg
    rw [← map_neg] at hn
    exact hn.hasFDerivWithinAt

/-- Global Lipschitz continuity of `saddleGradOp (emMspbeGradX ρ Ai) (emMspbeGradY lam Ai Ci bi)`
with an explicit strictly positive constant `L > 0`. -/
theorem emMspbeSaddleComp_gradOp_lipschitz {d : ℕ} (ρ lam : ℝ)
    (Ai Ci : Matrix (Fin d) (Fin d) ℝ) (bi : EuclideanSpace ℝ (Fin d)) :
    ∃ L > 0, ∀ z₁ z₂ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖Optimization.saddleGradOp (emMspbeGradX ρ Ai) (emMspbeGradY lam Ai Ci bi) z₁ -
        Optimization.saddleGradOp (emMspbeGradX ρ Ai) (emMspbeGradY lam Ai Ci bi) z₂‖ ≤
        L * ‖z₁ - z₂‖ := by
  let Tlin : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun w ↦
        WithLp.toLp 2
          (ρ • w.fst - WithLp.toLp 2 (Aiᵀ *ᵥ w.snd.ofLp),
           WithLp.toLp 2 (Ai *ᵥ w.fst.ofLp) + WithLp.toLp 2 ((Ci + lam • 1) *ᵥ w.snd.ofLp))
      map_add' := fun w₁ w₂ ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · change ρ • (w₁.fst + w₂.fst) - WithLp.toLp 2 (Aiᵀ *ᵥ (w₁.snd + w₂.snd).ofLp) =
            (ρ • w₁.fst - WithLp.toLp 2 (Aiᵀ *ᵥ w₁.snd.ofLp)) +
              (ρ • w₂.fst - WithLp.toLp 2 (Aiᵀ *ᵥ w₂.snd.ofLp))
          rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
          module
        · change WithLp.toLp 2 (Ai *ᵥ (w₁.fst + w₂.fst).ofLp) +
              WithLp.toLp 2 ((Ci + lam • 1) *ᵥ (w₁.snd + w₂.snd).ofLp) =
            (WithLp.toLp 2 (Ai *ᵥ w₁.fst.ofLp) +
              WithLp.toLp 2 ((Ci + lam • 1) *ᵥ w₁.snd.ofLp)) +
              (WithLp.toLp 2 (Ai *ᵥ w₂.fst.ofLp) +
                WithLp.toLp 2 ((Ci + lam • 1) *ᵥ w₂.snd.ofLp))
          rw [WithLp.ofLp_add, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_add,
            WithLp.toLp_add, WithLp.toLp_add]
          module
      map_smul' := fun c w ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · change ρ • (c • w.fst) - WithLp.toLp 2 (Aiᵀ *ᵥ (c • w.snd).ofLp) =
            c • (ρ • w.fst - WithLp.toLp 2 (Aiᵀ *ᵥ w.snd.ofLp))
          rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
          module
        · change WithLp.toLp 2 (Ai *ᵥ (c • w.fst).ofLp) +
              WithLp.toLp 2 ((Ci + lam • 1) *ᵥ (c • w.snd).ofLp) =
            c • (WithLp.toLp 2 (Ai *ᵥ w.fst.ofLp) +
              WithLp.toLp 2 ((Ci + lam • 1) *ᵥ w.snd.ofLp))
          rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            WithLp.toLp_smul, WithLp.toLp_smul]
          module }
  let T : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    LinearMap.toContinuousLinearMap Tlin
  refine ⟨‖T‖ + 1, by positivity, fun z₁ z₂ ↦ ?_⟩
  have hdiff : Optimization.saddleGradOp (emMspbeGradX ρ Ai) (emMspbeGradY lam Ai Ci bi) z₁ -
      Optimization.saddleGradOp (emMspbeGradX ρ Ai) (emMspbeGradY lam Ai Ci bi) z₂ =
      T (z₁ - z₂) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (emMspbeGradX ρ Ai z₁.fst z₁.snd - emMspbeGradX ρ Ai z₂.fst z₂.snd) =
        ρ • (z₁ - z₂).fst - WithLp.toLp 2 (Aiᵀ *ᵥ (z₁ - z₂).snd.ofLp)
      simp only [emMspbeGradX_apply, WithLp.sub_fst, WithLp.sub_snd]
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]
      module
    · change (-emMspbeGradY lam Ai Ci bi z₁.fst z₁.snd -
          -emMspbeGradY lam Ai Ci bi z₂.fst z₂.snd) =
        WithLp.toLp 2 (Ai *ᵥ (z₁ - z₂).fst.ofLp) +
          WithLp.toLp 2 ((Ci + lam • 1) *ᵥ (z₁ - z₂).snd.ofLp)
      simp only [emMspbeGradY_apply, WithLp.sub_fst, WithLp.sub_snd]
      rw [WithLp.ofLp_sub, WithLp.ofLp_sub, Matrix.mulVec_sub, Matrix.mulVec_sub,
        WithLp.toLp_sub, WithLp.toLp_sub]
      module
  rw [hdiff]
  calc ‖T (z₁ - z₂)‖ ≤ ‖T‖ * ‖z₁ - z₂‖ := T.le_opNorm (z₁ - z₂)
    _ ≤ (‖T‖ + 1) * ‖z₁ - z₂‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- Linear convergence of Point-SAGA (`cor_main`) on the regularized EM-MSPBE saddle-point
problem `\eqref{prob:saddle}` with strong convexity-concavity parameter `μ = min ρ lam`. -/
theorem emMspbe_pointSaga_cor_main {n d : ℕ} (hn : 0 < n) {ρ lam L : ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hL : 0 < L)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    {C : Fin n → Matrix (Fin d) (Fin d) ℝ} (hC : ∀ i, (C i).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    (hlip : ∀ j, ∀ z₁ z₂ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖Optimization.saddleGradOp (emMspbeGradX ρ (A j)) (emMspbeGradY lam (A j) (C j) (b j)) z₁ -
        Optimization.saddleGradOp (emMspbeGradX ρ (A j)) (emMspbeGradY lam (A j) (C j) (b j)) z₂‖ ≤
        L * ‖z₁ - z₂‖)
    {xStar yStar : EuclideanSpace ℝ (Fin d)}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ
      (saddleAvgObj (fun i ↦ emMspbeSaddleComp ρ lam (A i) (C i) (b i))) xStar yStar)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    let μ := min ρ lam
    let f := fun i ↦ emMspbeSaddleComp ρ lam (A i) (C i) (b i)
    let gx := fun i ↦ emMspbeGradX ρ (A i)
    let gy := fun i ↦ emMspbeGradY lam (A i) (C i) (b i)
    let γ := gamOpt n μ L
    let c := cOpt n μ γ
    let α := alphaOpt μ γ
    let zStar := WithLp.toLp 2 (xStar, yStar)
    ∫ ω, ‖(psagaState f gx gy γ z₀ k ω).1 - zStar‖ ^ 2 ∂psagaMeasure k n ≤
      α ^ k * (c * L ^ 2 + 1) * ‖z₀ - zStar‖ ^ 2 := by
  have hμ : 0 < min ρ lam := lt_min hρ hlam
  exact cor_main hn hμ hL
    (fun j y ↦ (emMspbeSaddleComp_strongConvexOn ρ lam (A j) (C j) (b j) y).mono (min_le_left _ _))
    (fun j x ↦ (emMspbeSaddleComp_strongConcaveOn ρ lam (A j) (hC j) (b j) x).mono
      (min_le_right _ _))
    (fun j x y ↦ emMspbeSaddleComp_hasGradientAt_fst ρ lam (A j) (C j) (b j) x y)
    (fun j x y ↦ emMspbeSaddleComp_hasGradientAt_snd ρ lam (hC j).isHermitian.eq (b j) x y)
    hlip hsaddle z₀ k

end RegularityAndConvergence

/-! ### Part 3: Closed-Form Proximal Operator, Woodbury Identity, and Appendix G Erratum -/

section ClosedFormProxAndWoodbury

open scoped ComplexOrder

/-- Repaired closed-form proximal operator of `emMspbeRankOneComp ρ lam z z' b` at step size `γ`
(`appendix.tex:433-462`), correcting the `z ↔ z'` swap in `appendix.tex:448-450`. -/
def emMspbeProxClosedForm {d : ℕ} (ρ lam γ : ℝ)
    (z z' b x y : EuclideanSpace ℝ (Fin d)) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  let θ := lam + γ⁻¹
  let α₀ := γ * ‖z'‖ ^ 2 / (γ * ρ + 1) + 1
  let w := b + γ⁻¹ • y - ((γ * ρ + 1)⁻¹ * ⟪z', x⟫_ℝ) • z
  let v := θ⁻¹ • w - (α₀ * ⟪z, w⟫_ℝ / (θ * (θ + α₀ * ‖z‖ ^ 2))) • z
  let u := (γ * ρ + 1)⁻¹ • ((γ * ⟪z, v⟫_ℝ) • z' + x)
  WithLp.toLp 2 (u, v)

/-- Definitional unfolding of `emMspbeProxClosedForm`. -/
theorem emMspbeProxClosedForm_def {d : ℕ} (ρ lam γ : ℝ)
    (z z' b x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeProxClosedForm ρ lam γ z z' b x y =
      let θ := lam + γ⁻¹
      let α₀ := γ * ‖z'‖ ^ 2 / (γ * ρ + 1) + 1
      let w := b + γ⁻¹ • y - ((γ * ρ + 1)⁻¹ * ⟪z', x⟫_ℝ) • z
      let v := θ⁻¹ • w - (α₀ * ⟪z, w⟫_ℝ / (θ * (θ + α₀ * ‖z‖ ^ 2))) • z
      let u := (γ * ρ + 1)⁻¹ • ((γ * ⟪z, v⟫_ℝ) • z' + x)
      WithLp.toLp 2 (u, v) := by rfl

private lemma vecMulVec_mulVec_toLp {d : ℕ} (a b v : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (Matrix.vecMulVec a.ofLp b.ofLp *ᵥ v.ofLp) = ⟪b, v⟫_ℝ • a := by
  refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  change (Matrix.vecMulVec a.ofLp b.ofLp *ᵥ v.ofLp) i = (⟪b, v⟫_ℝ • a).ofLp i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma vecMulVec_transpose_mulVec_toLp {d : ℕ} (a b v : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 ((Matrix.vecMulVec a.ofLp b.ofLp)ᵀ *ᵥ v.ofLp) = ⟪a, v⟫_ℝ • b := by
  have htr : (Matrix.vecMulVec a.ofLp b.ofLp)ᵀ = Matrix.vecMulVec b.ofLp a.ofLp := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  rw [htr]
  exact vecMulVec_mulVec_toLp b a v

/-- Exact agreement between `emMspbeProxClosedForm` and
`saddleProx (emMspbeRankOneComp ρ lam z z' b)` for all `0 < ρ`, `0 < lam`, and `0 < γ`. -/
theorem emMspbeProxClosedForm_eq_saddleProx {d : ℕ} {ρ lam γ : ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hγ : 0 < γ)
    (z z' b x y : EuclideanSpace ℝ (Fin d)) :
    emMspbeProxClosedForm ρ lam γ z z' b x y =
      saddleProx (emMspbeRankOneComp ρ lam z z' b) γ (WithLp.toLp 2 (x, y)) := by
  let Ai := Matrix.vecMulVec z.ofLp z'.ofLp
  let Ci := Matrix.vecMulVec z.ofLp z.ofLp
  have hCi : Ci.PosSemidef := by
    simpa [Ci, star_trivial] using Matrix.posSemidef_vecMulVec_self_star z.ofLp
  have hconv : ∀ v, ConvexOn ℝ Set.univ (fun u ↦ emMspbeRankOneComp ρ lam z z' b u v) :=
    fun v ↦ strongConvexOn_zero.mp
      ((emMspbeSaddleComp_strongConvexOn ρ lam Ai Ci b v).mono hρ.le)
  have hconc : ∀ u, ConcaveOn ℝ Set.univ (fun v ↦ emMspbeRankOneComp ρ lam z z' b u v) :=
    fun u ↦ strongConcaveOn_zero.mp
      ((emMspbeSaddleComp_strongConcaveOn ρ lam Ai hCi b u).mono hlam.le)
  rw [saddleProx_eq_iff_saddleGradOp hconv hconc
    (fun u v ↦ emMspbeSaddleComp_hasGradientAt_fst ρ lam Ai Ci b u v)
    (fun u v ↦ emMspbeSaddleComp_hasGradientAt_snd ρ lam (Ai := Ai) (Ci := Ci)
      hCi.isHermitian.eq b u v) hγ]
  rw [emMspbeProxClosedForm_def]
  dsimp only
  set θ : ℝ := lam + γ⁻¹
  set α₀ : ℝ := γ * ‖z'‖ ^ 2 / (γ * ρ + 1) + 1
  set w : EuclideanSpace ℝ (Fin d) := b + γ⁻¹ • y - ((γ * ρ + 1)⁻¹ * ⟪z', x⟫_ℝ) • z
  set v : EuclideanSpace ℝ (Fin d) :=
    θ⁻¹ • w - (α₀ * ⟪z, w⟫_ℝ / (θ * (θ + α₀ * ‖z‖ ^ 2))) • z
  set u : EuclideanSpace ℝ (Fin d) := (γ * ρ + 1)⁻¹ • ((γ * ⟪z, v⟫_ℝ) • z' + x)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hden_pos : 0 < θ + α₀ * ‖z‖ ^ 2 := by positivity
  have hγρ_pos : 0 < γ * ρ + 1 := by positivity
  have hzv : ⟪z, v⟫_ℝ = ⟪z, w⟫_ℝ / (θ + α₀ * ‖z‖ ^ 2) := by
    dsimp only [v]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hθ_pos.ne', hden_pos.ne']
    ring
  have hθv : θ • v + (α₀ * ⟪z, v⟫_ℝ) • z = w := by
    have hcoeff : θ * (α₀ * ⟪z, w⟫_ℝ / (θ * (θ + α₀ * ‖z‖ ^ 2))) =
        α₀ * (⟪z, w⟫_ℝ / (θ + α₀ * ‖z‖ ^ 2)) := by
      field_simp [hθ_pos.ne', hden_pos.ne']
    rw [hzv]
    dsimp only [v]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul, smul_smul, hcoeff]
    abel
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change u + γ • emMspbeGradX ρ Ai u v = x
    rw [emMspbeGradX_apply]
    have hAiT : WithLp.toLp 2 (Aiᵀ *ᵥ v.ofLp) = ⟪z, v⟫_ℝ • z' :=
      vecMulVec_transpose_mulVec_toLp z z' v
    rw [hAiT]
    have hstep1 : u + γ • (ρ • u - ⟪z, v⟫_ℝ • z') =
        (γ * ρ + 1) • u - (γ * ⟪z, v⟫_ℝ) • z' := by
      module
    rw [hstep1]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hγρ_pos.ne', one_smul]
    abel
  · change v + γ • (-emMspbeGradY lam Ai Ci b u v) = y
    rw [smul_neg, ← sub_eq_add_neg, emMspbeGradY_apply]
    have hAi : WithLp.toLp 2 (Ai *ᵥ u.ofLp) = ⟪z', u⟫_ℝ • z :=
      vecMulVec_mulVec_toLp z z' u
    have hCi_mul : WithLp.toLp 2 ((Ci + lam • 1) *ᵥ v.ofLp) = (⟪z, v⟫_ℝ • z) + lam • v := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_add,
        WithLp.toLp_smul, WithLp.toLp_ofLp]
      exact congrArg (· + lam • v) (vecMulVec_mulVec_toLp z z v)
    rw [hAi, hCi_mul]
    have hz'u : ⟪z', u⟫_ℝ = (γ * ρ + 1)⁻¹ * (γ * ⟪z, v⟫_ℝ * ‖z'‖ ^ 2 + ⟪z', x⟫_ℝ) := by
      dsimp only [u]
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hrel : (⟪z', u⟫_ℝ + ⟪z, v⟫_ℝ) • z + θ • v = b + γ⁻¹ • y := by
      have hcoeff : ⟪z', u⟫_ℝ + ⟪z, v⟫_ℝ =
          α₀ * ⟪z, v⟫_ℝ + (γ * ρ + 1)⁻¹ * ⟪z', x⟫_ℝ := by
        rw [hz'u]
        dsimp only [α₀]
        field_simp [hγρ_pos.ne']
        ring
      rw [hcoeff, add_smul]
      calc (α₀ * ⟪z, v⟫_ℝ) • z + ((γ * ρ + 1)⁻¹ * ⟪z', x⟫_ℝ) • z + θ • v
          = (θ • v + (α₀ * ⟪z, v⟫_ℝ) • z) + ((γ * ρ + 1)⁻¹ * ⟪z', x⟫_ℝ) • z := by abel
        _ = w + ((γ * ρ + 1)⁻¹ * ⟪z', x⟫_ℝ) • z := by rw [hθv]
        _ = b + γ⁻¹ • y := by dsimp only [w]; abel
    have hscaled : γ • ((⟪z', u⟫_ℝ + ⟪z, v⟫_ℝ) • z + θ • v) = γ • (b + γ⁻¹ • y) :=
      congrArg (γ • ·) hrel
    have hLHS : γ • ((⟪z', u⟫_ℝ + ⟪z, v⟫_ℝ) • z + θ • v) =
        v + γ • (⟪z', u⟫_ℝ • z + (⟪z, v⟫_ℝ • z + lam • v)) := by
      have hγθ : γ * θ = 1 + γ * lam := by
        dsimp only [θ]
        field_simp [hγ.ne']
        ring
      rw [smul_add, smul_smul, smul_smul, hγθ]
      module
    have hRHS : γ • (b + γ⁻¹ • y) = γ • b + y := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    rw [hLHS, hRHS] at hscaled
    have hsub_eq : v - γ • (-(⟪z', u⟫_ℝ • z) - (⟪z, v⟫_ℝ • z + lam • v) + b) =
        v + γ • (⟪z', u⟫_ℝ • z + (⟪z, v⟫_ℝ • z + lam • v)) - γ • b := by
      module
    rw [hsub_eq, hscaled]
    abel

/-- Woodbury matrix inversion identity (`appendix.tex:457-458`): for `0 < θ` and
`L : Matrix (Fin d) (Fin 2) ℝ`,
`(L * Lᵀ + θ • 1)⁻¹ = θ⁻¹ • 1 - (θ ^ 2)⁻¹ • (L * (1 + θ⁻¹ • (Lᵀ * L))⁻¹ * Lᵀ)`. -/
theorem emMspbe_woodbury_identity {d : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (L : Matrix (Fin d) (Fin 2) ℝ) :
    (L * Lᵀ + θ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      θ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) -
        (θ ^ 2)⁻¹ • (L * ((1 : Matrix (Fin 2) (Fin 2) ℝ) + θ⁻¹ • (Lᵀ * L))⁻¹ * Lᵀ) := by
  have hP : (θ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one (n := Fin d) (R := ℝ) |>.smul hθ
  have hW := hP.woodbury_inv_add_div_smul_self_mul_conjTranspose zero_lt_one zero_le_one L
  have hPinv : (θ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = θ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hθ.ne',
      one_smul]
  rw [add_comm, Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  simp only [RCLike.ofReal_one, div_one, one_smul, hPinv] at hW
  rw [hW]
  congr 1
  have hL1 : (θ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) * L = θ⁻¹ • L := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hL2 : Lᵀ * (θ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) * L = θ⁻¹ • (Lᵀ * L) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hL1, hL2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp [hθ.ne']

/-- Rank-two factorization (`appendix.tex:453`): the matrix inverted in the `v`-update equals
`L * Lᵀ + θ • 1` where `L : Matrix (Fin d) (Fin 2) ℝ` has columns
`(√γ * ‖z'‖ / √(γ * ρ + 1)) • z` and `z`. -/
theorem emMspbe_rankTwo_factor_eq {d : ℕ} {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (θ : ℝ)
    (z z' : EuclideanSpace ℝ (Fin d)) :
    let L : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun i j ↦
      if j = 0 then (Real.sqrt γ * ‖z'‖ / Real.sqrt (γ * ρ + 1)) * z.ofLp i else z.ofLp i
    L * Lᵀ + θ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (γ * ‖z'‖ ^ 2 / (γ * ρ + 1)) • Matrix.vecMulVec z.ofLp z.ofLp +
        Matrix.vecMulVec z.ofLp z.ofLp + θ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro L
  have hγρ_pos : 0 < γ * ρ + 1 := by positivity
  congr 1
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
    one_ne_zero, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, L, Matrix.of_apply]
  have hsq : (Real.sqrt γ * ‖z'‖ / Real.sqrt (γ * ρ + 1)) ^ 2 = γ * ‖z'‖ ^ 2 / (γ * ρ + 1) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hγ, Real.sq_sqrt hγρ_pos.le]
  calc (Real.sqrt γ * ‖z'‖ / Real.sqrt (γ * ρ + 1)) * z.ofLp i *
        ((Real.sqrt γ * ‖z'‖ / Real.sqrt (γ * ρ + 1)) * z.ofLp k) + z.ofLp i * z.ofLp k
      = (Real.sqrt γ * ‖z'‖ / Real.sqrt (γ * ρ + 1)) ^ 2 * (z.ofLp i * z.ofLp k) +
          z.ofLp i * z.ofLp k := by ring
    _ = γ * ‖z'‖ ^ 2 / (γ * ρ + 1) * (z.ofLp i * z.ofLp k) + z.ofLp i * z.ofLp k := by
          rw [hsq]

/-- Literal printed proximal update from `appendix.tex`
(lines 448–450), which swaps `z` and `z'`. -/
def emMspbeProxAppendixPrinted {d : ℕ} (ρ lam γ : ℝ)
    (z z' b x y : EuclideanSpace ℝ (Fin d)) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  let M : Matrix (Fin d) (Fin d) ℝ :=
    (γ * ‖z‖ ^ 2 / (γ * ρ + 1)) • Matrix.vecMulVec z'.ofLp z'.ofLp +
      Matrix.vecMulVec z.ofLp z.ofLp + (lam + γ⁻¹) • 1
  let w : EuclideanSpace ℝ (Fin d) :=
    b + γ⁻¹ • y - ((γ * ρ + 1)⁻¹ * ⟪z, x⟫_ℝ) • z'
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M⁻¹ *ᵥ w.ofLp)
  let u : EuclideanSpace ℝ (Fin d) :=
    (γ * ρ + 1)⁻¹ • ((γ * ⟪z', v⟫_ℝ) • z + x)
  WithLp.toLp 2 (u, v)

/-- Concrete `d = 2` counterexample to `appendix.tex:448-450`: for `z = (1, 0)`, `z' = (0, 1)`,
`ρ = lam = γ = 1`, `b = 0`, `x = (1, 0)`, `y = (0, 1)`, the printed formula
`emMspbeProxAppendixPrinted` disagrees with `saddleProx (emMspbeRankOneComp 1 1 z z' 0) 1 (x, y)`,
whereas `emMspbeProxClosedForm` equals it. -/
theorem emMspbe_prox_appendix_counterexample :
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 : ℝ), 0])
    let z' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(0 : ℝ), 1])
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 : ℝ), 0])
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(0 : ℝ), 1])
    emMspbeProxAppendixPrinted 1 1 1 z z' b x y ≠
        saddleProx (emMspbeRankOneComp 1 1 z z' b) 1 (WithLp.toLp 2 (x, y)) ∧
      emMspbeProxClosedForm 1 1 1 z z' b x y =
        saddleProx (emMspbeRankOneComp 1 1 z z' b) 1 (WithLp.toLp 2 (x, y)) := by
  intro z z' b x y
  have htrue : emMspbeProxClosedForm 1 1 1 z z' b x y =
      saddleProx (emMspbeRankOneComp 1 1 z z' b) 1 (WithLp.toLp 2 (x, y)) :=
    emMspbeProxClosedForm_eq_saddleProx zero_lt_one zero_lt_one zero_lt_one z z' b x y
  refine ⟨?_, htrue⟩
  rw [← htrue]
  intro heq
  have hv_eq : (emMspbeProxAppendixPrinted 1 1 1 z z' b x y).snd.ofLp 1 =
      (emMspbeProxClosedForm 1 1 1 z z' b x y).snd.ofLp 1 :=
    congrFun (congrArg WithLp.ofLp (congrArg Prod.snd (congrArg WithLp.ofLp heq))) 1
  have hz_norm : ‖z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hz'_norm : ‖z'‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z', PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hzx : ⟪z, x⟫_ℝ = 1 := by
    simp only [z, x, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hz'x : ⟪z', x⟫_ℝ = 0 := by
    simp only [z', x, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hM_eq : (1 * ‖z‖ ^ 2 / (1 * 1 + 1)) • Matrix.vecMulVec z'.ofLp z'.ofLp +
      Matrix.vecMulVec z.ofLp z.ofLp + (1 + (1 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![(3 : ℝ), 5 / 2] := by
    rw [hz_norm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z, z'] <;> norm_num
  have hMinv : (Matrix.diagonal ![(3 : ℝ), 5 / 2])⁻¹ = Matrix.diagonal ![(1 / 3 : ℝ), 2 / 5] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hprinted_val : (emMspbeProxAppendixPrinted 1 1 1 z z' b x y).snd.ofLp 1 = 1 / 5 := by
    dsimp only [emMspbeProxAppendixPrinted]
    rw [hM_eq, hMinv, hzx]
    simp [b, y, z', Matrix.mulVec_diagonal]
    norm_num
  have hclosed_val : (emMspbeProxClosedForm 1 1 1 z z' b x y).snd.ofLp 1 = 1 / 2 := by
    dsimp only [emMspbeProxClosedForm]
    rw [hz'_norm, hz_norm, hz'x]
    have hzw : ⟪z, b + (1 : ℝ)⁻¹ • y - (((1 : ℝ) * 1 + 1)⁻¹ * 0) • z⟫_ℝ = 0 := by
      simp [z, b, y, PiLp.inner_apply]
    rw [hzw]
    simp [b, y, z]
    norm_num
  linarith

end ClosedFormProxAndWoodbury

end Papers.arxiv_1909_06946

end

end
