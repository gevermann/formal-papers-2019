module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ma, Zhen Qian, "Statistical inference
   of probabilistic origin-destination demand using day-to-day traffic data", arXiv:1901.10068
   (v1), https://arxiv.org/abs/1901.10068, DOI: https://doi.org/10.1016/j.trc.2017.12.015.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_1901_10068.CongestedObservability
public import Papers.arxiv_1901_10068.LinkFlowMLE
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Positivity

/-!
# Observability, Statistical Risk Bounds, and Counterexamples (Proposition 9, Lemma 1)

Formalizes Section 4.3 (Proposition 9) and Appendix C (Eqs. (60)–(61), Lemma 1, and risk
bounds) of Ma and Qian, *"Statistical inference of probabilistic origin-destination demand using
day-to-day traffic data"* (`arXiv:1901.10068v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1901_10068.whitener`, `Papers.arxiv_1901_10068.posPart`,
  `Papers.arxiv_1901_10068.uncongestedGLSObj_eq_nnls_whitened`: whitening matrix
  $\hat{\Sigma}_x^{-1/2}$, coordinatewise nonnegative projection, and equivalence between Eq. (18)
  (Eq. (60)) and the whitened NNLS problem (Eq. (61)).
* `Papers.arxiv_1901_10068.lem_q_not_isPrimalOptimal_counterexample`,
  `Papers.arxiv_1901_10068.isPrimalOptimal_posPart_pinv_of_nonneg`,
  `Papers.arxiv_1901_10068.isPrimalOptimal_posPart_pinv_of_diagonal_gram`: counterexamples and
  sharp repairs for Lemma 1 (Eq. (64)) and the wide/tall pseudoinverse formulas (`SODE.tex:1237`).
* `Papers.arxiv_1901_10068.statRisk`,
  `Papers.arxiv_1901_10068.pro_better_counterexample_without_injective`: quadratic statistical
  risk and counterexamples showing Proposition 9 fails without injectivity of
  $\Delta^o \tilde{p}$ even when $\Delta^o$ has full row rank and $|K_q| \le |A^o|$.
* `Papers.arxiv_1901_10068.traOD_risk_bound`,
  `Papers.arxiv_1901_10068.clippedPinv_risk_bound`,
  `Papers.arxiv_1901_10068.pro_better_iid_gaussian_risk`,
  `Papers.arxiv_1901_10068.observabilityAndRisk_realizable_witness`: repaired $O(1/n)$ risk
  theorems for exact Eq. (18) NNLS, clipped Moore–Penrose, and GESTA-reduced Eq. (22)
  without historical prior, plus a concrete joint non-vacuity witness.

## Source correspondence

* `SODE.tex:762-765` (Section 4.3, Proposition 9): `statRisk`,
  `pro_better_counterexample_without_injective`, `traOD_risk_bound`, `pro_better_iid_gaussian_risk`.
* `SODE.tex:1198-1225` (Appendix C, Eqs. (60)–(61)): `whitener`,
  `uncongestedGLSObj_eq_nnls_whitened`, `isUncongestedGLSOpt_iff_nnls_whitened`.
* `SODE.tex:1228-1237` (Lemma 1, Eq. (64)): `posPart`,
  `lem_q_not_isPrimalOptimal_counterexample`, `isPrimalOptimal_posPart_pinv_of_nonneg`,
  `isPrimalOptimal_posPart_pinv_of_diagonal_gram`, `pinv_formula_wide_counterexample`.
* `SODE.tex:1240-1274` (Eq. (69)): `norm_sub_posPart_le`, `clippedPinvEstimator`,
  `clippedPinv_risk_bound`, `pro_better_iid_gaussian_risk`.

## Formalization notes

* `SODE.tex:1228-1235` (Lemma 1): $\max(\tilde{D}^+ v^o, 0)$ does not generally solve NNLS
  Eq. (61) when $\tilde{D}^T \tilde{D}$ is non-diagonal; sharp repairs require either
  $\tilde{D}^+ v^o \ge 0$ or diagonal $\tilde{D}^T \tilde{D} \succ 0$.
* `SODE.tex:1237`: swaps $|K| \le |A^o|$ and $|K| > |A^o|$ pseudoinverse cases; repaired via
  `Matrix.IsUnit.pinv_eq_inv`, `Matrix.pinv_eq_of_mulVec_injective`, and
  `Matrix.pinv_eq_of_vecMul_injective`.
* `SODE.tex:762-765, 1251-1252, 1256, 1265` (Proposition 9): fails for arbitrary $p \ge 0$ even
  with full-row-rank $\Delta^o$ unless $\Delta^o \tilde{p}$ is injective; Appendix C also drops a
  $\|\hat{\Sigma}_x^{-1/2}\|$ factor (`1251-1252`) and writes $\|\cdot\|_2^2$ for the trace
  (`1265`). Repaired in `traOD_risk_bound`, `clippedPinv_risk_bound`, and
  `pro_better_iid_gaussian_risk`.
-/

public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_1901_10068

section Helpers

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, Aᵀ.toEuclideanLin y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma toEuclideanLin_mul_apply {m n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) (x : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm x

private lemma inner_primalGrad_sub_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {D : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {q y : EuclideanSpace ℝ n}
    (hq : NNLS.IsPrimalOptimal D b q) (hy : ∀ j, 0 ≤ y j) :
    0 ≤ ⟪NNLS.primalGrad D b q, y - q⟫ := by
  obtain ⟨_, hν, _, hcs⟩ := (NNLS.isPrimalOptimal_iff_isKKT_residual D b q).mp hq
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hg : (NNLS.primalGrad D b q).ofLp j =
      ⟪WithLp.toLp 2 (fun i ↦ D i j), WithLp.toLp 2 (D *ᵥ q.ofLp) - b⟫ :=
    NNLS.primalGrad_apply D b q j
  have h1 : 0 ≤ (NNLS.primalGrad D b q).ofLp j := hg ▸ hν j
  have h2 : q j * (NNLS.primalGrad D b q).ofLp j = 0 := hg ▸ hcs j
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  have hmul : (y j - q j) * (NNLS.primalGrad D b q).ofLp j =
      y j * (NNLS.primalGrad D b q).ofLp j := by linarith
  rw [hmul]; exact mul_nonneg (hy j) h1

end Helpers

/-! ### 1. Whitening matrix, nonnegative clipping, and Eq. (60) / Eq. (61) equivalence -/

section WhiteningAndNNLS

/-- Coordinatewise nonnegative projection `posPart u j = max (u j) 0` (`SODE.tex:1232`). -/
def posPart {ι : Type*} (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ max (u j) 0
lemma posPart_def {ι : Type*} (u : EuclideanSpace ℝ ι) :
    posPart u = WithLp.toLp 2 (fun j ↦ max (u j) 0) := by unfold posPart; rfl
@[simp] lemma posPart_apply {ι : Type*} (u : EuclideanSpace ℝ ι) (j : ι) :
    posPart u j = max (u j) 0 := by unfold posPart; rfl

lemma posPart_nonneg {ι : Type*} (u : EuclideanSpace ℝ ι) (j : ι) : 0 ≤ posPart u j := by
  simp

lemma posPart_eq_self_of_nonneg {ι : Type*} {u : EuclideanSpace ℝ ι} (hu : ∀ j, 0 ≤ u j) :
    posPart u = u := by
  ext j; simp [max_eq_left (hu j)]

/-- Coordinatewise non-expansiveness of `posPart` relative to any nonnegative vector `q ≥ 0`
(`SODE.tex:1244-1245`). -/
theorem norm_sub_posPart_le {ι : Type*} [Fintype ι] {q u : EuclideanSpace ℝ ι}
    (hq : ∀ j, 0 ≤ q j) : ‖q - posPart u‖ ^ 2 ≤ ‖q - u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, posPart_apply]
  rcases le_total 0 (u j) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, sub_zero]
    exact pow_le_pow_left₀ (hq j) (by linarith) 2

/-- `1`-Lipschitz continuity of `posPart` on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_posPart {ι : Type*} [Fintype ι] :
    LipschitzWith 1 (posPart : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, posPart_apply]
  have hcoord : |max (u j) 0 - max (v j) 0| ≤ |u j - v j| := by
    rcases le_total 0 (u j) with hu | hu <;> rcases le_total 0 (v j) with hv | hv
    · rw [max_eq_left hu, max_eq_left hv]
    · rw [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right hu, max_eq_right hv, sub_self, abs_zero]; exact abs_nonneg _
  rw [← sq_abs (max (u j) 0 - max (v j) 0), ← sq_abs (u j - v j)]
  exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2

/-- Symmetric whitening matrix $\hat{\Sigma}_x^{-1/2} = (\mathrm{CFC.sqrt}\,\hat{\Sigma}_x)^{-1}$
(`SODE.tex:1222`). -/
def whitener {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt S)⁻¹
lemma whitener_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    whitener S = (CFC.sqrt S)⁻¹ := by unfold whitener; rfl

lemma whitener_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    (whitener S)ᵀ = whitener S := by
  have hsym : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
  rw [whitener_def, Matrix.transpose_nonsing_inv, hsym]

lemma whitener_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : whitener S * whitener S = S⁻¹ := by
  simpa only [whitener_def, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.mul_one] using
    (hS.inv_sub_eq_conjugate 0).symm

lemma whitener_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (whitener S)ᵀ * whitener S = S⁻¹ := by
  rw [whitener_transpose, whitener_mul_self hS]

lemma whitener_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (whitener S).det ≠ 0 := by
  intro h0
  have hmul := congrArg Matrix.det (whitener_mul_self hS)
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hmul
  exact (inv_pos.mpr hS.det_pos).ne' hmul.symm

lemma whitener_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : Function.Injective (whitener S).toEuclideanLin := by
  have hinv := Matrix.nonsing_inv_mul (whitener S)
    (isUnit_iff_ne_zero.mpr (whitener_det_ne_zero hS))
  intro u v huv
  have := congrArg (whitener S)⁻¹.toEuclideanLin huv
  simpa only [← toEuclideanLin_mul_apply, hinv, Matrix.toLpLin_one, LinearMap.id_apply] using this

/-- **Objective equivalence (Eq. (18) = Eq. (60) = Eq. (61), `SODE.tex:1209-1225`)**:
whitening by `whitener SigxHat` transforms `uncongestedGLSObj` into `(2 * n) * NNLS.primalObj`. -/
theorem uncongestedGLSObj_eq_nnls_whitened {Link ODPair Path ObsLink : Type*}
    [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [Fintype ObsLink] [DecidableEq ObsLink]
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ) (n : ℕ)
    (xBar : EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxHat.PosDef) (q : EuclideanSpace ℝ ODPair) :
    let W := whitener SigxHat
    let D := W * (obsLinkPathIncidence net obs * routeChoiceMat net p)
    uncongestedGLSObj net obs p n xBar SigxHat⁻¹ q =
      (2 * (n : ℝ)) * NNLS.primalObj D (W.toEuclideanLin xBar) q := by
  dsimp only; set W := whitener SigxHat
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  rw [uncongestedGLSObj_apply, NNLS.primalObj_eq_toEuclideanLin, toEuclideanLin_mul_apply W A q,
    ← map_sub, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left,
    ← toEuclideanLin_mul_apply Wᵀ W, whitener_transpose_mul_self hSigx]
  ring

/-- Optimality equivalence between `IsUncongestedGLSOpt` (Eq. (18)) and `NNLS.IsPrimalOptimal`
for the whitened system (Eq. (61)). -/
theorem isUncongestedGLSOpt_iff_nnls_whitened {Link ODPair Path ObsLink : Type*}
    [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [Fintype ObsLink] [DecidableEq ObsLink]
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)
    {n : ℕ} (hn : 0 < n) (xBar : EuclideanSpace ℝ ObsLink)
    {SigxHat : Matrix ObsLink ObsLink ℝ} (hSigx : SigxHat.PosDef)
    (q : EuclideanSpace ℝ ODPair) :
    let W := whitener SigxHat
    let D := W * (obsLinkPathIncidence net obs * routeChoiceMat net p)
    IsUncongestedGLSOpt net obs p n xBar SigxHat⁻¹ q ↔
      NNLS.IsPrimalOptimal D (W.toEuclideanLin xBar) q := by
  have hn2 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  simp only [isUncongestedGLSOpt_iff, NNLS.isPrimalOptimal_iff, ProperCone.mem_nonnegOrthant_iff,
    uncongestedGLSObj_eq_nnls_whitened net obs p n xBar hSigx]
  exact ⟨fun ⟨hq, hmin⟩ ↦ ⟨hq, fun q' hq' ↦ le_of_mul_le_mul_left (hmin q' hq') hn2⟩,
    fun ⟨hq, hmin⟩ ↦ ⟨hq, fun q' hq' ↦ mul_le_mul_of_nonneg_left (hmin q' hq') hn2.le⟩⟩

end WhiteningAndNNLS

/-! ### 2. Discrepancies and sharp repairs for Lemma 1 and pseudoinverses (`SODE.tex:1228-1237`) -/

section LemmaQCounterexamplesAndRepairs

/-- **Disproof of literal Lemma 1 (`SODE.tex:1228-1235`)**: for the invertible `2 × 2` matrix
`D = !![1, 1; 0, 1]` and EVERY `ε > 0` with `v = !₂[1, -ε]`, `posPart (D.pinv v) = !₂[1 + ε, 0]`
has strictly higher NNLS objective than `!₂[1, 0]` and thus fails `NNLS.IsPrimalOptimal`. -/
theorem lem_q_not_isPrimalOptimal_counterexample (ε : ℝ) (hε : 0 < ε) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -ε]
    IsUnit D ∧
      posPart (D.pinv.toEuclideanLin v) = WithLp.toLp 2 ![1 + ε, 0] ∧
      NNLS.primalObj D v (WithLp.toLp 2 ![1, 0]) <
        NNLS.primalObj D v (posPart (D.pinv.toEuclideanLin v)) ∧
      ¬ NNLS.IsPrimalOptimal D v (posPart (D.pinv.toEuclideanLin v)) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -ε]
  let Dinv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
  have hDDinv : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hDinvD : Dinv * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hUnit : IsUnit D := ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩
  have hpinv : D.pinv = Dinv :=
    hUnit.pinv_eq_inv.trans (Matrix.inv_eq_right_inv hDDinv)
  have hclip : posPart (D.pinv.toEuclideanLin v) = WithLp.toLp 2 ![1 + ε, 0] := by
    ext j; rw [hpinv, posPart_apply]; fin_cases j
    · simp [Dinv, v]; linarith
    · simp [Dinv, v]; linarith
  have hobj1 : NNLS.primalObj D v (WithLp.toLp 2 ![1, 0]) = ε ^ 2 / 2 := by
    rw [NNLS.primalObj_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [D, v]; ring
  have hobj2 : NNLS.primalObj D v (WithLp.toLp 2 ![1 + ε, 0]) = ε ^ 2 := by
    rw [NNLS.primalObj_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [D, v]; ring
  have hlt : NNLS.primalObj D v (WithLp.toLp 2 ![1, 0]) <
      NNLS.primalObj D v (posPart (D.pinv.toEuclideanLin v)) := by
    rw [hclip, hobj1, hobj2]; nlinarith [sq_pos_of_pos hε]
  refine ⟨hUnit, hclip, hlt, fun hopt ↦ ?_⟩
  exact absurd (hopt.2 (WithLp.toLp 2 ![1, 0]) (fun j ↦ by fin_cases j <;> norm_num))
    (not_le_of_gt hlt)

/-- **Sharp repair 1 for Lemma 1 (`SODE.tex:1228-1235`)**: whenever `D.pinv v` is already
coordinatewise nonnegative, `posPart (D.pinv v)` solves NNLS. -/
theorem isPrimalOptimal_posPart_pinv_of_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {D : Matrix m n ℝ}
    {v : EuclideanSpace ℝ m} (hnn : ∀ j, 0 ≤ (D.pinv.toEuclideanLin v) j) :
    NNLS.IsPrimalOptimal D v (posPart (D.pinv.toEuclideanLin v)) := by
  rw [posPart_eq_self_of_nonneg hnn, NNLS.isPrimalOptimal_iff_isKKT_residual, NNLS.isKKT_iff]
  have hnorm : ∀ j, ⟪WithLp.toLp 2 (fun i ↦ D i j),
      WithLp.toLp 2 (D *ᵥ (D.pinv.toEuclideanLin v).ofLp) - v⟫ = 0 := fun j ↦ by
    have hmul : Dᵀ *ᵥ (D *ᵥ (D.pinv *ᵥ v.ofLp)) = Dᵀ *ᵥ v.ofLp := by
      rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_eq_transpose_of_trivial D]
      exact Matrix.conjTranspose_mul_self_mulVec_pinv D v.ofLp
    have hsub : (Dᵀ *ᵥ (D *ᵥ (D.pinv *ᵥ v.ofLp) - v.ofLp)) j = 0 := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hmul, sub_self]
    rw [← hsub, PiLp.inner_apply]
    simp [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, mul_comm]
  exact ⟨hnn, fun j ↦ (hnorm j).ge, rfl, fun j ↦ by rw [hnorm j, mul_zero]⟩

/-- **Sharp repair 2 for Lemma 1**: when `Dᵀ * D = Matrix.diagonal d` is positive diagonal,
`posPart (D.pinv v)` is the exact NNLS optimum for EVERY `v`. -/
theorem isPrimalOptimal_posPart_pinv_of_diagonal_gram {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {D : Matrix m n ℝ} {d : n → ℝ}
    (hd_pos : ∀ j, 0 < d j) (hgram : Dᵀ * D = Matrix.diagonal d)
    (v : EuclideanSpace ℝ m) :
    NNLS.IsPrimalOptimal D v (posPart (D.pinv.toEuclideanLin v)) := by
  have hDinj : Function.Injective D.mulVec := by
    intro x y hxy
    have h0 := congrArg (Dᵀ *ᵥ ·) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hgram] at h0
    ext j; have hj := congrFun h0 j
    simp only [Matrix.mulVec_diagonal] at hj
    exact mul_left_cancel₀ (hd_pos j).ne' hj
  have hpinv : D.pinv = Matrix.diagonal (fun j ↦ (d j)⁻¹) * Dᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hDinj,
      Matrix.conjTranspose_eq_transpose_of_trivial, hgram]
    congr 1; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp [(hd_pos _).ne']
  set u := D.pinv.toEuclideanLin v
  have hgrad : ∀ j, ⟪WithLp.toLp 2 (fun i ↦ D i j),
      WithLp.toLp 2 (D *ᵥ (posPart u).ofLp) - v⟫ = d j * (max (u j) 0 - u j) := fun j ↦ by
    have hu_j : d j * u j = (Dᵀ *ᵥ v.ofLp) j := by
      have hu_eq : u.ofLp j = (d j)⁻¹ * (Dᵀ *ᵥ v.ofLp) j := by
        change (D.pinv *ᵥ v.ofLp) j = _
        rw [hpinv, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      rw [hu_eq]; field_simp [(hd_pos j).ne']
    have hDx : (Dᵀ *ᵥ (D *ᵥ (posPart u).ofLp - v.ofLp)) j = d j * (max (u j) 0 - u j) := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, hgram,
        Matrix.mulVec_diagonal, posPart_apply, ← hu_j]; ring
    rw [← hDx, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [NNLS.isPrimalOptimal_iff_isKKT_residual, NNLS.isKKT_iff]
  refine ⟨posPart_nonneg u, fun j ↦ ?_, rfl, fun j ↦ ?_⟩
  · rw [hgrad j]; exact mul_nonneg (hd_pos j).le (sub_nonneg.mpr (le_max_left _ _))
  · rw [posPart_apply, hgrad j]
    rcases le_total 0 (u j) with h | h
    · rw [max_eq_left h, sub_self, mul_zero, mul_zero]
    · rw [max_eq_right h, zero_mul]

/-- **Counterexample to wide pseudoinverse formula (`SODE.tex:1237`)**: for `D = ![![1, 0]]`
(`1 < 2`, i.e., `|A^o| < |K|`), `(Dᵀ * D).det = 0`, so `(Dᵀ * D)⁻¹ * Dᵀ = 0 ≠ D.pinv`.
The sharp repair for full row rank is `D.pinv = Dᴴ * (D * Dᴴ)⁻¹`. -/
theorem pinv_formula_wide_counterexample :
    let D : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    Function.Injective D.vecMul ∧ (Dᵀ * D).det = 0 ∧
      D.pinv = Dᵀ * (D * Dᵀ)⁻¹ ∧ (Dᵀ * D)⁻¹ * Dᵀ ≠ D.pinv := by
  let D : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hvec : Function.Injective D.vecMul := fun u v huv ↦ by
    ext i; fin_cases i
    simpa [D, Matrix.vecMul, dotProduct] using congrFun huv 0
  have hDDt : D * Dᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : (Dᵀ * D).det = 0 := by
    rw [Matrix.det_fin_two]; simp [D, Matrix.mul_apply]
  have hpinv : D.pinv = Dᵀ * (D * Dᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hvec
  refine ⟨hvec, hdet, hpinv, fun heq ↦ ?_⟩
  have hbad : ((Dᵀ * D)⁻¹ * Dᵀ) 0 0 = 0 := by
    rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul, Matrix.zero_mul]; rfl
  have hgood : D.pinv 0 0 = 1 := by
    rw [hpinv, hDDt, inv_one, Matrix.mul_one]; simp [D]
  have h00 := congrFun (congrFun heq 0) 0; linarith

end LemmaQCounterexamplesAndRepairs

/-! ### 3. Statistical risk and counterexamples to unguarded Proposition 9 (`SODE.tex:762-765`) -/

section StatisticalRiskAndCounterexamples

/-- Quadratic statistical risk `R(q, d) = 𝔼[‖q - d‖₂²]` (`SODE.tex:1200-1206`). -/
def statRisk {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (q : EuclideanSpace ℝ ι) (qHat : Ω → EuclideanSpace ℝ ι) : ℝ :=
  ∫ ω, ‖q - qHat ω‖ ^ 2 ∂P
lemma statRisk_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (q : EuclideanSpace ℝ ι) (qHat : Ω → EuclideanSpace ℝ ι) :
    statRisk P q qHat = ∫ ω, ‖q - qHat ω‖ ^ 2 ∂P := by
  unfold statRisk; rfl
lemma statRisk_nonneg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (q : EuclideanSpace ℝ ι) (qHat : Ω → EuclideanSpace ℝ ι) : 0 ≤ statRisk P q qHat :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- **Counterexample to unguarded Proposition 9 (`SODE.tex:762-765`)**: on a full-row-rank `2`-link,
`2`-OD, `4`-path network (`Δ^o = !![1, 0, 1, 0; 0, 1, 0, 1]`, `|K_q| ≤ |A^o|`, `SigxHat = I₂ ≻ 0`,
`Sigx = I₂ ≻ 0`) with valid route-choice probabilities `p = ![1, 0, 1, 0]` (`IsRouteChoiceProb`),
`Δ^o p̃ = !![1, 1; 0, 0]` fails injectivity and for every sample size `n ≥ 1`:
1) the clipped pseudoinverse estimator (Lemma 1) has risk `≥ 2` at `q₁ = !₂[2, 0]`;
2) the symmetric Eq. (18) NNLS minimizer has risk `≥ 2` at `q₁ = !₂[2, 0]`;
3) EVERY measurable `L^2` estimator `d` on sample mean `xBar` satisfies
   `4 ≤ statRisk (P q₁ n) q₁ (d ∘ xBar) + statRisk (P q₂ n) q₂ (d ∘ xBar)`. -/
theorem pro_better_counterexample_without_injective :
    let Δ : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 1, 0; 0, 1, 0, 1]
    let net : TransportNetwork (Fin 2) (Fin 2) (Fin 4) := ⟨Δ, fun k ↦ if k.1 < 2 then 0 else 1⟩
    let p : Fin 4 → ℝ := ![1, 0, 1, 0]
    let A := obsLinkPathIncidence net id * routeChoiceMat net p
    let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    let qClip : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ posPart (A.pinv.toEuclideanLin x)
    let qOpt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![max (x 0) 0 / 2, max (x 0) 0 / 2]
    let P (q : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
        Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun _ ↦ multivariateGaussian (A.toEuclideanLin q) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let xBar (n : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
      TauCeti.finiteMean ℝ ω
    Function.Surjective net.linkPathIncidence.mulVec ∧
    IsRouteChoiceProb net p ∧
    (∀ x n, IsUncongestedGLSOpt net id p n x (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (qOpt x)) ∧
    (∀ n ≥ 1, 2 ≤ statRisk (P q₁ n) q₁ (fun ω ↦ qClip (xBar n ω)) ∧
      2 ≤ statRisk (P q₁ n) q₁ (fun ω ↦ qOpt (xBar n ω))) ∧
    (∀ (n : ℕ) (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      Integrable (fun ω ↦ ‖q₁ - d (xBar n ω)‖ ^ 2) (P q₁ n) →
      Integrable (fun ω ↦ ‖q₂ - d (xBar n ω)‖ ^ 2) (P q₂ n) →
      4 ≤ statRisk (P q₁ n) q₁ (fun ω ↦ d (xBar n ω)) +
        statRisk (P q₂ n) q₂ (fun ω ↦ d (xBar n ω))) := by
  let Δ : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 1, 0; 0, 1, 0, 1]
  let net : TransportNetwork (Fin 2) (Fin 2) (Fin 4) := ⟨Δ, fun k ↦ if k.1 < 2 then 0 else 1⟩
  let p : Fin 4 → ℝ := ![1, 0, 1, 0]
  let A := obsLinkPathIncidence net id * routeChoiceMat net p
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have hsurj : Function.Surjective net.linkPathIncidence.mulVec := fun y ↦
    ⟨![y 0, y 1, 0, 0], by
      ext i; fin_cases i <;> simp [net, Δ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩
  have hp : IsRouteChoiceProb net p := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [p], fun rs ↦ ?_⟩
    rw [Finset.sum_filter, Fin.sum_univ_four]; fin_cases rs <;> simp [net, p]
  have hA_eq : A = !![1, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, net, Δ, p, Matrix.mul_apply, Fin.sum_univ_four]
  have hApinv_eq : A.pinv = !![(1 / 2 : ℝ), 0; (1 / 2 : ℝ), 0] := by
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; (1 / 2 : ℝ), 0]
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    rw [hA_eq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num
  let qClip : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ posPart (A.pinv.toEuclideanLin x)
  let qOpt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![max (x 0) 0 / 2, max (x 0) 0 / 2]
  have hqOpt : ∀ x n,
      IsUncongestedGLSOpt net id p n x (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (qOpt x) := fun x n ↦ by
    rw [isUncongestedGLSOpt_iff]
    refine ⟨fun j ↦ by fin_cases j <;> change 0 ≤ max (x 0) 0 / 2 <;> positivity,
      fun q' hq' ↦ ?_⟩
    rw [uncongestedGLSObj_apply, uncongestedGLSObj_apply,
      show obsLinkPathIncidence net id * routeChoiceMat net p = A from rfl,
      inv_one, Matrix.toLpLin_one]
    simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    have hAx_opt : (A.toEuclideanLin (qOpt x)) 0 = max (x 0) 0 ∧
        (A.toEuclideanLin (qOpt x)) 1 = 0 := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hA_eq, Fin.sum_univ_two, qOpt]
      constructor <;> [simp; simp]
    have hAx_q' : (A.toEuclideanLin q') 0 = q' 0 + q' 1 ∧ (A.toEuclideanLin q') 1 = 0 := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hA_eq, Fin.sum_univ_two]
      constructor <;> simp
    simp only [PiLp.sub_apply, hAx_opt.1, hAx_opt.2, hAx_q'.1, hAx_q'.2,
      Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg n)
    have hqsum : 0 ≤ q' 0 + q' 1 := add_nonneg (hq' 0) (hq' 1)
    rcases le_total 0 (x 0) with hx | hx
    · rw [max_eq_left hx, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_right hx, zero_sub, neg_sq]; nlinarith
  have hAq_eq : A.toEuclideanLin q₁ = A.toEuclideanLin q₂ := by
    ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, hA_eq, q₁, q₂]
  let P (q : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
      Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    Measure.pi fun _ ↦ multivariateGaussian (A.toEuclideanLin q) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let xBar (n : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    TauCeti.finiteMean ℝ ω
  have hxMem : ∀ q n, 1 ≤ n → MemLp (xBar n) 2 (P q n) := fun q n hn ↦ by
    have hind : iIndepFun (fun i : Fin n ↦ fun ω : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ω i)
        (P q n) := iIndepFun_pi fun _ ↦ aemeasurable_id
    have hX : ∀ i : Fin n, HasLaw (fun ω : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ω i)
        (multivariateGaussian (A.toEuclideanLin q) 1) (P q n) :=
      fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ _) i).hasLaw
    have hlaw := linkFlowSampleMean_finiteMean_hasLaw hn (A.toEuclideanLin q)
      Matrix.PosSemidef.one hind hX
    exact hlaw.memLp IsGaussian.memLp_two_id
  have hdiag_lb : ∀ u : ℝ, 2 ≤ ‖q₁ - WithLp.toLp 2 ![u, u]‖ ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, q₁]
    nlinarith [sq_nonneg (u - 1)]
  have hclip_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      qClip x = WithLp.toLp 2 ![max (x 0 / 2) 0, max (x 0 / 2) 0] := fun x ↦ by
    ext j; simp only [qClip, posPart_apply, hApinv_eq, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]; fin_cases j <;> simp <;> ring_nf
  have hrisk_ge : ∀ (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hf_cont : Continuous f) (hf_bound : ∀ x, ‖f x‖ ≤ ‖x‖)
      (hf_lb : ∀ x, 2 ≤ ‖q₁ - f x‖ ^ 2),
      2 ≤ statRisk (P q₁ n) q₁ (fun ω ↦ f (xBar n ω)) := fun n hn f hf_cont hf_bound hf_lb ↦ by
    have hf_mem : MemLp (fun ω ↦ f (xBar n ω)) 2 (P q₁ n) :=
      (hxMem q₁ n hn).mono
        (hf_cont.comp_aestronglyMeasurable (hxMem q₁ n hn).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ hf_bound (xBar n ω))
    have hfMem : MemLp (fun ω ↦ q₁ - f (xBar n ω)) 2 (P q₁ n) := (memLp_const q₁).sub hf_mem
    have hint : Integrable (fun ω ↦ ‖q₁ - f (xBar n ω)‖ ^ 2) (P q₁ n) := hfMem.norm.integrable_sq
    have hconst : ∫ _ω, (2 : ℝ) ∂(P q₁ n) = 2 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [statRisk_def, ← hconst]
    exact integral_mono (integrable_const _) hint fun ω ↦ hf_lb (xBar n ω)
  have hcont_clip : Continuous qClip :=
    lipschitzWith_posPart.continuous.comp A.pinv.toEuclideanLin.continuous_of_finiteDimensional
  have hcont_opt : Continuous qOpt := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ max (x 0) 0 / 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.max continuous_const).div_const 2
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ by fin_cases j <;> exact hc)
  have hbd_clip : ∀ x, ‖qClip x‖ ≤ ‖x‖ := fun x ↦ by
    rw [hclip_eq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero,
      Real.norm_eq_abs, sq_abs, cons_val_one, cons_val_fin_one]
    have hx0 : max (x 0 / 2) 0 ^ 2 ≤ (x 0 / 2) ^ 2 := by
      rcases le_total 0 (x 0 / 2) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
    nlinarith [sq_nonneg (x 1)]
  have hbd_opt : ∀ x, ‖qOpt x‖ ≤ ‖x‖ := fun x ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [qOpt, Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    have hx0 : (max (x 0) 0 / 2) ^ 2 ≤ (x 0 / 2) ^ 2 := by
      rcases le_total 0 (x 0) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, zero_div, zero_pow two_ne_zero]; exact sq_nonneg _
    nlinarith [sq_nonneg (x 1)]
  refine ⟨hsurj, hp, hqOpt, fun n hn ↦ ⟨hrisk_ge n hn qClip hcont_clip hbd_clip
      fun x ↦ hclip_eq x ▸ hdiag_lb (max (x 0 / 2) 0),
    hrisk_ge n hn qOpt hcont_opt hbd_opt fun x ↦ hdiag_lb (max (x 0) 0 / 2)⟩,
    fun n d hd1 hd2 ↦ ?_⟩
  have hPeq : P q₂ n = P q₁ n := by simp only [P, hAq_eq]
  change 4 ≤ statRisk (P q₁ n) q₁ (fun ω ↦ d (xBar n ω)) +
    statRisk (P q₂ n) q₂ (fun ω ↦ d (xBar n ω))
  have hd1' : Integrable (fun ω ↦ ‖q₁ - d (xBar n ω)‖ ^ 2) (P q₁ n) := hd1
  have hd2' : Integrable (fun ω ↦ ‖q₂ - d (xBar n ω)‖ ^ 2) (P q₁ n) := by
    rw [← hPeq]; exact hd2
  rw [statRisk_def, statRisk_def, hPeq, ← integral_add hd1' hd2']
  have hconst : ∫ _ω, (4 : ℝ) ∂(P q₁ n) = 4 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← hconst]
  refine integral_mono (integrable_const _) (hd1'.add hd2') fun ω ↦ ?_
  have hdiff : ‖q₁ - q₂‖ ^ 2 = 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [q₁, q₂]; norm_num
  have hpar : ‖q₁ - q₂‖ ^ 2 ≤
      2 * (‖q₁ - d (xBar n ω)‖ ^ 2 + ‖q₂ - d (xBar n ω)‖ ^ 2) := by
    have htri : ‖q₁ - q₂‖ ≤ ‖q₁ - d (xBar n ω)‖ + ‖q₂ - d (xBar n ω)‖ := by
      calc ‖q₁ - q₂‖ = ‖(q₁ - d (xBar n ω)) - (q₂ - d (xBar n ω))‖ := by abel_nf
        _ ≤ ‖q₁ - d (xBar n ω)‖ + ‖q₂ - d (xBar n ω)‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [sq_nonneg (‖q₁ - d (xBar n ω)‖ - ‖q₂ - d (xBar n ω)‖)]
  linarith

end StatisticalRiskAndCounterexamples

/-! ### 4. Repaired $O(1/n)$ statistical risk bounds (Proposition 9, Appendix C) -/

section RepairedRiskBounds

/-- Canonical NNLS minimizer selector `nnlsSolver D b`. -/
def nnlsSolver {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  Classical.choose (NNLS.exists_isPrimalOptimal D b)
lemma isPrimalOptimal_nnlsSolver {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) : NNLS.IsPrimalOptimal D b (nnlsSolver D b) :=
  Classical.choose_spec (NNLS.exists_isPrimalOptimal D b)

lemma nnlsSolver_eq_of_isPrimalOptimal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hinj : Function.Injective D.toEuclideanLin) {b : EuclideanSpace ℝ m}
    {q : EuclideanSpace ℝ n} (hq : NNLS.IsPrimalOptimal D b q) : nnlsSolver D b = q :=
  (NNLS.existsUnique_isPrimalOptimal_of_injective hinj b).unique
    (isPrimalOptimal_nnlsSolver D b) hq

lemma continuous_nnlsSolver_of_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {D : Matrix m n ℝ} (hinj : Function.Injective D.toEuclideanLin) :
    Continuous (nnlsSolver D) := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · refine Metric.continuous_iff.mpr fun b₀ ε hε ↦ ⟨1, one_pos, fun {b} _ ↦ ?_⟩
    rw [show nnlsSolver D b = nnlsSolver D b₀ from by ext j; exact (hn.false j).elim, dist_self]
    exact hε
  · set μ := NNLS.minSingularValSq D
    have hμ : 0 < μ := (NNLS.minSingularValSq_pos_iff_injective D).mpr hinj
    have hLip : ∀ b₁ b₂ : EuclideanSpace ℝ m,
        ‖nnlsSolver D b₁ - nnlsSolver D b₂‖ ≤ (√μ)⁻¹ * ‖b₁ - b₂‖ := fun b₁ b₂ ↦ by
      set q₁ := nnlsSolver D b₁; set q₂ := nnlsSolver D b₂
      have hq₁ := isPrimalOptimal_nnlsSolver D b₁; have hq₂ := isPrimalOptimal_nnlsSolver D b₂
      have hg₁ := inner_primalGrad_sub_nonneg hq₁ hq₂.1
      have hg₂ := inner_primalGrad_sub_nonneg hq₂ hq₁.1
      have hgrad_eq : ∀ (b : EuclideanSpace ℝ m) (q y : EuclideanSpace ℝ n),
          ⟪NNLS.primalGrad D b q, y⟫ =
            ⟪D.toEuclideanLin q - b, D.toEuclideanLin y⟫ := fun b q y ↦ by
        rw [NNLS.primalGrad_eq_toEuclideanLin, inner_toEuclideanLin_left,
          Matrix.transpose_transpose]
      rw [hgrad_eq] at hg₁ hg₂
      have hsum : ‖D.toEuclideanLin (q₁ - q₂)‖ ^ 2 ≤ ⟪b₁ - b₂, D.toEuclideanLin (q₁ - q₂)⟫ := by
        rw [show q₂ - q₁ = -(q₁ - q₂) by abel, map_neg, inner_neg_right] at hg₁
        have hadd : 0 ≤ ⟪(D.toEuclideanLin q₂ - b₂) - (D.toEuclideanLin q₁ - b₁),
            D.toEuclideanLin (q₁ - q₂)⟫ := by
          rw [inner_sub_left]; linarith
        rw [show (D.toEuclideanLin q₂ - b₂) - (D.toEuclideanLin q₁ - b₁) =
            (b₁ - b₂) - D.toEuclideanLin (q₁ - q₂) by rw [map_sub]; abel,
          inner_sub_left, real_inner_self_eq_norm_sq] at hadd
        linarith
      have hDle : ‖D.toEuclideanLin (q₁ - q₂)‖ ≤ ‖b₁ - b₂‖ := by
        by_cases h0 : ‖D.toEuclideanLin (q₁ - q₂)‖ = 0
        · rw [h0]; exact norm_nonneg _
        · have hcs := hsum.trans (real_inner_le_norm _ _)
          rw [sq] at hcs
          exact le_of_mul_le_mul_right hcs (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      have hsq : μ * ‖q₁ - q₂‖ ^ 2 ≤ ‖b₁ - b₂‖ ^ 2 :=
        (NNLS.minSingularValSq_mul_norm_sq_le D (q₁ - q₂)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hDle 2)
      rw [← Real.sqrt_sq (norm_nonneg (q₁ - q₂)), ← Real.sqrt_sq (norm_nonneg (b₁ - b₂)),
        ← Real.sqrt_sq (inv_nonneg.mpr (Real.sqrt_nonneg μ)),
        ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_pow, Real.sq_sqrt hμ.le, inv_mul_eq_div, le_div_iff₀ hμ, mul_comm]; exact hsq
    refine Metric.continuous_iff.mpr fun b₀ ε hε ↦ ⟨ε * √μ, mul_pos hε (Real.sqrt_pos.mpr hμ),
      fun {b} hb ↦ ?_⟩
    rw [dist_eq_norm] at hb ⊢
    calc ‖nnlsSolver D b - nnlsSolver D b₀‖ ≤ (√μ)⁻¹ * ‖b - b₀‖ := hLip b b₀
      _ < (√μ)⁻¹ * (ε * √μ) := mul_lt_mul_of_pos_left hb (inv_pos.mpr (Real.sqrt_pos.mpr hμ))
      _ = ε := by field_simp [(Real.sqrt_pos.mpr hμ).ne']

lemma secondMomentMatrix_sub_mean_eq_cov {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ ι}
    (hY : MemLp Y 2 P) {m : EuclideanSpace ℝ ι} (hm : ∫ ω, Y ω ∂P = m) :
    secondMomentMatrix P (fun ω ↦ Y ω - m) = TauCeti.covMatrix (P.map Y) := by
  ext i j
  have hmap : cov[fun z : EuclideanSpace ℝ ι ↦ z i, fun z ↦ z j; P.map Y] =
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] :=
    covariance_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      hY.aestronglyMeasurable.aemeasurable
  have hmi : ∫ ω, (Y ω).ofLp i ∂P = m.ofLp i := by
    rw [← hm]
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hY.integrable one_le_two)
  have hmj : ∫ ω, (Y ω).ofLp j ∂P = m.ofLp j := by
    rw [← hm]
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hY.integrable one_le_two)
  rw [secondMomentMatrix_apply, TauCeti.covMatrix_apply, hmap]
  simp only [ProbabilityTheory.covariance, PiLp.sub_apply, hmi, hmj]

/-- **Repaired Proposition 9 (exact Eq. (18) NNLS estimator)**:
whenever `A = Δ^o p̃` is injective, `SigxHat.PosDef`, `qTrue ≥ 0`, and `xBarRV n` has mean
`A qTrue` and covariance `n⁻¹ • Sigx`, the exact Eq. (18) NNLS estimator satisfies
`statRisk (P n) qTrue (qHatRV n) ≤ (SigxHat⁻¹ * Sigx).trace / (μ * n)` for all `n ≥ 1`. -/
theorem traOD_risk_bound {Link ODPair Path ObsLink : Type*} {Ω : ℕ → Type*}
    [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [Fintype ObsLink] [DecidableEq ObsLink]
    [∀ n, MeasurableSpace (Ω n)] (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    (p : Path → ℝ) (hinj : Function.Injective
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin)
    {SigxHat : Matrix ObsLink ObsLink ℝ} (hShat : SigxHat.PosDef) (Sigx : Matrix ObsLink ObsLink ℝ)
    {qTrue : EuclideanSpace ℝ ODPair} (hqTrue : ∀ rs, 0 ≤ qTrue rs)
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (xBarRV : (n : ℕ) → Ω n → EuclideanSpace ℝ ObsLink) (hxMem : ∀ n, MemLp (xBarRV n) 2 (P n))
    (hxMean : ∀ n ≥ 1, ∫ ω, xBarRV n ω ∂(P n) =
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin qTrue)
    (hxCov : ∀ n ≥ 1, TauCeti.covMatrix ((P n).map (xBarRV n)) = (n : ℝ)⁻¹ • Sigx) :
    let W := whitener SigxHat
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let D := W * A
    let qHatRV := fun n (ω : Ω n) ↦ nnlsSolver D (W.toEuclideanLin (xBarRV n ω))
    (∀ n (ω : Ω n), IsUncongestedGLSOpt net obs p n (xBarRV n ω) SigxHat⁻¹ (qHatRV n ω)) ∧
    (∀ n ≥ 1, NNLS.minSingularValSq D * statRisk (P n) qTrue (qHatRV n) ≤
      (SigxHat⁻¹ * Sigx).trace / (n : ℝ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, statRisk (P n) qTrue (qHatRV n) ≤ C / (n : ℝ)) := by
  dsimp only; set W := whitener SigxHat
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p; set D := W * A
  let qHatRV : (n : ℕ) → Ω n → EuclideanSpace ℝ ODPair :=
    fun n ω ↦ nnlsSolver D (W.toEuclideanLin (xBarRV n ω))
  have hDinj : Function.Injective D.toEuclideanLin := by
    intro u v huv; apply hinj; apply whitener_injective hShat
    simpa only [← toEuclideanLin_mul_apply] using huv
  have hopt : ∀ n (ω : Ω n), IsUncongestedGLSOpt net obs p n (xBarRV n ω) SigxHat⁻¹ (qHatRV n ω) :=
    fun n ω ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [isUncongestedGLSOpt_iff]; refine ⟨(isPrimalOptimal_nnlsSolver D _).1, fun q' _ ↦ ?_⟩
        simp [uncongestedGLSObj_apply]
      · exact (isUncongestedGLSOpt_iff_nnls_whitened net obs p (Nat.pos_of_ne_zero hn) _
          hShat _).mpr (isPrimalOptimal_nnlsSolver D _)
  have hpt : ∀ n (ω : Ω n), NNLS.minSingularValSq D * ‖qTrue - qHatRV n ω‖ ^ 2 ≤
      ‖W.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)‖ ^ 2 := fun n ω ↦ by
    set qHat := qHatRV n ω; set b := W.toEuclideanLin (xBarRV n ω)
    have hqHat := isPrimalOptimal_nnlsSolver D b
    have hexp := NNLS.primalObj_sub_primalObj D b qHat qTrue
    have hgrad := inner_primalGrad_sub_nonneg hqHat hqTrue
    have hpr_nn := NNLS.primalObj_nonneg D b qHat
    have hpr_true : 2 * NNLS.primalObj D b qTrue =
        ‖W.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)‖ ^ 2 := by
      rw [NNLS.primalObj_eq_toEuclideanLin, toEuclideanLin_mul_apply W A qTrue, ← map_sub,
        ← neg_sub (xBarRV n ω), map_neg, norm_neg]; ring
    have hle := NNLS.minSingularValSq_mul_norm_sq_le D (qTrue - qHat)
    linarith
  have hbound : ∀ n ≥ 1, NNLS.minSingularValSq D * statRisk (P n) qTrue (qHatRV n) ≤
      (SigxHat⁻¹ * Sigx).trace / (n : ℝ) := fun n hn ↦ by
    have hdiffMem : MemLp (fun ω ↦ xBarRV n ω - A.toEuclideanLin qTrue) 2 (P n) :=
      (hxMem n).sub (memLp_const _)
    have hWMem : MemLp (fun ω ↦ W.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)) 2 (P n) :=
      W.toEuclideanLin.toContinuousLinearMap.comp_memLp' hdiffMem
    have hint_W : Integrable (fun ω ↦
        ‖W.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)‖ ^ 2) (P n) :=
      hWMem.norm.integrable_sq
    have hcont_q : Continuous (fun x : EuclideanSpace ℝ ObsLink ↦
        nnlsSolver D (W.toEuclideanLin x)) :=
      (continuous_nnlsSolver_of_injective hDinj).comp
        W.toEuclideanLin.continuous_of_finiteDimensional
    have haesm_q : AEStronglyMeasurable (qHatRV n) (P n) :=
      hcont_q.comp_aestronglyMeasurable (hxMem n).aestronglyMeasurable
    have haesm_sq : AEStronglyMeasurable (fun ω ↦
        NNLS.minSingularValSq D * ‖qTrue - qHatRV n ω‖ ^ 2) (P n) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2))
        |>.comp_aestronglyMeasurable haesm_q
    have hint_q : Integrable (fun ω ↦
        NNLS.minSingularValSq D * ‖qTrue - qHatRV n ω‖ ^ 2) (P n) :=
      hint_W.mono' haesm_sq (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (NNLS.minSingularValSq_nonneg D) (sq_nonneg _))]
        exact hpt n ω)
    have hint_eq : ∫ ω, ‖W.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)‖ ^ 2 ∂(P n) =
        (SigxHat⁻¹ * Sigx).trace / (n : ℝ) := by
      rw [integral_norm_mulVec_sq hdiffMem W, whitener_transpose_mul_self hShat,
        secondMomentMatrix_sub_mean_eq_cov (hxMem n) (hxMean n hn), hxCov n hn,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div]
    rw [statRisk_def, ← integral_const_mul, ← hint_eq]
    exact integral_mono hint_q hint_W fun ω ↦ hpt n ω
  refine ⟨hopt, hbound, ?_⟩
  rcases isEmpty_or_nonempty ODPair with hE | hNE
  · refine ⟨0, le_rfl, fun n _ ↦ ?_⟩
    have hzero : ∀ ω, qTrue - qHatRV n ω = 0 := fun ω ↦ by ext rs; exact (hE.false rs).elim
    rw [statRisk_def, show (fun ω ↦ ‖qTrue - qHatRV n ω‖ ^ 2) = fun _ ↦ (0 : ℝ) from
      funext fun ω ↦ by rw [hzero ω, norm_zero, zero_pow two_ne_zero],
      integral_zero, zero_div]
  · set μ := NNLS.minSingularValSq D
    have hμ : 0 < μ := (NNLS.minSingularValSq_pos_iff_injective D).mpr hDinj
    have htr_nn : 0 ≤ (SigxHat⁻¹ * Sigx).trace := by
      have h := hbound 1 le_rfl; have hr := statRisk_nonneg (P 1) qTrue (qHatRV 1)
      simp only [Nat.cast_one, div_one] at h; exact (mul_nonneg hμ.le hr).trans h
    refine ⟨(SigxHat⁻¹ * Sigx).trace / μ, div_nonneg htr_nn hμ.le, fun n hn ↦ ?_⟩
    rw [div_div, mul_comm μ (n : ℝ), ← div_div, le_div_iff₀' hμ]
    exact hbound n hn

/-- Clipped Moore–Penrose estimator `max(D⁺ (W xBar), 0)` (Lemma 1, `SODE.tex:1232`). -/
def clippedPinvEstimator {ODPair ObsLink : Type*} [Fintype ODPair] [Fintype ObsLink]
    [DecidableEq ObsLink] (SigxHat : Matrix ObsLink ObsLink ℝ) (A : Matrix ObsLink ODPair ℝ)
    (xBar : EuclideanSpace ℝ ObsLink) : EuclideanSpace ℝ ODPair :=
  posPart ((whitener SigxHat * A).pinv.toEuclideanLin ((whitener SigxHat).toEuclideanLin xBar))
lemma clippedPinvEstimator_def {ODPair ObsLink : Type*} [Fintype ODPair] [Fintype ObsLink]
    [DecidableEq ObsLink] (SigxHat : Matrix ObsLink ObsLink ℝ) (A : Matrix ObsLink ODPair ℝ)
    (xBar : EuclideanSpace ℝ ObsLink) :
    clippedPinvEstimator SigxHat A xBar =
      posPart ((whitener SigxHat * A).pinv.toEuclideanLin
        ((whitener SigxHat).toEuclideanLin xBar)) := by unfold clippedPinvEstimator; rfl

private lemma clippedPinv_matrix_eq {ODPair ObsLink : Type*} [Fintype ODPair] [DecidableEq ODPair]
    [Fintype ObsLink] [DecidableEq ObsLink] {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hShat : SigxHat.PosDef) {A : Matrix ObsLink ODPair ℝ}
    (hinj : Function.Injective A.toEuclideanLin) :
    let W := whitener SigxHat
    let G := Aᵀ * SigxHat⁻¹ * A
    (W * A).pinv * (W * A) = 1 ∧ (W * A).pinv * W = G⁻¹ * Aᵀ * SigxHat⁻¹ := by
  dsimp only; set W := whitener SigxHat; set D := W * A; set G := Aᵀ * SigxHat⁻¹ * A
  have hDmul : Function.Injective D.mulVec := fun u v huv ↦ by
    have h1 : D.toEuclideanLin (WithLp.toLp 2 u) = D.toEuclideanLin (WithLp.toLp 2 v) := by
      ext i; exact congrFun huv i
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply] at h1
    exact congrArg WithLp.ofLp (hinj (whitener_injective hShat h1))
  have hpinv : D.pinv = (Dᵀ * D)⁻¹ * Dᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hDmul
  have hDtD : Dᵀ * D = G := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᵀ W A, whitener_transpose_mul_self hShat]
    simp only [G, Matrix.mul_assoc]
  have hG : G.PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hShat.inv.conjTranspose_mul_mul_same fun u v huv ↦
        congrArg WithLp.ofLp (hinj (congrArg (WithLp.toLp 2) huv))
  have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  refine ⟨?_, ?_⟩
  · rw [hpinv, Matrix.mul_assoc, hDtD, hGinv]
  · rw [hpinv, hDtD, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.mul_assoc,
      whitener_transpose_mul_self hShat, ← Matrix.mul_assoc G⁻¹ Aᵀ SigxHat⁻¹]

/-- **Repaired clipped pseudoinverse risk bound (`SODE.tex:1241-1269`)**:
exact trace bound and explicit operator-norm bound repairing the dropped $\hat{\Sigma}_x^{-1/2}$
in `SODE.tex:1251-1252` and missing dimension/trace factor in `SODE.tex:1265`. -/
theorem clippedPinv_risk_bound {Link ODPair Path ObsLink : Type*} {Ω : ℕ → Type*}
    [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [Fintype ObsLink] [DecidableEq ObsLink]
    [∀ n, MeasurableSpace (Ω n)] (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    (p : Path → ℝ) (hinj : Function.Injective
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin)
    {SigxHat : Matrix ObsLink ObsLink ℝ} (hShat : SigxHat.PosDef) (Sigx : Matrix ObsLink ObsLink ℝ)
    {qTrue : EuclideanSpace ℝ ODPair} (hqTrue : ∀ rs, 0 ≤ qTrue rs)
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (xBarRV : (n : ℕ) → Ω n → EuclideanSpace ℝ ObsLink) (hxMem : ∀ n, MemLp (xBarRV n) 2 (P n))
    (hxMean : ∀ n ≥ 1, ∫ ω, xBarRV n ω ∂(P n) =
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin qTrue)
    (hxCov : ∀ n ≥ 1, TauCeti.covMatrix ((P n).map (xBarRV n)) = (n : ℝ)⁻¹ • Sigx) :
    let W := whitener SigxHat
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let G := Aᵀ * SigxHat⁻¹ * A
    let K := G⁻¹ * Aᵀ * SigxHat⁻¹
    let qClipRV := fun n (ω : Ω n) ↦ clippedPinvEstimator SigxHat A (xBarRV n ω)
    ∀ n ≥ 1,
      statRisk (P n) qTrue (qClipRV n) ≤ (Kᵀ * K * Sigx).trace / (n : ℝ) ∧
      statRisk (P n) qTrue (qClipRV n) ≤
        (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖ * (W * Sigx * W).trace) / (n : ℝ) ∧
      statRisk (P n) qTrue (qClipRV n) ≤
        (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖ * (Fintype.card ObsLink : ℝ) *
          ‖W * Sigx * W‖) / (n : ℝ) := by
  dsimp only; set W := whitener SigxHat
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  set G := Aᵀ * SigxHat⁻¹ * A; set K := G⁻¹ * Aᵀ * SigxHat⁻¹
  have ⟨hpinv_left, hKW⟩ := clippedPinv_matrix_eq hShat hinj
  have hKeq : K = (W * A).pinv * W := hKW.symm
  have hKA : K * A = 1 := by
    rw [hKeq, Matrix.mul_assoc]; exact hpinv_left
  have hpt1 : ∀ x : EuclideanSpace ℝ ObsLink,
      ‖qTrue - clippedPinvEstimator SigxHat A x‖ ^ 2 ≤
        ‖K.toEuclideanLin (x - A.toEuclideanLin qTrue)‖ ^ 2 := fun x ↦ by
    have h1 := norm_sub_posPart_le hqTrue
      (u := (W * A).pinv.toEuclideanLin (W.toEuclideanLin x))
    have hKapp : K.toEuclideanLin x = (W * A).pinv.toEuclideanLin (W.toEuclideanLin x) := by
      rw [hKeq, toEuclideanLin_mul_apply]
    have hKq : K.toEuclideanLin (A.toEuclideanLin qTrue) = qTrue := by
      rw [← toEuclideanLin_mul_apply, hKA, Matrix.toLpLin_one, LinearMap.id_apply]
    calc ‖qTrue - clippedPinvEstimator SigxHat A x‖ ^ 2
        = ‖qTrue - posPart ((W * A).pinv.toEuclideanLin (W.toEuclideanLin x))‖ ^ 2 := by
          rw [clippedPinvEstimator_def]
      _ ≤ ‖qTrue - (W * A).pinv.toEuclideanLin (W.toEuclideanLin x)‖ ^ 2 := h1
      _ = ‖qTrue - K.toEuclideanLin x‖ ^ 2 := by rw [← hKapp]
      _ = ‖K.toEuclideanLin (x - A.toEuclideanLin qTrue)‖ ^ 2 := by
          rw [map_sub, hKq, norm_sub_rev]
  have hW_norm_sq : ‖W‖ ^ 2 = ‖SigxHat⁻¹‖ := by
    calc ‖W‖ ^ 2 = ‖W‖ * ‖W‖ := sq _
      _ = ‖Wᴴ * W‖ := (Matrix.l2_opNorm_conjTranspose_mul_self W).symm
      _ = ‖SigxHat⁻¹‖ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, whitener_transpose_mul_self hShat]
  have hK_factor : K = (G⁻¹ * Aᵀ * W) * W := by
    calc K = G⁻¹ * Aᵀ * SigxHat⁻¹ := rfl
      _ = G⁻¹ * Aᵀ * (W * W) := by rw [whitener_mul_self hShat]
      _ = (G⁻¹ * Aᵀ * W) * W := by simp only [Matrix.mul_assoc]
  have hpt2 : ∀ x : EuclideanSpace ℝ ObsLink,
      ‖K.toEuclideanLin (x - A.toEuclideanLin qTrue)‖ ^ 2 ≤
        (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖) *
          ‖W.toEuclideanLin (x - A.toEuclideanLin qTrue)‖ ^ 2 := fun x ↦ by
    rw [hK_factor, toEuclideanLin_mul_apply]
    have h1 := norm_toEuclideanLin_le_l2_opNorm (G⁻¹ * Aᵀ * W)
      (W.toEuclideanLin (x - A.toEuclideanLin qTrue))
    have h2 : ‖G⁻¹ * Aᵀ * W‖ ≤ ‖G⁻¹‖ * ‖Aᵀ‖ * ‖W‖ :=
      (Matrix.l2_opNorm_mul (G⁻¹ * Aᵀ) W).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul G⁻¹ Aᵀ) (norm_nonneg W))
    have h3 : ‖(G⁻¹ * Aᵀ * W).toEuclideanLin (W.toEuclideanLin (x - A.toEuclideanLin qTrue))‖ ≤
        (‖G⁻¹‖ * ‖Aᵀ‖ * ‖W‖) * ‖W.toEuclideanLin (x - A.toEuclideanLin qTrue)‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    calc ‖(G⁻¹ * Aᵀ * W).toEuclideanLin (W.toEuclideanLin (x - A.toEuclideanLin qTrue))‖ ^ 2
        ≤ ((‖G⁻¹‖ * ‖Aᵀ‖ * ‖W‖) * ‖W.toEuclideanLin (x - A.toEuclideanLin qTrue)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖W‖ ^ 2) *
            ‖W.toEuclideanLin (x - A.toEuclideanLin qTrue)‖ ^ 2 := by ring
      _ = (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖) *
            ‖W.toEuclideanLin (x - A.toEuclideanLin qTrue)‖ ^ 2 := by rw [hW_norm_sq]
  intro n hn
  have hdiffMem : MemLp (fun ω ↦ xBarRV n ω - A.toEuclideanLin qTrue) 2 (P n) :=
    (hxMem n).sub (memLp_const _)
  have hKMem : MemLp (fun ω ↦ K.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)) 2 (P n) :=
    K.toEuclideanLin.toContinuousLinearMap.comp_memLp' hdiffMem
  have hWMem : MemLp (fun ω ↦ W.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)) 2 (P n) :=
    W.toEuclideanLin.toContinuousLinearMap.comp_memLp' hdiffMem
  have hint_K : Integrable (fun ω ↦
      ‖K.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)‖ ^ 2) (P n) :=
    hKMem.norm.integrable_sq
  have hint_W : Integrable (fun ω ↦
      ‖W.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)‖ ^ 2) (P n) :=
    hWMem.norm.integrable_sq
  have hcont_clip : Continuous (clippedPinvEstimator SigxHat A) :=
    lipschitzWith_posPart.continuous.comp
      ((W * A).pinv.toEuclideanLin.continuous_of_finiteDimensional.comp
        W.toEuclideanLin.continuous_of_finiteDimensional)
  have haesm_clip : AEStronglyMeasurable
      (fun ω ↦ ‖qTrue - clippedPinvEstimator SigxHat A (xBarRV n ω)‖ ^ 2) (P n) :=
    ((continuous_const.sub continuous_id).norm.pow 2).comp_aestronglyMeasurable
      (hcont_clip.comp_aestronglyMeasurable (hxMem n).aestronglyMeasurable)
  have hint_clip : Integrable (fun ω ↦
      ‖qTrue - clippedPinvEstimator SigxHat A (xBarRV n ω)‖ ^ 2) (P n) :=
    hint_K.mono' haesm_clip (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt1 (xBarRV n ω))
  have hr1 : statRisk (P n) qTrue (fun ω ↦ clippedPinvEstimator SigxHat A (xBarRV n ω)) ≤
      (Kᵀ * K * Sigx).trace / (n : ℝ) := by
    have heq : ∫ ω, ‖K.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)‖ ^ 2 ∂(P n) =
        (Kᵀ * K * Sigx).trace / (n : ℝ) := by
      rw [integral_norm_mulVec_sq hdiffMem K, secondMomentMatrix_sub_mean_eq_cov (hxMem n)
        (hxMean n hn), hxCov n hn, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div]
    rw [statRisk_def, ← heq]; exact integral_mono hint_clip hint_K fun ω ↦ hpt1 (xBarRV n ω)
  have hr2 : statRisk (P n) qTrue (fun ω ↦ clippedPinvEstimator SigxHat A (xBarRV n ω)) ≤
      (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖ * (W * Sigx * W).trace) / (n : ℝ) := by
    have heq : ∫ ω, (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖) *
          ‖W.toEuclideanLin (xBarRV n ω - A.toEuclideanLin qTrue)‖ ^ 2 ∂(P n) =
        (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖ * (W * Sigx * W).trace) / (n : ℝ) := by
      rw [integral_const_mul, integral_norm_mulVec_sq hdiffMem W,
        secondMomentMatrix_sub_mean_eq_cov (hxMem n) (hxMean n hn), hxCov n hn,
        whitener_transpose, show whitener SigxHat = W from rfl,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_assoc W W Sigx, Matrix.trace_mul_comm W (W * Sigx), inv_mul_eq_div]
      ring
    rw [statRisk_def, ← heq]
    exact integral_mono hint_clip (hint_W.const_mul _) fun ω ↦
      (hpt1 (xBarRV n ω)).trans (hpt2 (xBarRV n ω))
  have hr3 : statRisk (P n) qTrue (fun ω ↦ clippedPinvEstimator SigxHat A (xBarRV n ω)) ≤
      (‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖ * (Fintype.card ObsLink : ℝ) *
        ‖W * Sigx * W‖) / (n : ℝ) := by
    have htr_le : (W * Sigx * W).trace ≤ (Fintype.card ObsLink : ℝ) * ‖W * Sigx * W‖ :=
      (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using Matrix.norm_trace_le_card_mul_l2_opNorm (W * Sigx * W))
    have hfac_nn : 0 ≤ ‖G⁻¹‖ ^ 2 * ‖Aᵀ‖ ^ 2 * ‖SigxHat⁻¹‖ := by positivity
    refine hr2.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    have hmul := mul_le_mul_of_nonneg_left htr_le hfac_nn
    linarith
  exact ⟨hr1, hr2, hr3⟩

/-- **Corollary for i.i.d. Gaussian observed link counts (Proposition 9, `SODE.tex:762-765`)**:
specialization to i.i.d. draws $\mathsf{x}_i^o \sim \mathcal{N}(\Delta^o \tilde{p} q, \Sigma_x^o)$
with sample mean `TauCeti.finiteMean`, covering both Eq. (18) and GESTA-reduced Eq. (22)
without historical prior (`SigqHInv = 0`). -/
theorem pro_better_iid_gaussian_risk {Link ODPair Path ObsLink : Type*}
    {Ω : ℕ → Type*} [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
    [Fintype ObsLink] [DecidableEq ObsLink] [∀ n, MeasurableSpace (Ω n)]
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    {p : Path → ℝ} (hp : IsRouteChoiceProb net p) (hinj : Function.Injective
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin)
    {SigxHat Sigx : Matrix ObsLink ObsLink ℝ} (hShat : SigxHat.PosDef) (hSigx : Sigx.PosSemidef)
    {qTrue : EuclideanSpace ℝ ODPair} (hqTrue : ∀ rs, 0 ≤ qTrue rs)
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Fin n → Ω n → EuclideanSpace ℝ ObsLink)
    (hind : ∀ n, iIndepFun (X n) (P n))
    (hX : ∀ n, 1 ≤ n → ∀ (i : Fin n), HasLaw (X n i) (multivariateGaussian
      ((obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin qTrue) Sigx) (P n)) :
    let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ (hind n).isProbabilityMeasure
    let W := whitener SigxHat
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let xBar := fun n (ω : Ω n) ↦ TauCeti.finiteMean ℝ (fun i : Fin n ↦ X n i ω)
    let qHat := fun n (ω : Ω n) ↦ nnlsSolver (W * A) (W.toEuclideanLin (xBar n ω))
    (∀ n ≥ 1, NNLS.minSingularValSq (W * A) * statRisk (P n) qTrue (qHat n) ≤
      (SigxHat⁻¹ * Sigx).trace / (n : ℝ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, statRisk (P n) qTrue (qHat n) ≤ C / (n : ℝ)) ∧
    (∀ n (ω : Ω n), IsCongestedEquilibriumPFEOpt net obs n (xBar n ω) SigxHat⁻¹ 0 0
      {f | ∃ q : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q rs) ∧
        f = (routeChoiceMat net p).toEuclideanLin q}
      ((routeChoiceMat net p).toEuclideanLin (qHat n ω))) := by
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ (hind n).isProbabilityMeasure
  dsimp only; set W := whitener SigxHat
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  let xBar : (n : ℕ) → Ω n → EuclideanSpace ℝ ObsLink :=
    fun n ω ↦ TauCeti.finiteMean ℝ (fun i : Fin n ↦ X n i ω)
  let qHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ODPair :=
    fun n ω ↦ nnlsSolver (W * A) (W.toEuclideanLin (xBar n ω))
  have hlaw : ∀ n ≥ 1, HasLaw (xBar n) (multivariateGaussian (A.toEuclideanLin qTrue)
      ((n : ℝ)⁻¹ • Sigx)) (P n) := fun n hn ↦
    linkFlowSampleMean_finiteMean_hasLaw hn (A.toEuclideanLin qTrue) hSigx (hind n) (hX n hn)
  have hxMem : ∀ n, MemLp (xBar n) 2 (P n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [xBar, TauCeti.finiteMean_eq_inv_smul_sum, Finset.univ_eq_empty,
        Finset.sum_empty, smul_zero]; exact memLp_const 0
    · exact (hlaw n (Nat.pos_of_ne_zero hn)).memLp IsGaussian.memLp_two_id
  have hxMean : ∀ n ≥ 1, ∫ ω, xBar n ω ∂(P n) = A.toEuclideanLin qTrue := fun n hn ↦ by
    rw [(hlaw n hn).integral_eq, integral_id_multivariateGaussian]
  have hxCov : ∀ n ≥ 1, TauCeti.covMatrix ((P n).map (xBar n)) = (n : ℝ)⁻¹ • Sigx :=
    fun n hn ↦ by
      rw [(hlaw n hn).map_eq, covMatrix_multivariateGaussian _ (hSigx.smul (by positivity))]
  have ⟨hopt_tra, hbd, hO⟩ := traOD_risk_bound net obs p hinj hShat Sigx hqTrue P xBar
    hxMem hxMean hxCov
  have hcongested : ∀ n (ω : Ω n), IsCongestedEquilibriumPFEOpt net obs n (xBar n ω) SigxHat⁻¹ 0 0
      {f | ∃ q : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q rs) ∧
        f = (routeChoiceMat net p).toEuclideanLin q}
      ((routeChoiceMat net p).toEuclideanLin (qHat n ω)) := fun n ω ↦ by
    have hopt := (isUncongestedGLSOpt_iff net obs p n (xBar n ω) SigxHat⁻¹ (qHat n ω)).mp
      (hopt_tra n ω)
    rw [isCongestedEquilibriumPFEOpt_iff]
    refine ⟨⟨qHat n ω, hopt.1, rfl⟩, ?_⟩
    rintro f' ⟨q', hq', rfl⟩
    simp only [congestedEquilibriumPFEObj_apply,
      congestedPFEObj_routeChoiceMat net obs n (xBar n ω) SigxHat⁻¹ 0 0 hp,
      uncongestedHistGLSObj_apply, map_zero, LinearMap.zero_apply, inner_zero_right, add_zero]
    exact hopt.2 q' hq'
  exact ⟨hbd, hO, hcongested⟩

/-- Concrete joint non-vacuity witness for `pro_better_iid_gaussian_risk` with non-diagonal
$\hat{\Sigma}_x \succ 0$, non-diagonal $\Sigma_x \succ 0$, injective $\Delta^o \tilde{p}$, and
strictly positive demand `qTrue = !₂[5, 3]`. -/
theorem observabilityAndRisk_realizable_witness :
    let net : TransportNetwork (Fin 2) (Fin 2) (Fin 2) := ⟨1, id⟩
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let SigxHat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let Sigx : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 3]
    let qTrue : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 3]
    let A := obsLinkPathIncidence net id * routeChoiceMat net p
    let P (n : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun _ ↦ multivariateGaussian (A.toEuclideanLin qTrue) Sigx
    let xBar (n : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin 2)) := TauCeti.finiteMean ℝ ω
    let qHat (n : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin 2)) :=
      nnlsSolver (whitener SigxHat * A) ((whitener SigxHat).toEuclideanLin (xBar n ω))
    IsRouteChoiceProb net p ∧ Function.Injective A.toEuclideanLin ∧
      SigxHat.PosDef ∧ Sigx.PosDef ∧ (∀ rs, 0 ≤ qTrue rs) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, statRisk (P n) qTrue (qHat n) ≤ C / (n : ℝ) := by
  let net : TransportNetwork (Fin 2) (Fin 2) (Fin 2) := ⟨1, id⟩
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let SigxHat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let Sigx : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 3]
  let qTrue : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 3]
  have hp : IsRouteChoiceProb net p := by
    refine ⟨fun _ ↦ zero_le_one, fun rs ↦ ?_⟩
    rw [Finset.sum_filter, Fin.sum_univ_two]; fin_cases rs <;> simp [net, p]
  have hA1 : obsLinkPathIncidence net id * routeChoiceMat net p = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [net, p, Matrix.mul_apply, Matrix.one_apply]
  have hinj : Function.Injective
      (obsLinkPathIncidence net id * routeChoiceMat net p).toEuclideanLin := by
    rw [hA1, Matrix.toLpLin_one]; exact Function.injective_id
  have hpd2 : ∀ a : ℝ, a = 2 ∨ a = 3 → (!![a, (1 : ℝ); 1, a] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    fun a h ↦ by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
      have h01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
      have hq : star v ⬝ᵥ !![a, (1 : ℝ); 1, a] *ᵥ v =
          (a - 1) * (v 0 ^ 2 + v 1 ^ 2) + (v 0 + v 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hq]; rcases h with rfl | rfl
      · rcases h01 with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
      · rcases h01 with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
  have hShat : SigxHat.PosDef := hpd2 2 (Or.inl rfl)
  have hSigx : Sigx.PosDef := hpd2 3 (Or.inr rfl)
  have hq : ∀ rs : Fin 2, 0 ≤ qTrue rs := fun rs ↦ by fin_cases rs <;> norm_num [qTrue]
  let P (n : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    Measure.pi fun _ ↦ multivariateGaussian
      ((obsLinkPathIncidence net id * routeChoiceMat net p).toEuclideanLin qTrue) Sigx
  let X : (n : ℕ) → Fin n → (Fin n → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun _ i ω ↦ ω i
  have hind : ∀ n, iIndepFun (X n) (P n) := fun n ↦ iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ n, 1 ≤ n → ∀ (i : Fin n),
      HasLaw (X n i)
        (multivariateGaussian
          ((obsLinkPathIncidence net id * routeChoiceMat net p).toEuclideanLin qTrue) Sigx)
        (P n) := fun n _ i ↦ (measurePreserving_eval (fun _ : Fin n ↦ _) i).hasLaw
  exact ⟨hp, hinj, hShat, hSigx, hq,
    (pro_better_iid_gaussian_risk net id hp hinj hShat hSigx.posSemidef hq P X hind hX).2.1⟩

end RepairedRiskBounds

end Papers.arxiv_1901_10068
