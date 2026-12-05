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

public import Papers.arxiv_1901_10068.DemandMeanEstimation

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closed-Form Historical O-D Estimator, Consistency, Variance Shrinkage, and Bias

Formalizes the closed-form normal-equation estimator for Eq. (20) and Remarks 2 and 4
(Section 3.6.2) of Ma and Qian, *"Statistical inference of probabilistic origin-destination
demand using day-to-day traffic data"* (`arXiv:1901.10068v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1901_10068.uncongestedHistEstimator`,
  `Papers.arxiv_1901_10068.isMinOn_univ_uncongestedHistGLSObj`,
  `Papers.arxiv_1901_10068.isUncongestedHistGLSOpt_uncongestedHistEstimator_of_nonneg`:
  closed-form normal-equation solution, unconstrained optimality, and constrained Eq. (20)
  optimality when nonnegative.
* `Papers.arxiv_1901_10068.uncongestedHistEstimator_zero`,
  `Papers.arxiv_1901_10068.uncongestedHistEstimator_eq_weighted_avg`,
  `Papers.arxiv_1901_10068.tendsto_uncongestedHistEstimator_atTop`,
  `Papers.arxiv_1901_10068.uncongestedHistEstimator_cov_shrinkage`: Remark 2 ($n = 0$ prior
  recovery, weighted average, consistency limit, and $O(1/n)$ covariance shrinkage).
* `Papers.arxiv_1901_10068.integral_uncongestedHistEstimator_sub`,
  `Papers.arxiv_1901_10068.uncongestedHistEstimator_biased_of_ne`: Remark 4 exact bias
  formula and biasedness when $q^H \neq q$.

## Source correspondence

* `SODE.tex:506-510` (Section 3.6.2, Remark 2): `uncongestedHistEstimator`,
  `uncongestedHistEstimator_zero`, `uncongestedHistEstimator_eq_weighted_avg`,
  `tendsto_uncongestedHistEstimator_atTop`, `uncongestedHistEstimator_cov_shrinkage`.
* `SODE.tex:517-519` (Section 3.6.2, Remark 4): `integral_uncongestedHistEstimator_sub`,
  `uncongestedHistEstimator_biased_of_ne`.

## Formalization notes

* `SODE.tex:506-510, 517-519` (Remarks 2 and 4): formalized for the unconstrained normal-equation
  estimator `uncongestedHistEstimator`, which agrees with nonnegativity-constrained Eq. (20)
  whenever it is coordinatewise nonnegative. Remark 2 covariance shrinkage applies for $n \ge 1$
  (at $n = 0$ the estimator equals $q^H$ with zero variance), and boundary clipping at $0$ can
  offset downward prior shrinkage in Remark 4 when $0 < q^H < q$.
-/

public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1901_10068

section Helpers

private lemma toEuclideanLin_mul_apply {m n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) (x : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

private lemma smul_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n] (c : ℝ)
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma isSymm_of_posSemidef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hM.isHermitian.eq i) j

private lemma normalMat_posDef {Link ODPair Path ObsLink : Type*} [Finite ODPair]
    [DecidableEq ODPair] [Fintype Path] [Fintype ObsLink] (net : TransportNetwork Link ODPair Path)
    (obs : ObsLink → Link) (p : Path → ℝ) (n : ℕ) {SigxInv : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxInv.PosSemidef) {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef) :
    ((n : ℝ) • ((obsLinkPathIncidence net obs * routeChoiceMat net p)ᵀ * SigxInv *
      (obsLinkPathIncidence net obs * routeChoiceMat net p)) + SigqHInv).PosDef := by
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  have hcongr : (Aᵀ * SigxInv * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hSigx.mul_mul_conjTranspose_same Aᵀ
  exact Matrix.PosDef.posSemidef_add (hcongr.smul (Nat.cast_nonneg n)) hSigqH

private lemma smul_add_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G SigqHInv : Matrix ι ι ℝ} (hG : G.PosDef) (hSigqH : SigqHInv.PosDef) {n : ℕ} (hn : 1 ≤ n) :
    (G + (n : ℝ)⁻¹ • SigqHInv).PosDef ∧
      ((n : ℝ) • G + SigqHInv)⁻¹ = (n : ℝ)⁻¹ • (G + (n : ℝ)⁻¹ • SigqHInv)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK : (G + (n : ℝ)⁻¹ • SigqHInv).PosDef :=
    hG.add_posSemidef (hSigqH.posSemidef.smul (inv_nonneg.mpr (Nat.cast_nonneg n)))
  refine ⟨hK, Matrix.inv_eq_right_inv ?_⟩
  have hfact : (n : ℝ) • G + SigqHInv = (n : ℝ) • (G + (n : ℝ)⁻¹ • SigqHInv) := by
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  rw [hfact, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hn0, one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK.det_pos.ne')]

private lemma continuous_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : Continuous fun M : Matrix m n ℝ ↦ M.toEuclideanLin v := by
  have hfun : (fun M : Matrix m n ℝ ↦ M.toEuclideanLin v) =
      (WithLp.equiv 2 (m → ℝ)).symm ∘ fun M : Matrix m n ℝ ↦ fun i : m ↦ (M *ᵥ v.ofLp) i := rfl
  rw [hfun]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.continuous.comp <|
    continuous_pi fun i ↦ ?_
  simp_rw [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_id.matrix_elem i j).mul continuous_const

private lemma covMatrix_affine_map {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι)
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) :
    TauCeti.covMatrix (P.map fun ω ↦ A.toEuclideanLin (X ω) + m) =
      A * TauCeti.covMatrix (P.map X) * Aᵀ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hmX := hX.aestronglyMeasurable.aemeasurable
  have hμ : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hmX).mpr hX
  have hcomp : (fun ω ↦ A.toEuclideanLin (X ω) + m) = fun ω ↦ L (X ω) + m :=
    funext fun ω ↦ by simp [L, Matrix.toEuclideanCLM_apply]
  have hmap : P.map (fun ω ↦ A.toEuclideanLin (X ω) + m) = ((P.map X).map L).map (m + ·) := by
    rw [Measure.map_map (by fun_prop) L.continuous.measurable,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmX]
    congr 1; funext ω; simp [L, Matrix.toEuclideanCLM_apply, add_comm]
  have hmem : MemLp id 2 (P.map (fun ω ↦ A.toEuclideanLin (X ω) + m)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (hcomp ▸ ((L.comp_memLp' hX).add (memLp_const m)).aestronglyMeasurable.aemeasurable)).mpr
      (hcomp ▸ (L.comp_memLp' hX).add (memLp_const m))
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_)
  rw [← TauCeti.covarianceBilin_eq_covMatrix _ hmem, hmap, covarianceBilin_map_const_add,
    covarianceBilin_map hμ L, TauCeti.covarianceBilin_eq_covMatrix _ hμ,
    Matrix.adjoint_toEuclideanCLM]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanCLM_apply] using
    (Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose (𝕜 := ℝ) A
      (TauCeti.covMatrix (P.map X)) x y).symm

private lemma normalMat_limit_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G SigqHInv : Matrix ι ι ℝ} (hG : G.PosDef) :
    Filter.Tendsto (fun n : ℕ ↦ (G + ((n : ℝ)⁻¹) • SigqHInv)⁻¹) Filter.atTop (𝓝 G⁻¹) := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ G + ((n : ℝ)⁻¹) • SigqHInv) Filter.atTop (𝓝 G) := by
    simpa only [zero_smul, add_zero, Function.comp_def] using (tendsto_const_nhds (x := G)).add
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul
        (tendsto_const_nhds (x := SigqHInv)))
  exact (continuousAt_matrix_inv G
    (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hG.det_pos.ne')).tendsto.comp ht

end Helpers

/-! ### 1. Closed-form historical O-D estimator and Remarks 2 and 4 (`SODE.tex:506-519`) -/

section Remarks2And4

variable {Link ODPair Path ObsLink : Type*} [Fintype ODPair] [DecidableEq ODPair]
  [Fintype Path] [Fintype ObsLink] [DecidableEq ObsLink]

section GeneralObs
variable (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)

/-- Closed-form interior normal-equation estimator (Eq. (20), `SODE.tex:506-510`). -/
def uncongestedHistEstimator (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (qH : EuclideanSpace ℝ ODPair)
    (SigqHInv : Matrix ODPair ODPair ℝ) : EuclideanSpace ℝ ODPair :=
  let A := obsLinkPathIncidence net obs * routeChoiceMat net p
  ((n : ℝ) • (Aᵀ * SigxInv * A) + SigqHInv)⁻¹.toEuclideanLin
    ((n : ℝ) • (Aᵀ * SigxInv).toEuclideanLin xBar + SigqHInv.toEuclideanLin qH)
@[simp] lemma uncongestedHistEstimator_apply (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (qH : EuclideanSpace ℝ ODPair)
    (SigqHInv : Matrix ODPair ODPair ℝ) (rs : ODPair) :
    (uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv) rs =
      (((n : ℝ) • ((obsLinkPathIncidence net obs * routeChoiceMat net p)ᵀ * SigxInv *
        (obsLinkPathIncidence net obs * routeChoiceMat net p)) + SigqHInv)⁻¹.toEuclideanLin
        ((n : ℝ) • ((obsLinkPathIncidence net obs * routeChoiceMat net p)ᵀ *
          SigxInv).toEuclideanLin xBar + SigqHInv.toEuclideanLin qH)) rs := by
  unfold uncongestedHistEstimator; rfl
lemma uncongestedHistEstimator_def (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (qH : EuclideanSpace ℝ ODPair)
    (SigqHInv : Matrix ODPair ODPair ℝ) :
    uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv =
      ((n : ℝ) • ((obsLinkPathIncidence net obs * routeChoiceMat net p)ᵀ * SigxInv *
        (obsLinkPathIncidence net obs * routeChoiceMat net p)) + SigqHInv)⁻¹.toEuclideanLin
        ((n : ℝ) • ((obsLinkPathIncidence net obs * routeChoiceMat net p)ᵀ *
          SigxInv).toEuclideanLin xBar + SigqHInv.toEuclideanLin qH) := by
  ext rs; exact uncongestedHistEstimator_apply net obs p n xBar SigxInv qH SigqHInv rs

private lemma uncongestedHistEstimator_affine (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (qH : EuclideanSpace ℝ ODPair)
    (SigqHInv : Matrix ODPair ODPair ℝ) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let M := (n : ℝ) • (Aᵀ * SigxInv * A) + SigqHInv
    uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv =
      (M⁻¹ * ((n : ℝ) • (Aᵀ * SigxInv))).toEuclideanLin xBar +
        M⁻¹.toEuclideanLin (SigqHInv.toEuclideanLin qH) := by
  dsimp only; rw [uncongestedHistEstimator_def, map_add, map_smul, ← toEuclideanLin_mul_apply,
    ← smul_toEuclideanLin_apply, ← Matrix.mul_smul]

/-- Global unconstrained optimality and uniqueness of `uncongestedHistEstimator` on `Set.univ`. -/
theorem isMinOn_univ_uncongestedHistGLSObj (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    {SigxInv : Matrix ObsLink ObsLink ℝ} (hSigx : SigxInv.PosSemidef)
    (qH : EuclideanSpace ℝ ODPair) {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef) :
    let qHat := uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv
    IsMinOn (uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv) Set.univ qHat ∧
      ∀ q', IsMinOn (uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv) Set.univ q' →
        q' = qHat := by
  dsimp only; have hM := normalMat_posDef net obs p n hSigx hSigqH
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  let M := (n : ℝ) • (Aᵀ * SigxInv * A) + SigqHInv; let H := (2 : ℝ) • M
  let rhs := (n : ℝ) • ((Aᵀ * SigxInv) *ᵥ xBar.ofLp) + SigqHInv *ᵥ qH.ofLp
  let g := -(2 : ℝ) • rhs
  let C := (n : ℝ) * ⟪xBar, SigxInv.toEuclideanLin xBar⟫ + ⟪qH, SigqHInv.toEuclideanLin qH⟫
  have hH : H.PosDef := hM.smul (zero_lt_two : (0 : ℝ) < 2)
  have hqp : ∀ q, uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q =
      Optimization.qpObj H g q.ofLp + C :=
    uncongestedHistGLSObj_eq_qpObj net obs p n xBar
      (isSymm_of_posSemidef hSigx) qH (isSymm_of_posSemidef hSigqH.posSemidef)
  have hqHat : (uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv).ofLp =
      Optimization.qpUnconstrainedMin H g := by
    have hHinv : H⁻¹ = (2 : ℝ)⁻¹ • M⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num,
        one_smul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')]
    rw [uncongestedHistEstimator_def, Optimization.qpUnconstrainedMin_def, hHinv]
    change M⁻¹ *ᵥ rhs = -(((2 : ℝ)⁻¹ • M⁻¹) *ᵥ (-(2 : ℝ) • rhs))
    rw [Matrix.smul_mulVec, neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg, neg_neg,
      smul_smul]; norm_num
  have hmin_qp := Optimization.isMin_qpUnconstrainedMin hH g
  refine ⟨fun q' _ ↦ ?_, fun q' hq' ↦ WithLp.ofLp_injective 2 ?_⟩
  · change uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv _ ≤
      uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q'
    rw [hqp, hqp, hqHat]; exact add_le_add_left (hmin_qp (Set.mem_univ q'.ofLp)) C
  · refine (Optimization.eq_qpUnconstrainedMin_of_isMin hH fun y _ ↦ ?_).trans hqHat.symm
    have hle := hq' (Set.mem_univ (WithLp.toLp 2 y))
    change uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q' ≤
      uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv (WithLp.toLp 2 y) at hle
    rw [hqp, hqp] at hle; exact (add_le_add_iff_right C).mp hle

/-- Whenever `uncongestedHistEstimator` is coordinatewise nonnegative, it is the unique
constrained minimizer of Eq. (20) (`IsUncongestedHistGLSOpt`). -/
theorem isUncongestedHistGLSOpt_uncongestedHistEstimator_of_nonneg (n : ℕ)
    (xBar : EuclideanSpace ℝ ObsLink) {SigxInv : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxInv.PosSemidef) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef)
    (hnn : ∀ rs, 0 ≤ uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv rs) :
    IsUncongestedHistGLSOpt net obs p n xBar SigxInv qH SigqHInv
      (uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv) :=
  (isUncongestedHistGLSOpt_iff net obs p n xBar SigxInv qH SigqHInv _).mpr
    ⟨hnn, fun q' _ ↦
      (isMinOn_univ_uncongestedHistGLSObj net obs p n xBar hSigx qH hSigqH).1 (Set.mem_univ q')⟩

/-- **Remark 2 (`SODE.tex:509`, $n = 0$ case)**: at $n = 0$, the estimator equals $q^H$. -/
theorem uncongestedHistEstimator_zero (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hdet : SigqHInv.det ≠ 0) :
    uncongestedHistEstimator net obs p 0 xBar SigxInv qH SigqHInv = qH := by
  rw [uncongestedHistEstimator_def]; simp only [Nat.cast_zero, zero_smul, zero_add]
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- **Remark 4 (`SODE.tex:517-519`, exact bias formula)**: if $\mathbb{E}[\bar{x}^o] = A q$,
then $\mathbb{E}[\hat{q}(n)] - q = (n A^T \Sigma_x^{-1} A + \Sigma_q^{H,-1})^{-1} \Sigma_q^{H,-1}
(q^H - q)$. -/
theorem integral_uncongestedHistEstimator_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) {SigxInv : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxInv.PosSemidef) (qH qTrue : EuclideanSpace ℝ ODPair)
    {SigqH : Matrix ODPair ODPair ℝ} (hSigqH : SigqH.PosDef)
    {xBarRV : Ω → EuclideanSpace ℝ ObsLink} (hxInt : Integrable xBarRV P)
    (hxMean : ∫ ω, xBarRV ω ∂P =
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin qTrue) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let M := (n : ℝ) • (Aᵀ * SigxInv * A) + SigqH⁻¹
    (∫ ω, uncongestedHistEstimator net obs p n (xBarRV ω) SigxInv qH SigqH⁻¹ ∂P) - qTrue =
      (M⁻¹ * SigqH⁻¹).toEuclideanLin (qH - qTrue) := by
  dsimp only; set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  set M := (n : ℝ) • (Aᵀ * SigxInv * A) + SigqH⁻¹
  have hM : M.PosDef := normalMat_posDef net obs p n hSigx hSigqH.inv
  let L : EuclideanSpace ℝ ObsLink →L[ℝ] EuclideanSpace ℝ ODPair :=
    (M⁻¹ * ((n : ℝ) • (Aᵀ * SigxInv))).toEuclideanLin.toContinuousLinearMap
  have hfn : (fun ω ↦ uncongestedHistEstimator net obs p n (xBarRV ω) SigxInv qH SigqH⁻¹) =
      fun ω ↦ L (xBarRV ω) + M⁻¹.toEuclideanLin (SigqH⁻¹.toEuclideanLin qH) :=
    funext fun ω ↦ uncongestedHistEstimator_affine net obs p n (xBarRV ω) SigxInv qH SigqH⁻¹
  rw [hfn, integral_add (L.integrable_comp hxInt) (integrable_const _), integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, L.integral_comp_comm hxInt,
    hxMean]
  simp only [L, LinearMap.coe_toContinuousLinearMap']
  have hqTrue : qTrue = M⁻¹.toEuclideanLin (M.toEuclideanLin qTrue) := by
    rw [← toEuclideanLin_mul_apply,
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hM_app : M.toEuclideanLin qTrue =
      ((n : ℝ) • (Aᵀ * SigxInv * A)).toEuclideanLin qTrue + SigqH⁻¹.toEuclideanLin qTrue := by
    ext i; simp [M, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  nth_rw 2 [hqTrue]
  rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, toEuclideanLin_mul_apply, Matrix.smul_mul,
    hM_app, map_add, add_sub_add_left_eq_sub, ← map_sub M⁻¹.toEuclideanLin,
    ← map_sub SigqH⁻¹.toEuclideanLin, ← toEuclideanLin_mul_apply]

/-- **Remark 4 (`SODE.tex:517-519`, biasedness)**: if `qH ≠ qTrue` and $\Sigma_q^H \succ 0$, then
the Eq. (20) estimator $\hat{q}(n)$ is biased ($\mathbb{E}[\hat{q}(n)] \neq q$). -/
theorem uncongestedHistEstimator_biased_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) {SigxInv : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxInv.PosSemidef) {qH qTrue : EuclideanSpace ℝ ODPair} (hne : qH ≠ qTrue)
    {SigqH : Matrix ODPair ODPair ℝ} (hSigqH : SigqH.PosDef)
    {xBarRV : Ω → EuclideanSpace ℝ ObsLink} (hxInt : Integrable xBarRV P)
    (hxMean : ∫ ω, xBarRV ω ∂P =
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin qTrue) :
    ∫ ω, uncongestedHistEstimator net obs p n (xBarRV ω) SigxInv qH SigqH⁻¹ ∂P ≠ qTrue := by
  intro heq
  have hbias := integral_uncongestedHistEstimator_sub net obs p n hSigx qH qTrue hSigqH hxInt hxMean
  rw [heq, sub_self] at hbias
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  set M := (n : ℝ) • (Aᵀ * SigxInv * A) + SigqH⁻¹
  have hM : M.PosDef := normalMat_posDef net obs p n hSigx hSigqH.inv
  have h1 := congrArg M.toEuclideanLin hbias
  rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), Matrix.one_mul,
    map_zero] at h1
  have h2 := congrArg SigqH.toEuclideanLin h1
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv SigqH (isUnit_iff_ne_zero.mpr hSigqH.det_pos.ne'),
    Matrix.toLpLin_one, LinearMap.id_apply, map_zero] at h2
  exact sub_ne_zero.mpr hne h2.symm

end GeneralObs

private lemma gram_posDef_of_det_ne_zero {net : TransportNetwork Link ODPair Path}
    {obs : ODPair → Link} {p : Path → ℝ} {SigxInv : Matrix ODPair ODPair ℝ}
    (hSigx : SigxInv.PosDef) (hA : (obsLinkPathIncidence net obs * routeChoiceMat net p).det ≠ 0) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    (Aᵀ * SigxInv * A).PosDef := by
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  have hAi := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSigx.conjTranspose_mul_mul_same fun u v huv ↦ by
      simpa [Matrix.mulVec_mulVec, hAi] using congrArg A⁻¹.mulVec huv

/-- **Remark 2 (`SODE.tex:509`, weighted-average formula)**: for square invertible
$A = \Delta^o \tilde{p}$, `qHat(n)` is the matrix-weighted average of $A^{-1} \hat{x}^o$ and
$q^H$. -/
theorem uncongestedHistEstimator_eq_weighted_avg (net : TransportNetwork Link ODPair Path)
    (obs : ODPair → Link) (p : Path → ℝ) (n : ℕ) (xBar : EuclideanSpace ℝ ODPair)
    (SigxInv : Matrix ODPair ODPair ℝ) (qH : EuclideanSpace ℝ ODPair)
    (SigqHInv : Matrix ODPair ODPair ℝ)
    (hA : (obsLinkPathIncidence net obs * routeChoiceMat net p).det ≠ 0) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let G := Aᵀ * SigxInv * A
    uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv =
      ((n : ℝ) • G + SigqHInv)⁻¹.toEuclideanLin
        (((n : ℝ) • G).toEuclideanLin (A⁻¹.toEuclideanLin xBar) + SigqHInv.toEuclideanLin qH) := by
  dsimp only; set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  have hx : (Aᵀ * SigxInv).toEuclideanLin xBar =
      (Aᵀ * SigxInv * A).toEuclideanLin (A⁻¹.toEuclideanLin xBar) := by
    rw [← toEuclideanLin_mul_apply (Aᵀ * SigxInv * A) A⁻¹ xBar, Matrix.mul_assoc (Aᵀ * SigxInv),
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  rw [uncongestedHistEstimator_def, hx, smul_toEuclideanLin_apply]

/-- **Remark 2 (`SODE.tex:506-510`, consistency limit)**: as $n \to \infty$ with square
invertible $A = \Delta^o \tilde{p}$ and $\hat{\Sigma}_x^{-1}, \Sigma_q^{H,-1} \succ 0$,
$\hat{q}(n) \to A^{-1} \hat{x}^o$. -/
theorem tendsto_uncongestedHistEstimator_atTop (net : TransportNetwork Link ODPair Path)
    (obs : ODPair → Link) (p : Path → ℝ) (xBar : EuclideanSpace ℝ ODPair)
    {SigxInv : Matrix ODPair ODPair ℝ} (hSigx : SigxInv.PosDef) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef)
    (hA : (obsLinkPathIncidence net obs * routeChoiceMat net p).det ≠ 0) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    Filter.Tendsto (fun n : ℕ ↦ uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv)
      Filter.atTop (𝓝 (A⁻¹.toEuclideanLin xBar)) := by
  dsimp only; set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  set G := Aᵀ * SigxInv * A; have hG : G.PosDef := gram_posDef_of_det_ne_zero hSigx hA
  have hKinv := normalMat_limit_aux (SigqHInv := SigqHInv) hG
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hEq : ∀ᶠ n : ℕ in Filter.atTop,
      uncongestedHistEstimator net obs p n xBar SigxInv qH SigqHInv =
        ((G + (n : ℝ)⁻¹ • SigqHInv)⁻¹ * G).toEuclideanLin (A⁻¹.toEuclideanLin xBar) +
          ((n : ℝ)⁻¹ • (G + (n : ℝ)⁻¹ • SigqHInv)⁻¹).toEuclideanLin
            (SigqHInv.toEuclideanLin qH) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [uncongestedHistEstimator_eq_weighted_avg net obs p n xBar SigxInv qH SigqHInv hA]
    change (((n : ℝ) • G + SigqHInv)⁻¹).toEuclideanLin
      (((n : ℝ) • G).toEuclideanLin (A⁻¹.toEuclideanLin xBar) + SigqHInv.toEuclideanLin qH) = _
    rw [(smul_add_inv_eq hG hSigqH hn).2, map_add, smul_toEuclideanLin_apply, map_smul,
      smul_toEuclideanLin_apply, LinearMap.smul_apply, map_smul, smul_smul,
      inv_mul_cancel₀ hn0, one_smul,
      ← toEuclideanLin_mul_apply (G + (n : ℝ)⁻¹ • SigqHInv)⁻¹ G (A⁻¹.toEuclideanLin xBar)]
  have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have h1 : Filter.Tendsto (fun n : ℕ ↦
      ((G + (n : ℝ)⁻¹ • SigqHInv)⁻¹ * G).toEuclideanLin (A⁻¹.toEuclideanLin xBar))
      Filter.atTop (𝓝 (A⁻¹.toEuclideanLin xBar)) := by
    have ht := (continuous_toEuclideanLin_apply
      (A⁻¹.toEuclideanLin xBar)).continuousAt.tendsto.comp (hKinv.mul (tendsto_const_nhds (x := G)))
    simpa only [Function.comp_def, hGinv, Matrix.toLpLin_one, LinearMap.id_apply] using ht
  have h2 : Filter.Tendsto (fun n : ℕ ↦
      ((n : ℝ)⁻¹ • (G + (n : ℝ)⁻¹ • SigqHInv)⁻¹).toEuclideanLin (SigqHInv.toEuclideanLin qH))
      Filter.atTop (𝓝 0) := by
    have ht := (continuous_toEuclideanLin_apply
      (SigqHInv.toEuclideanLin qH)).continuousAt.tendsto.comp (by simpa using hinv.smul hKinv)
    simpa only [Function.comp_def, map_zero, LinearMap.zero_apply] using ht
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hEq) (by simpa using h1.add h2)

/-- **Remark 2 (`SODE.tex:506-510`, $O(1/n)$ variance shrinkage)**: if the sample-mean observed
link flow $\bar{X}_n$ has covariance $\frac{1}{n} \Sigma_x$, then $\mathrm{Cov}(\hat{q}(n))$
converges to `0` at explicit rate $O(1/n)$. -/
theorem uncongestedHistEstimator_cov_shrinkage {Ω : Type*} [MeasurableSpace Ω]
    (net : TransportNetwork Link ODPair Path) (obs : ODPair → Link) (p : Path → ℝ)
    {SigxInv : Matrix ODPair ODPair ℝ} (hSigxInv : SigxInv.PosDef)
    (qH : EuclideanSpace ℝ ODPair) {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef)
    (hA : (obsLinkPathIncidence net obs * routeChoiceMat net p).det ≠ 0)
    (Sigx : Matrix ODPair ODPair ℝ) (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (xBarRV : ℕ → Ω → EuclideanSpace ℝ ODPair) (hxMem : ∀ n, MemLp (xBarRV n) 2 (P n))
    (hxCov : ∀ n ≥ 1, TauCeti.covMatrix ((P n).map (xBarRV n)) = (n : ℝ)⁻¹ • Sigx) :
    let qHatRV := fun n ω ↦
      uncongestedHistEstimator net obs p n (xBarRV n ω) SigxInv qH SigqHInv
    Filter.Tendsto (fun n ↦ TauCeti.covMatrix ((P n).map (qHatRV n))) Filter.atTop (𝓝 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ i j : ODPair,
        |TauCeti.covMatrix ((P n).map (qHatRV n)) i j| ≤ C / (n : ℝ) := by
  dsimp only; set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  set G := Aᵀ * SigxInv * A; have hG : G.PosDef := gram_posDef_of_det_ne_zero hSigxInv hA
  let L : ℕ → Matrix ODPair ODPair ℝ := fun n ↦
    ((n : ℝ) • G + SigqHInv)⁻¹ * ((n : ℝ) • (Aᵀ * SigxInv))
  have hcov_eq : ∀ n ≥ 1, TauCeti.covMatrix ((P n).map fun ω ↦
      uncongestedHistEstimator net obs p n (xBarRV n ω) SigxInv qH SigqHInv) =
      (n : ℝ)⁻¹ • (L n * Sigx * (L n)ᵀ) := fun n hn ↦ by
    have hfn : (fun ω ↦ uncongestedHistEstimator net obs p n (xBarRV n ω) SigxInv qH SigqHInv) =
        fun ω ↦ (L n).toEuclideanLin (xBarRV n ω) +
          ((n : ℝ) • G + SigqHInv)⁻¹.toEuclideanLin (SigqHInv.toEuclideanLin qH) :=
      funext fun ω ↦ uncongestedHistEstimator_affine net obs p n (xBarRV n ω) SigxInv qH SigqHInv
    rw [hfn, covMatrix_affine_map (L n) _ (hxMem n), hxCov n hn, Matrix.mul_smul, Matrix.smul_mul]
  have hL_ev : ∀ᶠ n : ℕ in Filter.atTop,
      L n = (G + (n : ℝ)⁻¹ • SigqHInv)⁻¹ * (Aᵀ * SigxInv) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [L]
    rw [(smul_add_inv_eq hG hSigqH hn).2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hn0, one_smul]
  have hL_tend : Filter.Tendsto L Filter.atTop (𝓝 (G⁻¹ * (Aᵀ * SigxInv))) :=
    Filter.Tendsto.congr' (Filter.EventuallyEq.symm hL_ev)
      ((normalMat_limit_aux (SigqHInv := SigqHInv) hG).mul (tendsto_const_nhds (x := Aᵀ * SigxInv)))
  have hLS_tend : Filter.Tendsto (fun n ↦ L n * Sigx * (L n)ᵀ) Filter.atTop
      (𝓝 (G⁻¹ * (Aᵀ * SigxInv) * Sigx * (G⁻¹ * (Aᵀ * SigxInv))ᵀ)) :=
    (hL_tend.mul (tendsto_const_nhds (x := Sigx))).mul
      (continuous_id.matrix_transpose.tendsto _ |>.comp hL_tend)
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨Filter.Tendsto.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (hcov_eq n hn).symm⟩)
    (by simpa using hinv.smul hLS_tend), ?_⟩
  have hentry : ∀ i j : ODPair,
      ∃ Cij : ℝ, 0 ≤ Cij ∧ ∀ n : ℕ, |(L n * Sigx * (L n)ᵀ) i j| ≤ Cij := fun i j ↦ by
    obtain ⟨C0, hC0⟩ := (((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp
      hLS_tend).abs.bddAbove_range
    exact ⟨max C0 0, le_max_right _ _, fun n ↦ (hC0 ⟨n, rfl⟩).trans (le_max_left _ _)⟩
  choose Cij hCij_nn hCij_le using hentry
  refine ⟨∑ i : ODPair, ∑ j : ODPair, Cij i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCij_nn i j, fun n hn i j ↦ ?_⟩
  rw [hcov_eq n hn, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hCij_le i j n).trans <|
    (Finset.single_le_sum (fun j' _ ↦ hCij_nn i j') (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hCij_nn i' j')
        (Finset.mem_univ i)) (Nat.cast_nonneg n)

end Remarks2And4

end Papers.arxiv_1901_10068
