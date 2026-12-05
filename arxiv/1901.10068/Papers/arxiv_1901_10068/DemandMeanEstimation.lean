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

public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_1901_10068.NetworkModel
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Uncongested O-D Demand Mean Estimation, Non-Uniqueness, and Prior Formulations

Formalizes Section 3.6.2 (Eqs. (18)–(20), Remarks 1 and 3) of Ma and Qian,
*"Statistical inference of probabilistic origin-destination demand using day-to-day traffic data"*
(`arXiv:1901.10068v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1901_10068.uncongestedGLSObj`, `Papers.arxiv_1901_10068.IsUncongestedGLSOpt`:
  uncongested GLS objective and optimality predicate (Eq. (18)).
* `Papers.arxiv_1901_10068.uncongestedWeightedLSObj`,
  `Papers.arxiv_1901_10068.isMin_uncongestedWeightedLSObj_iff_isPrimalOptimal`,
  `Papers.arxiv_1901_10068.existsUnique_uncongestedWeightedLS_of_injective`: weighted NNLS
  formulation (Eq. (19)) and equivalence with Eq. (18).
* `Papers.arxiv_1901_10068.uncongestedHistGLSObj`,
  `Papers.arxiv_1901_10068.IsUncongestedHistGLSOpt`,
  `Papers.arxiv_1901_10068.existsUnique_isUncongestedHistGLSOpt`: historical O-D prior GLS
  formulation (Eq. (20)) and unique solvability.
* `Papers.arxiv_1901_10068.not_unique_isUncongestedGLSOpt_of_nontrivial_ker`,
  `Papers.arxiv_1901_10068.remark1_nonunique_traOD_vs_unique_ODu1_witness`: Remark 1
  non-uniqueness of Eq. (18) vs uniqueness of Eq. (20).
* `Papers.arxiv_1901_10068.linkPriorGLSObj`,
  `Papers.arxiv_1901_10068.uncongestedHistGLSObj_eq_neg_two_log_gaussian_posterior`,
  `not_exists_const_uncongestedHistGLSObj_eq_linkPriorGLSObj_of_noninjective`: Remark 3
  comparison between Eq. (20), Gaussian MAP over $Q$, and link-flow prior GLS.

## Source correspondence

* `SODE.tex:454-496` (Eqs. (18)–(20)): uncongested
  objectives, NNLS/QP bridges, and uniqueness theorems.
* `SODE.tex:502-505` (Remark 1): `not_unique_isUncongestedGLSOpt_of_nontrivial_ker`,
  `remark1_nonunique_traOD_vs_unique_ODu1_witness`.
* `SODE.tex:512-515` (Remark 3): `linkPriorGLSObj`,
  `uncongestedHistGLSObj_eq_neg_two_log_gaussian_posterior`,
  `not_exists_const_uncongestedHistGLSObj_eq_linkPriorGLSObj_of_noninjective`,
  `uncongestedHistGLSObj_eq_linkPriorGLSObj_of_congruence`.

## Formalization notes

* `SODE.tex:503` (Remark 1): cites Eq. (20) where `SODE.tex:505` discusses Eq. (18);
  Eq. (20) has a unique solution when $\Sigma_q^H \succ 0$
  (`remark1_nonunique_traOD_vs_unique_ODu1_witness`).
* `SODE.tex:512-515` (Remark 3): Eq. (20) is the exact MAP estimator for a Gaussian prior on
  O-D demand $Q \sim \mathcal{N}(q^H, \Sigma_q^H)$, though it differs from a link-flow prior
  `linkPriorGLSObj` when $\Delta^o \tilde{p}$ is non-injective.
-/

public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_1901_10068

section Helpers

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, Aᵀ.toEuclideanLin y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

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

private lemma matrix_quad_expand {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℝ) (S : Matrix m m ℝ) (hS : S.IsSymm)
    (q : EuclideanSpace ℝ n) (x : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin q - x, S.toEuclideanLin (A.toEuclideanLin q - x)⟫ =
      q.ofLp ⬝ᵥ ((Aᵀ * S * A) *ᵥ q.ofLp) -
        2 * (((Aᵀ * S) *ᵥ x.ofLp) ⬝ᵥ q.ofLp) + ⟪x, S.toEuclideanLin x⟫ := by
  have h1 : ⟪A.toEuclideanLin q, S.toEuclideanLin (A.toEuclideanLin q)⟫ =
      q.ofLp ⬝ᵥ ((Aᵀ * S * A) *ᵥ q.ofLp) := by
    rw [inner_toEuclideanLin_left, euclidean_inner_eq_dotProduct]
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : ⟪A.toEuclideanLin q, S.toEuclideanLin x⟫ = ((Aᵀ * S) *ᵥ x.ofLp) ⬝ᵥ q.ofLp := by
    rw [inner_toEuclideanLin_left, euclidean_inner_eq_dotProduct, dotProduct_comm]
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  have h3 : ⟪x, S.toEuclideanLin (A.toEuclideanLin q)⟫ = ((Aᵀ * S) *ᵥ x.ofLp) ⬝ᵥ q.ofLp := by
    rw [real_inner_comm, inner_toEuclideanLin_left, hS.eq]; simpa [Matrix.mulVec_mulVec] using h2
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]; ring

private lemma isMin_nonneg_iff_isQPPrimalOpt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → ℝ) (H : Matrix ι ι ℝ) (g : ι → ℝ) (C : ℝ)
    (hF : ∀ q, F q = Optimization.qpObj H g q.ofLp + C) (q : EuclideanSpace ℝ ι) :
    ((∀ i, 0 ≤ q i) ∧ ∀ q' : EuclideanSpace ℝ ι, (∀ i, 0 ≤ q' i) → F q ≤ F q') ↔
      Optimization.IsQPPrimalOpt H g (-1 : Matrix ι ι ℝ) 0 q.ofLp := by
  rw [Optimization.isQPPrimalOpt_iff]
  simp_rw [Optimization.isQPFeasible_neg_iff, Matrix.one_mulVec, Pi.zero_apply, zero_add]
  refine ⟨fun ⟨hq, hm⟩ ↦ ⟨hq, fun q' hq' ↦ ?_⟩, fun ⟨hq, hm⟩ ↦ ⟨hq, fun q' hq' ↦ ?_⟩⟩
  · have hle := hm (WithLp.toLp 2 q') hq'; rw [hF, hF] at hle; linarith
  · rw [hF, hF]; linarith [hm q'.ofLp hq']

private lemma existsUnique_isQPPrimalOpt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : EuclideanSpace ℝ ι → Prop} {H : Matrix ι ι ℝ} {g : ι → ℝ} (hH : H.PosDef)
    (hiff : ∀ q : EuclideanSpace ℝ ι,
      P q ↔ Optimization.IsQPPrimalOpt H g (-1 : Matrix ι ι ℝ) 0 q.ofLp) :
    ∃! q : EuclideanSpace ℝ ι, P q := by
  have hfeas : ∃ q₀ : ι → ℝ, Optimization.IsQPFeasible (-1 : Matrix ι ι ℝ) 0 q₀ :=
    ⟨0, by rw [Optimization.isQPFeasible_neg_iff]; simp⟩
  obtain ⟨qStar, hqStar, huniq⟩ :=
    Optimization.existsUnique_isQPPrimalOpt_of_posDef hH g (-1) 0 hfeas
  exact ⟨WithLp.toLp 2 qStar, (hiff _).mpr hqStar,
    fun q' hq' ↦ WithLp.ofLp_injective 2 (huniq q'.ofLp ((hiff q').mp hq'))⟩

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

end Helpers

/-! ### 1. Uncongested demand mean formulations (`SODE.tex:454-496`) -/

section UncongestedFormulations

variable {Link ODPair Path ObsLink : Type*} [Fintype ODPair] [DecidableEq ODPair]
  [Fintype Path] [Fintype ObsLink] [DecidableEq ObsLink]
variable (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)

section UncongestedDefs
variable (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink) (SigxInv : Matrix ObsLink ObsLink ℝ)

/-- Uncongested GLS objective (Eq. (18), `SODE.tex:461`). -/
def uncongestedGLSObj (q : EuclideanSpace ℝ ODPair) : ℝ :=
  (n : ℝ) * ⟪(obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q - xBar,
    SigxInv.toEuclideanLin
      ((obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q - xBar)⟫
@[simp] lemma uncongestedGLSObj_apply (q : EuclideanSpace ℝ ODPair) :
    uncongestedGLSObj net obs p n xBar SigxInv q =
      (n : ℝ) * ⟪(obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q - xBar,
        SigxInv.toEuclideanLin ((obsLinkPathIncidence net obs *
          routeChoiceMat net p).toEuclideanLin q - xBar)⟫ := by unfold uncongestedGLSObj; rfl
lemma uncongestedGLSObj_def : uncongestedGLSObj net obs p n xBar SigxInv = fun q ↦
    (n : ℝ) * ⟪(obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q - xBar,
      SigxInv.toEuclideanLin ((obsLinkPathIncidence net obs *
        routeChoiceMat net p).toEuclideanLin q - xBar)⟫ :=
  funext (uncongestedGLSObj_apply net obs p n xBar SigxInv)

/-- Nonnegative optimality for Eq. (18) (`SODE.tex:461`). -/
def IsUncongestedGLSOpt (q : EuclideanSpace ℝ ODPair) : Prop :=
  (∀ rs, 0 ≤ q rs) ∧ ∀ q' : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q' rs) →
    uncongestedGLSObj net obs p n xBar SigxInv q ≤ uncongestedGLSObj net obs p n xBar SigxInv q'
@[simp, grind =] lemma isUncongestedGLSOpt_iff (q : EuclideanSpace ℝ ODPair) :
    IsUncongestedGLSOpt net obs p n xBar SigxInv q ↔ (∀ rs, 0 ≤ q rs) ∧
      ∀ q' : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q' rs) →
        uncongestedGLSObj net obs p n xBar SigxInv q ≤
          uncongestedGLSObj net obs p n xBar SigxInv q' := by unfold IsUncongestedGLSOpt; rfl
lemma isUncongestedGLSOpt_def (q : EuclideanSpace ℝ ODPair) :
    IsUncongestedGLSOpt net obs p n xBar SigxInv q = ((∀ rs, 0 ≤ q rs) ∧
      ∀ q' : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q' rs) →
        uncongestedGLSObj net obs p n xBar SigxInv q ≤
          uncongestedGLSObj net obs p n xBar SigxInv q') :=
  propext (isUncongestedGLSOpt_iff net obs p n xBar SigxInv q)

section HistDefs
variable (qH : EuclideanSpace ℝ ODPair) (SigqHInv : Matrix ODPair ODPair ℝ)

/-- Extended GLS objective with historical O-D prior (Eq. (20), `SODE.tex:492`). -/
def uncongestedHistGLSObj (q : EuclideanSpace ℝ ODPair) : ℝ :=
  uncongestedGLSObj net obs p n xBar SigxInv q + ⟪qH - q, SigqHInv.toEuclideanLin (qH - q)⟫
@[simp] lemma uncongestedHistGLSObj_apply (q : EuclideanSpace ℝ ODPair) :
    uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q =
      uncongestedGLSObj net obs p n xBar SigxInv q +
        ⟪qH - q, SigqHInv.toEuclideanLin (qH - q)⟫ := by unfold uncongestedHistGLSObj; rfl
lemma uncongestedHistGLSObj_def : uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv =
    fun q ↦ uncongestedGLSObj net obs p n xBar SigxInv q +
      ⟪qH - q, SigqHInv.toEuclideanLin (qH - q)⟫ :=
  funext (uncongestedHistGLSObj_apply net obs p n xBar SigxInv qH SigqHInv)

/-- Nonnegative optimality for Eq. (20) (`SODE.tex:492`). -/
def IsUncongestedHistGLSOpt (q : EuclideanSpace ℝ ODPair) : Prop :=
  (∀ rs, 0 ≤ q rs) ∧ ∀ q' : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q' rs) →
    uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q ≤
      uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q'
@[simp, grind =] lemma isUncongestedHistGLSOpt_iff (q : EuclideanSpace ℝ ODPair) :
    IsUncongestedHistGLSOpt net obs p n xBar SigxInv qH SigqHInv q ↔ (∀ rs, 0 ≤ q rs) ∧
      ∀ q' : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q' rs) →
        uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q ≤
          uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q' := by
  unfold IsUncongestedHistGLSOpt; rfl
lemma isUncongestedHistGLSOpt_def (q : EuclideanSpace ℝ ODPair) :
    IsUncongestedHistGLSOpt net obs p n xBar SigxInv qH SigqHInv q = ((∀ rs, 0 ≤ q rs) ∧
      ∀ q' : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q' rs) →
        uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q ≤
          uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q') :=
  propext (isUncongestedHistGLSOpt_iff net obs p n xBar SigxInv qH SigqHInv q)

end HistDefs
end UncongestedDefs

/-- Deterministic weighted least-squares ODE objective (Eq. (19), `SODE.tex:474`). -/
def uncongestedWeightedLSObj (xBar : EuclideanSpace ℝ ObsLink) (Θx : Matrix ObsLink ObsLink ℝ)
    (q : EuclideanSpace ℝ ODPair) : ℝ :=
  ‖Θx.toEuclideanLin
    ((obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q - xBar)‖ ^ 2
@[simp] lemma uncongestedWeightedLSObj_apply (xBar : EuclideanSpace ℝ ObsLink)
    (Θx : Matrix ObsLink ObsLink ℝ) (q : EuclideanSpace ℝ ODPair) :
    uncongestedWeightedLSObj net obs p xBar Θx q = ‖Θx.toEuclideanLin
      ((obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q - xBar)‖ ^ 2 := by
  unfold uncongestedWeightedLSObj; rfl
lemma uncongestedWeightedLSObj_def (xBar : EuclideanSpace ℝ ObsLink)
    (Θx : Matrix ObsLink ObsLink ℝ) :
    uncongestedWeightedLSObj net obs p xBar Θx = fun q ↦ ‖Θx.toEuclideanLin
      ((obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q - xBar)‖ ^ 2 :=
  funext (uncongestedWeightedLSObj_apply net obs p xBar Θx)

/-- Bridge between `uncongestedWeightedLSObj` (Eq. (19)) and `NNLS.primalObj`. -/
theorem uncongestedWeightedLSObj_eq_two_mul_nnls (xBar : EuclideanSpace ℝ ObsLink)
    (Θx : Matrix ObsLink ObsLink ℝ) (q : EuclideanSpace ℝ ODPair) :
    uncongestedWeightedLSObj net obs p xBar Θx q =
      2 * NNLS.primalObj (Θx * (obsLinkPathIncidence net obs * routeChoiceMat net p))
        (Θx.toEuclideanLin xBar) q := by
  rw [uncongestedWeightedLSObj_apply, NNLS.primalObj_eq_toEuclideanLin,
    toEuclideanLin_mul_apply Θx (obsLinkPathIncidence net obs * routeChoiceMat net p) q, ← map_sub]
  ring

/-- Equivalence between nonnegative optimality of Eq. (19) and `NNLS.IsPrimalOptimal`. -/
theorem isMin_uncongestedWeightedLSObj_iff_isPrimalOptimal (xBar : EuclideanSpace ℝ ObsLink)
    (Θx : Matrix ObsLink ObsLink ℝ) (q : EuclideanSpace ℝ ODPair) :
    ((∀ rs, 0 ≤ q rs) ∧ ∀ q' : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q' rs) →
      uncongestedWeightedLSObj net obs p xBar Θx q ≤
        uncongestedWeightedLSObj net obs p xBar Θx q') ↔
      NNLS.IsPrimalOptimal (Θx * (obsLinkPathIncidence net obs * routeChoiceMat net p))
        (Θx.toEuclideanLin xBar) q := by
  simp only [NNLS.isPrimalOptimal_iff, ProperCone.mem_nonnegOrthant_iff,
    uncongestedWeightedLSObj_eq_two_mul_nnls]
  exact ⟨fun ⟨h, m⟩ ↦ ⟨h, fun q' hq' ↦ by linarith [m q' hq']⟩,
    fun ⟨h, m⟩ ↦ ⟨h, fun q' hq' ↦ by linarith [m q' hq']⟩⟩

/-- Equivalence between Eq. (19) and Eq. (18) when $n (\hat{\Sigma}_x^o)^{-1} =
\Theta_x^T \Theta_x$ (`SODE.tex:479`). -/
theorem uncongestedWeightedLSObj_eq_uncongestedGLSObj (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv Θx : Matrix ObsLink ObsLink ℝ) (hwt : (n : ℝ) • SigxInv = Θxᵀ * Θx)
    (q : EuclideanSpace ℝ ODPair) :
    uncongestedWeightedLSObj net obs p xBar Θx q =
      uncongestedGLSObj net obs p n xBar SigxInv q := by
  set r := (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q - xBar
  rw [uncongestedWeightedLSObj_apply, uncongestedGLSObj_apply, ← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply Θxᵀ Θx r, ← hwt,
    smul_toEuclideanLin_apply, real_inner_smul_right]

/-- Uniqueness of the Eq. (19) NNLS estimator when $\Theta_x \Delta^o \tilde{p}$ is
injective (`SODE.tex:474`). -/
theorem existsUnique_uncongestedWeightedLS_of_injective (xBar : EuclideanSpace ℝ ObsLink)
    (Θx : Matrix ObsLink ObsLink ℝ) (hinj : Function.Injective
      (Θx * (obsLinkPathIncidence net obs * routeChoiceMat net p)).toEuclideanLin) :
    ∃! q : EuclideanSpace ℝ ODPair,
      NNLS.IsPrimalOptimal (Θx * (obsLinkPathIncidence net obs * routeChoiceMat net p))
        (Θx.toEuclideanLin xBar) q :=
  NNLS.existsUnique_isPrimalOptimal_of_injective hinj (Θx.toEuclideanLin xBar)

/-- Quadratic-program objective identity for `uncongestedGLSObj` (Eq. (18)). -/
theorem uncongestedGLSObj_eq_qpObj (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    {SigxInv : Matrix ObsLink ObsLink ℝ} (hSigx : SigxInv.IsSymm) (q : EuclideanSpace ℝ ODPair) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    uncongestedGLSObj net obs p n xBar SigxInv q =
      Optimization.qpObj ((2 * (n : ℝ)) • (Aᵀ * SigxInv * A))
        (-(2 * (n : ℝ)) • ((Aᵀ * SigxInv) *ᵥ xBar.ofLp)) q.ofLp +
        (n : ℝ) * ⟪xBar, SigxInv.toEuclideanLin xBar⟫ := by
  dsimp only; set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  rw [uncongestedGLSObj_apply, matrix_quad_expand A SigxInv hSigx q xBar, Optimization.qpObj_def,
    neg_smul, neg_dotProduct, smul_dotProduct, smul_mulVec, dotProduct_smul]
  simp only [smul_eq_mul]; ring

/-- Equivalence between `IsUncongestedGLSOpt` and `Optimization.IsQPPrimalOpt`. -/
theorem isUncongestedGLSOpt_iff_isQPPrimalOpt (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    {SigxInv : Matrix ObsLink ObsLink ℝ} (hSigx : SigxInv.IsSymm) (q : EuclideanSpace ℝ ODPair) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    IsUncongestedGLSOpt net obs p n xBar SigxInv q ↔
      Optimization.IsQPPrimalOpt ((2 * (n : ℝ)) • (Aᵀ * SigxInv * A))
        (-(2 * (n : ℝ)) • ((Aᵀ * SigxInv) *ᵥ xBar.ofLp)) (-1 : Matrix ODPair ODPair ℝ) 0 q.ofLp :=
  (isUncongestedGLSOpt_iff _ _ _ _ _ _ _).trans <|
    isMin_nonneg_iff_isQPPrimalOpt (uncongestedGLSObj net obs p n xBar SigxInv) _ _ _
      (uncongestedGLSObj_eq_qpObj net obs p n xBar hSigx) q

/-- Existence and uniqueness of the Eq. (18) minimizer when `0 < n`, `SigxHat.PosDef`, and
$\Delta^o \tilde{p}$ is injective (`SODE.tex:461, 505`). -/
theorem existsUnique_isUncongestedGLSOpt_of_posDef {n : ℕ} (hn : 0 < n)
    (xBar : EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxHat.PosDef) (hinj : Function.Injective
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin) :
    ∃! q : EuclideanSpace ℝ ODPair, IsUncongestedGLSOpt net obs p n xBar SigxHat⁻¹ q := by
  set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  have hGram : (Aᵀ * SigxHat⁻¹ * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigx.inv.conjTranspose_mul_mul_same fun u v huv ↦
        congrArg WithLp.ofLp (hinj (congrArg (WithLp.toLp 2) huv))
  exact existsUnique_isQPPrimalOpt_nonneg
    (hGram.smul (mul_pos (zero_lt_two : (0 : ℝ) < 2) (Nat.cast_pos.mpr hn)))
    (isUncongestedGLSOpt_iff_isQPPrimalOpt net obs p n xBar
      (isSymm_of_posSemidef hSigx.inv.posSemidef))

/-- Quadratic-program objective identity for `uncongestedHistGLSObj` (Eq. (20)). -/
theorem uncongestedHistGLSObj_eq_qpObj (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    {SigxInv : Matrix ObsLink ObsLink ℝ} (hSigx : SigxInv.IsSymm) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.IsSymm) (q : EuclideanSpace ℝ ODPair) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let H := (2 : ℝ) • ((n : ℝ) • (Aᵀ * SigxInv * A) + SigqHInv)
    let g := -(2 : ℝ) • ((n : ℝ) • ((Aᵀ * SigxInv) *ᵥ xBar.ofLp) + SigqHInv *ᵥ qH.ofLp)
    uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q = Optimization.qpObj H g q.ofLp +
      ((n : ℝ) * ⟪xBar, SigxInv.toEuclideanLin xBar⟫ + ⟪qH, SigqHInv.toEuclideanLin qH⟫) := by
  dsimp only; set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  have hdiff : ⟪qH - q, SigqHInv.toEuclideanLin (qH - q)⟫ = q.ofLp ⬝ᵥ (SigqHInv *ᵥ q.ofLp) -
      2 * ((SigqHInv *ᵥ qH.ofLp) ⬝ᵥ q.ofLp) + ⟪qH, SigqHInv.toEuclideanLin qH⟫ := by
    rw [show ⟪qH - q, SigqHInv.toEuclideanLin (qH - q)⟫ =
      ⟪q - qH, SigqHInv.toEuclideanLin (q - qH)⟫ by
        rw [show qH - q = -(q - qH) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]]
    simpa using matrix_quad_expand (1 : Matrix ODPair ODPair ℝ) SigqHInv hSigqH q qH
  rw [uncongestedHistGLSObj_apply, uncongestedGLSObj_apply,
    matrix_quad_expand A SigxInv hSigx q xBar, hdiff, Optimization.qpObj_def]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, smul_add, neg_smul, neg_dotProduct,
    smul_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul]; ring

/-- Equivalence between `IsUncongestedHistGLSOpt` and `Optimization.IsQPPrimalOpt`. -/
theorem isUncongestedHistGLSOpt_iff_isQPPrimalOpt (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    {SigxInv : Matrix ObsLink ObsLink ℝ} (hSigx : SigxInv.IsSymm) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.IsSymm) (q : EuclideanSpace ℝ ODPair) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let H := (2 : ℝ) • ((n : ℝ) • (Aᵀ * SigxInv * A) + SigqHInv)
    let g := -(2 : ℝ) • ((n : ℝ) • ((Aᵀ * SigxInv) *ᵥ xBar.ofLp) + SigqHInv *ᵥ qH.ofLp)
    IsUncongestedHistGLSOpt net obs p n xBar SigxInv qH SigqHInv q ↔
      Optimization.IsQPPrimalOpt H g (-1 : Matrix ODPair ODPair ℝ) 0 q.ofLp :=
  (isUncongestedHistGLSOpt_iff _ _ _ _ _ _ _ _ _).trans <|
    isMin_nonneg_iff_isQPPrimalOpt
      (uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv) _ _ _
      (uncongestedHistGLSObj_eq_qpObj net obs p n xBar hSigx qH hSigqH) q

/-- Existence and uniqueness of the Eq. (20) minimizer for any `n : ℕ`, `SigxInv.PosSemidef`,
and `SigqHInv.PosDef` (`SODE.tex:487-492`). -/
theorem existsUnique_isUncongestedHistGLSOpt_of_posSemidef_posDef (n : ℕ)
    (xBar : EuclideanSpace ℝ ObsLink) {SigxInv : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxInv.PosSemidef) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef) :
    ∃! q : EuclideanSpace ℝ ODPair,
      IsUncongestedHistGLSOpt net obs p n xBar SigxInv qH SigqHInv q :=
  existsUnique_isQPPrimalOpt_nonneg
    ((normalMat_posDef net obs p n hSigx hSigqH).smul (zero_lt_two : (0 : ℝ) < 2))
    (isUncongestedHistGLSOpt_iff_isQPPrimalOpt net obs p n xBar
      (isSymm_of_posSemidef hSigx) qH (isSymm_of_posSemidef hSigqH.posSemidef))

/-- Existence and uniqueness of the Eq. (20) minimizer when `SigxHat.PosSemidef` and
`SigqH.PosDef` (`SODE.tex:487-492`). -/
theorem existsUnique_isUncongestedHistGLSOpt (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    {SigxHat : Matrix ObsLink ObsLink ℝ} (hSigx : SigxHat.PosSemidef)
    (qH : EuclideanSpace ℝ ODPair) {SigqH : Matrix ODPair ODPair ℝ} (hSigqH : SigqH.PosDef) :
    ∃! q : EuclideanSpace ℝ ODPair,
      IsUncongestedHistGLSOpt net obs p n xBar SigxHat⁻¹ qH SigqH⁻¹ q := by
  have hinv : SigxHat⁻¹.PosSemidef := by
    by_cases hdet : SigxHat.det = 0
    · rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]; exact Matrix.PosSemidef.zero
    · exact ((hSigx.posDef_iff_det_ne_zero).mpr hdet).inv.posSemidef
  exact existsUnique_isUncongestedHistGLSOpt_of_posSemidef_posDef net obs p n xBar hinv qH
    hSigqH.inv

end UncongestedFormulations

/-! ### 2. Remarks 1 and 3 on non-uniqueness and MAP vs link-prior GLS (`SODE.tex:502-515`) -/

section Remarks1And3

variable {Link ODPair Path ObsLink : Type*} [Fintype ODPair] [DecidableEq ODPair]
  [Fintype Path] [Fintype ObsLink] [DecidableEq ObsLink]
variable (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)

/-- **Remark 1 (`SODE.tex:502-505`)**: adding a kernel vector of $\Delta^o \tilde{p}$ leaves
`uncongestedGLSObj` (Eq. (18)) unchanged for every `n`. -/
theorem uncongestedGLSObj_add_ker (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (q : EuclideanSpace ℝ ODPair)
    {v : EuclideanSpace ℝ ODPair}
    (hv : (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin v = 0) (t : ℝ) :
    uncongestedGLSObj net obs p n xBar SigxInv (q + t • v) =
      uncongestedGLSObj net obs p n xBar SigxInv q := by
  simp only [uncongestedGLSObj_apply, map_add, map_smul, hv, smul_zero, add_zero]

/-- **Remark 1 (`SODE.tex:502-505`)**: when $\Delta^o \tilde{p}$ has a nontrivial kernel vector
`v ≠ 0`, any positive minimizer of Eq. (18) admits a distinct feasible perturbation with identical
objective for every `n : ℕ` (`SODE.tex:503` cites Eq. (20) for Eq. (18)). -/
theorem not_unique_isUncongestedGLSOpt_of_nontrivial_ker (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) {qStar v : EuclideanSpace ℝ ODPair}
    (hq_pos : ∀ rs, 0 < qStar rs) (hv_ne : v ≠ 0)
    (hv_ker : (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin v = 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ rs, 0 ≤ (qStar + t • v) rs) ∧ qStar + t • v ≠ qStar ∧
      ∀ n : ℕ, IsUncongestedGLSOpt net obs p n xBar SigxInv qStar →
        IsUncongestedGLSOpt net obs p n xBar SigxInv (qStar + t • v) := by
  obtain ⟨rs₀, _⟩ : ∃ rs : ODPair, v rs ≠ 0 :=
    by_contra fun h ↦ hv_ne (by push Not at h; ext rs; exact h rs)
  have hne : (Finset.univ : Finset ODPair).Nonempty := ⟨rs₀, Finset.mem_univ rs₀⟩
  let t : ℝ := (1 / 2 : ℝ) * Finset.univ.inf' hne fun rs ↦ qStar rs / (|v rs| + 1)
  have ht_pos : 0 < t := mul_pos (by norm_num) <|
    (Finset.lt_inf'_iff hne).mpr fun rs _ ↦ div_pos (hq_pos rs) (by positivity)
  have hfeas : ∀ rs, 0 ≤ (qStar + t • v) rs := fun rs ↦ by
    have hinf := mul_le_mul_of_nonneg_left (Finset.inf'_le (f := fun r ↦ qStar r / (|v r| + 1))
      (Finset.mem_univ rs)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hdiv : |v rs| / (|v rs| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hmul : t * |v rs| ≤ (1 / 2 : ℝ) * qStar rs * (|v rs| / (|v rs| + 1)) := by
      rw [show (1 / 2 : ℝ) * qStar rs * (|v rs| / (|v rs| + 1)) =
        (1 / 2 : ℝ) * (qStar rs / (|v rs| + 1)) * |v rs| by ring]
      exact mul_le_mul_of_nonneg_right hinf (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (v rs)) ht_pos.le,
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hq_pos rs).le,
      show (qStar + t • v) rs = qStar rs + t * v rs from rfl]
  refine ⟨t, ht_pos, hfeas, fun h ↦ hv_ne ?_, fun n hopt ↦ ⟨hfeas, fun q' hq' ↦ ?_⟩⟩
  · exact (smul_eq_zero.mp
      (add_left_cancel (a := qStar) (by simpa using h))).resolve_left ht_pos.ne'
  · rw [uncongestedGLSObj_add_ker net obs p n xBar SigxInv qStar hv_ker t]; exact hopt.2 q' hq'

/-- Concrete witness for **Remark 1**: Eq. (18) has multiple minimizers for every `n : ℕ`,
whereas Eq. (20) has a unique optimal estimator for every `n : ℕ`. -/
theorem remark1_nonunique_traOD_vs_unique_ODu1_witness :
    let net : TransportNetwork (Fin 1) (Fin 2) (Fin 2) := ⟨Matrix.of (fun _ _ ↦ 1), id⟩
    let xBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![100]
    let qH : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![50, 50]
    let qAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![60, 40]
    IsRouteChoiceProb net (fun _ ↦ 1) ∧ qAlt ≠ qH ∧
      (∀ n : ℕ, IsUncongestedGLSOpt net id (fun _ ↦ 1) n xBar 1 qH ∧
        IsUncongestedGLSOpt net id (fun _ ↦ 1) n xBar 1 qAlt) ∧
      (∀ n : ℕ, ∃! q : EuclideanSpace ℝ (Fin 2),
        IsUncongestedHistGLSOpt net id (fun _ ↦ 1) n xBar 1 qH 1 q) := by
  let net : TransportNetwork (Fin 1) (Fin 2) (Fin 2) := ⟨Matrix.of (fun _ _ ↦ 1), id⟩
  let xBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![100]
  let qH : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![50, 50]
  let qAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![60, 40]
  have hp : IsRouteChoiceProb net (fun _ ↦ 1) :=
    ⟨fun _ ↦ zero_le_one, fun rs ↦ by fin_cases rs <;> simp [net, Finset.filter_eq']⟩
  have hne : qAlt ≠ qH := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [qAlt, qH] at h0
  have hval0 : ∀ q : EuclideanSpace ℝ (Fin 2), (∀ rs, 0 ≤ q rs) → q 0 + q 1 = 100 →
      ∀ n : ℕ, IsUncongestedGLSOpt net id (fun _ ↦ 1) n xBar 1 q := fun q hq hsum n ↦ by
    refine ⟨hq, fun q' _ ↦ ?_⟩
    have hdiff : (obsLinkPathIncidence net id *
        routeChoiceMat net (fun _ ↦ 1)).toEuclideanLin q - xBar = 0 := by
      ext i; fin_cases i
      simp [net, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        obsLinkPathIncidence_apply, routeChoiceMat_apply, Fin.sum_univ_two, hsum, xBar]
    rw [uncongestedGLSObj_apply, hdiff, map_zero, inner_zero_left, mul_zero,
      uncongestedGLSObj_apply, Matrix.toLpLin_one, LinearMap.id_apply]
    exact mul_nonneg (Nat.cast_nonneg n) real_inner_self_nonneg
  exact ⟨hp, hne, fun n ↦
    ⟨hval0 qH (fun rs ↦ by fin_cases rs <;> simp [qH]) (by simp [qH]; norm_num) n,
     hval0 qAlt (fun rs ↦ by fin_cases rs <;> simp [qAlt]) (by simp [qAlt]; norm_num) n⟩,
    fun n ↦ existsUnique_isUncongestedHistGLSOpt_of_posSemidef_posDef net id (fun _ ↦ 1) n xBar
      Matrix.PosSemidef.one qH Matrix.PosDef.one⟩

/-- Link-flow prior GLS objective (`Remark 3`, `SODE.tex:512-515`). -/
def linkPriorGLSObj (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (xH : EuclideanSpace ℝ ObsLink)
    (SigxHInv : Matrix ObsLink ObsLink ℝ) (q : EuclideanSpace ℝ ODPair) : ℝ :=
  uncongestedGLSObj net obs p n xBar SigxInv q +
    ⟪xH - (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q,
      SigxHInv.toEuclideanLin
        (xH - (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q)⟫
@[simp] lemma linkPriorGLSObj_apply (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (xH : EuclideanSpace ℝ ObsLink)
    (SigxHInv : Matrix ObsLink ObsLink ℝ) (q : EuclideanSpace ℝ ODPair) :
    linkPriorGLSObj net obs p n xBar SigxInv xH SigxHInv q =
      uncongestedGLSObj net obs p n xBar SigxInv q +
        ⟪xH - (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q,
          SigxHInv.toEuclideanLin (xH -
            (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q)⟫ := by
  unfold linkPriorGLSObj; rfl
lemma linkPriorGLSObj_def (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (xH : EuclideanSpace ℝ ObsLink)
    (SigxHInv : Matrix ObsLink ObsLink ℝ) :
    linkPriorGLSObj net obs p n xBar SigxInv xH SigxHInv = fun q ↦
      uncongestedGLSObj net obs p n xBar SigxInv q +
        ⟪xH - (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q,
          SigxHInv.toEuclideanLin (xH -
            (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin q)⟫ :=
  funext (linkPriorGLSObj_apply net obs p n xBar SigxInv xH SigxHInv)

/-- **Remark 3 (`SODE.tex:512-515`)**: `uncongestedHistGLSObj` equals `-2 * log` of the Gaussian
posterior under $Q \sim \mathcal{N}(q^H, \Sigma_q^H)$ and $\bar{x}^o \mid Q \sim
\mathcal{N}(A Q, \frac{1}{n} \hat{\Sigma}_x^o)$. -/
theorem uncongestedHistGLSObj_eq_neg_two_log_gaussian_posterior {n : ℕ} (hn : 0 < n)
    (xBar : EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxHat.PosDef) (qH : EuclideanSpace ℝ ODPair)
    {SigqH : Matrix ODPair ODPair ℝ} (hSigqH : SigqH.PosDef) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    ∃ c : ℝ, ∀ q : EuclideanSpace ℝ ODPair,
      -2 * Real.log (multivariateGaussianPDFReal (A.toEuclideanLin q) ((n : ℝ)⁻¹ • SigxHat) xBar *
          multivariateGaussianPDFReal qH SigqH q) =
        uncongestedHistGLSObj net obs p n xBar SigxHat⁻¹ qH SigqH⁻¹ q + c := by
  dsimp only; set A := obsLinkPathIncidence net obs * routeChoiceMat net p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdet_x : 0 < ((n : ℝ)⁻¹ • SigxHat).det := by
    rw [Matrix.det_smul]; exact mul_pos (pow_pos (inv_pos.mpr hn_pos) _) hSigx.det_pos
  have hinv_smul : ((n : ℝ)⁻¹ • SigxHat)⁻¹ = (n : ℝ) • SigxHat⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul,
      Matrix.mul_nonsing_inv SigxHat (isUnit_iff_ne_zero.mpr hSigx.det_pos.ne')]
  let c1 : ℝ := (2 * π) ^ (-(Fintype.card ObsLink : ℝ) / 2) *
    ((n : ℝ)⁻¹ • SigxHat).det ^ (-(1 : ℝ) / 2)
  let c2 : ℝ := (2 * π) ^ (-(Fintype.card ODPair : ℝ) / 2) * SigqH.det ^ (-(1 : ℝ) / 2)
  have hc1 : 0 < c1 :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hdet_x _)
  have hc2 : 0 < c2 :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hSigqH.det_pos _)
  refine ⟨-2 * (Real.log c1 + Real.log c2), fun q ↦ ?_⟩
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]; dsimp only
  rw [Real.log_mul (mul_pos hc1 (Real.exp_pos _)).ne' (mul_pos hc2 (Real.exp_pos _)).ne',
    Real.log_mul hc1.ne' (Real.exp_pos _).ne', Real.log_mul hc2.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, hinv_smul]
  have hsym1 : ⟪xBar - A.toEuclideanLin q,
      ((n : ℝ) • SigxHat⁻¹).toEuclideanLin (xBar - A.toEuclideanLin q)⟫ = (n : ℝ) *
      ⟪A.toEuclideanLin q - xBar, SigxHat⁻¹.toEuclideanLin (A.toEuclideanLin q - xBar)⟫ := by
    rw [show xBar - A.toEuclideanLin q = -(A.toEuclideanLin q - xBar) by abel, map_neg,
      inner_neg_left, inner_neg_right, neg_neg, smul_toEuclideanLin_apply, real_inner_smul_right]
  have hsym2 : ⟪q - qH, SigqH⁻¹.toEuclideanLin (q - qH)⟫ =
      ⟪qH - q, SigqH⁻¹.toEuclideanLin (qH - q)⟫ := by
    rw [show q - qH = -(qH - q) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hsym1, hsym2, uncongestedHistGLSObj_apply, uncongestedGLSObj_apply]; ring

/-- **Remark 3 (`SODE.tex:512-515`)**: `linkPriorGLSObj` is invariant under $\ker(A)$. -/
theorem linkPriorGLSObj_add_ker (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink)
    (SigxInv : Matrix ObsLink ObsLink ℝ) (xH : EuclideanSpace ℝ ObsLink)
    (SigxHInv : Matrix ObsLink ObsLink ℝ) (q : EuclideanSpace ℝ ODPair)
    {v : EuclideanSpace ℝ ODPair}
    (hv : (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin v = 0) (t : ℝ) :
    linkPriorGLSObj net obs p n xBar SigxInv xH SigxHInv (q + t • v) =
      linkPriorGLSObj net obs p n xBar SigxInv xH SigxHInv q := by
  simp only [linkPriorGLSObj_apply, uncongestedGLSObj_add_ker net obs p n xBar SigxInv q hv t,
    map_add, map_smul, hv, smul_zero, add_zero]

/-- **Remark 3 (`SODE.tex:512-515`)**: if $A$ is non-injective and $\Sigma_q^{H,-1} \succ 0$,
Eq. (20) cannot agree up to a constant with `linkPriorGLSObj`. -/
theorem not_exists_const_uncongestedHistGLSObj_eq_linkPriorGLSObj_of_noninjective (n : ℕ)
    (xBar : EuclideanSpace ℝ ObsLink) (SigxInv : Matrix ObsLink ObsLink ℝ)
    (qH : EuclideanSpace ℝ ODPair) {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef)
    (xH : EuclideanSpace ℝ ObsLink) (SigxHInv : Matrix ObsLink ObsLink ℝ)
    (hnoninj : ¬ Function.Injective
      (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin) :
    ¬ ∃ c : ℝ, ∀ q : EuclideanSpace ℝ ODPair,
      uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q =
        linkPriorGLSObj net obs p n xBar SigxInv xH SigxHInv q + c := by
  rw [injective_iff_map_eq_zero] at hnoninj; push Not at hnoninj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnoninj; rintro ⟨c, hc⟩
  have hqH := hc qH; have hqHv := hc (qH + v)
  have hlink := linkPriorGLSObj_add_ker net obs p n xBar SigxInv xH SigxHInv qH hv_ker 1
  have hgls := uncongestedGLSObj_add_ker net obs p n xBar SigxInv qH hv_ker 1
  simp only [one_smul] at hlink hgls
  have hpos : 0 < ⟪-v, SigqHInv.toEuclideanLin (-v)⟫ := by
    rw [euclidean_inner_eq_dotProduct]
    exact hSigqH.dotProduct_mulVec_pos fun h ↦ hv_ne (WithLp.ofLp_injective 2 (neg_eq_zero.mp h))
  simp only [uncongestedHistGLSObj_apply, hgls, hlink, sub_self, map_zero, inner_zero_left,
    add_zero, sub_add_cancel_left] at hqH hqHv; linarith

/-- **Remark 3 (`SODE.tex:512-515`)**: under covariance congruence, Eq. (20) coincides with
`linkPriorGLSObj`. -/
theorem uncongestedHistGLSObj_eq_linkPriorGLSObj_of_congruence (n : ℕ)
    (xBar : EuclideanSpace ℝ ObsLink) (SigxInv : Matrix ObsLink ObsLink ℝ)
    (qH : EuclideanSpace ℝ ODPair) (SigqHInv : Matrix ODPair ODPair ℝ)
    (xH : EuclideanSpace ℝ ObsLink) (SigxHInv : Matrix ObsLink ObsLink ℝ)
    (hxH : xH = (obsLinkPathIncidence net obs * routeChoiceMat net p).toEuclideanLin qH)
    (hSig : SigqHInv = (obsLinkPathIncidence net obs * routeChoiceMat net p)ᵀ * SigxHInv *
      (obsLinkPathIncidence net obs * routeChoiceMat net p)) (q : EuclideanSpace ℝ ODPair) :
    uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q =
      linkPriorGLSObj net obs p n xBar SigxInv xH SigxHInv q := by
  rw [uncongestedHistGLSObj_apply, linkPriorGLSObj_apply, hxH, hSig, ← map_sub, Matrix.mul_assoc,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, inner_toEuclideanLin_left]

end Remarks1And3

end Papers.arxiv_1901_10068
