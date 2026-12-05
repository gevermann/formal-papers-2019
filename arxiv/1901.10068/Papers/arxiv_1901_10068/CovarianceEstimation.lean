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

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_1901_10068.CongestedMeanEstimation
public import Papers.arxiv_1901_10068.LinkFlowMLE
public import Papers.arxiv_1901_10068.NetworkModel
public import TauCeti.Probability.Distributions.Wishart.Agreement
public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# O-D Covariance Estimation, Lasso Convexity, Proximal Splitting, and IGLS Non-Uniqueness

Formalizes Sections 3.7, 4.3 (Proposition 8), and Appendix B of Ma and Qian,
*"Statistical inference of probabilistic origin-destination demand using day-to-day traffic
data"* (`arXiv:1901.10068v1`).

## Main declarations and source correspondence

* `SODE.tex:603-623` (Section 3.7.1, Proposition 5, Eq. (27)):
  `nsmul_empiricalLinkCov_eq_wishartGram`, `obsLinkCov`, `linkCovNegLogLik`,
  `hasLaw_wishartGram_obsLink_nonsingular`,
  `neg_log_nonsingularWishartPDFReal_eq_linkCovNegLogLik`,
  `linkCovNegLogLik_sub_self_eq_logDetDiv`, `linkCovNegLogLik_self_le`,
  `linkCovNegLogLik_eq_self_iff`, `log_det_inv_sub_trace_le_self_and_eq_iff`.
* `SODE.tex:625-657` (Section 3.7.2, Eqs. (28)–(29), Proposition 6): `l1EntryNorm`,
  `frobenius_norm_sq_eq_sum`, `frobenius_norm_sq_eq_trace`, `covMLELassoObj`, `covFrobLassoObj`,
  `convex_setOf_posSemidef`, `convexOn_covFrobLassoObj`, `convexOn_covFrobLassoObj_posSemidef`,
  `exists_isMinOn_covFrobLassoObj_posSemidef`.
* `SODE.tex:1149-1193` (Appendix B): `frobenius_norm_sq_add`,
  `frobenius_norm_sq_congr_add`, `matToEuc`, `eucToMat`, `frobSqLoss`, `frobSqGrad`,
  `hasGradientAt_frobSqLoss`, `frobSqLip`, `hasLipschitzGrad_frobSqLoss`, `l1Reg`,
  `proxGradStep_frobSq_l1Reg`, `compositeObj_frobSq_l1Reg_eq_covFrobLassoObj`,
  `ista_frobSq_l1Reg_rate`, `isAcceleratedProxGradSeq_fista_frobSq`, `fista_frobSq_l1Reg_rate`.
* `SODE.tex:753-756` (Section 4.3, Proposition 8): `IsIGLSSolution`,
  `exists_nonunique_iglsSolution` (via `IsCongestedEquilibriumPFEOpt`, `logitEquilibriumSet`,
  and `ueEquilibriumSet`).

## Formalization notes

* `SODE.tex:1151`: Swaps ISTA ($O(1/k)$) and FISTA ($O(1/k^2)$) rates; repaired in
  `ista_frobSq_l1Reg_rate` and `fista_frobSq_l1Reg_rate`.
* `SODE.tex:1164-1165, 1171-1172`: Writes $+2\Sigma_x^o$ for $-2\Sigma_x^o$ and omits $\Sigma_e$;
  repaired in `frobenius_norm_sq_congr_add` and `hasGradientAt_frobSqLoss`.
* `SODE.tex:1184, 1189, 1192`: Omits step size $\gamma$ in the soft-thresholding argument and
  evaluates $\nabla f$ at $\Sigma_q$ rather than $y_k$ (`fistaY`) in FISTA; repaired with
  threshold $\gamma \lambda$ in `proxGradStep_frobSq_l1Reg` and
  `isAcceleratedProxGradSeq_fista_frobSq`. Matching `SODE.tex:1184, 1189`, the ISTA/FISTA rate
  theorems formalize unconstrained entrywise soft-thresholding without projecting onto Eq. (29)'s
  PSD cone $\Sigma_q \succeq 0$.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_1901_10068

/-! ### 1. Empirical Covariance, Wishart Law, and Log-Det MLE (`SODE.tex:603-623`) -/

section WishartMLE

variable {Link ODPair Path ObsLink : Type*}

/-- For `0 < n` on `Fin d`, `n • empiricalLinkCov xObs` equals `wishartGram` of the centered
observations (`SODE.tex:604`). -/
theorem nsmul_empiricalLinkCov_eq_wishartGram {n d : ℕ} (hn : 0 < n)
    (xObs : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ) • empiricalLinkCov xObs =
      (wishartGram (fun i ↦ xObs i - TauCeti.finiteMean ℝ xObs) :
        Matrix (Fin d) (Fin d) ℝ) := by
  rw [empiricalLinkCov_def, TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum,
    Fintype.card_fin, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul,
    coe_wishartGram]
  rfl

section ObsCov
variable [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]

/-- GESTA model-implied observed link-flow covariance $\Sigma_x^o(\Sigma_q)$ (Eq. (27)). -/
def obsLinkCov (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    (p : Path → ℝ) (q : ODPair → ℝ) (Sigq : Matrix ODPair ODPair ℝ) : Matrix ObsLink ObsLink ℝ :=
  obsLinkPathIncidence net obs * gestaPathFlowCov net p q Sigq * (obsLinkPathIncidence net obs)ᵀ
lemma obsLinkCov_def (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    (p : Path → ℝ) (q : ODPair → ℝ) (Sigq : Matrix ODPair ODPair ℝ) :
    obsLinkCov net obs p q Sigq =
      obsLinkPathIncidence net obs * gestaPathFlowCov net p q Sigq *
        (obsLinkPathIncidence net obs)ᵀ := by unfold obsLinkCov; rfl

/-- Exact affine expansion of `obsLinkCov` in `Sigq` (`SODE.tex:612`). -/
theorem obsLinkCov_eq_add (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    (p : Path → ℝ) (q : ODPair → ℝ) (Sigq : Matrix ODPair ODPair ℝ) :
    obsLinkCov net obs p q Sigq =
      obsLinkPathIncidence net obs * condPathCov net p q * (obsLinkPathIncidence net obs)ᵀ +
        (obsLinkPathIncidence net obs * routeChoiceMat net p) * Sigq *
          (obsLinkPathIncidence net obs * routeChoiceMat net p)ᵀ := by
  rw [obsLinkCov_def, gestaPathFlowCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- `obsLinkCov` is positive semidefinite for valid `p`, `q ≥ 0`, and PSD `Sigq`. -/
theorem obsLinkCov_posSemidef [Finite ObsLink] (net : TransportNetwork Link ODPair Path)
    (obs : ObsLink → Link) {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    {q : ODPair → ℝ} (hq : ∀ rs, 0 ≤ q rs) {Sigq : Matrix ODPair ODPair ℝ}
    (hSigq : Sigq.PosSemidef) : (obsLinkCov net obs p q Sigq).PosSemidef := by
  have := Fintype.ofFinite ObsLink; rw [obsLinkCov_def]
  exact (gestaPathFlowCov_posSemidef net hp hq hSigq).mul_mul_conjTranspose_same _
end ObsCov

section LogLik
variable [Fintype ObsLink] [DecidableEq ObsLink]

/-- Negative Wishart log-likelihood $\log \det \Sigma_x^o + \mathrm{tr}(S_x^o (\Sigma_x^o)^{-1})$
(Eq. (27), `SODE.tex:611`, up to sign). -/
def linkCovNegLogLik (Sxo Sigxo : Matrix ObsLink ObsLink ℝ) : ℝ :=
  Real.log Sigxo.det + (Sxo * Sigxo⁻¹).trace
lemma linkCovNegLogLik_def (Sxo Sigxo : Matrix ObsLink ObsLink ℝ) :
    linkCovNegLogLik Sxo Sigxo = Real.log Sigxo.det + (Sxo * Sigxo⁻¹).trace := by
  unfold linkCovNegLogLik; rfl

/-- Negating `linkCovNegLogLik` yields $\log\det((\Sigma_x^o)^{-1}) - \mathrm{tr}(S_x^o
(\Sigma_x^o)^{-1})$ (Eq. (27), `SODE.tex:611`). -/
theorem neg_linkCovNegLogLik_eq_log_det_inv (Sxo Sigxo : Matrix ObsLink ObsLink ℝ) :
    -linkCovNegLogLik Sxo Sigxo = Real.log Sigxo⁻¹.det - (Sxo * Sigxo⁻¹).trace := by
  rw [linkCovNegLogLik_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv]; ring

/-- **Identification with `Matrix.logDetDiv`**: for `Sxo.PosDef` and `Sigxo.PosDef`,
`linkCovNegLogLik Sxo Sigxo - linkCovNegLogLik Sxo Sxo = Matrix.logDetDiv Sxo Sigxo`. -/
theorem linkCovNegLogLik_sub_self_eq_logDetDiv {Sxo Sigxo : Matrix ObsLink ObsLink ℝ}
    (hSxo : Sxo.PosDef) (hSig : Sigxo.PosDef) :
    linkCovNegLogLik Sxo Sigxo - linkCovNegLogLik Sxo Sxo =
      PaperLib.Matrix.logDetDiv Sxo Sigxo := by
  have hunit : IsUnit Sxo.det := (Matrix.isUnit_iff_isUnit_det Sxo).mp hSxo.isUnit
  have hself : linkCovNegLogLik Sxo Sxo = Real.log Sxo.det + Fintype.card ObsLink := by
    rw [linkCovNegLogLik_def, Sxo.mul_nonsing_inv hunit, Matrix.trace_one]
  rw [linkCovNegLogLik_def, hself, PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hSxo hSig]
  simp only [RCLike.re_to_real]; ring

/-- Unconstrained global optimality of $\Sigma_x^o = S_x^o$ for `linkCovNegLogLik`. -/
theorem linkCovNegLogLik_self_le {Sxo Sigxo : Matrix ObsLink ObsLink ℝ}
    (hSxo : Sxo.PosDef) (hSig : Sigxo.PosDef) :
    linkCovNegLogLik Sxo Sxo ≤ linkCovNegLogLik Sxo Sigxo := by
  linarith [PaperLib.Matrix.PosDef.logDetDiv_nonneg hSxo hSig,
    linkCovNegLogLik_sub_self_eq_logDetDiv hSxo hSig]

/-- Uniqueness of the unconstrained MLE over positive-definite matrices. -/
theorem linkCovNegLogLik_eq_self_iff {Sxo Sigxo : Matrix ObsLink ObsLink ℝ}
    (hSxo : Sxo.PosDef) (hSig : Sigxo.PosDef) :
    linkCovNegLogLik Sxo Sigxo ≤ linkCovNegLogLik Sxo Sxo ↔ Sigxo = Sxo :=
  ⟨fun hle ↦ ((PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hSxo hSig).mp (by
      linarith [linkCovNegLogLik_sub_self_eq_logDetDiv hSxo hSig,
        PaperLib.Matrix.PosDef.logDetDiv_nonneg hSxo hSig])).symm,
    fun heq ↦ heq ▸ le_rfl⟩

/-- Equivalent maximization statement for Eq. (27) (`SODE.tex:611`): `Sigxo = Sxo` uniquely
maximizes $\log \det((\Sigma_x^o)^{-1}) - \mathrm{tr}(S_x^o (\Sigma_x^o)^{-1})$ on PD matrices. -/
theorem log_det_inv_sub_trace_le_self_and_eq_iff {Sxo Sigxo : Matrix ObsLink ObsLink ℝ}
    (hSxo : Sxo.PosDef) (hSig : Sigxo.PosDef) :
    Real.log Sigxo⁻¹.det - (Sxo * Sigxo⁻¹).trace ≤
        Real.log Sxo⁻¹.det - (Sxo * Sxo⁻¹).trace ∧
      (Real.log Sxo⁻¹.det - (Sxo * Sxo⁻¹).trace ≤
          Real.log Sigxo⁻¹.det - (Sxo * Sigxo⁻¹).trace ↔ Sigxo = Sxo) := by
  rw [← neg_linkCovNegLogLik_eq_log_det_inv Sxo Sigxo,
    ← neg_linkCovNegLogLik_eq_log_det_inv Sxo Sxo, neg_le_neg_iff, neg_le_neg_iff]
  exact ⟨linkCovNegLogLik_self_le hSxo hSig, linkCovNegLogLik_eq_self_iff hSxo hSig⟩
end LogLik

/-- Centered i.i.d. Gaussian deviations `Z r ~ N(0, Sigxo)` have Gram matrix distributed as
`nonsingularWishartMeasure n Sigxo` when `d ≤ n` and `Sigxo.PosDef` (`SODE.tex:604`). -/
theorem hasLaw_wishartGram_obsLink_nonsingular {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Sigxo : Matrix (Fin d) (Fin d) ℝ} (hSig : Sigxo.PosDef) (hd : d ≤ n)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ r, HasLaw (Z r) (multivariateGaussian 0 Sigxo) P) (hind : iIndepFun Z P) :
    HasLaw (fun ω ↦ wishartGram fun r ↦ Z r ω) (nonsingularWishartMeasure (n : ℝ) Sigxo) P :=
  hasLaw_wishartGram_gaussian_nonsingularWishartMeasure hSig hd hZ hind

/-- `-log(nonsingularWishartPDFReal n Sigxo A)` at `A = n • Sxo` equals
`(n / 2) * linkCovNegLogLik Sxo Sigxo` up to a `Sigxo`-independent constant (`SODE.tex:605-611`).
-/
theorem neg_log_nonsingularWishartPDFReal_eq_linkCovNegLogLik {n d : ℕ} (hn : (d : ℝ) - 1 < n)
    (hn0 : 0 < n) {Sxo Sigxo : Matrix (Fin d) (Fin d) ℝ} (hSxo : Sxo.PosDef)
    (hSig : Sigxo.PosDef) {A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (hAeq : (A : Matrix (Fin d) (Fin d) ℝ) = (n : ℝ) • Sxo) :
    0 < nonsingularWishartPDFReal (n : ℝ) Sigxo A ∧
      -Real.log (nonsingularWishartPDFReal (n : ℝ) Sigxo A) =
        ((n : ℝ) / 2) * linkCovNegLogLik Sxo Sigxo +
          (((n : ℝ) * d / 2) * Real.log 2 + Real.log (multivariateGamma d ((n : ℝ) / 2)) -
            (((n : ℝ) - d - 1) / 2) * Real.log (A : Matrix (Fin d) (Fin d) ℝ).det) := by
  have hA : (A : Matrix (Fin d) (Fin d) ℝ).PosDef := hAeq ▸ hSxo.smul (Nat.cast_pos.mpr hn0)
  refine ⟨(nonsingularWishartPDFReal_pos_iff hSig hn).mpr hA, ?_⟩
  rw [nonsingularWishartPDFReal_of_posDef (n : ℝ) Sigxo hA]
  have hAdet : 0 < (A : Matrix (Fin d) (Fin d) ℝ).det := hA.det_pos
  have hSdet : 0 < Sigxo.det := hSig.det_pos
  have hgam : 0 < multivariateGamma d ((n : ℝ) / 2) := multivariateGamma_pos (by linarith)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.rpow_pos_of_pos hAdet _).ne' (Real.exp_pos _).ne',
    Real.log_mul (by positivity) hgam.ne',
    Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' (Real.rpow_pos_of_pos hSdet _).ne',
    Real.log_rpow hAdet, Real.log_rpow two_pos, Real.log_rpow hSdet, Real.log_exp, hAeq,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm Sigxo⁻¹ Sxo,
    linkCovNegLogLik_def]
  ring

end WishartMLE

/-! ### 2. Sparse Lasso Formulations, Convexity, and Minimizer Existence (`SODE.tex:625-657`) -/

section SparseLasso

open scoped Matrix.Norms.Frobenius

variable {Link ODPair Path ObsLink : Type*}

/-- Elementwise $\ell_1$ matrix norm $\|A\|_1 = \sum_{i,j} |A_{ij}|$ (`SODE.tex:649`). -/
def l1EntryNorm [Fintype ODPair] (Sigq : Matrix ODPair ODPair ℝ) : ℝ :=
  ∑ i : ODPair, ∑ j : ODPair, |Sigq i j|
lemma l1EntryNorm_def [Fintype ODPair] (Sigq : Matrix ODPair ODPair ℝ) :
    l1EntryNorm Sigq = ∑ i : ODPair, ∑ j : ODPair, |Sigq i j| := by unfold l1EntryNorm; rfl
@[simp] lemma l1EntryNorm_zero [Fintype ODPair] :
    l1EntryNorm (0 : Matrix ODPair ODPair ℝ) = 0 := by simp [l1EntryNorm_def]
lemma l1EntryNorm_nonneg [Fintype ODPair] (Sigq : Matrix ODPair ODPair ℝ) :
    0 ≤ l1EntryNorm Sigq := by rw [l1EntryNorm_def]; positivity

lemma convexOn_l1EntryNorm [Fintype ODPair] :
    ConvexOn ℝ Set.univ (l1EntryNorm : Matrix ODPair ODPair ℝ → ℝ) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  simp only [l1EntryNorm_def, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Under `Matrix.Norms.Frobenius`, `‖M‖ ^ 2 = ∑ i j, (M i j) ^ 2` (`SODE.tex:649`). -/
theorem frobenius_norm_sq_eq_sum {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  simp [Real.norm_eq_abs]

/-- Under `Matrix.Norms.Frobenius`, `‖M‖ ^ 2 = \mathrm{tr}(M^T M)` (`SODE.tex:649`). -/
theorem frobenius_norm_sq_eq_trace {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq_eq_sum, Matrix.trace, Finset.sum_comm]; simp [Matrix.mul_apply, sq]

section LassoObjs
variable [Fintype ObsLink] [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]

/-- Sparse Lasso MLE objective (Eq. (28), `SODE.tex:631`). -/
def covMLELassoObj [DecidableEq ObsLink] (Sxo : Matrix ObsLink ObsLink ℝ)
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)
    (q : ODPair → ℝ) (lam : ℝ) (Sigq : Matrix ODPair ODPair ℝ) : ℝ :=
  linkCovNegLogLik Sxo (obsLinkCov net obs p q Sigq) + lam * l1EntryNorm Sigq
lemma covMLELassoObj_def [DecidableEq ObsLink] (Sxo : Matrix ObsLink ObsLink ℝ)
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)
    (q : ODPair → ℝ) (lam : ℝ) (Sigq : Matrix ODPair ODPair ℝ) :
    covMLELassoObj Sxo net obs p q lam Sigq =
      linkCovNegLogLik Sxo (obsLinkCov net obs p q Sigq) + lam * l1EntryNorm Sigq := by
  unfold covMLELassoObj; rfl

/-- Convexified Frobenius Lasso objective (Eq. (29), `SODE.tex:643`). -/
def covFrobLassoObj (Sxo : Matrix ObsLink ObsLink ℝ) (net : TransportNetwork Link ODPair Path)
    (obs : ObsLink → Link) (p : Path → ℝ) (q : ODPair → ℝ) (lam : ℝ)
    (Sigq : Matrix ODPair ODPair ℝ) : ℝ :=
  ‖Sxo - obsLinkCov net obs p q Sigq‖ ^ 2 + lam * l1EntryNorm Sigq
lemma covFrobLassoObj_def (Sxo : Matrix ObsLink ObsLink ℝ)
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)
    (q : ODPair → ℝ) (lam : ℝ) (Sigq : Matrix ODPair ODPair ℝ) :
    covFrobLassoObj Sxo net obs p q lam Sigq =
      ‖Sxo - obsLinkCov net obs p q Sigq‖ ^ 2 + lam * l1EntryNorm Sigq := by
  unfold covFrobLassoObj; rfl
theorem covFrobLassoObj_eq_sum (Sxo : Matrix ObsLink ObsLink ℝ)
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)
    (q : ODPair → ℝ) (lam : ℝ) (Sigq : Matrix ODPair ODPair ℝ) :
    covFrobLassoObj Sxo net obs p q lam Sigq =
      (∑ i : ObsLink, ∑ j : ObsLink, (Sxo i j - obsLinkCov net obs p q Sigq i j) ^ 2) +
        lam * ∑ i : ODPair, ∑ j : ODPair, |Sigq i j| := by
  rw [covFrobLassoObj_def, frobenius_norm_sq_eq_sum, l1EntryNorm_def]; rfl
end LassoObjs

/-- **Proposition 6 (`SODE.tex:650-655`, Part 1)**: the PSD cone is convex over `ℝ`. -/
theorem convex_setOf_posSemidef : Convex ℝ {Sigq : Matrix ODPair ODPair ℝ | Sigq.PosSemidef} := by
  rw [convex_iff_forall_pos]
  exact fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha.le).add (hB.smul hb.le)

section LassoProp6
variable [Fintype ObsLink] [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]

/-- **Proposition 6 (`SODE.tex:650-655`, Part 2)**: for `0 ≤ lam`, `covFrobLassoObj` is globally
convex on `Matrix ODPair ODPair ℝ`. -/
theorem convexOn_covFrobLassoObj (Sxo : Matrix ObsLink ObsLink ℝ)
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)
    (q : ODPair → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (covFrobLassoObj Sxo net obs p q lam) := by
  have hsmooth : ConvexOn ℝ Set.univ
      (fun Sigq : Matrix ODPair ODPair ℝ ↦ ‖Sxo - obsLinkCov net obs p q Sigq‖ ^ 2) := by
    refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
    have hlin : Sxo - obsLinkCov net obs p q (a • A + b • B) =
        a • (Sxo - obsLinkCov net obs p q A) + b • (Sxo - obsLinkCov net obs p q B) := by
      set C := obsLinkPathIncidence net obs * condPathCov net p q *
        (obsLinkPathIncidence net obs)ᵀ
      set M := obsLinkPathIncidence net obs * routeChoiceMat net p
      have h1 : Sxo - (C + M * (a • A + b • B) * Mᵀ) =
          a • (Sxo - (C + M * A * Mᵀ)) + b • (Sxo - (C + M * B * Mᵀ)) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, ← sub_sub, show Sxo - C = a • (Sxo - C) + b • (Sxo - C) by
            rw [← add_smul, hab, one_smul]]
        simp only [smul_sub, smul_add]; abel
      simpa only [obsLinkCov_eq_add] using h1
    dsimp only
    rw [hlin, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
    simp only [smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    set x := (Sxo - obsLinkCov net obs p q A) i j
    set y := (Sxo - obsLinkCov net obs p q B) i j
    have h1 : a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 =
        a * b * (x - y) ^ 2 := by ring
    rw [hab, mul_one, mul_one] at h1
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  rw [show covFrobLassoObj Sxo net obs p q lam =
      (fun Sigq ↦ ‖Sxo - obsLinkCov net obs p q Sigq‖ ^ 2) + (fun Sigq ↦ lam * l1EntryNorm Sigq)
    from funext (covFrobLassoObj_def Sxo net obs p q lam)]
  exact hsmooth.add (convexOn_l1EntryNorm.smul hlam)

/-- **Proposition 6 (`SODE.tex:650-655`, Part 3)**:
`covFrobLassoObj` is convex on the PSD cone. -/
theorem convexOn_covFrobLassoObj_posSemidef (Sxo : Matrix ObsLink ObsLink ℝ)
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)
    (q : ODPair → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ {Sigq : Matrix ODPair ODPair ℝ | Sigq.PosSemidef}
      (covFrobLassoObj Sxo net obs p q lam) :=
  (convexOn_covFrobLassoObj Sxo net obs p q hlam).subset (Set.subset_univ _)
    convex_setOf_posSemidef

/-- **Minimizer existence** for Eq. (29) (`SODE.tex:643`) over the PSD cone (`0 < lam`),
by Frobenius compactness of the sublevel set through `0`. -/
theorem exists_isMinOn_covFrobLassoObj_posSemidef (Sxo : Matrix ObsLink ObsLink ℝ)
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (p : Path → ℝ)
    (q : ODPair → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ SigqStar : Matrix ODPair ODPair ℝ, SigqStar.PosSemidef ∧
      IsMinOn (covFrobLassoObj Sxo net obs p q lam)
        {Sigq : Matrix ODPair ODPair ℝ | Sigq.PosSemidef} SigqStar := by
  have hentry : ∀ i j : ODPair, Continuous (fun M : Matrix ODPair ODPair ℝ ↦ M i j) :=
    fun i j ↦ continuous_iff_continuousAt.mpr fun M ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {N} hNM ↦ by
        rw [Real.dist_eq, ← Matrix.sub_apply]
        exact (Matrix.norm_apply_le_frobenius_norm (N - M) i j).trans_lt hNM⟩
  have hobs_cont : ∀ a b : ObsLink,
      Continuous (fun M : Matrix ODPair ODPair ℝ ↦ obsLinkCov net obs p q M a b) := fun a b ↦ by
    simp only [obsLinkCov_eq_add, Matrix.add_apply, Matrix.mul_apply]; fun_prop
  have hcont : Continuous (covFrobLassoObj Sxo net obs p q lam) := by
    rw [show covFrobLassoObj Sxo net obs p q lam = fun Sigq ↦
        (∑ i : ObsLink, ∑ j : ObsLink, (Sxo i j - obsLinkCov net obs p q Sigq i j) ^ 2) +
          lam * ∑ i : ODPair, ∑ j : ODPair, |Sigq i j| from
      funext (covFrobLassoObj_eq_sum Sxo net obs p q lam)]
    fun_prop
  have hpsd_closed : IsClosed {Sigq : Matrix ODPair ODPair ℝ | Sigq.PosSemidef} := by
    have heq : {Sigq : Matrix ODPair ODPair ℝ | Sigq.PosSemidef} =
        (⋂ i : ODPair, ⋂ j : ODPair, {M : Matrix ODPair ODPair ℝ | M j i = M i j}) ∩
          ⋂ v : ODPair → ℝ, {M : Matrix ODPair ODPair ℝ |
            0 ≤ ∑ i : ODPair, ∑ j : ODPair, v i * M i j * v j} := by
      ext M
      have hsym : M.IsHermitian ↔ ∀ i j : ODPair, M j i = M i j :=
        ⟨fun h i j ↦ (by simpa using congr_fun (congr_fun h j) i : M i j = M j i).symm,
          fun h ↦ by ext i j; simp [Matrix.conjTranspose_apply, h j i]⟩
      simp only [Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_iInter, dotProduct, Matrix.mulVec, Finset.mul_sum, hsym]
      exact and_congr Iff.rfl (forall_congr' fun v ↦ by simp_rw [mul_assoc])
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hentry j i) (hentry i j)).inter (isClosed_iInter fun v ↦
        isClosed_le continuous_const (by fun_prop))
  set C0 : ℝ := covFrobLassoObj Sxo net obs p q lam 0
  let K : Set (Matrix ODPair ODPair ℝ) :=
    {Sigq | Sigq.PosSemidef ∧ covFrobLassoObj Sxo net obs p q lam Sigq ≤ C0}
  have hC0_nn : 0 ≤ C0 / lam := div_nonneg (by simp [C0, covFrobLassoObj_def]) hlam.le
  have hK_sub : K ⊆ Metric.closedBall (0 : Matrix ODPair ODPair ℝ) (C0 / lam) := fun M hM ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hl1 : l1EntryNorm M ≤ C0 / lam := by
      rw [le_div_iff₀ hlam]
      have hMle := hM.2; rw [covFrobLassoObj_def] at hMle
      linarith [sq_nonneg ‖Sxo - obsLinkCov net obs p q M‖]
    have hsum_sq : ‖M‖ ^ 2 ≤ (C0 / lam) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans ((Finset.sum_sq_le_sq_sum_of_nonneg
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
        (pow_le_pow_left₀ (l1EntryNorm_nonneg M) hl1 2))
      simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg (M i j)
    exact le_of_sq_le_sq hsum_sq hC0_nn
  obtain ⟨SigqStar, hSigK, hmin⟩ :=
    ((isCompact_closedBall _ _).of_isClosed_subset
      (hpsd_closed.inter (isClosed_le hcont continuous_const)) hK_sub).exists_isMinOn
      ⟨0, Matrix.PosSemidef.zero, le_rfl⟩ hcont.continuousOn
  refine ⟨SigqStar, hSigK.1, fun M hM ↦ ?_⟩
  by_cases hle : covFrobLassoObj Sxo net obs p q lam M ≤ C0
  · exact hmin ⟨hM, hle⟩
  · exact hSigK.2.trans (le_of_not_ge hle)
end LassoProp6

end SparseLasso

/-! ### 3. Appendix B: Frobenius Trace Expansion, Gradient, ISTA & FISTA (`SODE.tex:1149-1193`) -/

section AppendixB

section TraceAndMatrixGrad
open scoped Matrix.Norms.Frobenius
variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Exact Frobenius trace expansion** (`SODE.tex:1163-1166`):
`‖X + B‖_F^2 = tr(X^T (2 B + X)) + ‖B‖_F^2`. -/
theorem frobenius_norm_sq_add (X B : Matrix m n ℝ) :
    ‖X + B‖ ^ 2 = (Xᵀ * (2 • B + X)).trace + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have hswap : (Bᵀ * X).trace = (Xᵀ * B).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [two_smul, Matrix.mul_add, Matrix.trace_add, hswap]; ring

/-- **Symmetric congruence Frobenius trace expansion** (`SODE.tex:1165`, repairing $+2\Sigma_x^o$
and missing $\Sigma_e$). -/
theorem frobenius_norm_sq_congr_add (A : Matrix m n ℝ) {Sigq : Matrix n n ℝ}
    (hSigq : Sigqᵀ = Sigq) (B : Matrix m m ℝ) :
    ‖A * Sigq * Aᵀ + B‖ ^ 2 = ((A * Sigq * Aᵀ) * (2 • B + A * Sigq * Aᵀ)).trace + ‖B‖ ^ 2 := by
  have hsym : (A * Sigq * Aᵀ)ᵀ = A * Sigq * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSigq,
      Matrix.mul_assoc]
  simpa only [hsym] using frobenius_norm_sq_add (A * Sigq * Aᵀ) B
end TraceAndMatrixGrad

/-- Vectorize an `α × β` real matrix into `EuclideanSpace ℝ (α × β)` (Frobenius inner product). -/
def matToEuc {α β : Type*} (M : Matrix α β ℝ) : EuclideanSpace ℝ (α × β) :=
  WithLp.toLp 2 fun ij ↦ M ij.1 ij.2
lemma matToEuc_def {α β : Type*} (M : Matrix α β ℝ) :
    matToEuc M = WithLp.toLp 2 fun ij ↦ M ij.1 ij.2 := by unfold matToEuc; rfl
@[simp] lemma matToEuc_apply {α β : Type*} (M : Matrix α β ℝ) (ij : α × β) :
    matToEuc M ij = M ij.1 ij.2 := by unfold matToEuc; rfl

/-- Reshape a vector in `EuclideanSpace ℝ (α × β)` into an `α × β` real matrix. -/
def eucToMat {α β : Type*} (v : EuclideanSpace ℝ (α × β)) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ v (i, j)
lemma eucToMat_def {α β : Type*} (v : EuclideanSpace ℝ (α × β)) :
    eucToMat v = Matrix.of fun i j ↦ v (i, j) := by unfold eucToMat; rfl
@[simp] lemma eucToMat_apply {α β : Type*} (v : EuclideanSpace ℝ (α × β)) (i : α) (j : β) :
    eucToMat v i j = v (i, j) := by unfold eucToMat; rfl

@[simp] lemma eucToMat_matToEuc {α β : Type*} (M : Matrix α β ℝ) : eucToMat (matToEuc M) = M := by
  ext i j; simp
@[simp] lemma matToEuc_eucToMat {α β : Type*} (v : EuclideanSpace ℝ (α × β)) :
    matToEuc (eucToMat v) = v := by ext ⟨i, j⟩; simp
@[simp] lemma eucToMat_add {α β : Type*} (u v : EuclideanSpace ℝ (α × β)) :
    eucToMat (u + v) = eucToMat u + eucToMat v := by ext i j; simp
@[simp] lemma eucToMat_sub {α β : Type*} (u v : EuclideanSpace ℝ (α × β)) :
    eucToMat (u - v) = eucToMat u - eucToMat v := by ext i j; simp
@[simp] lemma eucToMat_smul {α β : Type*} (c : ℝ) (v : EuclideanSpace ℝ (α × β)) :
    eucToMat (c • v) = c • eucToMat v := by ext i j; simp

lemma norm_sq_matToEuc {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    ‖matToEuc M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; simp

lemma inner_eucToMat {α β : Type*} [Fintype α] [Fintype β] (u v : EuclideanSpace ℝ (α × β)) :
    ⟪u, v⟫ = ((eucToMat u)ᵀ * eucToMat v).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, eucToMat_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

section SmoothFrobGrad
open scoped Matrix.Norms.Frobenius
variable {ObsLink ODPair : Type*} [Fintype ObsLink] [Fintype ODPair]

private lemma frobenius_norm_mul₃ {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (P : Matrix α β ℝ) (Q : Matrix β γ ℝ) (R : Matrix γ δ ℝ) :
    ‖P * Q * R‖ ≤ ‖P‖ * ‖R‖ * ‖Q‖ :=
  ((Matrix.frobenius_norm_mul (P * Q) R).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul P Q) (norm_nonneg R))).trans_eq
    (by ring)

private lemma norm_eucToMat_eq (v : EuclideanSpace ℝ (ODPair × ODPair)) : ‖eucToMat v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum,
    ← norm_sq_matToEuc, matToEuc_eucToMat]

/-- Smooth least-squares covariance loss $f(\Sigma_q) = \|A \Sigma_q A^T + B\|_F^2$ on
`EuclideanSpace ℝ (ODPair × ODPair)` (`SODE.tex:1163`). -/
def frobSqLoss (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    (v : EuclideanSpace ℝ (ODPair × ODPair)) : ℝ :=
  ∑ a : ObsLink, ∑ b : ObsLink, (A * eucToMat v * Aᵀ + B) a b ^ 2
lemma frobSqLoss_def (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    (v : EuclideanSpace ℝ (ODPair × ODPair)) :
    frobSqLoss A B v = ∑ a : ObsLink, ∑ b : ObsLink, (A * eucToMat v * Aᵀ + B) a b ^ 2 := by
  unfold frobSqLoss; rfl
lemma frobSqLoss_eq_frobenius_norm_sq (A : Matrix ObsLink ODPair ℝ)
    (B : Matrix ObsLink ObsLink ℝ) (v : EuclideanSpace ℝ (ODPair × ODPair)) :
    frobSqLoss A B v = ‖A * eucToMat v * Aᵀ + B‖ ^ 2 := by
  rw [frobSqLoss_def, frobenius_norm_sq_eq_sum]

/-- Exact gradient $\nabla f(\Sigma_q) = 2 A^T (A \Sigma_q A^T + B) A$ (`SODE.tex:1172`, exact
under the Frobenius inner product for general `B` and repaired $\Sigma_e$). -/
def frobSqGrad (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    (v : EuclideanSpace ℝ (ODPair × ODPair)) : EuclideanSpace ℝ (ODPair × ODPair) :=
  matToEuc ((2 : ℝ) • (Aᵀ * (A * eucToMat v * Aᵀ + B) * A))
lemma frobSqGrad_def (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    (v : EuclideanSpace ℝ (ODPair × ODPair)) :
    frobSqGrad A B v = matToEuc ((2 : ℝ) • (Aᵀ * (A * eucToMat v * Aᵀ + B) * A)) := by
  unfold frobSqGrad; rfl
@[simp] lemma frobSqGrad_apply (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    (v : EuclideanSpace ℝ (ODPair × ODPair)) :
    eucToMat (frobSqGrad A B v) = (2 : ℝ) • (Aᵀ * (A * eucToMat v * Aᵀ + B) * A) := by
  rw [frobSqGrad_def, eucToMat_matToEuc]

/-- Exact second-order remainder `f(v + h) - f(v) - ⟪∇f(v), h⟫ = ‖A H A^T‖_F^2`. -/
theorem frobSqLoss_sub_sub_inner (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    (v h : EuclideanSpace ℝ (ODPair × ODPair)) :
    frobSqLoss A B (v + h) - frobSqLoss A B v - ⟪frobSqGrad A B v, h⟫ =
      ‖matToEuc (A * eucToMat h * Aᵀ)‖ ^ 2 := by
  set R : Matrix ObsLink ObsLink ℝ := A * eucToMat v * Aᵀ + B
  set D : Matrix ObsLink ObsLink ℝ := A * eucToMat h * Aᵀ
  have hsum : A * eucToMat (v + h) * Aᵀ + B = D + R := by
    rw [eucToMat_add, Matrix.mul_add, Matrix.add_mul]; dsimp only [D, R]; abel
  rw [frobSqLoss_eq_frobenius_norm_sq, hsum, frobenius_norm_sq_add D R,
    ← frobSqLoss_eq_frobenius_norm_sq]
  have htr : (Dᵀ * (2 • R + D)).trace = 2 * (Rᵀ * D).trace + ‖D‖ ^ 2 := by
    rw [two_smul, Matrix.mul_add, Matrix.trace_add, ← frobenius_norm_sq_eq_trace]
    have hswap : (Dᵀ * R).trace = (Rᵀ * D).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.mul_add, Matrix.trace_add, hswap]; ring
  have hgrad : ⟪frobSqGrad A B v, h⟫ = 2 * (Rᵀ * D).trace := by
    rw [inner_eucToMat, frobSqGrad_apply, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc ((Aᵀ * R * A)ᵀ * eucToMat h).trace
        = (Aᵀ * (Rᵀ * (A * eucToMat h))).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Rᵀ * (A * eucToMat h * Aᵀ)).trace := by rw [Matrix.trace_mul_comm Aᵀ, Matrix.mul_assoc]
  rw [htr, hgrad, norm_sq_matToEuc, frobenius_norm_sq_eq_sum]; ring

/-- Exact Fréchet gradient of `frobSqLoss` (`SODE.tex:1172`). -/
theorem hasGradientAt_frobSqLoss (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    (v : EuclideanSpace ℝ (ODPair × ODPair)) :
    HasGradientAt (frobSqLoss A B) (frobSqGrad A B v) v := by
  rw [hasGradientAt_iff_tendsto]
  have hbound : ∀ x : EuclideanSpace ℝ (ODPair × ODPair),
      ‖x - v‖⁻¹ * ‖frobSqLoss A B x - frobSqLoss A B v - ⟪frobSqGrad A B v, x - v⟫‖ ≤
        (‖A‖ ^ 2) ^ 2 * ‖x - v‖ := fun x ↦ by
    have hrem := frobSqLoss_sub_sub_inner A B v (x - v); rw [add_sub_cancel] at hrem
    rw [hrem, Real.norm_of_nonneg (sq_nonneg _), norm_sq_matToEuc, ← frobenius_norm_sq_eq_sum]
    have hmul : ‖A * eucToMat (x - v) * Aᵀ‖ ≤ ‖A‖ ^ 2 * ‖x - v‖ :=
      (frobenius_norm_mul₃ A (eucToMat (x - v)) Aᵀ).trans_eq
        (by rw [Matrix.frobenius_norm_transpose, norm_eucToMat_eq, sq])
    have hsq : ‖A * eucToMat (x - v) * Aᵀ‖ ^ 2 ≤ (‖A‖ ^ 2) ^ 2 * ‖x - v‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hmul 2).trans_eq (by ring)
    by_cases hx : x = v
    · simp [hx]
    · have hpos : 0 < ‖x - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      exact (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hpos.le)).trans_eq (by
        field_simp [hpos.ne'])
  refine squeeze_zero (fun _ ↦ by positivity) hbound ?_
  simpa using ((continuous_id.sub (continuous_const (y := v))).norm.const_mul
    ((‖A‖ ^ 2) ^ 2)).tendsto v

/-- Supporting tangent-plane inequality for `frobSqLoss`. -/
theorem frobSqLoss_add_inner_le (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    (y z : EuclideanSpace ℝ (ODPair × ODPair)) :
    frobSqLoss A B y + ⟪frobSqGrad A B y, z - y⟫ ≤ frobSqLoss A B z := by
  have hrem := frobSqLoss_sub_sub_inner A B y (z - y); rw [add_sub_cancel] at hrem
  linarith [sq_nonneg ‖matToEuc (A * eucToMat (z - y) * Aᵀ)‖]

/-- Global convexity of `frobSqLoss A B` on `EuclideanSpace ℝ (ODPair × ODPair)`. -/
theorem convexOn_frobSqLoss (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ) :
    ConvexOn ℝ Set.univ (frobSqLoss A B) :=
  convexOn_univ_of_forall_add_inner_le (frobSqLoss_add_inner_le A B)

/-- Exact Lipschitz gradient constant $L = 2 \|A^T A\|_F^2$ of `frobSqGrad A B`. -/
def frobSqLip (A : Matrix ObsLink ODPair ℝ) : ℝ :=
  2 * ∑ i : ODPair, ∑ j : ODPair, ((Aᵀ * A) i j) ^ 2
lemma frobSqLip_def (A : Matrix ObsLink ODPair ℝ) :
    frobSqLip A = 2 * ∑ i : ODPair, ∑ j : ODPair, ((Aᵀ * A) i j) ^ 2 := by unfold frobSqLip; rfl
lemma frobSqLip_nonneg (A : Matrix ObsLink ODPair ℝ) : 0 ≤ frobSqLip A := by
  rw [frobSqLip_def]; positivity

/-- Exact `TauCeti.HasLipschitzGrad` bound for `frobSqLoss A B` with constant `frobSqLip A`. -/
theorem hasLipschitzGrad_frobSqLoss (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ) :
    HasLipschitzGrad (frobSqLip A) (frobSqLoss A B) (frobSqGrad A B) := by
  refine ⟨frobSqLip_nonneg A, fun x ↦ ?_, fun x y ↦ ?_⟩
  · convert hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_frobSqLoss A B x) using 2; ext z; simp
  · have hdiff : eucToMat (frobSqGrad A B x - frobSqGrad A B y) =
        (2 : ℝ) • ((Aᵀ * A) * eucToMat (x - y) * (Aᵀ * A)) := by
      rw [eucToMat_sub, frobSqGrad_apply, frobSqGrad_apply, ← smul_sub]
      congr 1; simp only [eucToMat_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [← norm_eucToMat_eq (frobSqGrad A B x - frobSqGrad A B y), hdiff, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    have h2 : ‖(Aᵀ * A) * eucToMat (x - y) * (Aᵀ * A)‖ ≤ ‖Aᵀ * A‖ ^ 2 * ‖x - y‖ :=
      (frobenius_norm_mul₃ (Aᵀ * A) (eucToMat (x - y)) (Aᵀ * A)).trans_eq
        (by rw [norm_eucToMat_eq, ← sq])
    rw [frobSqLip_def, ← frobenius_norm_sq_eq_sum]; nlinarith
end SmoothFrobGrad

section ProximalISTAandFISTA
variable {Link ODPair Path ObsLink : Type*} [Fintype ObsLink] [Fintype ODPair]

/-- Extended-real $\ell_1$ regularizer `(Optimization.weightedL1 lam v : EReal)`. -/
def l1Reg (lam : ℝ) (v : EuclideanSpace ℝ (ODPair × ODPair)) : EReal :=
  (Optimization.weightedL1 lam v : EReal)
lemma l1Reg_def (lam : ℝ) (v : EuclideanSpace ℝ (ODPair × ODPair)) :
    l1Reg lam v = (Optimization.weightedL1 lam v : EReal) := by unfold l1Reg; rfl
private lemma l1Reg_fun (lam : ℝ) : (l1Reg lam : EuclideanSpace ℝ (ODPair × ODPair) → EReal) =
    fun u ↦ (Optimization.weightedL1 lam u : EReal) := funext (l1Reg_def lam)

/-- **Soft-thresholding bridge (`SODE.tex:1174-1184`)**:
`proxGradStep (frobSqGrad A B) (l1Reg lam)` equals `EuclideanSpace.softThreshold ((γ : ℝ) * lam)`
on the gradient step. -/
theorem proxGradStep_frobSq_l1Reg (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {γ : ℝ≥0} (hγ : 0 < γ)
    (v : EuclideanSpace ℝ (ODPair × ODPair)) :
    proxGradStep (frobSqGrad A B) (l1Reg lam) γ v =
      EuclideanSpace.softThreshold ((γ : ℝ) * lam) (v - (γ : ℝ) • frobSqGrad A B v) := by
  rw [proxGradStep_def, l1Reg_fun]; exact Optimization.proximalMap_weightedL1 hlam hγ _

/-- Exact identification of `compositeObj (frobSqLoss A B) (l1Reg lam)` with `covFrobLassoObj`. -/
theorem compositeObj_frobSq_l1Reg_eq_covFrobLassoObj [DecidableEq ODPair] [Fintype Path]
    [DecidableEq Path] (Sxo : Matrix ObsLink ObsLink ℝ) (net : TransportNetwork Link ODPair Path)
    (obs : ObsLink → Link) (p : Path → ℝ) (q : ODPair → ℝ) (lam : ℝ)
    (Sigq : Matrix ODPair ODPair ℝ) :
    let A := obsLinkPathIncidence net obs * routeChoiceMat net p
    let B := obsLinkPathIncidence net obs * condPathCov net p q *
        (obsLinkPathIncidence net obs)ᵀ - Sxo
    compositeObj (frobSqLoss A B) (l1Reg lam) (matToEuc Sigq) =
      covFrobLassoObj Sxo net obs p q lam Sigq := by
  dsimp only
  rw [l1Reg_fun, compositeObj_coe, frobSqLoss_def, Optimization.weightedL1_def,
    covFrobLassoObj_eq_sum, eucToMat_matToEuc, Fintype.sum_prod_type]
  have hobs : ∀ a b : ObsLink, ((obsLinkPathIncidence net obs * routeChoiceMat net p) * Sigq *
      (obsLinkPathIncidence net obs * routeChoiceMat net p)ᵀ + (obsLinkPathIncidence net obs *
        condPathCov net p q * (obsLinkPathIncidence net obs)ᵀ - Sxo)) a b =
      -(Sxo a b - obsLinkCov net obs p q Sigq a b) := fun a b ↦ by
    rw [obsLinkCov_eq_add]; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  simp_rw [hobs, neg_sq]; rfl

/-- **ISTA $O(1/k)$ convergence rate** (`SODE.tex:1182-1185`, repairing `SODE.tex:1151`). -/
theorem ista_frobSq_l1Reg_rate (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {γ : ℝ≥0} (hγ : 0 < γ) (hγL : (γ : ℝ) * frobSqLip A ≤ 1)
    (v₀ z : EuclideanSpace ℝ (ODPair × ODPair)) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj (frobSqLoss A B) (l1Reg lam)
        (proxGradIter (frobSqGrad A B) (l1Reg lam) γ v₀ k) -
      compositeObj (frobSqLoss A B) (l1Reg lam) z ≤ ‖v₀ - z‖ ^ 2 / (2 * (γ : ℝ) * k) := by
  rw [l1Reg_fun]
  exact compositeObj_proxGradIter_sub_le (Optimization.isProper_weightedL1_ereal lam)
    (Optimization.lowerSemicontinuous_weightedL1_ereal lam)
    (Optimization.convex_epigraph_weightedL1_ereal (ι := ODPair × ODPair) hlam) hγ
    ((hasLipschitzGrad_frobSqLoss A B).apply_le_add_inner_add_div_norm_sq)
    (frobSqLoss_add_inner_le A B) hγL v₀ (EReal.coe_ne_top _) hk

/-- **FISTA trajectory admissibility** (`SODE.tex:1186-1190`). -/
theorem isAcceleratedProxGradSeq_fista_frobSq (A : Matrix ObsLink ODPair ℝ)
    (B : Matrix ObsLink ObsLink ℝ) (lam : ℝ) (γ : ℝ≥0)
    (v₀ : EuclideanSpace ℝ (ODPair × ODPair)) :
    IsAcceleratedProxGradSeq (frobSqGrad A B) (l1Reg lam) γ
      (fistaX (frobSqGrad A B) (l1Reg lam) γ nesterovWeight v₀)
      (fistaY (frobSqGrad A B) (l1Reg lam) γ nesterovWeight v₀) nesterovWeight :=
  isAcceleratedProxGradSeq_fista _ _ _ isNesterovWeightSeq_nesterovWeight v₀

/-- **FISTA $O(1/k^2)$ convergence rate** (`SODE.tex:1186-1190`, repairing `SODE.tex:1151`). -/
theorem fista_frobSq_l1Reg_rate (A : Matrix ObsLink ODPair ℝ) (B : Matrix ObsLink ObsLink ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {γ : ℝ≥0} (hγ : 0 < γ) (hγL : (γ : ℝ) * frobSqLip A ≤ 1)
    (v₀ z : EuclideanSpace ℝ (ODPair × ODPair)) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj (frobSqLoss A B) (l1Reg lam)
        (fistaX (frobSqGrad A B) (l1Reg lam) γ nesterovWeight v₀ k) -
      compositeObj (frobSqLoss A B) (l1Reg lam) z ≤
      2 * ‖v₀ - z‖ ^ 2 / ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  rw [l1Reg_fun]
  refine compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (Optimization.isProper_weightedL1_ereal lam)
    (Optimization.lowerSemicontinuous_weightedL1_ereal lam)
    (Optimization.convex_epigraph_weightedL1_ereal (ι := ODPair × ODPair) hlam) hγ
    (fun w y ↦ (hasLipschitzGrad_frobSqLoss A B).apply_le_add_inner_add_div_norm_sq y w)
    (frobSqLoss_add_inner_le A B) hγL
    (isAcceleratedProxGradSeq_fista _ _ _ isNesterovWeightSeq_nesterovWeight v₀)
    (EReal.coe_ne_top _) hk
end ProximalISTAandFISTA

end AppendixB

/-! ### 4. Joint IGLS Non-Uniqueness (Proposition 8, `SODE.tex:753-756`) -/

section NonUniqueness

section IGLSDefs
variable {Link ODPair Path ObsLink : Type*} [Fintype ObsLink] [DecidableEq ObsLink]
  [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]

/-- Joint stationary IGLS solution predicate for Eq. (22) (`IsCongestedEquilibriumPFEOpt`)
and Eq. (29) (`covFrobLassoObj`) together with network loading
(`SODE.tex:753-756, 786-791`). -/
def IsIGLSSolution {n : ℕ} (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    (p : Path → ℝ) (Phi : Set (EuclideanSpace ℝ Path))
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (qH : EuclideanSpace ℝ ODPair)
    (SigqH : Matrix ODPair ODPair ℝ) (lam : ℝ) (qHat : EuclideanSpace ℝ ODPair)
    (SigqHat : Matrix ODPair ODPair ℝ) (fHat : EuclideanSpace ℝ Path)
    (xHat : EuclideanSpace ℝ Link) : Prop :=
  IsRouteChoiceProb net p ∧ (∀ rs, 0 ≤ qHat rs) ∧ SigqHat.PosSemidef ∧
  fHat = (routeChoiceMat net p).toEuclideanLin qHat ∧
  xHat = net.linkPathIncidence.toEuclideanLin fHat ∧
  IsCongestedEquilibriumPFEOpt net obs n (TauCeti.finiteMean ℝ xObs)
    (obsLinkCov net obs p qHat.ofLp SigqHat)⁻¹ qH SigqH⁻¹ Phi fHat ∧
  (∀ Sigq' : Matrix ODPair ODPair ℝ, Sigq'.PosSemidef →
    covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam SigqHat ≤
      covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam Sigq')

lemma isIGLSSolution_def {n : ℕ} (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    (p : Path → ℝ) (Phi : Set (EuclideanSpace ℝ Path))
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (qH : EuclideanSpace ℝ ODPair)
    (SigqH : Matrix ODPair ODPair ℝ) (lam : ℝ) (qHat : EuclideanSpace ℝ ODPair)
    (SigqHat : Matrix ODPair ODPair ℝ) (fHat : EuclideanSpace ℝ Path)
    (xHat : EuclideanSpace ℝ Link) :
    IsIGLSSolution net obs p Phi xObs qH SigqH lam qHat SigqHat fHat xHat =
      (IsRouteChoiceProb net p ∧ (∀ rs, 0 ≤ qHat rs) ∧ SigqHat.PosSemidef ∧
      fHat = (routeChoiceMat net p).toEuclideanLin qHat ∧
      xHat = net.linkPathIncidence.toEuclideanLin fHat ∧
      IsCongestedEquilibriumPFEOpt net obs n (TauCeti.finiteMean ℝ xObs)
        (obsLinkCov net obs p qHat.ofLp SigqHat)⁻¹ qH SigqH⁻¹ Phi fHat ∧
      (∀ Sigq' : Matrix ODPair ODPair ℝ, Sigq'.PosSemidef →
        covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam SigqHat ≤
          covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam Sigq')) := by
  unfold IsIGLSSolution; rfl

@[simp] lemma isIGLSSolution_iff {n : ℕ} (net : TransportNetwork Link ODPair Path)
    (obs : ObsLink → Link) (p : Path → ℝ) (Phi : Set (EuclideanSpace ℝ Path))
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (qH : EuclideanSpace ℝ ODPair)
    (SigqH : Matrix ODPair ODPair ℝ) (lam : ℝ) (qHat : EuclideanSpace ℝ ODPair)
    (SigqHat : Matrix ODPair ODPair ℝ) (fHat : EuclideanSpace ℝ Path)
    (xHat : EuclideanSpace ℝ Link) :
    IsIGLSSolution net obs p Phi xObs qH SigqH lam qHat SigqHat fHat xHat ↔
      IsRouteChoiceProb net p ∧ (∀ rs, 0 ≤ qHat rs) ∧ SigqHat.PosSemidef ∧
      fHat = (routeChoiceMat net p).toEuclideanLin qHat ∧
      xHat = net.linkPathIncidence.toEuclideanLin fHat ∧
      IsCongestedEquilibriumPFEOpt net obs n (TauCeti.finiteMean ℝ xObs)
        (obsLinkCov net obs p qHat.ofLp SigqHat)⁻¹ qH SigqH⁻¹ Phi fHat ∧
      (∀ Sigq' : Matrix ODPair ODPair ℝ, Sigq'.PosSemidef →
        covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam SigqHat ≤
          covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam Sigq') := by
  rw [isIGLSSolution_def]
end IGLSDefs

private lemma inner_toEuclideanLin_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (w : EuclideanSpace ℝ ι) :
    0 ≤ ⟪w, M.toEuclideanLin w⟫ := by
  have hnn := hM.dotProduct_mulVec_nonneg w.ofLp
  simpa [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Matrix.toLpLin_apply,
    star_trivial, mul_comm] using hnn

/-- **Proposition 8 (`SODE.tex:753-756`)**: on a single-link two-O-D network with
$\Delta = \Delta^o = [1, 1]$, observed counts `(8), (12)` ($S_x^o = (4) \succ 0$), $q^H = (5, 5)$,
$\Sigma_q^H = I_2$, and $\lambda = 2$, both `diag(3, 0)` and `diag(0, 3)` solve IGLS for any
feasible set `Phi` containing `(5, 5)` as well as explicitly for `logitEquilibriumSet`,
`ueEquilibriumSet`, and `probitFlowSet`. -/
theorem exists_nonunique_iglsSolution :
    ∃ (net : TransportNetwork Unit (Fin 2) (Fin 2)) (obs : Unit → Unit) (p : Fin 2 → ℝ)
      (xObs : Fin 2 → EuclideanSpace ℝ Unit) (qH : EuclideanSpace ℝ (Fin 2))
      (SigqH : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (qHat : EuclideanSpace ℝ (Fin 2))
      (Sigq₁ Sigq₂ : Matrix (Fin 2) (Fin 2) ℝ) (fHat : EuclideanSpace ℝ (Fin 2))
      (xHat : EuclideanSpace ℝ Unit),
      0 < lam ∧ SigqH.PosDef ∧ (empiricalLinkCov xObs).PosDef ∧
        (obsLinkCov net obs p qHat.ofLp Sigq₁).PosDef ∧ Sigq₁ ≠ Sigq₂ ∧
        (∀ Phi : Set (EuclideanSpace ℝ (Fin 2)), fHat ∈ Phi →
          IsIGLSSolution net obs p Phi xObs qH SigqH lam qHat Sigq₁ fHat xHat ∧
          IsIGLSSolution net obs p Phi xObs qH SigqH lam qHat Sigq₂ fHat xHat) ∧
        (IsIGLSSolution net obs p (logitEquilibriumSet net 1) xObs qH SigqH lam qHat
            Sigq₁ fHat xHat ∧
          IsIGLSSolution net obs p (logitEquilibriumSet net 1) xObs qH SigqH lam qHat
            Sigq₂ fHat xHat) ∧
        (IsIGLSSolution net obs p (ueEquilibriumSet net (fun _ w ↦ 1 + w) 1) xObs qH SigqH lam
            qHat Sigq₁ fHat xHat ∧
          IsIGLSSolution net obs p (ueEquilibriumSet net (fun _ w ↦ 1 + w) 1) xObs qH SigqH lam
            qHat Sigq₂ fHat xHat) ∧
        (IsIGLSSolution net obs p (probitFlowSet net (fun _ ↦ 0) (fun _ ↦ 1)) xObs qH SigqH lam
            qHat Sigq₁ fHat xHat ∧
          IsIGLSSolution net obs p (probitFlowSet net (fun _ ↦ 0) (fun _ ↦ 1)) xObs qH SigqH lam
            qHat Sigq₂ fHat xHat) := by
  let net : TransportNetwork Unit (Fin 2) (Fin 2) := ⟨Matrix.of fun _ _ ↦ 1, id⟩
  let obs : Unit → Unit := id; let p : Fin 2 → ℝ := fun _ ↦ 1
  let xObs : Fin 2 → EuclideanSpace ℝ Unit :=
    fun i ↦ if i = 0 then WithLp.toLp 2 (fun _ ↦ 8) else WithLp.toLp 2 (fun _ ↦ 12)
  let qH : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 5]
  let SigqH : Matrix (Fin 2) (Fin 2) ℝ := 1
  let lam : ℝ := 2; let qHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 5]
  let Sigq₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
  let Sigq₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 3]
  let fHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 5]
  let xHat : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ 10)
  have hconst_pd : ∀ c : ℝ, 0 < c → (Matrix.of fun (_ _ : Unit) ↦ c).PosDef := fun c hc ↦
    Matrix.PosDef.of_dotProduct_mulVec_pos (by ext _ _; simp) fun v hv ↦ by
      have hv0 : v default ≠ 0 := fun h ↦ hv (funext fun u ↦ by cases u; exact h)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_unique]
      exact (mul_pos hc (sq_pos_of_ne_zero hv0)).trans_eq (by ring)
  have hp : IsRouteChoiceProb net p := by
    rw [isRouteChoiceProb_iff]; refine ⟨fun _ ↦ by norm_num, fun rs ↦ ?_⟩
    rw [Finset.sum_filter, Fin.sum_univ_two]; fin_cases rs <;> simp [net, p]
  have hcond : condPathCov net p qHat.ofLp = 0 := by
    ext j k; rw [condPathCov_apply]; fin_cases j <;> fin_cases k <;> simp [net, p]
  have hpMat : routeChoiceMat net p = 1 := by
    ext j k; rw [routeChoiceMat_apply, Matrix.one_apply]
    fin_cases j <;> fin_cases k <;> simp [net, p]
  have hodMat : odPathIncidence net = 1 := by
    ext i j; rw [Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [odPathIncidence_apply, net]
  have hmean : TauCeti.finiteMean ℝ xObs = xHat := by
    ext _; simp [TauCeti.finiteMean_eq_inv_smul_sum, Fin.sum_univ_two, xObs, xHat]; norm_num
  have hSxo : empiricalLinkCov xObs = Matrix.of fun _ _ ↦ 4 := by
    ext _ _; rw [empiricalLinkCov_apply, hmean, Fin.sum_univ_two]; norm_num [xObs, xHat]
  have hobsCov : ∀ Sigq : Matrix (Fin 2) (Fin 2) ℝ, obsLinkCov net obs p qHat.ofLp Sigq =
      Matrix.of fun _ _ ↦ Sigq 0 0 + Sigq 0 1 + Sigq 1 0 + Sigq 1 1 := fun Sigq ↦ by
    ext _ _; rw [obsLinkCov_eq_add, hcond, hpMat, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, zero_add]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, obsLinkPathIncidence_apply, net, obs,
      Fin.sum_univ_two, Matrix.of_apply, id_eq]; ring
  let S3 : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 3
  have hSigxo : ∀ Sigq, Sigq = Sigq₁ ∨ Sigq = Sigq₂ →
      obsLinkCov net obs p qHat.ofLp Sigq = S3 := fun Sigq hw ↦ by
    rcases hw with rfl | rfl <;> (rw [hobsCov]; ext _ _; simp [Sigq₁, Sigq₂, S3])
  have hS3_pd : S3.PosDef := hconst_pd 3 (by norm_num)
  have hopt_lasso : ∀ Sigq, Sigq = Sigq₁ ∨ Sigq = Sigq₂ → ∀ Sigq' : Matrix (Fin 2) (Fin 2) ℝ,
      Sigq'.PosSemidef → covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam Sigq ≤
        covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam Sigq' :=
    fun Sigq hw Sigq' _ ↦ by
      have hv : covFrobLassoObj (empiricalLinkCov xObs) net obs p qHat.ofLp lam Sigq = 7 := by
        rw [covFrobLassoObj_eq_sum, hSxo, hSigxo Sigq hw, Fintype.sum_unique, Fintype.sum_unique]
        rcases hw with rfl | rfl <;> simp [Sigq₁, Sigq₂, S3, Fin.sum_univ_two, lam] <;> norm_num
      rw [hv, covFrobLassoObj_eq_sum, hSxo, hobsCov Sigq', Fintype.sum_unique, Fintype.sum_unique]
      set s : ℝ := Sigq' 0 0 + Sigq' 0 1 + Sigq' 1 0 + Sigq' 1 1
      have hl1 : s ≤ ∑ i : Fin 2, ∑ j : Fin 2, |Sigq' i j| := by
        simp only [Fin.sum_univ_two, s]; linarith [le_abs_self (Sigq' 0 0),
          le_abs_self (Sigq' 0 1), le_abs_self (Sigq' 1 0), le_abs_self (Sigq' 1 1)]
      simp only [PUnit.default_eq_unit, Matrix.of_apply, lam]; nlinarith [sq_nonneg (s - 3)]
  have hSigqH_inv : SigqH⁻¹.PosSemidef := Matrix.PosDef.one.inv.posSemidef
  have hopt_mean : ∀ f' : EuclideanSpace ℝ (Fin 2),
      congestedEquilibriumPFEObj net obs 2 xHat S3⁻¹ qH SigqH⁻¹ fHat ≤
        congestedEquilibriumPFEObj net obs 2 xHat S3⁻¹ qH SigqH⁻¹ f' := fun f' ↦ by
    have hf0 : (obsLinkPathIncidence net obs).toEuclideanLin fHat - xHat = 0 := by
      ext u; change ((obsLinkPathIncidence net obs) *ᵥ fHat.ofLp) u - xHat u = 0
      rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
      simp [obsLinkPathIncidence_apply, net, obs, fHat, xHat]; norm_num
    have hq0 : qH - (odPathIncidence net).toEuclideanLin fHat = 0 := by
      ext rs; rw [hodMat, Matrix.toLpLin_one, LinearMap.id_apply]
      fin_cases rs <;> simp [qH, fHat]
    rw [show congestedEquilibriumPFEObj net obs 2 xHat S3⁻¹ qH SigqH⁻¹ fHat = 0 by
        simp [congestedEquilibriumPFEObj_apply, congestedPFEObj_apply, hf0, hq0],
      congestedEquilibriumPFEObj_apply, congestedPFEObj_apply]
    exact add_nonneg
      (mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg hS3_pd.inv.posSemidef _))
      (inner_toEuclideanLin_nonneg hSigqH_inv _)
  have hf : fHat = (routeChoiceMat net p).toEuclideanLin qHat := by
    rw [hpMat, Matrix.toLpLin_one, LinearMap.id_apply]
  have hx : xHat = net.linkPathIncidence.toEuclideanLin fHat := by
    ext u; change xHat u = (net.linkPathIncidence *ᵥ fHat.ofLp) u
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
    simp [net, fHat, xHat]; norm_num
  have hq : ∀ rs : Fin 2, 0 ≤ qHat rs := fun rs ↦ by fin_cases rs <;> norm_num [qHat]
  have hpsd1 : Sigq₁.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hpsd2 : Sigq₂.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hall : ∀ Phi : Set (EuclideanSpace ℝ (Fin 2)), fHat ∈ Phi →
      IsIGLSSolution net obs p Phi xObs qH SigqH lam qHat Sigq₁ fHat xHat ∧
      IsIGLSSolution net obs p Phi xObs qH SigqH lam qHat Sigq₂ fHat xHat := fun Phi hPhi ↦ by
    refine ⟨?_, ?_⟩ <;> rw [isIGLSSolution_iff, isCongestedEquilibriumPFEOpt_iff]
    · exact ⟨hp, hq, hpsd1, hf, hx, ⟨hPhi, fun f' _ ↦ by
          rw [hmean, hSigxo Sigq₁ (Or.inl rfl)]; exact hopt_mean f'⟩,
        hopt_lasso Sigq₁ (Or.inl rfl)⟩
    · exact ⟨hp, hq, hpsd2, hf, hx, ⟨hPhi, fun f' _ ↦ by
          rw [hmean, hSigxo Sigq₂ (Or.inr rfl)]; exact hopt_mean f'⟩,
        hopt_lasso Sigq₂ (Or.inr rfl)⟩
  have hf_nn : ∀ k : Fin 2, 0 ≤ fHat k := fun k ↦ by fin_cases k <;> norm_num [fHat]
  have hf_logit : fHat ∈ logitEquilibriumSet net 1 := by
    rw [mem_logitEquilibriumSet_iff]
    refine ⟨hf_nn, fun f' _ heq ↦ ?_⟩
    rw [hodMat, Matrix.toLpLin_one, LinearMap.id_apply] at heq
    subst heq; exact le_rfl
  have hf_ue : fHat ∈ ueEquilibriumSet net (fun _ w ↦ 1 + w) 1 := by
    rw [mem_ueEquilibriumSet_iff]
    refine ⟨hf_nn, fun f' _ heq ↦ ?_⟩
    rw [hodMat, Matrix.toLpLin_one, LinearMap.id_apply] at heq
    subst heq; exact le_rfl
  have hprob_eq : randomUtilityChoiceProb net (multivariateGaussian 0 1) = p := by
    ext k; rw [randomUtilityChoiceProb_def]
    have huniv : {c : EuclideanSpace ℝ (Fin 2) |
          ∀ j, net.pathOD j = net.pathOD k → c k ≤ c j} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun c j hj ↦ by
        have : j = k := hj; subst this; exact le_rfl
    rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hf_prob : fHat ∈ probitFlowSet net (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [mem_probitFlowSet_iff]; refine ⟨p, ?_⟩
    rw [mem_probitEquilibriumSet_iff, isStatisticalEquilibrium_iff]
    exact ⟨⟨hp, hprob_eq.symm⟩, qHat, hq, hf⟩
  exact ⟨net, obs, p, xObs, qH, SigqH, lam, qHat, Sigq₁, Sigq₂, fHat, xHat, by norm_num,
    Matrix.PosDef.one, hSxo ▸ hconst_pd 4 (by norm_num),
    (hSigxo Sigq₁ (Or.inl rfl)) ▸ hS3_pd,
    fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [Sigq₁, Sigq₂] at h00,
    hall, hall _ hf_logit, hall _ hf_ue, hall _ hf_prob⟩

end NonUniqueness

end Papers.arxiv_1901_10068

end
