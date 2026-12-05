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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1901_10068.DemandMeanEstimation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Congested Path Flow Estimators, Equilibrium Sets, and Logit–Probit Correspondence

Formalizes Sections 3.6.3 and 3.8 (Eqs. (21)–(22), (30), UE/Logit/Probit
equilibrium feasible sets, and Remarks 5 and 6) of Ma and Qian, *"Statistical inference of
probabilistic origin-destination demand using day-to-day traffic data"* (`arXiv:1901.10068v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1901_10068.congestedPFEObj`,
  `Papers.arxiv_1901_10068.IsCongestedPFEOpt`: congested Path Flow Estimator (Eq. (21)).
* `Papers.arxiv_1901_10068.congestedEquilibriumPFEObj`,
  `Papers.arxiv_1901_10068.IsCongestedEquilibriumPFEOpt`,
  `Papers.arxiv_1901_10068.congestedPFEObj_routeChoiceMat`: bi-level PFE (Eq. (22)) and
  reduction to `uncongestedHistGLSObj` along $f = \tilde{p} q$.
* `Papers.arxiv_1901_10068.travelTimePFEObj`,
  `Papers.arxiv_1901_10068.travelTimePFEObj_w3_zero`: travel-time augmented PFE (Eq. (30)).
* `Papers.arxiv_1901_10068.beckmannObj`, `Papers.arxiv_1901_10068.ueEquilibriumSet`,
  `Papers.arxiv_1901_10068.logitDualObj`, `Papers.arxiv_1901_10068.logitEquilibriumSet`,
  `Papers.arxiv_1901_10068.probitEquilibriumSet`,
  `Papers.arxiv_1901_10068.probitFlowSet`: GESTA feasible path-flow sets under UE, Logit, and
  Probit.
* `Papers.arxiv_1901_10068.not_convex_ueEquilibriumSet_witness`: Remark 5 non-convexity of
  $\Phi^+_{\mathrm{UE}}$.
* `Papers.arxiv_1901_10068.binaryLogitProb`, `Papers.arxiv_1901_10068.binaryProbitProb`,
  `Papers.arxiv_1901_10068.randomUtilityChoiceProb_twoLinkToyNet_diagonal`,
  `Papers.arxiv_1901_10068.binaryLogit_probit_correspondence`: Remark 6 Logit–Probit binary
  correspondence and Gumbel–Gaussian variance matching.

## Source correspondence

* `SODE.tex:525-586` (Section 3.6.3, Eqs. (21)–(22)): congested PFE objectives,
  equilibrium feasible sets, and route-choice reduction.
* `SODE.tex:590-592` (Remark 5): `not_convex_ueEquilibriumSet_witness`.
* `SODE.tex:595-597` (Remark 6): `binaryLogitProb`, `binaryProbitProb`,
  `randomUtilityChoiceProb_twoLinkToyNet_diagonal`, `binaryLogit_probit_correspondence`.
* `SODE.tex:661-672` (Section 3.8, Eq. (30)): `travelTimePFEObj`, `travelTimePFEObj_w3_zero`.

## Formalization notes

* `SODE.tex:574` (`logitDualObj`, Eq. (25)): states the Logit dual objective $Z_2(f) = \Theta^{-1}
  \sum f_{rs}^k \log(f_{rs}^k)$ without the link travel-time integral term; formalized verbatim
  here.
-/

public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_1901_10068

section Helpers

private lemma toEuclideanLin_mul_apply {m n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) (x : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

private lemma odPathIncidence_apply_eq {Link ODPair Path : Type*} [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path] (net : TransportNetwork Link ODPair Path)
    (f : EuclideanSpace ℝ Path) (rs : ODPair) :
    ((odPathIncidence net).toEuclideanLin f) rs = ∑ k with net.pathOD k = rs, f k := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, odPathIncidence_apply,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp

end Helpers

/-! ### 1. Congested PFE, travel-time PFE, and equilibrium sets (`SODE.tex:525-586, 661-672`) -/

section CongestedFormulations

variable {Link ODPair Path ObsLink : Type*}

section PFE

variable [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
  [Fintype ObsLink] [DecidableEq ObsLink]
variable (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (n : ℕ)
  (xBar : EuclideanSpace ℝ ObsLink) (SigxInv : Matrix ObsLink ObsLink ℝ)
  (qH : EuclideanSpace ℝ ODPair) (SigqHInv : Matrix ODPair ODPair ℝ)

/-- Congested Path Flow Estimator (PFE) objective (Eq. (21), `SODE.tex:534`). -/
def congestedPFEObj (f : EuclideanSpace ℝ Path) : ℝ :=
  (n : ℝ) * ⟪(obsLinkPathIncidence net obs).toEuclideanLin f - xBar,
    SigxInv.toEuclideanLin ((obsLinkPathIncidence net obs).toEuclideanLin f - xBar)⟫ +
  ⟪qH - (odPathIncidence net).toEuclideanLin f,
    SigqHInv.toEuclideanLin (qH - (odPathIncidence net).toEuclideanLin f)⟫
@[simp] lemma congestedPFEObj_apply (f : EuclideanSpace ℝ Path) :
    congestedPFEObj net obs n xBar SigxInv qH SigqHInv f =
      (n : ℝ) * ⟪(obsLinkPathIncidence net obs).toEuclideanLin f - xBar,
        SigxInv.toEuclideanLin ((obsLinkPathIncidence net obs).toEuclideanLin f - xBar)⟫ +
      ⟪qH - (odPathIncidence net).toEuclideanLin f,
        SigqHInv.toEuclideanLin (qH - (odPathIncidence net).toEuclideanLin f)⟫ := by
  unfold congestedPFEObj; rfl
lemma congestedPFEObj_def : congestedPFEObj net obs n xBar SigxInv qH SigqHInv = fun f ↦
    (n : ℝ) * ⟪(obsLinkPathIncidence net obs).toEuclideanLin f - xBar,
      SigxInv.toEuclideanLin ((obsLinkPathIncidence net obs).toEuclideanLin f - xBar)⟫ +
    ⟪qH - (odPathIncidence net).toEuclideanLin f,
      SigqHInv.toEuclideanLin (qH - (odPathIncidence net).toEuclideanLin f)⟫ :=
  funext (congestedPFEObj_apply net obs n xBar SigxInv qH SigqHInv)

/-- Optimality predicate for Eq. (21) (`SODE.tex:534`) over $f \ge 0$. -/
def IsCongestedPFEOpt (f : EuclideanSpace ℝ Path) : Prop :=
  (∀ k, 0 ≤ f k) ∧ ∀ f' : EuclideanSpace ℝ Path, (∀ k, 0 ≤ f' k) →
    congestedPFEObj net obs n xBar SigxInv qH SigqHInv f ≤
      congestedPFEObj net obs n xBar SigxInv qH SigqHInv f'
@[simp, grind =] lemma isCongestedPFEOpt_iff (f : EuclideanSpace ℝ Path) :
    IsCongestedPFEOpt net obs n xBar SigxInv qH SigqHInv f ↔ (∀ k, 0 ≤ f k) ∧
      ∀ f' : EuclideanSpace ℝ Path, (∀ k, 0 ≤ f' k) →
        congestedPFEObj net obs n xBar SigxInv qH SigqHInv f ≤
          congestedPFEObj net obs n xBar SigxInv qH SigqHInv f' := by
  unfold IsCongestedPFEOpt; rfl
lemma isCongestedPFEOpt_def (f : EuclideanSpace ℝ Path) :
    IsCongestedPFEOpt net obs n xBar SigxInv qH SigqHInv f = ((∀ k, 0 ≤ f k) ∧
      ∀ f' : EuclideanSpace ℝ Path, (∀ k, 0 ≤ f' k) →
        congestedPFEObj net obs n xBar SigxInv qH SigqHInv f ≤
          congestedPFEObj net obs n xBar SigxInv qH SigqHInv f') :=
  propext (isCongestedPFEOpt_iff net obs n xBar SigxInv qH SigqHInv f)

/-- Objective of the equilibrium-constrained PFE formulation (Eq. (22), `SODE.tex:547`). -/
def congestedEquilibriumPFEObj (f : EuclideanSpace ℝ Path) : ℝ :=
  congestedPFEObj net obs n xBar SigxInv qH SigqHInv f
@[simp] lemma congestedEquilibriumPFEObj_apply (f : EuclideanSpace ℝ Path) :
    congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv f =
      congestedPFEObj net obs n xBar SigxInv qH SigqHInv f := by
  unfold congestedEquilibriumPFEObj; rfl
lemma congestedEquilibriumPFEObj_def :
    congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv =
      congestedPFEObj net obs n xBar SigxInv qH SigqHInv :=
  funext (congestedEquilibriumPFEObj_apply net obs n xBar SigxInv qH SigqHInv)

/-- Optimality predicate for Eq. (22) (`SODE.tex:547-549`) over equilibrium set `Φ`. -/
def IsCongestedEquilibriumPFEOpt (Φ : Set (EuclideanSpace ℝ Path))
    (f : EuclideanSpace ℝ Path) : Prop :=
  f ∈ Φ ∧ ∀ f' ∈ Φ, congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv f ≤
    congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv f'
@[simp, grind =] lemma isCongestedEquilibriumPFEOpt_iff (Φ : Set (EuclideanSpace ℝ Path))
    (f : EuclideanSpace ℝ Path) :
    IsCongestedEquilibriumPFEOpt net obs n xBar SigxInv qH SigqHInv Φ f ↔ (f ∈ Φ ∧ ∀ f' ∈ Φ,
      congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv f ≤
        congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv f') := by
  unfold IsCongestedEquilibriumPFEOpt; rfl
lemma isCongestedEquilibriumPFEOpt_def (Φ : Set (EuclideanSpace ℝ Path))
    (f : EuclideanSpace ℝ Path) :
    IsCongestedEquilibriumPFEOpt net obs n xBar SigxInv qH SigqHInv Φ f = (f ∈ Φ ∧ ∀ f' ∈ Φ,
      congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv f ≤
        congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv f') :=
  propext (isCongestedEquilibriumPFEOpt_iff net obs n xBar SigxInv qH SigqHInv Φ f)

/-- Reduction of `congestedPFEObj` along $f = \tilde{p} q$ to `uncongestedHistGLSObj`. -/
theorem congestedPFEObj_routeChoiceMat {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    (q : EuclideanSpace ℝ ODPair) :
    congestedPFEObj net obs n xBar SigxInv qH SigqHInv ((routeChoiceMat net p).toEuclideanLin q) =
      uncongestedHistGLSObj net obs p n xBar SigxInv qH SigqHInv q := by
  rw [congestedPFEObj_apply, uncongestedHistGLSObj_apply, uncongestedGLSObj_apply,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    odPathIncidence_mul_routeChoiceMat net hp, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Day-to-day travel-time augmented PFE objective (Eq. (30), `SODE.tex:667-669`). -/
def travelTimePFEObj (t : EuclideanSpace ℝ Link → EuclideanSpace ℝ Link) (w₁ w₂ w₃ : ℝ)
    (cBar : EuclideanSpace ℝ ObsLink) (Sigc : Matrix ObsLink ObsLink ℝ)
    (f : EuclideanSpace ℝ Path) : ℝ :=
  let cObs : EuclideanSpace ℝ ObsLink :=
    WithLp.toLp 2 fun a ↦ (t (net.linkPathIncidence.toEuclideanLin f)) (obs a)
  w₁ * ⟪(obsLinkPathIncidence net obs).toEuclideanLin f - xBar,
      SigxInv.toEuclideanLin ((obsLinkPathIncidence net obs).toEuclideanLin f - xBar)⟫ +
    w₂ * ⟪qH - (odPathIncidence net).toEuclideanLin f,
      SigqHInv.toEuclideanLin (qH - (odPathIncidence net).toEuclideanLin f)⟫ +
    w₃ * ⟪cObs - cBar, Sigc.toEuclideanLin (cObs - cBar)⟫
@[simp] lemma travelTimePFEObj_apply (t : EuclideanSpace ℝ Link → EuclideanSpace ℝ Link)
    (w₁ w₂ w₃ : ℝ) (cBar : EuclideanSpace ℝ ObsLink) (Sigc : Matrix ObsLink ObsLink ℝ)
    (f : EuclideanSpace ℝ Path) :
    travelTimePFEObj net obs xBar SigxInv qH SigqHInv t w₁ w₂ w₃ cBar Sigc f =
      let cObs : EuclideanSpace ℝ ObsLink :=
        WithLp.toLp 2 fun a ↦ (t (net.linkPathIncidence.toEuclideanLin f)) (obs a)
      w₁ * ⟪(obsLinkPathIncidence net obs).toEuclideanLin f - xBar,
          SigxInv.toEuclideanLin ((obsLinkPathIncidence net obs).toEuclideanLin f - xBar)⟫ +
        w₂ * ⟪qH - (odPathIncidence net).toEuclideanLin f,
          SigqHInv.toEuclideanLin (qH - (odPathIncidence net).toEuclideanLin f)⟫ +
        w₃ * ⟪cObs - cBar, Sigc.toEuclideanLin (cObs - cBar)⟫ := by unfold travelTimePFEObj; rfl
lemma travelTimePFEObj_def (t : EuclideanSpace ℝ Link → EuclideanSpace ℝ Link) (w₁ w₂ w₃ : ℝ)
    (cBar : EuclideanSpace ℝ ObsLink) (Sigc : Matrix ObsLink ObsLink ℝ) :
    travelTimePFEObj net obs xBar SigxInv qH SigqHInv t w₁ w₂ w₃ cBar Sigc = fun f ↦
      let cObs : EuclideanSpace ℝ ObsLink :=
        WithLp.toLp 2 fun a ↦ (t (net.linkPathIncidence.toEuclideanLin f)) (obs a)
      w₁ * ⟪(obsLinkPathIncidence net obs).toEuclideanLin f - xBar,
          SigxInv.toEuclideanLin ((obsLinkPathIncidence net obs).toEuclideanLin f - xBar)⟫ +
        w₂ * ⟪qH - (odPathIncidence net).toEuclideanLin f,
          SigqHInv.toEuclideanLin (qH - (odPathIncidence net).toEuclideanLin f)⟫ +
        w₃ * ⟪cObs - cBar, Sigc.toEuclideanLin (cObs - cBar)⟫ :=
  funext (travelTimePFEObj_apply net obs xBar SigxInv qH SigqHInv t w₁ w₂ w₃ cBar Sigc)

/-- When $w_1 = n$, $w_2 = 1$, $w_3 = 0$, `travelTimePFEObj` reduces to
`congestedEquilibriumPFEObj`. -/
theorem travelTimePFEObj_w3_zero (t : EuclideanSpace ℝ Link → EuclideanSpace ℝ Link)
    (cBar : EuclideanSpace ℝ ObsLink) (Sigc : Matrix ObsLink ObsLink ℝ)
    (f : EuclideanSpace ℝ Path) :
    travelTimePFEObj net obs xBar SigxInv qH SigqHInv t n 1 0 cBar Sigc f =
      congestedEquilibriumPFEObj net obs n xBar SigxInv qH SigqHInv f := by
  simp only [travelTimePFEObj_apply, one_mul, zero_mul, add_zero, congestedEquilibriumPFEObj_apply,
    congestedPFEObj_apply]

end PFE

/-- Beckmann UE objective (`SODE.tex:558`). -/
def beckmannObj [Fintype Link] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (t : Link → ℝ → ℝ) (θ : ℝ)
    (f : EuclideanSpace ℝ Path) : ℝ :=
  θ⁻¹ * ∑ a : Link, ∫ w in (0 : ℝ)..(net.linkPathIncidence.toEuclideanLin f) a, t a w
@[simp] lemma beckmannObj_apply [Fintype Link] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (t : Link → ℝ → ℝ) (θ : ℝ)
    (f : EuclideanSpace ℝ Path) :
    beckmannObj net t θ f =
      θ⁻¹ * ∑ a : Link, ∫ w in (0 : ℝ)..(net.linkPathIncidence.toEuclideanLin f) a, t a w := by
  unfold beckmannObj; rfl
lemma beckmannObj_def [Fintype Link] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (t : Link → ℝ → ℝ) (θ : ℝ) :
    beckmannObj net t θ = fun f ↦
      θ⁻¹ * ∑ a : Link, ∫ w in (0 : ℝ)..(net.linkPathIncidence.toEuclideanLin f) a, t a w :=
  funext (beckmannObj_apply net t θ)

/-- UE feasible path-flow set $\Phi^+_{\mathrm{UE}}$ (`SODE.tex:565`). -/
def ueEquilibriumSet [Fintype Link] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (t : Link → ℝ → ℝ) (θ : ℝ) :
    Set (EuclideanSpace ℝ Path) :=
  {f₁ | (∀ k, 0 ≤ f₁ k) ∧ ∀ f₂ : EuclideanSpace ℝ Path, (∀ k, 0 ≤ f₂ k) →
    (odPathIncidence net).toEuclideanLin f₁ = (odPathIncidence net).toEuclideanLin f₂ →
    beckmannObj net t θ f₁ ≤ beckmannObj net t θ f₂}
@[simp, grind =] lemma mem_ueEquilibriumSet_iff [Fintype Link] [DecidableEq ODPair] [Fintype Path]
    [DecidableEq Path] (net : TransportNetwork Link ODPair Path) (t : Link → ℝ → ℝ) (θ : ℝ)
    (f₁ : EuclideanSpace ℝ Path) :
    f₁ ∈ ueEquilibriumSet net t θ ↔ (∀ k, 0 ≤ f₁ k) ∧ ∀ f₂ : EuclideanSpace ℝ Path,
      (∀ k, 0 ≤ f₂ k) →
      (odPathIncidence net).toEuclideanLin f₁ = (odPathIncidence net).toEuclideanLin f₂ →
      beckmannObj net t θ f₁ ≤ beckmannObj net t θ f₂ := by unfold ueEquilibriumSet; rfl
lemma ueEquilibriumSet_def [Fintype Link] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (t : Link → ℝ → ℝ) (θ : ℝ) :
    ueEquilibriumSet net t θ = {f₁ | (∀ k, 0 ≤ f₁ k) ∧ ∀ f₂ : EuclideanSpace ℝ Path,
      (∀ k, 0 ≤ f₂ k) →
      (odPathIncidence net).toEuclideanLin f₁ = (odPathIncidence net).toEuclideanLin f₂ →
      beckmannObj net t θ f₁ ≤ beckmannObj net t θ f₂} := by unfold ueEquilibriumSet; rfl

/-- Logit dual objective $Z_2(f) = \Theta^{-1} \sum_k f_k \log f_k$ (`SODE.tex:574`). -/
def logitDualObj [Fintype Path] (θ : ℝ) (f : EuclideanSpace ℝ Path) : ℝ :=
  θ⁻¹ * ∑ k : Path, f k * Real.log (f k)
@[simp] lemma logitDualObj_apply [Fintype Path] (θ : ℝ) (f : EuclideanSpace ℝ Path) :
    logitDualObj θ f = θ⁻¹ * ∑ k : Path, f k * Real.log (f k) := by unfold logitDualObj; rfl
lemma logitDualObj_def [Fintype Path] (θ : ℝ) :
    logitDualObj (Path := Path) θ = fun f ↦ θ⁻¹ * ∑ k : Path, f k * Real.log (f k) :=
  funext (logitDualObj_apply θ)

/-- Logit feasible path-flow set $\Phi^+_{\mathrm{Logit}}$ (`SODE.tex:580`). -/
def logitEquilibriumSet [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (θ : ℝ) : Set (EuclideanSpace ℝ Path) :=
  {f₁ | (∀ k, 0 ≤ f₁ k) ∧ ∀ f₂ : EuclideanSpace ℝ Path, (∀ k, 0 ≤ f₂ k) →
    (odPathIncidence net).toEuclideanLin f₁ = (odPathIncidence net).toEuclideanLin f₂ →
    logitDualObj θ f₁ ≤ logitDualObj θ f₂}
@[simp, grind =] lemma mem_logitEquilibriumSet_iff [DecidableEq ODPair] [Fintype Path]
    [DecidableEq Path] (net : TransportNetwork Link ODPair Path) (θ : ℝ)
    (f₁ : EuclideanSpace ℝ Path) :
    f₁ ∈ logitEquilibriumSet net θ ↔ (∀ k, 0 ≤ f₁ k) ∧ ∀ f₂ : EuclideanSpace ℝ Path,
      (∀ k, 0 ≤ f₂ k) →
      (odPathIncidence net).toEuclideanLin f₁ = (odPathIncidence net).toEuclideanLin f₂ →
      logitDualObj θ f₁ ≤ logitDualObj θ f₂ := by unfold logitEquilibriumSet; rfl
lemma logitEquilibriumSet_def [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (θ : ℝ) :
    logitEquilibriumSet net θ = {f₁ | (∀ k, 0 ≤ f₁ k) ∧ ∀ f₂ : EuclideanSpace ℝ Path,
      (∀ k, 0 ≤ f₂ k) →
      (odPathIncidence net).toEuclideanLin f₁ = (odPathIncidence net).toEuclideanLin f₂ →
      logitDualObj θ f₁ ≤ logitDualObj θ f₂} := by unfold logitEquilibriumSet; rfl

section ProbitDefs
variable [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
  (net : TransportNetwork Link ODPair Path) (costMean : (Path → ℝ) → EuclideanSpace ℝ Path)
  (costCov : (Path → ℝ) → Matrix Path Path ℝ)

/-- Probit-based GESTA equilibrium set $\Phi^+_{\mathrm{Probit}}$ (`SODE.tex:584`). -/
def probitEquilibriumSet : Set ((Path → ℝ) × EuclideanSpace ℝ Path) :=
  {pf | IsStatisticalEquilibrium net (fun p' ↦ (costMean p', costCov p'))
      (fun cs ↦ randomUtilityChoiceProb net (multivariateGaussian cs.1 cs.2)) pf.1 ∧
    ∃ q : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q rs) ∧
      pf.2 = (routeChoiceMat net pf.1).toEuclideanLin q}
@[simp, grind =] lemma mem_probitEquilibriumSet_iff (pf : (Path → ℝ) × EuclideanSpace ℝ Path) :
    pf ∈ probitEquilibriumSet net costMean costCov ↔
      IsStatisticalEquilibrium net (fun p' ↦ (costMean p', costCov p'))
          (fun cs ↦ randomUtilityChoiceProb net (multivariateGaussian cs.1 cs.2)) pf.1 ∧
        ∃ q : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q rs) ∧
          pf.2 = (routeChoiceMat net pf.1).toEuclideanLin q := by unfold probitEquilibriumSet; rfl
lemma probitEquilibriumSet_def : probitEquilibriumSet net costMean costCov =
    {pf | IsStatisticalEquilibrium net (fun p' ↦ (costMean p', costCov p'))
        (fun cs ↦ randomUtilityChoiceProb net (multivariateGaussian cs.1 cs.2)) pf.1 ∧
      ∃ q : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q rs) ∧
        pf.2 = (routeChoiceMat net pf.1).toEuclideanLin q} := by unfold probitEquilibriumSet; rfl

/-- Path-flow projection of `probitEquilibriumSet` for Eq. (22). -/
def probitFlowSet : Set (EuclideanSpace ℝ Path) :=
  {f | ∃ p, (p, f) ∈ probitEquilibriumSet net costMean costCov}
@[simp, grind =] lemma mem_probitFlowSet_iff (f : EuclideanSpace ℝ Path) :
    f ∈ probitFlowSet net costMean costCov ↔
      ∃ p, (p, f) ∈ probitEquilibriumSet net costMean costCov := by unfold probitFlowSet; rfl
lemma probitFlowSet_def : probitFlowSet net costMean costCov =
    {f | ∃ p, (p, f) ∈ probitEquilibriumSet net costMean costCov} := by unfold probitFlowSet; rfl

end ProbitDefs

end CongestedFormulations

/-! ### 2. Remarks 5 and 6: UE non-convexity and Logit–Probit correspondence (`SODE.tex:590-597`) -/

section Remarks5And6

private lemma beckmannObj_twoLink_eval (t : Fin 2 → ℝ → ℝ)
    (ht0 : t 0 = fun w ↦ 1 + w) (ht1 : t 1 = fun _ ↦ 3) (f : EuclideanSpace ℝ (Fin 2)) :
    beckmannObj twoLinkToyNet t 1 f = f 0 + (f 0) ^ 2 / 2 + 3 * f 1 := by
  have hlink : ∀ a : Fin 2, (twoLinkToyNet.linkPathIncidence.toEuclideanLin f) a = f a := fun a ↦ by
    rw [twoLinkToyNet_linkPathIncidence, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [beckmannObj_apply, inv_one, one_mul, Fin.sum_univ_two, hlink 0, hlink 1, ht0, ht1,
    intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun w ↦ w)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul]; ring

/-- **Remark 5 (`SODE.tex:590-592`)**: $\Phi^+_{\mathrm{UE}}$ is not convex in general, witnessed
on `twoLinkToyNet` with `t 0 w = 1 + w`, `t 1 w = 3`, `f₁ = ![1, 0]`, `f₂ = ![2, 2]`. -/
theorem not_convex_ueEquilibriumSet_witness :
    let t : Fin 2 → ℝ → ℝ := fun a ↦ if a = 0 then fun w ↦ 1 + w else fun _ ↦ 3
    let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let f₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    f₁ ∈ ueEquilibriumSet twoLinkToyNet t 1 ∧ f₂ ∈ ueEquilibriumSet twoLinkToyNet t 1 ∧
      (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ ∉ ueEquilibriumSet twoLinkToyNet t 1 ∧
      ¬ Convex ℝ (ueEquilibriumSet twoLinkToyNet t 1) := by
  let t : Fin 2 → ℝ → ℝ := fun a ↦ if a = 0 then fun w ↦ 1 + w else fun _ ↦ 3
  let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let f₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have ht0 : t 0 = fun w ↦ 1 + w := by ext w; simp [t]
  have ht1 : t 1 = fun _ ↦ 3 := by ext w; simp [t]
  have hod : ∀ f : EuclideanSpace ℝ (Fin 2),
      ((odPathIncidence twoLinkToyNet).toEuclideanLin f) () = f 0 + f 1 := fun f ↦ by
    rw [odPathIncidence_apply_eq]; simp [twoLinkToyNet_pathOD, Fin.sum_univ_two]
  have hmem1 : f₁ ∈ ueEquilibriumSet twoLinkToyNet t 1 := by
    refine ⟨fun k ↦ by fin_cases k <;> simp [f₁], fun f' hf' heq ↦ ?_⟩
    have hsum : f' 0 + f' 1 = 1 := by
      have h := congrArg (fun z : EuclideanSpace ℝ Unit ↦ z ()) heq.symm
      rw [hod, hod] at h; simpa [f₁] using h
    rw [beckmannObj_twoLink_eval t ht0 ht1, beckmannObj_twoLink_eval t ht0 ht1]
    have hsq : 0 ≤ (1 - f' 0) * (3 - f' 0) :=
      mul_nonneg (by linarith [hf' 1]) (by linarith [hf' 0, hf' 1])
    simp [f₁]; nlinarith
  have hmem2 : f₂ ∈ ueEquilibriumSet twoLinkToyNet t 1 := by
    refine ⟨fun k ↦ by fin_cases k <;> simp [f₂], fun f' _ heq ↦ ?_⟩
    have hsum : f' 0 + f' 1 = 4 := by
      have h := congrArg (fun z : EuclideanSpace ℝ Unit ↦ z ()) heq.symm
      rw [hod, hod] at h; simp [f₂] at h; linarith
    rw [beckmannObj_twoLink_eval t ht0 ht1, beckmannObj_twoLink_eval t ht0 ht1]
    have hsq : 0 ≤ (f' 0 - 2) ^ 2 := sq_nonneg _; simp [f₂]; nlinarith
  have hnot : (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ ∉ ueEquilibriumSet twoLinkToyNet t 1 := by
    intro hmem; let fComp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1 / 2]
    have hcomp_eq : (odPathIncidence twoLinkToyNet).toEuclideanLin ((1 / 2 : ℝ) • f₁ +
        (1 / 2 : ℝ) • f₂) = (odPathIncidence twoLinkToyNet).toEuclideanLin fComp := by
      ext u; cases u; change ((odPathIncidence twoLinkToyNet).toEuclideanLin _) () = _
      rw [hod, hod]; simp [f₁, f₂, fComp]; norm_num
    have hle := hmem.2 fComp (fun k ↦ by fin_cases k <;> simp [fComp]) hcomp_eq
    rw [beckmannObj_twoLink_eval t ht0 ht1, beckmannObj_twoLink_eval t ht0 ht1] at hle
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f₁, f₂, fComp] at hle; norm_num at hle
  exact ⟨hmem1, hmem2, hnot, fun hconv ↦ hnot (hconv hmem1 hmem2 (by norm_num) (by norm_num)
    (by norm_num))⟩

/-- Binary Logit route-choice probability for path `0` (`Remark 6`, `SODE.tex:595-597`). -/
def binaryLogitProb (θ c₀ c₁ : ℝ) : ℝ :=
  Real.exp (-θ * c₀) / (Real.exp (-θ * c₀) + Real.exp (-θ * c₁))
@[simp] lemma binaryLogitProb_apply (θ c₀ c₁ : ℝ) :
    binaryLogitProb θ c₀ c₁ = Real.exp (-θ * c₀) / (Real.exp (-θ * c₀) + Real.exp (-θ * c₁)) :=
  by unfold binaryLogitProb; rfl
lemma binaryLogitProb_def (θ c₀ c₁ : ℝ) :
    binaryLogitProb θ c₀ c₁ = Real.exp (-θ * c₀) / (Real.exp (-θ * c₀) + Real.exp (-θ * c₁)) :=
  binaryLogitProb_apply θ c₀ c₁

/-- Binary diagonal-covariance Probit probability for path `0` (`Remark 6`, `SODE.tex:595-597`). -/
def binaryProbitProb (m₀ m₁ : ℝ) (v₀ v₁ : NNReal) : ℝ :=
  (gaussianReal (m₀ - m₁) (v₀ + v₁)).real (Set.Iic 0)
@[simp] lemma binaryProbitProb_apply (m₀ m₁ : ℝ) (v₀ v₁ : NNReal) :
    binaryProbitProb m₀ m₁ v₀ v₁ = (gaussianReal (m₀ - m₁) (v₀ + v₁)).real (Set.Iic 0) := by
  unfold binaryProbitProb; rfl
lemma binaryProbitProb_def (m₀ m₁ : ℝ) (v₀ v₁ : NNReal) :
    binaryProbitProb m₀ m₁ v₀ v₁ = (gaussianReal (m₀ - m₁) (v₀ + v₁)).real (Set.Iic 0) :=
  binaryProbitProb_apply m₀ m₁ v₀ v₁

/-- Exact bridge equating `randomUtilityChoiceProb` on `twoLinkToyNet` under diagonal
multivariate Gaussian path costs with `binaryProbitProb`. -/
theorem randomUtilityChoiceProb_twoLinkToyNet_diagonal (m₀ m₁ : ℝ) (v₀ v₁ : NNReal) :
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![m₀, m₁]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![((v₀ : ℝ)), ((v₁ : ℝ))]
    randomUtilityChoiceProb twoLinkToyNet (multivariateGaussian m S) 0 =
      binaryProbitProb m₀ m₁ v₀ v₁ ∧
    randomUtilityChoiceProb twoLinkToyNet (multivariateGaussian m S) 1 =
      binaryProbitProb m₁ m₀ v₁ v₀ := by
  dsimp only; set m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![m₀, m₁]
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![((v₀ : ℝ)), ((v₁ : ℝ))]
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hbridge : ∀ a b : Fin 2, a ≠ b →
      randomUtilityChoiceProb twoLinkToyNet (multivariateGaussian m S) a =
        binaryProbitProb (m a) (m b) (if a = 0 then v₀ else v₁) (if b = 0 then v₀ else v₁) := by
    intro a b hab
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.proj (𝕜 := ℝ) a - EuclideanSpace.proj (𝕜 := ℝ) b
    have hset : {c : EuclideanSpace ℝ (Fin 2) |
          ∀ j : Fin 2, twoLinkToyNet.pathOD j = twoLinkToyNet.pathOD a → c a ≤ c j} =
        L ⁻¹' Set.Iic 0 := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, L, sub_apply,
        EuclideanSpace.proj, sub_nonpos]
      refine ⟨fun h ↦ h b (by simp), fun hc j _ ↦ ?_⟩
      rcases eq_or_ne j a with rfl | _
      · exact le_rfl
      · exact (by fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all : j = b) ▸ hc
    have hL_mean : ∫ x, L x ∂multivariateGaussian m S = m a - m b := by
      have hi : ∀ i : Fin 2,
          Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) (multivariateGaussian m S) :=
        fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
          (IsGaussian.integrable_id (μ := multivariateGaussian m S))
      change ∫ x, x a - x b ∂multivariateGaussian m S = m a - m b
      rw [integral_sub (hi a) (hi b), integral_eval_multivariateGaussian,
        integral_eval_multivariateGaussian]
    have hL_var : (variance L (multivariateGaussian m S)).toNNReal =
        (if a = 0 then v₀ else v₁) + (if b = 0 then v₀ else v₁) := by
      have hm : ∀ i : Fin 2,
          MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2 (multivariateGaussian m S) :=
        fun i ↦ IsGaussian.memLp_two_id.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
      have hvar_eq : variance L (multivariateGaussian m S) = S a a - 2 * S a b + S b b := by
        change variance (fun x : EuclideanSpace ℝ (Fin 2) ↦ x a - x b)
          (multivariateGaussian m S) = _
        rw [variance_fun_sub (hm a) (hm b), ← covariance_self (hm a).aemeasurable,
          ← covariance_self (hm b).aemeasurable, covariance_eval_multivariateGaussian hS,
          covariance_eval_multivariateGaussian hS, covariance_eval_multivariateGaussian hS]
      have hSab : S a b = 0 := by simp [S, hab]
      have hSaa : S a a = ((if a = 0 then v₀ else v₁ : NNReal) : ℝ) := by fin_cases a <;> simp [S]
      have hSbb : S b b = ((if b = 0 then v₀ else v₁ : NNReal) : ℝ) := by fin_cases b <;> simp [S]
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (variance_nonneg _ _), hvar_eq, hSab, hSaa, hSbb, NNReal.coe_add]
      ring
    rw [randomUtilityChoiceProb_def, hset, binaryProbitProb_def, ← hL_mean, ← hL_var,
      ← IsGaussian.map_eq_gaussianReal L, Measure.real_def, Measure.real_def,
      Measure.map_apply L.continuous.measurable measurableSet_Iic]
  exact ⟨by simpa [m] using hbridge 0 1 (by decide), by simpa [m] using hbridge 1 0 (by decide)⟩

/-- Symmetry, complement, strict monotonicity, and Greene/Gumbel variance-matching correspondence
between `binaryLogitProb` and `binaryProbitProb` (`Remark 6`, `SODE.tex:595-597`). -/
theorem binaryLogit_probit_correspondence (θ c₀ c₁ : ℝ) (hθ : 0 < θ) :
    let v0 : NNReal := ⟨π ^ 2 / (6 * θ ^ 2), by positivity⟩
    (0 < binaryLogitProb θ c₀ c₁ ∧ binaryLogitProb θ c₀ c₁ < 1) ∧
    (binaryLogitProb θ c₀ c₁ + binaryLogitProb θ c₁ c₀ = 1) ∧
    (binaryLogitProb θ c₀ c₁ = 1 / 2 ↔ c₀ = c₁) ∧
    (0 < binaryProbitProb c₀ c₁ v0 v0 ∧ binaryProbitProb c₀ c₁ v0 v0 < 1) ∧
    (binaryProbitProb c₀ c₁ v0 v0 + binaryProbitProb c₁ c₀ v0 v0 = 1) ∧
    (binaryProbitProb c₀ c₁ v0 v0 = 1 / 2 ↔ c₀ = c₁) ∧
    ((v0 : ℝ) + (v0 : ℝ) = π ^ 2 / (3 * θ ^ 2)) ∧
    (∀ {a b c : ℝ}, a < b → binaryLogitProb θ b c < binaryLogitProb θ a c ∧
      binaryProbitProb b c v0 v0 < binaryProbitProb a c v0 v0) := by
  intro v0; let v : NNReal := v0 + v0
  have hv_eq : (v0 : ℝ) + (v0 : ℝ) = π ^ 2 / (3 * θ ^ 2) := by
    change π ^ 2 / (6 * θ ^ 2) + π ^ 2 / (6 * θ ^ 2) = _; ring
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (by rw [NNReal.coe_add, hv_eq]; positivity)
  have hlog_pos : ∀ a b, 0 < binaryLogitProb θ a b := fun a b ↦ by
    rw [binaryLogitProb_def]; positivity
  have hlog_sum : ∀ a b, binaryLogitProb θ a b + binaryLogitProb θ b a = 1 := fun a b ↦ by
    simp only [binaryLogitProb_def]
    rw [add_comm (Real.exp (-θ * b)), ← add_div, div_self (by positivity)]
  have hlog_half : binaryLogitProb θ c₀ c₁ = 1 / 2 ↔ c₀ = c₁ := by
    rw [binaryLogitProb_def, div_eq_iff (by positivity)]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩
    nlinarith [Real.exp_injective (by linarith : Real.exp (-θ * c₀) = Real.exp (-θ * c₁))]
  have hprob_sum : ∀ a b, binaryProbitProb a b v0 v0 + binaryProbitProb b a v0 v0 = 1 :=
    fun a b ↦ by
      simp only [binaryProbitProb_def, show v0 + v0 = v from rfl]
      let μ := gaussianReal (a - b) v
      have hneg : gaussianReal (b - a) v = μ.map (fun x ↦ -x) := by
        rw [gaussianReal_map_neg, show -(a - b) = b - a by ring]
      have hIci : (gaussianReal (b - a) v).real (Set.Iic 0) = μ.real (Set.Ici 0) := by
        simp only [Measure.real_def, hneg, Measure.map_apply measurable_neg measurableSet_Iic]
        congr 2; ext x; simp
      have h0 : μ {0} = 0 := @measure_singleton _ _ _
        (nullSingletonClass_gaussianReal (μ := a - b) hv_ne) 0
      have hadd := measure_union_add_inter (μ := μ) (s := Set.Iic 0) (t := Set.Ici 0)
        measurableSet_Ici
      rw [Set.Iic_union_Ici, Set.Iic_inter_Ici, Set.Icc_self, h0, measure_univ, add_zero] at hadd
      rw [hIci, Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ← hadd, ENNReal.toReal_one]
  have hIoc_pos : ∀ (μ₀ r s : ℝ), r < s → 0 < (gaussianReal μ₀ v).real (Set.Ioc r s) :=
    fun μ₀ r s hrs ↦ by
      have hpos : 0 < ∫ x in Set.Ioc r s, gaussianPDFReal μ₀ v x := by
        rw [← intervalIntegral.integral_of_le hrs.le]
        exact intervalIntegral.intervalIntegral_pos_of_pos_on
          (integrable_gaussianPDFReal μ₀ v).intervalIntegrable
          (fun x _ ↦ gaussianPDFReal_pos μ₀ v x hv_ne) hrs
      rw [Measure.real_def, gaussianReal_apply_eq_integral μ₀ hv_ne, ENNReal.toReal_ofReal hpos.le]
      exact hpos
  have hprob_pos : ∀ a b, 0 < binaryProbitProb a b v0 v0 := fun a b ↦ by
    rw [binaryProbitProb_def, show v0 + v0 = v from rfl]
    exact lt_of_lt_of_le (hIoc_pos (a - b) (-1) 0 (by norm_num)) (measureReal_mono fun _ hx ↦ hx.2)
  have hprob_anti : ∀ {μ₁ μ₂ : ℝ}, μ₁ < μ₂ →
      (gaussianReal μ₂ v).real (Set.Iic 0) < (gaussianReal μ₁ v).real (Set.Iic 0) :=
    fun {μ₁ μ₂} hlt ↦ by
      have hmap : gaussianReal μ₂ v = (gaussianReal μ₁ v).map (fun x ↦ x + (μ₂ - μ₁)) := by
        rw [gaussianReal_map_add_const, add_sub_cancel]
      have hpre : (gaussianReal μ₂ v).real (Set.Iic 0) =
          (gaussianReal μ₁ v).real (Set.Iic (μ₁ - μ₂)) := by
        simp only [Measure.real_def, hmap,
          Measure.map_apply (measurable_add_const (μ₂ - μ₁)) measurableSet_Iic]
        congr 2; ext x; simp [le_sub_iff_add_le]
      have hsplit : Set.Iic (0 : ℝ) = Set.Iic (μ₁ - μ₂) ∪ Set.Ioc (μ₁ - μ₂) 0 := by
        ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hx ↦ if h : x ≤ μ₁ - μ₂ then Or.inl h else Or.inr ⟨not_le.mp h, hx⟩,
          fun h ↦ h.elim (fun h ↦ by linarith) fun h ↦ h.2⟩
      rw [hpre, hsplit, measureReal_union (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioc] at hx1 hx2; linarith) measurableSet_Ioc]
      linarith [hIoc_pos μ₁ (μ₁ - μ₂) 0 (by linarith)]
  have hprob_half : binaryProbitProb c₀ c₁ v0 v0 = 1 / 2 ↔ c₀ = c₁ := by
    have hzero : binaryProbitProb c₀ c₀ v0 v0 = 1 / 2 := by linarith [hprob_sum c₀ c₀]
    refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; exact hzero⟩
    simp only [binaryProbitProb_def, show v0 + v0 = v from rfl, sub_self] at h hzero
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [hprob_anti (μ₁ := c₀ - c₁) (μ₂ := 0) (by linarith)]
    · linarith [hprob_anti (μ₁ := 0) (μ₂ := c₀ - c₁) (by linarith)]
  refine ⟨⟨hlog_pos c₀ c₁, by linarith [hlog_sum c₀ c₁, hlog_pos c₁ c₀]⟩, hlog_sum c₀ c₁,
    hlog_half, ⟨hprob_pos c₀ c₁, by linarith [hprob_sum c₀ c₁, hprob_pos c₁ c₀]⟩,
    hprob_sum c₀ c₁, hprob_half, hv_eq, fun {a b c} hab ↦ ⟨?_, ?_⟩⟩
  · rw [binaryLogitProb_def, binaryLogitProb_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hexp := Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_lt_zero.mpr hθ))
    nlinarith [Real.exp_pos (-θ * c)]
  · rw [binaryProbitProb_def, binaryProbitProb_def, show v0 + v0 = v from rfl]
    exact hprob_anti (μ₁ := a - c) (μ₂ := b - c) (by linarith)

end Remarks5And6

end Papers.arxiv_1901_10068
