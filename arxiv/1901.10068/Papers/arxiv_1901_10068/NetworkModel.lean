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

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Sum
public import TauCeti.Probability.Distributions.Multinomial.Moments

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Transportation Network Representation, GESTA Equilibrium, and Variance Decomposition

Formalizes Sections 2, 3.1–3.3, and 4.2 of Ma and Qian, *"Statistical inference of
probabilistic origin-destination demand using day-to-day traffic data"* (`arXiv:1901.10068v1`).

## Main declarations

* `Papers.arxiv_1901_10068.TransportNetwork`: canonical network incidence model with
  link-path incidence $\Delta$ and path-to-O-D assignment generating incidence matrix $M$.
* `Papers.arxiv_1901_10068.IsRouteChoiceProb`, `Papers.arxiv_1901_10068.routeChoiceMat`,
  `Papers.arxiv_1901_10068.IsStatisticalEquilibrium`: route-choice probability simplex
  condition per O-D pair, transition matrix $\tilde{p} = \mathrm{diag}(p) B$, and GESTA
  statistical equilibrium fixed point (Definition 1, `SODE.tex:306-308`).
* `Papers.arxiv_1901_10068.condPathCov`, `Papers.arxiv_1901_10068.gestaPathFlowCov`,
  `Papers.arxiv_1901_10068.gesta_pathFlow_mean_and_cov`,
  `Papers.arxiv_1901_10068.gesta_pathFlow_gaussian_moments`: conditional multinomial
  covariance $\Sigma_{f|q}$ and marginal mean/covariance of path flow $F$ (Proposition 1,
  `SODE.tex:335-340`).
* `Papers.arxiv_1901_10068.gesta_linkFlow_law`,
  `Papers.arxiv_1901_10068.gesta_measuredLinkFlow_law`,
  `Papers.arxiv_1901_10068.gesta_observedLinkFlow_law`: marginal Gaussian distributions of
  link flow $X = \Delta F$, measured link flow $X_m = X + \epsilon_e$, and observed link flow
  $X^o = \Delta^o F$ (Proposition 2, `SODE.tex:342-348`).
* `Papers.arxiv_1901_10068.linkFlow_variance_decomposition_law`,
  `Papers.arxiv_1901_10068.linkFlow_variance_decomposition_cov`,
  `Papers.arxiv_1901_10068.linkFlow_trace_variance_decomposition`: three-component variance
  decomposition into O-D demand, route choice, and unknown error sources (Proposition 7,
  `SODE.tex:689-697`).
* `Papers.arxiv_1901_10068.twoLinkToy_variance_identity`,
  `Papers.arxiv_1901_10068.twoLinkToy_numerical_example`,
  `Papers.arxiv_1901_10068.twoLinkToy_realizable_witness`: illustrative two-link parallel
  network demonstrating the $33.3\%$ variance overestimate when route-choice stochasticity is
  omitted (Section 2, Figure 1, `SODE.tex:172-198`).

## Source correspondence

* `SODE.tex:172-198` (Section 2, Figure 1): `twoLinkToy_variance_identity`,
  `twoLinkToy_numerical_example`, `twoLinkToy_realizable_witness`.
* `SODE.tex:206-272` (Section 3.1, Table 1): `TransportNetwork`,
  `odPathIncidence`, `obsLinkPathIncidence`, `routeChoiceMat`.
* `SODE.tex:306-316` (Definition 1, Eq. (8)): `IsStatisticalEquilibrium`, `randomUtilityChoiceProb`.
* `SODE.tex:320-340` (Eq. (9), Proposition 1): `condPathCov`,
  `gestaPathFlowCov`, `gesta_pathFlow_mean_and_cov`, `gesta_pathFlow_gaussian_moments`.
* `SODE.tex:342-348` (Proposition 2): `gesta_linkFlow_law`,
  `gesta_measuredLinkFlow_law`, `gesta_observedLinkFlow_law`.
* `SODE.tex:689-697` (Proposition 7, link flow variance decomposition):
  `linkFlow_variance_decomposition_law`, `linkFlow_variance_decomposition_cov`,
  `linkFlow_trace_variance_decomposition`.

## Formalization notes

None.
-/

public section

open Convexity Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_1901_10068

/-! ### 1. Network incidence matrices and route-choice probabilities -/

section NetworkDefs

/-- A static transportation network represented by finite sets of links, O-D pairs, and paths,
together with the link-path incidence matrix `linkPathIncidence` ($\Delta$) and the path-to-O-D
assignment `pathOD`. -/
@[ext]
structure TransportNetwork (Link ODPair Path : Type*) where
  /-- Link-path incidence matrix $\Delta \in \mathbb{R}^{|A| \times |K|}$. -/
  linkPathIncidence : Matrix Link Path ℝ
  /-- The O-D pair served by each path $k \in K$. -/
  pathOD : Path → ODPair

variable {Link ODPair Path ObsLink : Type*}

/-- Path-O-D incidence matrix $M \in \mathbb{R}^{|K_q| \times |K|}$ whose `(rs, k)` entry is `1`
if path `k` serves O-D pair `rs` and `0` otherwise. -/
def odPathIncidence [DecidableEq ODPair] (net : TransportNetwork Link ODPair Path) :
    Matrix ODPair Path ℝ :=
  Matrix.of fun rs k ↦ if net.pathOD k = rs then 1 else 0

lemma odPathIncidence_def [DecidableEq ODPair] (net : TransportNetwork Link ODPair Path) :
    odPathIncidence net = Matrix.of fun rs k ↦ if net.pathOD k = rs then 1 else 0 := by
  unfold odPathIncidence; rfl

@[simp]
lemma odPathIncidence_apply [DecidableEq ODPair] (net : TransportNetwork Link ODPair Path)
    (rs : ODPair) (k : Path) :
    odPathIncidence net rs k = if net.pathOD k = rs then 1 else 0 := by
  unfold odPathIncidence; rfl

/-- Observed link-path incidence submatrix $\Delta^o \in \mathbb{R}^{|A^o| \times |K|}$ obtained
by restricting rows of $\Delta$ along `obs : ObsLink → Link`. -/
def obsLinkPathIncidence (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) :
    Matrix ObsLink Path ℝ :=
  net.linkPathIncidence.submatrix obs id

lemma obsLinkPathIncidence_def (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) :
    obsLinkPathIncidence net obs = net.linkPathIncidence.submatrix obs id := by
  unfold obsLinkPathIncidence; rfl

@[simp]
lemma obsLinkPathIncidence_apply (net : TransportNetwork Link ODPair Path)
    (obs : ObsLink → Link) (a : ObsLink) (k : Path) :
    obsLinkPathIncidence net obs a k = net.linkPathIncidence (obs a) k := by
  unfold obsLinkPathIncidence; rfl

/-- A vector `p : Path → ℝ` is a valid *route-choice probability assignment* on `net` if all
path probabilities are nonnegative and sum to `1` over the paths serving each O-D pair `rs`. -/
@[expose] def IsRouteChoiceProb [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path) (p : Path → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∀ rs : ODPair, ∑ k with net.pathOD k = rs, p k = 1

lemma isRouteChoiceProb_def [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path) (p : Path → ℝ) :
    IsRouteChoiceProb net p =
      ((∀ k, 0 ≤ p k) ∧ ∀ rs : ODPair, ∑ k with net.pathOD k = rs, p k = 1) := rfl

@[simp, grind =]
lemma isRouteChoiceProb_iff [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path) (p : Path → ℝ) :
    IsRouteChoiceProb net p ↔
      (∀ k, 0 ≤ p k) ∧ ∀ rs : ODPair, ∑ k with net.pathOD k = rs, p k = 1 := Iff.rfl

/-- Nonnegativity of route-choice probabilities from `IsRouteChoiceProb`. -/
theorem IsRouteChoiceProb.nonneg [Fintype Path] [DecidableEq ODPair]
    {net : TransportNetwork Link ODPair Path} {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    (k : Path) : 0 ≤ p k := hp.1 k

/-- O-D fiber normalization from `IsRouteChoiceProb`. -/
theorem IsRouteChoiceProb.sum_eq_one [Fintype Path] [DecidableEq ODPair]
    {net : TransportNetwork Link ODPair Path} {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    (rs : ODPair) : ∑ k with net.pathOD k = rs, p k = 1 := hp.2 rs

/-- The path-O-D route-choice transition matrix $\tilde{p} = \mathrm{diag}(p) B$, where
$B = M^T$, so `routeChoiceMat net p k rs = p k` when `net.pathOD k = rs` and `0` otherwise. -/
def routeChoiceMat [DecidableEq ODPair] (net : TransportNetwork Link ODPair Path)
    (p : Path → ℝ) : Matrix Path ODPair ℝ :=
  Matrix.of fun k rs ↦ if net.pathOD k = rs then p k else 0

lemma routeChoiceMat_def [DecidableEq ODPair] (net : TransportNetwork Link ODPair Path)
    (p : Path → ℝ) :
    routeChoiceMat net p = Matrix.of fun k rs ↦ if net.pathOD k = rs then p k else 0 := by
  unfold routeChoiceMat; rfl

@[simp]
lemma routeChoiceMat_apply [DecidableEq ODPair] (net : TransportNetwork Link ODPair Path)
    (p : Path → ℝ) (k : Path) (rs : ODPair) :
    routeChoiceMat net p k rs = if net.pathOD k = rs then p k else 0 := by
  unfold routeChoiceMat; rfl

/-- Exact matrix factorization $\tilde{p} = \mathrm{diag}(p) M^T$ (`SODE.tex:333`). -/
theorem routeChoiceMat_eq_diagonal_mul_transpose [Fintype Path] [DecidableEq Path]
    [DecidableEq ODPair] (net : TransportNetwork Link ODPair Path) (p : Path → ℝ) :
    routeChoiceMat net p = Matrix.diagonal p * (odPathIncidence net)ᵀ := by
  ext k rs
  rw [routeChoiceMat_apply, Matrix.diagonal_mul, Matrix.transpose_apply, odPathIncidence_apply]
  by_cases h : net.pathOD k = rs <;> simp [h]

/-- Flow conservation $M \tilde{p} = I_{|K_q|}$ whenever `p` is a valid route-choice probability
assignment. -/
theorem odPathIncidence_mul_routeChoiceMat [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path) {p : Path → ℝ} (hp : IsRouteChoiceProb net p) :
    odPathIncidence net * routeChoiceMat net p = 1 := by
  ext rs₁ rs₂
  simp only [Matrix.mul_apply, odPathIncidence_apply, routeChoiceMat_apply, Matrix.one_apply]
  by_cases h : rs₁ = rs₂
  · subst h
    have hsum : (∑ k : Path, (if net.pathOD k = rs₁ then (1 : ℝ) else 0) *
        (if net.pathOD k = rs₁ then p k else 0)) = ∑ k with net.pathOD k = rs₁, p k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hsum, hp.2 rs₁]
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1 h2
    · exact False.elim (h (h1.symm.trans h2))
    · simp
    · simp
    · simp

/-- Convert the fiber probabilities of `p` on O-D pair `rs` to a `StdSimplex NNReal`. -/
noncomputable def fiberSimplex [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path) {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    (rs : ODPair) : StdSimplex NNReal {k : Path // net.pathOD k = rs} where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦ Real.toNNReal (p k.1)
  nonneg := Finsupp.le_def.mpr fun _ ↦ by positivity
  total := by
    apply NNReal.coe_injective
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), NNReal.coe_sum, NNReal.coe_one, ← hp.sum_eq_one rs]
    trans ∑ k : {k : Path // net.pathOD k = rs}, p k.1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finsupp.equivFunOnFinite_symm_apply_apply, Real.coe_toNNReal _ (hp.nonneg k.1)]
    · symm
      exact Finset.sum_subtype (Finset.univ.filter fun k ↦ net.pathOD k = rs)
        (fun k ↦ by simp) (fun k ↦ p k)

@[simp]
lemma fiberSimplex_weights_apply [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path) {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    (rs : ODPair) (k : {k : Path // net.pathOD k = rs}) :
    (fiberSimplex net hp rs).weights k = ⟨p k.1, hp.nonneg k.1⟩ := by
  unfold fiberSimplex
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  ext
  exact Real.coe_toNNReal _ (hp.nonneg k.1)

end NetworkDefs

/-! ### 2. GESTA statistical equilibrium definition (`SODE.tex:306-316`) -/

section GestaDef

variable {Link ODPair Path Θ : Type*}

/-- **Statistical equilibrium** (`Definition`, `SODE.tex:306-308`): a valid route-choice
probability assignment `p` is in statistical equilibrium with respect to cost-distribution map
`θ` and route-choice model `ψ` iff `p = ψ (θ p)`. -/
@[expose] def IsStatisticalEquilibrium [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path)
    (θ : (Path → ℝ) → Θ) (ψ : Θ → Path → ℝ) (p : Path → ℝ) : Prop :=
  IsRouteChoiceProb net p ∧ p = ψ (θ p)

lemma isStatisticalEquilibrium_def [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path)
    (θ : (Path → ℝ) → Θ) (ψ : Θ → Path → ℝ) (p : Path → ℝ) :
    IsStatisticalEquilibrium net θ ψ p = (IsRouteChoiceProb net p ∧ p = ψ (θ p)) := rfl

@[simp, grind =]
lemma isStatisticalEquilibrium_iff [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path)
    (θ : (Path → ℝ) → Θ) (ψ : Θ → Path → ℝ) (p : Path → ℝ) :
    IsStatisticalEquilibrium net θ ψ p ↔ IsRouteChoiceProb net p ∧ p = ψ (θ p) := Iff.rfl

/-- Route-choice simplex condition from `IsStatisticalEquilibrium`. -/
theorem IsStatisticalEquilibrium.routeChoice [Fintype Path] [DecidableEq ODPair]
    {net : TransportNetwork Link ODPair Path} {θ : (Path → ℝ) → Θ} {ψ : Θ → Path → ℝ}
    {p : Path → ℝ} (h : IsStatisticalEquilibrium net θ ψ p) : IsRouteChoiceProb net p := h.1

/-- Equilibrium fixed-point identity from `IsStatisticalEquilibrium`. -/
theorem IsStatisticalEquilibrium.fixedPoint [Fintype Path] [DecidableEq ODPair]
    {net : TransportNetwork Link ODPair Path} {θ : (Path → ℝ) → Θ} {ψ : Θ → Path → ℝ}
    {p : Path → ℝ} (h : IsStatisticalEquilibrium net θ ψ p) : p = ψ (θ p) := h.2

/-- Random-utility route-choice probability (Eq. (8), `SODE.tex:314`):
`p_{rs}^k = Pr[C_{rs}^k ≤ min_{i ≠ k} C_{rs}^i]` under path-cost law `μC`. -/
noncomputable def randomUtilityChoiceProb
    (net : TransportNetwork Link ODPair Path)
    (μC : Measure (EuclideanSpace ℝ Path)) (k : Path) : ℝ :=
  μC.real {c : EuclideanSpace ℝ Path | ∀ j : Path, net.pathOD j = net.pathOD k → c k ≤ c j}

lemma randomUtilityChoiceProb_def
    (net : TransportNetwork Link ODPair Path)
    (μC : Measure (EuclideanSpace ℝ Path)) (k : Path) :
    randomUtilityChoiceProb net μC k =
      μC.real
        {c : EuclideanSpace ℝ Path | ∀ j : Path, net.pathOD j = net.pathOD k → c k ≤ c j} := by
  unfold randomUtilityChoiceProb; rfl

lemma randomUtilityChoiceProb_nonneg
    (net : TransportNetwork Link ODPair Path)
    (μC : Measure (EuclideanSpace ℝ Path)) (k : Path) :
    0 ≤ randomUtilityChoiceProb net μC k := by
  rw [randomUtilityChoiceProb_def]
  exact measureReal_nonneg

lemma randomUtilityChoiceProb_le_one
    (net : TransportNetwork Link ODPair Path)
    (μC : Measure (EuclideanSpace ℝ Path)) [IsProbabilityMeasure μC] (k : Path) :
    randomUtilityChoiceProb net μC k ≤ 1 := by
  rw [randomUtilityChoiceProb_def]
  exact measureReal_le_one

/-- When each O-D pair is served by at least one path and pairwise ties between distinct paths
serving the same O-D pair have probability zero under `μC`, `randomUtilityChoiceProb net μC` is
a valid route-choice probability assignment (Eq. (8), `SODE.tex:314`). -/
theorem isRouteChoiceProb_randomUtilityChoiceProb [Fintype Path] [DecidableEq ODPair]
    (net : TransportNetwork Link ODPair Path)
    (μC : Measure (EuclideanSpace ℝ Path)) [IsProbabilityMeasure μC]
    (hsurj : Function.Surjective net.pathOD)
    (htie : ∀ j k : Path, j ≠ k → net.pathOD j = net.pathOD k →
      μC {c : EuclideanSpace ℝ Path | c j = c k} = 0) :
    IsRouteChoiceProb net (randomUtilityChoiceProb net μC) := by
  classical
  refine ⟨fun k ↦ randomUtilityChoiceProb_nonneg net μC k, fun rs ↦ ?_⟩
  let S : Finset Path := Finset.univ.filter fun k ↦ net.pathOD k = rs
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hsurj rs
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let E : Path → Set (EuclideanSpace ℝ Path) := fun k ↦
    {c : EuclideanSpace ℝ Path | ∀ j : Path, net.pathOD j = rs → c k ≤ c j}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ by
    have hE_eq : E k = ⋂ j : Path, ⋂ (_ : net.pathOD j = rs),
        {c : EuclideanSpace ℝ Path | c k ≤ c j} := by
      ext c; simp [E]
    rw [hE_eq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hval : ∀ k ∈ S, randomUtilityChoiceProb net μC k = μC.real (E k) := fun k hk ↦ by
    rw [randomUtilityChoiceProb_def, (Finset.mem_filter.mp hk).2]
  have hdisj : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → μC (E j ∩ E k) = 0 := fun j hj k hk hne ↦ by
    refine measure_mono_null (fun c hc ↦ ?_) (htie j k hne
      ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm))
    exact le_antisymm (hc.1 k (Finset.mem_filter.mp hk).2) (hc.2 j (Finset.mem_filter.mp hj).2)
  have hunion : (⋃ k ∈ S, E k) = Set.univ := by
    ext c
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk, hmin⟩ := S.exists_min_image (fun j ↦ c j) hS_ne
    refine ⟨k, hk, fun j hj ↦ hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  have hadd_gen : ∀ T : Finset Path,
      (∀ j ∈ T, ∀ k ∈ T, j ≠ k → μC (E j ∩ E k) = 0) →
      μC (⋃ k ∈ T, E k) = ∑ k ∈ T, μC (E k) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hdisjT
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hdisj_a : AEDisjoint μC (E a) (⋃ k ∈ s, E k) := by
        change μC (E a ∩ ⋃ k ∈ s, E k) = 0
        rw [Set.inter_iUnion₂]
        exact (measure_biUnion_null_iff s.countable_toSet).mpr fun k hk ↦
          hdisjT a (Finset.mem_insert_self a s) k (Finset.mem_insert_of_mem hk)
            (fun h ↦ ha (h ▸ hk))
      have hmeas_s : MeasurableSet (⋃ k ∈ s, E k) :=
        Finset.measurableSet_biUnion s fun k _ ↦ hE_meas k
      rw [measure_union₀ hmeas_s.nullMeasurableSet hdisj_a,
        ih (fun j hj k hk hne ↦ hdisjT j (Finset.mem_insert_of_mem hj) k
          (Finset.mem_insert_of_mem hk) hne)]
  have hsum_enn : ∑ k ∈ S, μC (E k) = 1 := by
    rw [← hadd_gen S hdisj, hunion, measure_univ]
  rw [Finset.sum_congr rfl hval]
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μC (E k)), hsum_enn, ENNReal.toReal_one]

end GestaDef

/-! ### 3. Conditional multinomial covariance and GESTA path/link flow laws -/

section GestaPropositions

variable {Link ODPair Path : Type*}

/-- Conditional multinomial path-flow covariance matrix $\Sigma_{f|q}$ evaluated at O-D mean
`q : ODPair → ℝ` (Proposition 1, `SODE.tex:339`): block-diagonal across O-D pairs, with `(rs)`-block
`q rs * (diag(p_rs) - p_rs p_rsᵀ)`. -/
def condPathCov [DecidableEq ODPair] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (p : Path → ℝ) (q : ODPair → ℝ) :
    Matrix Path Path ℝ :=
  Matrix.of fun j k ↦
    if net.pathOD j = net.pathOD k then
      q (net.pathOD j) * ((if j = k then p j else 0) - p j * p k)
    else 0

lemma condPathCov_def [DecidableEq ODPair] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (p : Path → ℝ) (q : ODPair → ℝ) :
    condPathCov net p q = Matrix.of fun j k ↦
      if net.pathOD j = net.pathOD k then
        q (net.pathOD j) * ((if j = k then p j else 0) - p j * p k)
      else 0 := by
  unfold condPathCov; rfl

@[simp]
lemma condPathCov_apply [DecidableEq ODPair] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (p : Path → ℝ)
    (q : ODPair → ℝ) (j k : Path) :
    condPathCov net p q j k =
      if net.pathOD j = net.pathOD k then
        q (net.pathOD j) * ((if j = k then p j else 0) - p j * p k)
      else 0 := by
  unfold condPathCov; rfl

/-- `condPathCov` is symmetric (Hermitian over `ℝ`). -/
theorem condPathCov_isHermitian [DecidableEq ODPair] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path)
    (p : Path → ℝ) (q : ODPair → ℝ) : (condPathCov net p q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, condPathCov_apply]
  by_cases h : net.pathOD k = net.pathOD j
  · have h' : net.pathOD j = net.pathOD k := h.symm
    conv_lhs => simp only [h, ↓reduceIte]
    conv_rhs => simp only [h', ↓reduceIte]
    rw [h]
    by_cases hjk : k = j
    · subst hjk; simp
    · simp only [hjk, Ne.symm hjk, ↓reduceIte]; ring
  · have h' : net.pathOD j ≠ net.pathOD k := Ne.symm h
    conv_lhs => simp only [h, ↓reduceIte]
    conv_rhs => simp only [h', ↓reduceIte]

/-- `condPathCov net p q` is positive semidefinite whenever `p` is a valid route-choice
probability assignment and `q` is nonnegative. -/
theorem condPathCov_posSemidef [Fintype Path] [DecidableEq ODPair] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path)
    {p : Path → ℝ} (hp : IsRouteChoiceProb net p) {q : ODPair → ℝ} (hq : ∀ rs, 0 ≤ q rs) :
    (condPathCov net p q).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨condPathCov_isHermitian net p q, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  let T : Finset ODPair := (Finset.univ : Finset Path).image net.pathOD
  have hmaps : ∀ k ∈ (Finset.univ : Finset Path), net.pathOD k ∈ T :=
    fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hsum :
      (∑ j : Path, v j * ∑ k : Path, condPathCov net p q j k * v k) =
        ∑ rs ∈ T, q rs * (∑ j with net.pathOD j = rs, p j *
          (v j - ∑ k with net.pathOD k = rs, p k * v k) ^ 2) := by
    have hsplit : (∑ j : Path, v j * ∑ k : Path, condPathCov net p q j k * v k) =
        ∑ rs ∈ T, ∑ j with net.pathOD j = rs,
          v j * ∑ k with net.pathOD k = rs,
            q rs * ((if j = k then p j else 0) - p j * p k) * v k := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun rs _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [condPathCov_apply, hj.2]
      by_cases hk : net.pathOD k = rs
      · simp only [hk, ↓reduceIte]
      · have hk' : rs ≠ net.pathOD k := fun hcon ↦ hk hcon.symm
        simp only [hk, hk', ↓reduceIte, zero_mul]
    rw [hsplit]
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    set S := Finset.univ.filter (fun k : Path ↦ net.pathOD k = rs)
    set μ := ∑ k ∈ S, p k * v k
    have hS1 : ∑ k ∈ S, p k = 1 := hp.2 rs
    have hL :
        (∑ j ∈ S, v j * ∑ k ∈ S, q rs * ((if j = k then p j else 0) - p j * p k) * v k) =
          q rs * ((∑ j ∈ S, p j * v j ^ 2) - μ ^ 2) := by
      have hterm : ∀ j ∈ S,
          v j * (∑ k ∈ S, q rs * ((if j = k then p j else 0) - p j * p k) * v k) =
            q rs * (p j * v j ^ 2 - (p j * v j) * μ) := fun j hj ↦ by
        have hsum_k : (∑ k ∈ S, q rs * ((if j = k then p j else 0) - p j * p k) * v k) =
            q rs * (p j * v j - p j * μ) := by
          have h1 : ∀ k ∈ S, q rs * ((if j = k then p j else 0) - p j * p k) * v k =
              q rs * ((if j = k then p j * v k else 0) - p j * (p k * v k)) := fun k _ ↦ by
            split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_ite_eq S j (fun k ↦ p j * v k), ← Finset.mul_sum]
          simp [hj, μ]
        rw [hsum_k]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      ring
    have hR : q rs * (∑ j ∈ S, p j * (v j - μ) ^ 2) =
        q rs * ((∑ j ∈ S, p j * v j ^ 2) - μ ^ 2) := by
      have hsq : ∑ j ∈ S, p j * (v j - μ) ^ 2 =
          (∑ j ∈ S, p j * v j ^ 2) - 2 * μ * (∑ j ∈ S, p j * v j) +
            μ ^ 2 * (∑ j ∈ S, p j) := by
        have ht : ∀ j ∈ S, p j * (v j - μ) ^ 2 =
            p j * v j ^ 2 - 2 * μ * (p j * v j) + μ ^ 2 * p j := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsq, hS1]
      ring
    rw [hL, hR]
  rw [hsum]
  exact Finset.sum_nonneg fun rs _ ↦ mul_nonneg (hq rs)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.1 j) (sq_nonneg _))

/-- Exact identification of each O-D block `(rs)` of `condPathCov` with the Euclidean
multinomial covariance matrix from `TauCeti.Probability.Distributions.Multinomial.Moments`
when `q rs : ℕ`. -/
theorem condPathCov_submatrix_eq_covMatrix_multinomial [Fintype Path] [DecidableEq ODPair]
    [DecidableEq Path] (net : TransportNetwork Link ODPair Path)
    {p : Path → ℝ} (hp : IsRouteChoiceProb net p) (q : ODPair → ℕ) (rs : ODPair) :
    (condPathCov net p (fun r ↦ (q r : ℝ))).submatrix
        (Subtype.val : {k : Path // net.pathOD k = rs} → Path) Subtype.val =
      TauCeti.covMatrix
        ((multinomialMeasure (q rs) (fiberSimplex net hp rs)).map multinomialToEuclidean) := by
  rw [covMatrix_map_multinomialToEuclidean_multinomialMeasure]
  ext j k
  simp only [Matrix.submatrix_apply, condPathCov_apply, j.2, k.2, ↓reduceIte,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, fiberSimplex_weights_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; rfl
  · simp only [hjk, Subtype.coe_ne_coe.mpr hjk, ↓reduceIte, zero_sub, mul_neg]; rfl

/-- Combined GESTA path-flow covariance matrix
$\Sigma_f = \Sigma_{f|q} + \tilde{p} \Sigma_q \tilde{p}^T$ (Proposition 1, `SODE.tex:339`). -/
def gestaPathFlowCov [Fintype ODPair] [DecidableEq ODPair] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path)
    (p : Path → ℝ) (q : ODPair → ℝ) (Sigq : Matrix ODPair ODPair ℝ) : Matrix Path Path ℝ :=
  condPathCov net p q + routeChoiceMat net p * Sigq * (routeChoiceMat net p)ᵀ

lemma gestaPathFlowCov_def [Fintype ODPair] [DecidableEq ODPair] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path)
    (p : Path → ℝ) (q : ODPair → ℝ) (Sigq : Matrix ODPair ODPair ℝ) :
    gestaPathFlowCov net p q Sigq =
      condPathCov net p q + routeChoiceMat net p * Sigq * (routeChoiceMat net p)ᵀ := by
  unfold gestaPathFlowCov; rfl

/-- `gestaPathFlowCov` is positive semidefinite whenever `p` is a valid route-choice assignment,
`q ≥ 0`, and `Sigq` is positive semidefinite. -/
theorem gestaPathFlowCov_posSemidef [Fintype ODPair] [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path)
    {p : Path → ℝ} (hp : IsRouteChoiceProb net p) {q : ODPair → ℝ} (hq : ∀ rs, 0 ≤ q rs)
    {Sigq : Matrix ODPair ODPair ℝ} (hSigq : Sigq.PosSemidef) :
    (gestaPathFlowCov net p q Sigq).PosSemidef :=
  (condPathCov_posSemidef net hp hq).add (hSigq.mul_mul_conjTranspose_same (routeChoiceMat net p))

/-- **Proposition 1 (`SODE.tex:335-340`, exact hierarchical moment form)**:
For any joint probability space `(Ω, P)` carrying an $L^2$ O-D demand vector `Q` with mean `q` and
covariance `Sigq` and an $L^2$ path-flow vector `F` whose conditional expectation given a
sub-$\sigma$-algebra `m ≤ m₀` is $\tilde{p} Q$ and whose conditional covariance matrix given `m`
is `condPathCov net p (Q ω)` a.e., the marginal mean and covariance matrix of `F` are
`𝔼[F] = \tilde{p} q` and `\mathrm{Cov}(F) = \Sigma_{f|q} + \tilde{p} \Sigma_q \tilde{p}^T`. -/
theorem gesta_pathFlow_mean_and_cov [Fintype ODPair] [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path]
    {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (net : TransportNetwork Link ODPair Path) (p : Path → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {Q : Ω → EuclideanSpace ℝ ODPair} {F : Ω → EuclideanSpace ℝ Path}
    (hQ : MemLp Q 2 P) (hF : MemLp F 2 P)
    (hcondMean : P[F | m] =ᵐ[P] fun ω ↦ (routeChoiceMat net p).toEuclideanLin (Q ω))
    (hcondCov : ∀ j k : Path,
      (fun ω ↦ condCovMatrix P m F F ω j k) =ᵐ[P] fun ω ↦ condPathCov net p (Q ω) j k) :
    (∫ ω, F ω ∂P = (routeChoiceMat net p).toEuclideanLin (∫ ω, Q ω ∂P)) ∧
    TauCeti.covMatrix (P.map F) =
      gestaPathFlowCov net p (fun rs ↦ (∫ ω, Q ω ∂P) rs) (TauCeti.covMatrix (P.map Q)) := by
  set pMat := routeChoiceMat net p
  have hQ_int : Integrable Q P := hQ.integrable one_le_two
  have hmean : ∫ ω, F ω ∂P = pMat.toEuclideanLin (∫ ω, Q ω ∂P) := by
    calc ∫ ω, F ω ∂P = ∫ ω, P[F | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, pMat.toEuclideanLin (Q ω) ∂P := integral_congr_ae hcondMean
      _ = pMat.toEuclideanLin (∫ ω, Q ω ∂P) :=
          pMat.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hQ_int
  have hlaw := law_of_total_covariance hm hF
  have hterm1 : Matrix.of (fun j k ↦ ∫ ω, condCovMatrix P m F F ω j k ∂P) =
      condPathCov net p (fun rs ↦ (∫ ω, Q ω ∂P) rs) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [integral_congr_ae (hcondCov j k)]
    simp only [condPathCov_apply]
    have hint_j : Integrable (fun ω ↦ Q ω (net.pathOD j)) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) (net.pathOD j)).integrable_comp hQ_int
    have heval_j : ∫ ω, Q ω (net.pathOD j) ∂P = (∫ ω, Q ω ∂P) (net.pathOD j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (net.pathOD j)).integral_comp_comm hQ_int
    by_cases h : net.pathOD j = net.pathOD k
    · simp only [h, ↓reduceIte]
      have hint_k : Integrable (fun ω ↦ Q ω (net.pathOD k)) P := by
        simpa only [h] using hint_j
      have heval_k : ∫ ω, Q ω (net.pathOD k) ∂P = (∫ ω, Q ω ∂P) (net.pathOD k) := by
        simpa only [h] using heval_j
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, integral_mul_const, heval_k]
      · simp only [hjk, ↓reduceIte, zero_sub, mul_neg, integral_neg, integral_mul_const, heval_k]
    · simp [h]
  have hlin_cov : TauCeti.covMatrix (P.map (P[F | m])) =
      pMat * TauCeti.covMatrix (P.map Q) * pMatᵀ := by
    have hmap_eq : P.map (P[F | m]) = P.map (fun ω ↦ pMat.toEuclideanLin (Q ω)) :=
      Measure.map_congr hcondMean
    rw [hmap_eq]
    have hcont : Continuous
        (pMat.toEuclideanLin : EuclideanSpace ℝ ODPair → EuclideanSpace ℝ Path) :=
      pMat.toEuclideanLin.continuous_of_finiteDimensional
    have hme : P.map (fun ω ↦ pMat.toEuclideanLin (Q ω)) =
        (P.map Q).map pMat.toEuclideanLin := by
      have hmQ : AEMeasurable Q P := hQ.aestronglyMeasurable.aemeasurable
      exact (AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hmQ).symm
    rw [hme]
    ext j k
    rw [TauCeti.covMatrix_apply]
    have hm1 : MemLp id 2 (P.map Q) :=
      (memLp_map_measure_iff aestronglyMeasurable_id
        hQ.aestronglyMeasurable.aemeasurable).mpr hQ
    have hcov_map : cov[fun z : EuclideanSpace ℝ Path ↦ z j, fun z ↦ z k;
        (P.map Q).map pMat.toEuclideanLin] =
        cov[fun x : EuclideanSpace ℝ ODPair ↦ (pMat.toEuclideanLin x) j,
          fun x ↦ (pMat.toEuclideanLin x) k; P.map Q] :=
      covariance_map (by fun_prop) (by fun_prop) hcont.measurable.aemeasurable
    rw [hcov_map]
    have hrow_j : (fun x : EuclideanSpace ℝ ODPair ↦ (pMat.toEuclideanLin x) j) =
        ∑ rs : ODPair, fun x : EuclideanSpace ℝ ODPair ↦ pMat j rs * x rs := by
      ext x
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hrow_k : (fun x : EuclideanSpace ℝ ODPair ↦ (pMat.toEuclideanLin x) k) =
        ∑ rs : ODPair, fun x : EuclideanSpace ℝ ODPair ↦ pMat k rs * x rs := by
      ext x
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hcoord_mem : ∀ rs : ODPair, MemLp (fun x : EuclideanSpace ℝ ODPair ↦ x rs) 2 (P.map Q) :=
      fun rs ↦ hm1.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) rs)
    have hsum_mem : MemLp (∑ rs : ODPair, fun x : EuclideanSpace ℝ ODPair ↦ pMat k rs * x rs)
        2 (P.map Q) :=
      Finset.sum_induction _ (fun g ↦ MemLp g 2 (P.map Q)) (fun _ _ ha hb ↦ ha.add hb)
        MemLp.zero fun rs _ ↦ (hcoord_mem rs).const_mul (pMat k rs)
    rw [hrow_j, hrow_k, covariance_sum_left
      (fun rs ↦ (hcoord_mem rs).const_mul (pMat j rs)) hsum_mem]
    have hright : ∀ rs₁ : ODPair,
        cov[fun x : EuclideanSpace ℝ ODPair ↦ pMat j rs₁ * x rs₁,
          ∑ rs₂ : ODPair, fun x ↦ pMat k rs₂ * x rs₂; P.map Q] =
        ∑ rs₂ : ODPair, pMat j rs₁ * pMat k rs₂ * TauCeti.covMatrix (P.map Q) rs₁ rs₂ := by
      intro rs₁
      rw [covariance_sum_right (fun rs₂ ↦ (hcoord_mem rs₂).const_mul (pMat k rs₂))
        ((hcoord_mem rs₁).const_mul (pMat j rs₁))]
      refine Finset.sum_congr rfl fun rs₂ _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, TauCeti.covMatrix_apply]
      ring
    simp_rw [hright, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rs₂ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun rs₁ _ ↦ by ring
  rw [hlaw, hterm1, hlin_cov, ← gestaPathFlowCov_def]
  exact ⟨hmean, rfl⟩

/-- **Proposition 1 (`SODE.tex:335-340`, Gaussian approximation moments)**:
The approximating path-flow Gaussian `multivariateGaussian ((routeChoiceMat net p).toEuclideanLin q)
(gestaPathFlowCov net p (fun rs ↦ q rs) Sigq)` has exact mean `\tilde{p} q` and covariance
`\Sigma_{f|q} + \tilde{p} \Sigma_q \tilde{p}^T`. -/
theorem gesta_pathFlow_gaussian_moments [Fintype ODPair] [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path] (net : TransportNetwork Link ODPair Path)
    {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    (q : EuclideanSpace ℝ ODPair) (hq : ∀ rs, 0 ≤ q rs)
    {Sigq : Matrix ODPair ODPair ℝ} (hSigq : Sigq.PosSemidef) :
    let f := (routeChoiceMat net p).toEuclideanLin q
    let Sigf := gestaPathFlowCov net p (fun rs ↦ q rs) Sigq
    (∫ x, x ∂multivariateGaussian f Sigf = f) ∧
      TauCeti.covMatrix (multivariateGaussian f Sigf) = Sigf :=
  ⟨integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian _ (gestaPathFlowCov_posSemidef net hp hq hSigq)⟩

/-- **Proposition 2 (`SODE.tex:342-348`, Part 1 — link flow)**:
If `F` has law `multivariateGaussian f Sigf` (`Sigf.PosSemidef`), then `X = Δ F` has exact law
`multivariateGaussian (Δ f) (Δ * Sigf * Δᵀ)`. -/
theorem gesta_linkFlow_law [Fintype Link] [DecidableEq Link] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path)
    (f : EuclideanSpace ℝ Path) {Sigf : Matrix Path Path ℝ} (hSigf : Sigf.PosSemidef) :
    (multivariateGaussian f Sigf).map net.linkPathIncidence.toEuclideanLin =
      multivariateGaussian (net.linkPathIncidence.toEuclideanLin f)
        (net.linkPathIncidence * Sigf * net.linkPathIncidenceᵀ) := by
  simpa only [add_zero] using
    map_affine_multivariateGaussian f hSigf net.linkPathIncidence (0 : EuclideanSpace ℝ Link)

/-- **Proposition 2 (`SODE.tex:342-348`, Part 2 — measured link flow)**:
If link flow `X ~ N(x, Sigx)` and independent unknown error `ε ~ N(0, Sige)` (`Sigx, Sige` positive
semidefinite), then `X_m = X + ε` has exact law `N(x, Sigx + Sige)`. -/
theorem gesta_measuredLinkFlow_law [Fintype Link] [DecidableEq Link]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : Ω → EuclideanSpace ℝ Link}
    (x : EuclideanSpace ℝ Link) {Sigx Sige : Matrix Link Link ℝ}
    (hSigx : Sigx.PosSemidef) (hSige : Sige.PosSemidef)
    (hX : HasLaw X (multivariateGaussian x Sigx) P)
    (hε : HasLaw ε (multivariateGaussian 0 Sige) P)
    (hind : IndepFun X ε P) :
    HasLaw (fun ω ↦ X ω + ε ω) (multivariateGaussian x (Sigx + Sige)) P := by
  have hsum := hind.hasLaw_add hX hε
  rwa [multivariateGaussian_conv_multivariateGaussian x 0 hSigx hSige, add_zero] at hsum

/-- **Proposition 2 (`SODE.tex:342-348`, observed link projection)**:
Projecting `F ~ N(f, Sigf)` onto observed links via $\Delta^o$ yields
`N(Δᵒ f, Δᵒ Sigf (Δᵒ)ᵀ)`. -/
theorem gesta_observedLinkFlow_law {ObsLink : Type*}
    [Fintype ObsLink] [DecidableEq ObsLink] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path)
    (obs : ObsLink → Link) (f : EuclideanSpace ℝ Path)
    {Sigf : Matrix Path Path ℝ} (hSigf : Sigf.PosSemidef) :
    (multivariateGaussian f Sigf).map (obsLinkPathIncidence net obs).toEuclideanLin =
      multivariateGaussian ((obsLinkPathIncidence net obs).toEuclideanLin f)
        (obsLinkPathIncidence net obs * Sigf * (obsLinkPathIncidence net obs)ᵀ) := by
  simpa only [add_zero] using
    map_affine_multivariateGaussian f hSigf (obsLinkPathIncidence net obs)
      (0 : EuclideanSpace ℝ ObsLink)

end GestaPropositions

/-! ### 4. Link flow variance decomposition (`SODE.tex:689-697`) -/

section VarianceDecomposition

variable {Link ODPair Path : Type*}

/-- **Proposition 7 (`SODE.tex:689-697`, distributional decomposition)**:
If O-D demand variation `η ~ N(0, Δ p̃ Sigq p̃ᵀ Δᵀ)`, route-choice variation
`τ ~ N(0, Δ Σ_{f|q} Δᵀ)`, and unknown error `ε ~ N(0, Sige)` are independent (first `η` and `τ`,
then `η + τ` and `ε`), then `X_m = x + η + τ + ε` has exact law `N(x, Σx + Sige)` where
`Σx = Δ * gestaPathFlowCov net p q Sigq * Δᵀ`. -/
theorem linkFlow_variance_decomposition_law
    [Fintype Link] [DecidableEq Link]
    [Fintype ODPair] [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (net : TransportNetwork Link ODPair Path)
    {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    {q : ODPair → ℝ} (hq : ∀ rs, 0 ≤ q rs)
    {Sigq : Matrix ODPair ODPair ℝ} (hSigq : Sigq.PosSemidef)
    {Sige : Matrix Link Link ℝ} (hSige : Sige.PosSemidef)
    (x : EuclideanSpace ℝ Link)
    {η τ ε : Ω → EuclideanSpace ℝ Link}
    (hη : HasLaw η (multivariateGaussian 0
      (net.linkPathIncidence * (routeChoiceMat net p * Sigq * (routeChoiceMat net p)ᵀ) *
        net.linkPathIncidenceᵀ)) P)
    (hτ : HasLaw τ (multivariateGaussian 0
      (net.linkPathIncidence * condPathCov net p q * net.linkPathIncidenceᵀ)) P)
    (hε : HasLaw ε (multivariateGaussian 0 Sige) P)
    (hητ : IndepFun η τ P) (hητε : IndepFun (fun ω ↦ η ω + τ ω) ε P) :
    HasLaw (fun ω ↦ x + η ω + τ ω + ε ω)
      (multivariateGaussian x
        (net.linkPathIncidence * gestaPathFlowCov net p q Sigq *
          net.linkPathIncidenceᵀ + Sige)) P := by
  have hSigod : (net.linkPathIncidence * (routeChoiceMat net p * Sigq * (routeChoiceMat net p)ᵀ) *
      net.linkPathIncidenceᵀ).PosSemidef :=
    (hSigq.mul_mul_conjTranspose_same (routeChoiceMat net p)).mul_mul_conjTranspose_same
      net.linkPathIncidence
  have hSigrc : (net.linkPathIncidence * condPathCov net p q * net.linkPathIncidenceᵀ).PosSemidef :=
    (condPathCov_posSemidef net hp hq).mul_mul_conjTranspose_same net.linkPathIncidence
  have h12 : HasLaw (fun ω ↦ η ω + τ ω)
      (multivariateGaussian 0
        (net.linkPathIncidence * gestaPathFlowCov net p q Sigq * net.linkPathIncidenceᵀ)) P := by
    have hadd := hητ.hasLaw_add hη hτ
    rw [multivariateGaussian_conv_multivariateGaussian 0 0 hSigod hSigrc, add_zero] at hadd
    have hcov_eq :
        net.linkPathIncidence * (routeChoiceMat net p * Sigq * (routeChoiceMat net p)ᵀ) *
            net.linkPathIncidenceᵀ +
          net.linkPathIncidence * condPathCov net p q * net.linkPathIncidenceᵀ =
          net.linkPathIncidence * gestaPathFlowCov net p q Sigq * net.linkPathIncidenceᵀ := by
      simp only [gestaPathFlowCov_def, Matrix.mul_add, Matrix.add_mul, add_comm]
    rwa [hcov_eq] at hadd
  have h123 := hητε.hasLaw_add h12 hε
  have hSigx_ps : (net.linkPathIncidence * gestaPathFlowCov net p q Sigq *
      net.linkPathIncidenceᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (gestaPathFlowCov_posSemidef net hp hq hSigq).mul_mul_conjTranspose_same
        net.linkPathIncidence
  rw [multivariateGaussian_conv_multivariateGaussian 0 0 hSigx_ps hSige, add_zero] at h123
  have hf_meas : AEMeasurable (fun z : EuclideanSpace ℝ Link ↦ x + (1 : ℝ) • z)
      (multivariateGaussian 0 (net.linkPathIncidence * gestaPathFlowCov net p q Sigq *
        net.linkPathIncidenceᵀ + Sige)) :=
    (continuous_const.add (continuous_id.const_smul (1 : ℝ))).aemeasurable
  have hmap : HasLaw (fun z : EuclideanSpace ℝ Link ↦ x + (1 : ℝ) • z)
      (multivariateGaussian (x + (1 : ℝ) • 0)
        ((1 : ℝ) ^ 2 • (net.linkPathIncidence * gestaPathFlowCov net p q Sigq *
          net.linkPathIncidenceᵀ + Sige)))
      (multivariateGaussian 0 (net.linkPathIncidence * gestaPathFlowCov net p q Sigq *
        net.linkPathIncidenceᵀ + Sige)) :=
    ⟨hf_meas, map_add_smul_multivariateGaussian 0 (hSigx_ps.add hSige) x 1⟩
  have hshift := hmap.comp h123
  have hfn : (fun z : EuclideanSpace ℝ Link ↦ x + (1 : ℝ) • z) ∘ ((fun ω ↦ η ω + τ ω) + ε) =
      fun ω ↦ x + η ω + τ ω + ε ω := by
    ext ω; simp [add_assoc]
  have hm0 : x + (1 : ℝ) • (0 : EuclideanSpace ℝ Link) = x := by simp
  have hc1 : (1 : ℝ) ^ 2 • (net.linkPathIncidence * gestaPathFlowCov net p q Sigq *
      net.linkPathIncidenceᵀ + Sige) =
      net.linkPathIncidence * gestaPathFlowCov net p q Sigq * net.linkPathIncidenceᵀ + Sige := by
    simp
  rwa [hfn, hm0, hc1] at hshift

/-- **Proposition 7 (`SODE.tex:689-697`, trace variance decomposition)**:
The total link-flow variance decomposes additively into nonnegative O-D demand variance,
route-choice variance, and unknown-error variance traces. -/
theorem linkFlow_trace_variance_decomposition
    [Fintype Link] [Fintype ODPair] [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path)
    {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    {q : ODPair → ℝ} (hq : ∀ rs, 0 ≤ q rs)
    {Sigq : Matrix ODPair ODPair ℝ} (hSigq : Sigq.PosSemidef)
    {Sige : Matrix Link Link ℝ} (hSige : Sige.PosSemidef) :
    let Δ := net.linkPathIncidence
    let Vod := (Δ * (routeChoiceMat net p * Sigq * (routeChoiceMat net p)ᵀ) * Δᵀ).trace
    let Vrc := (Δ * condPathCov net p q * Δᵀ).trace
    let Verr := Sige.trace
    (Δ * gestaPathFlowCov net p q Sigq * Δᵀ + Sige).trace = Vod + Vrc + Verr ∧
      0 ≤ Vod ∧ 0 ≤ Vrc ∧ 0 ≤ Verr := by
  dsimp only
  have hSigod : (net.linkPathIncidence * (routeChoiceMat net p * Sigq * (routeChoiceMat net p)ᵀ) *
      net.linkPathIncidenceᵀ).PosSemidef :=
    (hSigq.mul_mul_conjTranspose_same (routeChoiceMat net p)).mul_mul_conjTranspose_same
      net.linkPathIncidence
  have hSigrc : (net.linkPathIncidence * condPathCov net p q * net.linkPathIncidenceᵀ).PosSemidef :=
    (condPathCov_posSemidef net hp hq).mul_mul_conjTranspose_same net.linkPathIncidence
  have htr : (net.linkPathIncidence * gestaPathFlowCov net p q Sigq *
      net.linkPathIncidenceᵀ + Sige).trace =
      (net.linkPathIncidence * (routeChoiceMat net p * Sigq * (routeChoiceMat net p)ᵀ) *
        net.linkPathIncidenceᵀ).trace +
      (net.linkPathIncidence * condPathCov net p q * net.linkPathIncidenceᵀ).trace +
      Sige.trace := by
    simp only [gestaPathFlowCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    ring
  refine ⟨htr, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun a _ ↦ hSigod.diag_nonneg
  · exact Finset.sum_nonneg fun a _ ↦ hSigrc.diag_nonneg
  · exact Finset.sum_nonneg fun a _ ↦ hSige.diag_nonneg

/-- Exact $L^2$ hierarchical variance decomposition (`SODE.tex:689-697`) via `condExp` and
`law_of_total_covariance`: for independent `X` and zero-mean error `ε`, the covariance matrix
of `X + ε` equals the sum of conditional expectation covariance, expected conditional
covariance, and `Cov(ε)`. -/
theorem linkFlow_variance_decomposition_cov [Fintype Link]
    {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {X ε : Ω → EuclideanSpace ℝ Link} (hX : MemLp X 2 P) (hε : MemLp ε 2 P)
    (hind : IndepFun X ε P) :
    TauCeti.covMatrix (P.map (fun ω ↦ X ω + ε ω)) =
      TauCeti.covMatrix (P.map (P[X | m])) +
        Matrix.of (fun i j ↦ ∫ ω, condCovMatrix P m X X ω i j ∂P) +
        TauCeti.covMatrix (P.map ε) := by
  have hcov_add : TauCeti.covMatrix (P.map (fun ω ↦ X ω + ε ω)) =
      TauCeti.covMatrix (P.map X) + TauCeti.covMatrix (P.map ε) := by
    ext i j
    rw [TauCeti.covMatrix_apply, Matrix.add_apply, TauCeti.covMatrix_apply,
      TauCeti.covMatrix_apply]
    have hXi : MemLp (fun ω ↦ X ω i) 2 P :=
      hX.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hXj : MemLp (fun ω ↦ X ω j) 2 P :=
      hX.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    have hεi : MemLp (fun ω ↦ ε ω i) 2 P :=
      hε.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hεj : MemLp (fun ω ↦ ε ω j) 2 P :=
      hε.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    have h1 : cov[fun z : EuclideanSpace ℝ Link ↦ z i, fun z ↦ z j; P.map (fun ω ↦ X ω + ε ω)] =
        cov[fun ω ↦ X ω i + ε ω i, fun ω ↦ X ω j + ε ω j; P] :=
      covariance_map (by fun_prop) (by fun_prop) (hX.add hε).aestronglyMeasurable.aemeasurable
    have h2 : cov[fun z : EuclideanSpace ℝ Link ↦ z i, fun z ↦ z j; P.map X] =
        cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] :=
      covariance_map (by fun_prop) (by fun_prop) hX.aestronglyMeasurable.aemeasurable
    have h3 : cov[fun z : EuclideanSpace ℝ Link ↦ z i, fun z ↦ z j; P.map ε] =
        cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; P] :=
      covariance_map (by fun_prop) (by fun_prop) hε.aestronglyMeasurable.aemeasurable
    rw [h1, h2, h3]
    have hind_ij : IndepFun (fun ω ↦ X ω i) (fun ω ↦ ε ω j) P :=
      hind.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    have hind_ji : IndepFun (fun ω ↦ X ω j) (fun ω ↦ ε ω i) P :=
      hind.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    have hc1 : cov[fun ω ↦ X ω i, fun ω ↦ ε ω j; P] = 0 :=
      hind_ij.covariance_eq_zero hXi hεj
    have hc2 : cov[fun ω ↦ ε ω i, fun ω ↦ X ω j; P] = 0 := by
      rw [covariance_comm]
      exact hind_ji.covariance_eq_zero hXj hεi
    change cov[(fun ω ↦ X ω i) + (fun ω ↦ ε ω i), (fun ω ↦ X ω j) + (fun ω ↦ ε ω j); P] = _
    rw [covariance_add_left hXi hεi (hXj.add hεj),
      covariance_add_right hXi hXj hεj,
      covariance_add_right hεi hXj hεj, hc1, hc2]
    ring
  rw [hcov_add, law_of_total_covariance hm hX]
  abel

end VarianceDecomposition

/-! ### 5. Illustrative two-link toy network (`SODE.tex:172-198`, Figure 1) -/

section IllustrativeExample

/-- The two-link parallel network (Figure 1, `SODE.tex:176-182`): one O-D pair `r → s`,
two parallel links (each link is a single path), with $\Delta = I_2$. -/
def twoLinkToyNet : TransportNetwork (Fin 2) Unit (Fin 2) where
  linkPathIncidence := 1
  pathOD := fun _ ↦ ()

@[simp]
lemma twoLinkToyNet_linkPathIncidence : twoLinkToyNet.linkPathIncidence = 1 := by
  unfold twoLinkToyNet; rfl

@[simp]
lemma twoLinkToyNet_pathOD (k : Fin 2) : twoLinkToyNet.pathOD k = () := by
  unfold twoLinkToyNet; rfl

lemma twoLinkToyNet_isRouteChoiceProb_half :
    IsRouteChoiceProb twoLinkToyNet (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) := by
  refine ⟨fun _ ↦ by norm_num, fun () ↦ ?_⟩
  simp

/-- **Law of total variance on the two-link network** (`SODE.tex:193`):
For any random demand `Q : Ω → ℝ` and square-integrable link-1 flow `X₁ : Ω → ℝ` satisfying
`𝔼[X₁ | m] = p₁ * Q` and `Var[X₁ | m] = p₁ * (1 - p₁) * Q` a.e.,
`Var[X₁] = p₁^2 * Var[Q] + p₁ * (1 - p₁) * 𝔼[Q]`. -/
theorem twoLinkToy_variance_identity {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {Q X₁ : Ω → ℝ} (hX₁ : MemLp X₁ 2 P) (p₁ : ℝ)
    (hmean : P[X₁ | m] =ᵐ[P] fun ω ↦ p₁ * Q ω)
    (hvar : Var[X₁; P | m] =ᵐ[P] fun ω ↦ p₁ * (1 - p₁) * Q ω) :
    Var[X₁; P] = p₁ ^ 2 * Var[Q; P] + p₁ * (1 - p₁) * (∫ ω, Q ω ∂P) := by
  have hlaw := integral_condVar_add_variance_condExp hm hX₁
  have hEvar : P[Var[X₁; P | m]] = p₁ * (1 - p₁) * (∫ ω, Q ω ∂P) := by
    rw [integral_congr_ae hvar, integral_const_mul]
  have hVexp : Var[P[X₁ | m]; P] = p₁ ^ 2 * Var[Q; P] := by
    rw [variance_congr hmean]
    simpa [Pi.smul_def, smul_eq_mul] using variance_const_mul p₁ Q P
  linarith

/-- **Numerical comparison on the two-link toy network** (`SODE.tex:193-197`):
When `p₁ = 1/2`, `𝔼[X₁] = 50`, and `Var[X₁] = 100`, we obtain `𝔼[Q] = 100` and `Var[Q] = 300`,
whereas ignoring route-choice variation yields `4 * Var[X₁] = 400`, an overestimate of `100`
(`1/3` = `33.3%` relative error). -/
theorem twoLinkToy_numerical_example {q vQ eX vX : ℝ}
    (heX : eX = 50) (hvX : vX = 100)
    (hmean : eX = (2⁻¹ : ℝ) * q)
    (hvar : vX = (2⁻¹ : ℝ) ^ 2 * vQ + (2⁻¹ : ℝ) * (1 - (2⁻¹ : ℝ)) * q) :
    q = 100 ∧ vQ = 300 ∧ (4 * vX - vQ) = 100 ∧ (4 * vX - vQ) / vQ = 1 / 3 := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hq : q = 100 := by linarith
  have hv : vQ = 300 := by linarith
  rw [hv, hvX]
  norm_num

/-- Concrete probability space realizing `twoLinkToy_numerical_example`: `Q ∈ {90, 130}` with
weights `(3/4, 1/4)` (so `𝔼[Q] = 100`, `Var[Q] = 300`), and `X₁ | Q ~ Binomial(Q, 1/2)`
(so `𝔼[X₁] = 50`, `Var[X₁] = 100`), verifying joint satisfiability on a discrete space. -/
theorem twoLinkToy_realizable_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Q X₁ : Ω → ℝ),
      MemLp Q 2 P ∧ MemLp X₁ 2 P ∧
      (∫ ω, Q ω ∂P = 100) ∧ Var[Q; P] = 300 ∧
      (∫ ω, X₁ ω ∂P = 50) ∧ Var[X₁; P] = 100 := by
  let qVal : Bool → ℕ := fun b ↦ if b then 130 else 90
  let pHalf : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let κ : Bool → Measure ℕ := fun b ↦ Bin(qVal b, pHalf)
  let μb : Bool → Measure (Bool × ℕ) := fun b ↦ (Measure.dirac b).prod (κ b)
  let w : Bool → ℝ≥0∞ := fun b ↦ if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (3 / 4)
  have hw_top : ∀ b, w b ≠ ∞ := fun b ↦ by cases b <;> exact ENNReal.ofReal_ne_top
  have hw_false : (w false).toReal = 3 / 4 := by
    simp only [w, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hw_true : (w true).toReal = 1 / 4 := by
    simp only [w, ↓reduceIte, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hμb_eq : ∀ b : Bool, μb b = (κ b).map (Prod.mk b) := fun b ↦ Measure.dirac_prod b
  let P : Measure (Bool × ℕ) := w false • μb false + w true • μb true
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, w,
      Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let Q : Bool × ℕ → ℝ := fun ω ↦ (qVal ω.1 : ℝ)
  let X₁ : Bool × ℕ → ℝ := fun ω ↦ (ω.2 : ℝ)
  have hQ_mem : MemLp Q 2 P := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 130
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    cases ω.1 <;> simp [qVal]; norm_num
  have hX₁_ae_b : ∀ b : Bool, ∀ᵐ ω ∂μb b, ‖X₁ ω‖ ≤ 130 := fun b ↦ by
    rw [hμb_eq b, ae_map_iff (by fun_prop) (MeasurableSet.of_discrete)]
    have hle : ∀ᵐ k ∂κ b, k ≤ qVal b :=
      ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(qVal b, pHalf)))
    filter_upwards [hle] with k hk
    have hqb : qVal b ≤ 130 := by cases b <;> simp [qVal]
    have hk' : (k : ℝ) ≤ 130 := Nat.cast_le.mpr (hk.trans hqb)
    simpa [X₁, Real.norm_of_nonneg (Nat.cast_nonneg k)] using hk'
  have hae_smul : ∀ (b : Bool) (pred : Bool × ℕ → Prop),
      (∀ᵐ ω ∂μb b, pred ω) → ∀ᵐ ω ∂(w b • μb b), pred ω := fun b pred h ↦ by
    rw [ae_iff] at h ⊢
    simp [smul_apply, smul_eq_mul, h]
  have hX₁_mem : MemLp X₁ 2 P := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 130 ?_
    simp only [P, ae_add_measure_iff]
    exact ⟨hae_smul false _ (hX₁_ae_b false), hae_smul true _ (hX₁_ae_b true)⟩
  have hint_Q_b : ∀ b : Bool, Integrable Q (μb b) := fun b ↦ by
    rw [hμb_eq b]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      (integrable_const (qVal b : ℝ))
  have hint_Q2_b : ∀ b : Bool, Integrable (fun ω : Bool × ℕ ↦ Q ω ^ 2) (μb b) := fun b ↦ by
    rw [hμb_eq b]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      (integrable_const ((qVal b : ℝ) ^ 2))
  have hEQ : ∫ ω, Q ω ∂P = 100 := by
    rw [integral_add_measure ((hint_Q_b false).smul_measure (hw_top false))
      ((hint_Q_b true).smul_measure (hw_top true)),
      integral_smul_measure, integral_smul_measure]
    have hQb : ∀ b : Bool, ∫ ω, Q ω ∂μb b = (qVal b : ℝ) := fun b ↦ by
      rw [hμb_eq b, integral_map (by fun_prop) (by fun_prop)]
      simp [Q]
    rw [hQb false, hQb true, hw_false, hw_true]
    simp [qVal]
    norm_num
  have hVQ : Var[Q; P] = 300 := by
    have hQ2b : ∀ b : Bool, ∫ ω, Q ω ^ 2 ∂μb b = (qVal b : ℝ) ^ 2 := fun b ↦ by
      rw [hμb_eq b, integral_map (by fun_prop) (by fun_prop)]
      simp [Q]
    have hsqP : ∫ ω, (Q ^ 2) ω ∂P = ∫ ω, Q ω ^ 2 ∂P := rfl
    rw [variance_eq_sub hQ_mem, hEQ, hsqP,
      integral_add_measure ((hint_Q2_b false).smul_measure (hw_top false))
        ((hint_Q2_b true).smul_measure (hw_top true)),
      integral_smul_measure, integral_smul_measure, hQ2b false, hQ2b true, hw_false, hw_true]
    simp [qVal]
    norm_num
  have hX₁_mem_b : ∀ b : Bool, MemLp X₁ 2 (μb b) := fun b ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 130 (hX₁_ae_b b)
  have hpHalf_val : (pHalf : ℝ) = 2⁻¹ := rfl
  have hbin_mean : ∀ b : Bool, ∫ ω, X₁ ω ∂μb b = (qVal b : ℝ) * (pHalf : ℝ) := fun b ↦ by
    rw [hμb_eq b, integral_map (by fun_prop) (by fun_prop)]
    have hhas : HasLaw (fun k : ℕ ↦ (k : ℝ)) Bin(ℝ, qVal b, pHalf) (κ b) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    simpa [X₁, mul_comm] using integral_of_hasLaw_binomial hhas
  have hbin_sq : ∀ b : Bool, ∫ ω, X₁ ω ^ 2 ∂μb b =
      (pHalf : ℝ) * (1 - (pHalf : ℝ)) * (qVal b : ℝ) +
        ((pHalf : ℝ) * (qVal b : ℝ)) ^ 2 := fun b ↦ by
    rw [hμb_eq b, integral_map (by fun_prop) (by fun_prop)]
    have hsq := integral_sq_id_map_cast_binomial (qVal b) pHalf
    rw [← hsq, integral_map (by fun_prop) (by fun_prop)]
  have hEX₁ : ∫ ω, X₁ ω ∂P = 50 := by
    rw [integral_add_measure (((hX₁_mem_b false).integrable one_le_two).smul_measure (hw_top false))
      (((hX₁_mem_b true).integrable one_le_two).smul_measure (hw_top true)),
      integral_smul_measure, integral_smul_measure,
      hbin_mean false, hbin_mean true, hw_false, hw_true, hpHalf_val]
    simp [qVal]
    norm_num
  have hVX₁ : Var[X₁; P] = 100 := by
    have hint_X2_b : ∀ b : Bool, Integrable (fun ω : Bool × ℕ ↦ X₁ ω ^ 2) (μb b) := fun b ↦
      (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mp (hX₁_mem_b b)
    have hsqP : ∫ ω, (X₁ ^ 2) ω ∂P = ∫ ω, X₁ ω ^ 2 ∂P := rfl
    rw [variance_eq_sub hX₁_mem, hEX₁, hsqP,
      integral_add_measure ((hint_X2_b false).smul_measure (hw_top false))
        ((hint_X2_b true).smul_measure (hw_top true)),
      integral_smul_measure, integral_smul_measure,
      hbin_sq false, hbin_sq true, hw_false, hw_true, hpHalf_val]
    simp [qVal]
    norm_num
  exact ⟨Bool × ℕ, inferInstance, P, hP, Q, X₁, hQ_mem, hX₁_mem, hEQ, hVQ, hEX₁, hVX₁⟩

end IllustrativeExample

end Papers.arxiv_1901_10068
