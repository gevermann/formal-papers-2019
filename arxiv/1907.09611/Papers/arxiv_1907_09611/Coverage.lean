module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Frequentist coverage of generalized posteriors

This module formalizes the asymptotic frequentist coverage results for generalized posteriors and
credible sets on `EuclideanSpace ℝ (Fin D)` from Jeffrey W. Miller, *Asymptotic normality,
concentration, and coverage of generalized posteriors* (`arXiv:1907.09611`, v2). When
`-√n • (θ_n - θ₀)` converges in distribution to `Q`, the `√n`-rescaled posteriors `Q_n` converge
almost surely in total variation to `Q`, and the rescaled convex sets `R_n` converge
indicator-pointwise almost surely to `R` with `0 < volume R < ∞` and `Q (frontier R) = 0`, credible
sets `S_n` of asymptotic posterior mass `ρ ∈ (0, 1)` satisfy `P.real {ω | θ₀ ∈ S_n n ω} → ρ`.

## Main declarations
* `TendstoIndicator`, `squeezeInnerSet`, `squeezeOuterSet`: indicator convergence and inner/outer
  metric squeeze sets.
* `convex_squeeze_of_tendstoIndicator`: uniform metric squeeze for convex sets.
* `tendsto_measureReal_mem_of_tendstoInDistribution_of_tendstoIndicator`: convergence of
  `P.real {ω | X n ω ∈ R_seq n ω}` along convergent random convex sets.
* `tvDist_eq_two_mul_sSup_abs_measureReal_sub` and `tendsto_tvDist_nhds_zero_iff_sSup`:
  event-supremum formula for `tvDist`.
* `tendsto_coverage_generalizedPosterior` (together with `_of_hasLaw`, `_of_squeeze`, and
  `_of_absolutelyContinuous`): asymptotic frequentist coverage theorem.
* `tendsto_coverage_gaussianBallWitness`: two-dimensional Gaussian credible-ball witness inhabiting
  all hypotheses of `tendsto_coverage_generalizedPosterior`.

## Source correspondence
* `section:coverage`, `section:coverage-proof` (`arXiv:1907.09611v2`) — coverage framework and
  proofs.
* `lemma:squeeze` — `convex_squeeze_of_tendstoIndicator`.
* `lemma:convergent-set` —
  `tendsto_measureReal_mem_of_tendstoInDistribution_of_tendstoIndicator`.
* `theorem:coverage` — `tendsto_coverage_generalizedPosterior`,
  `tendsto_coverage_generalizedPosterior_of_hasLaw`,
  `tendsto_coverage_generalizedPosterior_of_squeeze`,
  `measure_frontier_eq_zero_of_absolutelyContinuous_of_tendstoIndicator`, and
  `tendsto_coverage_generalizedPosterior_of_absolutelyContinuous`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric ProbabilityTheory Set Bornology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1907_09611

section IndicatorAndSqueeze
variable {α : Type*}

/-- Pointwise convergence of the real-valued indicator functions of `R_seq n` to that of `R`. -/
def TendstoIndicator (R_seq : ℕ → Set α) (R : Set α) : Prop :=
  ∀ x : α, Tendsto (fun n ↦ (R_seq n).indicator (fun _ ↦ (1 : ℝ)) x) atTop
    (𝓝 (R.indicator (fun _ ↦ (1 : ℝ)) x))

theorem tendstoIndicator_def (R_seq : ℕ → Set α) (R : Set α) :
    TendstoIndicator R_seq R = ∀ x : α, Tendsto (fun n ↦ (R_seq n).indicator (fun _ ↦ (1 : ℝ)) x)
      atTop (𝓝 (R.indicator (fun _ ↦ (1 : ℝ)) x)) := rfl

@[simp, grind =] theorem tendstoIndicator_iff {R_seq : ℕ → Set α} {R : Set α} :
    TendstoIndicator R_seq R ↔ ∀ x : α, Tendsto (fun n ↦ (R_seq n).indicator (fun _ ↦ (1 : ℝ)) x)
      atTop (𝓝 (R.indicator (fun _ ↦ (1 : ℝ)) x)) := Iff.rfl

/-- Pointwise indicator convergence is equivalent to eventual membership agreement at each point. -/
theorem tendstoIndicator_iff_eventually_iff {R_seq : ℕ → Set α} {R : Set α} :
    TendstoIndicator R_seq R ↔ ∀ x : α, ∀ᶠ n in atTop, x ∈ R_seq n ↔ x ∈ R := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ tendsto_const_nhds.congr' ?_⟩
  · have hx := (Metric.tendsto_nhds.mp (h x)) 1 zero_lt_one
    by_cases hmem : x ∈ R
    · filter_upwards [hx] with n hn
      exact iff_of_true (by by_contra hnmem; simp [hmem, hnmem] at hn) hmem
    · filter_upwards [hx] with n hn
      exact iff_of_false (fun hnmem ↦ by simp [hmem, hnmem] at hn) hmem
  · filter_upwards [h x] with n hn
    by_cases hmem : x ∈ R
    · simp [hmem, hn.mpr hmem]
    · have hn' : x ∉ R_seq n := fun hm ↦ hmem (hn.mp hm); simp [hmem, hn']

/-- Under `TendstoIndicator R_seq R`, every element of `R` eventually belongs to `R_seq n`. -/
theorem TendstoIndicator.eventually_mem {R_seq : ℕ → Set α} {R : Set α}
    (h : TendstoIndicator R_seq R) {x : α} (hx : x ∈ R) : ∀ᶠ n in atTop, x ∈ R_seq n :=
  ((tendstoIndicator_iff_eventually_iff.mp h) x).mono fun _ hn ↦ hn.mpr hx

/-- Under `TendstoIndicator R_seq R`, every point outside `R` eventually lies outside `R_seq n`. -/
theorem TendstoIndicator.eventually_notMem {R_seq : ℕ → Set α} {R : Set α}
    (h : TendstoIndicator R_seq R) {x : α} (hx : x ∉ R) : ∀ᶠ n in atTop, x ∉ R_seq n :=
  ((tendstoIndicator_iff_eventually_iff.mp h) x).mono fun _ hn hm ↦ hx (hn.mp hm)

/-- Pointwise indicator limits of convex sets in a real module are convex. -/
theorem TendstoIndicator.convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {R_seq : ℕ → Set E} {R : Set E} (h : TendstoIndicator R_seq R)
    (hconv : ∀ n, Convex ℝ (R_seq n)) : Convex ℝ R := fun x hx y hy a b ha hb hab ↦
  let ⟨n, ⟨⟨hxn, hyn⟩, hzn⟩⟩ := (((h.eventually_mem hx).and (h.eventually_mem hy)).and
    ((tendstoIndicator_iff_eventually_iff.mp h) (a • x + b • y))).exists
  hzn.mp ((hconv n) hxn hyn ha hb hab)

/-- Inner `ε`-erosion `{x | ε < Metric.infDist x Rᶜ}` of a subset `R` of `ℝ^D`. -/
def squeezeInnerSet {D : ℕ} (R : Set (EuclideanSpace ℝ (Fin D))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) := {x | ε < Metric.infDist x Rᶜ}

theorem squeezeInnerSet_def {D : ℕ} (R : Set (EuclideanSpace ℝ (Fin D))) (ε : ℝ) :
    squeezeInnerSet R ε = {x | ε < Metric.infDist x Rᶜ} := rfl

@[simp, grind =] theorem mem_squeezeInnerSet_iff {D : ℕ} {R : Set (EuclideanSpace ℝ (Fin D))}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ squeezeInnerSet R ε ↔ ε < Metric.infDist x Rᶜ := Iff.rfl

/-- Outer `ε`-thickening `{x | Metric.infDist x R ≤ ε}` of a subset `R` of `ℝ^D`. -/
def squeezeOuterSet {D : ℕ} (R : Set (EuclideanSpace ℝ (Fin D))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) := {x | Metric.infDist x R ≤ ε}

theorem squeezeOuterSet_def {D : ℕ} (R : Set (EuclideanSpace ℝ (Fin D))) (ε : ℝ) :
    squeezeOuterSet R ε = {x | Metric.infDist x R ≤ ε} := rfl

@[simp, grind =] theorem mem_squeezeOuterSet_iff {D : ℕ} {R : Set (EuclideanSpace ℝ (Fin D))}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ squeezeOuterSet R ε ↔ Metric.infDist x R ≤ ε := Iff.rfl

/-- The inner `ε`-erosion `squeezeInnerSet R ε` is open. -/
theorem isOpen_squeezeInnerSet {D : ℕ} (R : Set (EuclideanSpace ℝ (Fin D))) (ε : ℝ) :
    IsOpen (squeezeInnerSet R ε) := isOpen_lt continuous_const (Metric.continuous_infDist_pt Rᶜ)

/-- The outer `ε`-thickening `squeezeOuterSet R ε` is closed. -/
theorem isClosed_squeezeOuterSet {D : ℕ} (R : Set (EuclideanSpace ℝ (Fin D))) (ε : ℝ) :
    IsClosed (squeezeOuterSet R ε) := isClosed_le (Metric.continuous_infDist_pt R) continuous_const

theorem squeezeInnerSet_anti {D : ℕ} (R : Set (EuclideanSpace ℝ (Fin D))) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : squeezeInnerSet R ε₂ ⊆ squeezeInnerSet R ε₁ := fun _ hx ↦ lt_of_le_of_lt hε hx

theorem squeezeOuterSet_mono {D : ℕ} (R : Set (EuclideanSpace ℝ (Fin D))) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : squeezeOuterSet R ε₁ ⊆ squeezeOuterSet R ε₂ := fun _ hx ↦ le_trans hx hε

end IndicatorAndSqueeze

section SqueezeLemma

private def openDiamond {D : ℕ} (c : EuclideanSpace ℝ (Fin D)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) := {x | ∑ i : Fin D, |x i - c i| < δ}
private def diamondVertex {D : ℕ} (c : EuclideanSpace ℝ (Fin D)) (δ : ℝ) (p : Fin D × Bool) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j ↦ c j + if j = p.1 then (if p.2 then δ else -δ) else 0
private lemma isOpen_openDiamond {D : ℕ} (c : EuclideanSpace ℝ (Fin D)) (δ : ℝ) :
    IsOpen (openDiamond c δ) := isOpen_lt (by fun_prop) continuous_const
private lemma self_mem_openDiamond {D : ℕ} (c : EuclideanSpace ℝ (Fin D)) {δ : ℝ} (hδ : 0 < δ) :
    c ∈ openDiamond c δ := by simp [openDiamond, hδ]

private lemma diamondVertex_mem_ball {D : ℕ} (c : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r)
    (p : Fin D × Bool) : diamondVertex c (r / 2) p ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖diamondVertex c (r / 2) p - c‖ ^ 2 = (r / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ j : Fin D, ((diamondVertex c (r / 2) p - c).ofLp j) ^ 2 =
        if j = p.1 then (r / 2) ^ 2 else 0 := fun j ↦ by
      simp only [diamondVertex, PiLp.sub_apply, add_sub_cancel_left]
      by_cases hj : j = p.1
      · subst hj; simp only [↓reduceIte]; split_ifs <;> ring
      · simp [hj]
    simp_rw [PiLp.sub_apply] at hterm; simp [hterm]
  nlinarith [norm_nonneg (diamondVertex c (r / 2) p - c)]

private lemma openDiamond_subset_of_vertices_mem {D : ℕ} (hD : 0 < D)
    {c : EuclideanSpace ℝ (Fin D)} {δ : ℝ} (hδ : 0 < δ)
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : Convex ℝ S)
    (hverts : ∀ p : Fin D × Bool, diamondVertex c δ p ∈ S) : openDiamond c δ ⊆ S := by
  intro x hx; set s := ∑ i : Fin D, |x i - c i|; have hs_lt : s < δ := hx
  let w : Fin D × Bool → ℝ := fun p ↦
    (if p.2 then max (x p.1 - c p.1) 0 else max (c p.1 - x p.1) 0) / δ + (δ - s) / (2 * (D : ℝ) * δ)
  have hw_nonneg : ∀ p ∈ (Finset.univ : Finset (Fin D × Bool)), 0 ≤ w p := fun p _ ↦ by
    have hsub : 0 ≤ δ - s := by linarith
    dsimp [w]; split_ifs <;> positivity
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'; have hδ0 : δ ≠ 0 := hδ.ne'
  have hw_sum : ∑ p ∈ (Finset.univ : Finset (Fin D × Bool)), w p = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin D, ∑ b : Bool, w (i, b) = |x i - c i| / δ + (δ - s) / ((D : ℝ) * δ) :=
      fun i ↦ by
        rw [Fintype.sum_bool]; dsimp [w]
        have hmax : max (x i - c i) 0 + max (c i - x i) 0 = |x i - c i| := by
          rcases le_total (c i) (x i) with h | h
          · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
              abs_of_nonneg (sub_nonneg.mpr h), add_zero]
          · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
              abs_of_nonpos (sub_nonpos.mpr h), zero_add, neg_sub]
        field_simp; nlinarith [hmax]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]; dsimp [s]; field_simp; ring
  have hw_comb : ∑ p ∈ (Finset.univ : Finset (Fin D × Bool)), w p • diamondVertex c δ p = x := by
    ext j; simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      diamondVertex, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    rw [Fintype.sum_prod_type]
    have hj : ∀ i : Fin D, (∑ b : Bool, w (i, b) * if j = i then (if b then δ else -δ) else 0) =
        if j = i then x j - c j else 0 := fun i ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, Fintype.sum_bool]; dsimp [w]
        have hsub : max (x j - c j) 0 - max (c j - x j) 0 = x j - c j := by
          rcases le_total (c j) (x j) with h | h
          · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
          · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
        field_simp; nlinarith [hsub]
      · simp [hji]
    simp only [hj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_sub_cancel]
  rw [← hw_comb]; exact hS.sum_mem hw_nonneg hw_sum fun p _ ↦ hverts p

private lemma eventually_openDiamond_subset_of_ball_subset {D : ℕ} (hD : 0 < D)
    {R_seq : ℕ → Set (EuclideanSpace ℝ (Fin D))} (hconv : ∀ n, Convex ℝ (R_seq n))
    {R : Set (EuclideanSpace ℝ (Fin D))} (hlim : TendstoIndicator R_seq R)
    {c : EuclideanSpace ℝ (Fin D)} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ R) :
    ∀ᶠ n in atTop, openDiamond c (r / 2) ⊆ R_seq n := by
  filter_upwards [Filter.eventually_all.mpr fun p : Fin D × Bool ↦
    hlim.eventually_mem (hball (diamondVertex_mem_ball c hr p))] with n hn
  exact openDiamond_subset_of_vertices_mem hD (half_pos hr) (hconv n) hn

/-- If convex sets `R_seq n ⊆ ℝ^D` converge indicator-pointwise to `R` with positive finite
Lebesgue measure, then for every `ε > 0`, `R_seq n` is eventually squeezed between
`squeezeInnerSet R ε` and `squeezeOuterSet R ε`. -/
theorem convex_squeeze_of_tendstoIndicator {D : ℕ}
    {R_seq : ℕ → Set (EuclideanSpace ℝ (Fin D))} (hconv : ∀ n, Convex ℝ (R_seq n))
    {R : Set (EuclideanSpace ℝ (Fin D))} (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞)
    (hlim : TendstoIndicator R_seq R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, squeezeInnerSet R ε ⊆ R_seq n ∧ R_seq n ⊆ squeezeOuterSet R ε := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hR_univ : R = Set.univ :=
      Subsingleton.eq_univ_of_nonempty (nonempty_of_measure_ne_zero hR_pos.ne')
    refine Filter.Eventually.of_forall fun n ↦ ⟨fun x hx ↦ ?_, fun x _ ↦ ?_⟩
    · simp [squeezeInnerSet, hR_univ] at hx; linarith
    · rw [mem_squeezeOuterSet_iff, hR_univ, Metric.infDist_zero_of_mem (mem_univ x)]; exact hε.le
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hR_conv : Convex ℝ R := hlim.convex hconv
  have hR_int : (interior R).Nonempty :=
    (hR_conv.addHaar_pos_iff_interior_nonempty (μ := volume)).mp hR_pos
  have hR_bdd : IsBounded R :=
    (Measure.isBounded_iff_measure_ne_top_of_convex volume hR_conv hR_int).mpr hR_lt_top.ne
  have h_inner : ∀ᶠ n in atTop, squeezeInnerSet R ε ⊆ R_seq n := by
    set A := squeezeInnerSet R ε
    have hA_sub_R : A ⊆ R := fun x hx ↦ by
      by_contra hxR
      linarith [mem_squeezeInnerSet_iff.mp hx, Metric.infDist_zero_of_mem (show x ∈ Rᶜ from hxR)]
    have hclA_compact : IsCompact (closure A) :=
      isCompact_of_isClosed_isBounded isClosed_closure (hR_bdd.subset hA_sub_R).closure
    have hclA_le : closure A ⊆ {x | ε ≤ Metric.infDist x Rᶜ} :=
      closure_minimal (fun _ hx ↦ (mem_squeezeInnerSet_iff.mp hx).le)
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Rᶜ))
    obtain ⟨t, ht_cov⟩ := hclA_compact.elim_finite_subcover
      (fun x : closure A ↦ openDiamond x.1 (ε / 2)) (fun x ↦ isOpen_openDiamond x.1 (ε / 2))
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, self_mem_openDiamond x (half_pos hε)⟩)
    have ht_ev : ∀ x : t, ∀ᶠ n in atTop, openDiamond x.1.1 (ε / 2) ⊆ R_seq n := fun x ↦
      eventually_openDiamond_subset_of_ball_subset hD hconv hlim hε
        ((Metric.ball_subset_ball (hclA_le x.1.2)).trans Metric.ball_infDist_compl_subset)
    filter_upwards [Filter.eventually_all.mpr ht_ev] with n hn
    exact subset_closure.trans (ht_cov.trans (iUnion₂_subset fun x hxt ↦ hn ⟨x, hxt⟩))
  have h_outer : ∀ᶠ n in atTop, R_seq n ⊆ squeezeOuterSet R ε := by
    obtain ⟨z₀, hz₀_int⟩ := hR_int
    have hz₀_R : z₀ ∈ R := interior_subset hz₀_int
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀_int)
    set E_cube := openDiamond z₀ (r₀ / 2)
    have hz₀_E : z₀ ∈ E_cube := self_mem_openDiamond z₀ (half_pos hr₀_pos)
    have hE_ev : ∀ᶠ n in atTop, E_cube ⊆ R_seq n :=
      eventually_openDiamond_subset_of_ball_subset hD hconv hlim hr₀_pos hr₀_ball
    set S_half : Set (EuclideanSpace ℝ (Fin D)) := {x | Metric.infDist x R = ε / 2}
    set S_eps : Set (EuclideanSpace ℝ (Fin D)) := {x | Metric.infDist x R = ε}
    have hS_eps_compact : IsCompact S_eps := by
      refine isCompact_of_isClosed_isBounded
        (isClosed_eq (Metric.continuous_infDist_pt R) continuous_const)
        ((isBounded_iff_subset_closedBall z₀).mpr ⟨ε + Metric.diam R, fun x hx ↦ ?_⟩)
      have hx' : Metric.infDist x R = ε := hx
      simpa only [Metric.mem_closedBall, hx'] using
        Metric.dist_le_infDist_add_diam (x := x) hR_bdd hz₀_R
    let C_cone : EuclideanSpace ℝ (Fin D) → Set (EuclideanSpace ℝ (Fin D)) :=
      fun x ↦ ⋃ (t : ℝ) (_ : 1 < t), (fun w ↦ (1 - t)⁻¹ • (w - t • x)) ⁻¹' E_cube
    have hC_open : ∀ x, IsOpen (C_cone x) := fun x ↦
      isOpen_iUnion fun (t : ℝ) ↦ isOpen_iUnion fun (_ : 1 < t) ↦
        (isOpen_openDiamond z₀ (r₀ / 2)).preimage (by fun_prop)
    have hS_cov : S_eps ⊆ ⋃ x : S_half, C_cone x.1 := fun y hy ↦ by
      let g : ℝ → ℝ := fun s ↦ Metric.infDist (s • y + (1 - s) • z₀) R
      have hg_cont : Continuous g := (Metric.continuous_infDist_pt R).comp (by fun_prop)
      have hg0 : g 0 = 0 := by simp [g, Metric.infDist_zero_of_mem hz₀_R]
      have hg1 : g 1 = ε := by simpa [g, S_eps] using hy
      obtain ⟨s, hs_Icc, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn
        (⟨by rw [hg0]; positivity, by rw [hg1]; linarith⟩ : ε / 2 ∈ Set.Icc (g 0) (g 1))
      have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, hg0] at hgs; linarith
      have hs1 : s ≠ 1 := fun h1 ↦ by rw [h1, hg1] at hgs; linarith
      have hs_pos : 0 < s := lt_of_le_of_ne hs_Icc.1 hs0.symm
      have hs_lt1 : s < 1 := lt_of_le_of_ne hs_Icc.2 hs1
      set x := s • y + (1 - s) • z₀
      refine mem_iUnion.mpr ⟨⟨x, hgs⟩, mem_iUnion₂.mpr ⟨s⁻¹, (one_lt_inv₀ hs_pos).mpr hs_lt1, ?_⟩⟩
      simp only [mem_preimage]
      have h1s : 1 - s⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_lt ((one_lt_inv₀ hs_pos).mpr hs_lt1))
      have hsub : y - s⁻¹ • x = (1 - s⁻¹) • z₀ := by
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x]
        field_simp; ring
      rw [hsub, inv_smul_smul₀ h1s]; exact hz₀_E
    obtain ⟨u, hu_cov⟩ := hS_eps_compact.elim_finite_subcover
      (fun x : S_half ↦ C_cone x.1) (fun x ↦ hC_open x.1) hS_cov
    have hu_notMem : ∀ x : u, ∀ᶠ n in atTop, x.1.1 ∉ R_seq n := fun x ↦
      hlim.eventually_notMem fun hx_in ↦ by
        have hhalf : Metric.infDist x.1.1 R = ε / 2 := x.1.2
        linarith [Metric.infDist_zero_of_mem hx_in]
    filter_upwards [hE_ev, Filter.eventually_all.mpr hu_notMem] with n hEn hun w hw
    rw [mem_squeezeOuterSet_iff]; by_contra! hw_gt
    let h : ℝ → ℝ := fun s ↦ Metric.infDist (s • w + (1 - s) • z₀) R
    have hh_cont : Continuous h := (Metric.continuous_infDist_pt R).comp (by fun_prop)
    have hh0 : h 0 = 0 := by simp [h, Metric.infDist_zero_of_mem hz₀_R]
    have hh1 : ε < h 1 := by simpa [h] using hw_gt
    obtain ⟨s, hs_Icc, hhs⟩ := intermediate_value_Icc zero_le_one hh_cont.continuousOn
      (⟨by rw [hh0]; exact hε.le, hh1.le⟩ : ε ∈ Set.Icc (h 0) (h 1))
    set p := s • w + (1 - s) • z₀
    have hp_Rn : p ∈ R_seq n :=
      (hconv n) hw (hEn hz₀_E) hs_Icc.1 (sub_nonneg.mpr hs_Icc.2) (by ring)
    obtain ⟨x, hxu, hpx⟩ := mem_iUnion₂.mp (hu_cov hhs)
    obtain ⟨t, ht1, hpt⟩ := mem_iUnion₂.mp hpx
    set z := (1 - t)⁻¹ • (p - t • x.1)
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht1)
    have hx_comb : t⁻¹ • p + (1 - t⁻¹) • z = x.1 := by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, z]
      field_simp; ring
    exact hun ⟨x, hxu⟩ (hx_comb ▸ (hconv n) hp_Rn (hEn hpt)
      (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht1.le)) (by ring))
  exact h_inner.and h_outer
end SqueezeLemma

section ConvergentSetLemma

private lemma nonempty_and_compl_nonempty_of_volume {D : ℕ} (hD : 0 < D)
    {R : Set (EuclideanSpace ℝ (Fin D))} (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞) :
    R.Nonempty ∧ Rᶜ.Nonempty := by
  refine ⟨nonempty_of_measure_ne_zero hR_pos.ne', ?_⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [nonempty_compl]; rintro rfl; exact absurd hR_lt_top (by simp)

private lemma iUnion_squeezeInnerSet_eq_interior {D : ℕ} {R : Set (EuclideanSpace ℝ (Fin D))}
    (hRc : Rᶜ.Nonempty) :
    (⋃ k : ℕ, squeezeInnerSet R (1 / ((k : ℝ) + 1))) = interior R := by
  ext x; rw [mem_iUnion, interior_eq_compl_closure_compl, mem_compl_iff,
    Metric.infDist_pos_iff_notMem_closure hRc]
  exact ⟨fun ⟨k, hk⟩ ↦ lt_trans (by positivity) hk, exists_nat_one_div_lt⟩

private lemma iInter_squeezeOuterSet_eq_closure {D : ℕ} {R : Set (EuclideanSpace ℝ (Fin D))}
    (hR : R.Nonempty) :
    (⋂ k : ℕ, squeezeOuterSet R (1 / ((k : ℝ) + 1))) = closure R := by
  ext x; rw [mem_iInter, Metric.mem_closure_iff_infDist_zero hR]
  exact ⟨fun hx ↦ le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hx)
    Metric.infDist_nonneg, fun hx k ↦ by rw [mem_squeezeOuterSet_iff, hx]; positivity⟩

private lemma tendsto_measure_diff_eq_zero_of_ae_eventually_subset {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A_seq B_seq : ℕ → Set Ω}
    (hA : ∀ n, NullMeasurableSet (A_seq n) P) (hB : ∀ n, NullMeasurableSet (B_seq n) P)
    (hsub : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A_seq n → ω ∈ B_seq n) :
    Tendsto (fun n ↦ P (A_seq n \ B_seq n)) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEMeasurable ((A_seq n \ B_seq n).indicator (1 : Ω → ℝ≥0∞)) P := fun n ↦
    aemeasurable_const.indicator₀ ((hA n).diff (hB n))
  simp_rw [fun n ↦ (lintegral_indicator_one₀ ((hA n).diff (hB n))).symm]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _ω, (0 : ℝ≥0∞) ∂P by simp]
  refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ 1) hmeas
    (fun n ↦ Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ A_seq n \ B_seq n <;> simp [hω]) (by simp) ?_
  filter_upwards [hsub] with ω hω; refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with n hn
  have hnot : ω ∉ A_seq n \ B_seq n := fun h ↦ h.2 (hn h.1); simp [hnot]

private lemma measure_interior_eq_measure_eq_measure_closure_of_frontier_null
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {R : Set X}
    (hR_frontier : μ (frontier R) = 0) : μ (interior R) = μ R ∧ μ R = μ (closure R) := by
  have h_le1 : μ (interior R) ≤ μ R := measure_mono interior_subset
  have h_le2 : μ R ≤ μ (closure R) := measure_mono subset_closure
  have h_cl : μ (closure R) ≤ μ (interior R) :=
    (measure_mono (t := interior R ∪ frontier R) fun x hx ↦ by
      by_cases hxi : x ∈ interior R; exacts [Or.inl hxi, Or.inr ⟨hx, hxi⟩]).trans
      ((measure_union_le _ _).trans_eq (by simp [hR_frontier]))
  exact ⟨le_antisymm h_le1 (h_le2.trans h_cl), le_antisymm h_le2 (h_cl.trans h_le1)⟩

private lemma preimage_measure_eq_map_of_frontier_null
    {Ω' X : Type*} [MeasurableSpace Ω'] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P' : Measure Ω'} {X_lim : Ω' → X} (hX : AEMeasurable X_lim P')
    {R : Set X} (hR_frontier : (P'.map X_lim) (frontier R) = 0) :
    P' {ω' | X_lim ω' ∈ R} = (P'.map X_lim) R := by
  obtain ⟨hint_eq, hcl_eq⟩ :=
    measure_interior_eq_measure_eq_measure_closure_of_frontier_null hR_frontier
  have h1 : (P'.map X_lim) (interior R) ≤ P' (X_lim ⁻¹' R) := by
    rw [Measure.map_apply_of_aemeasurable hX isOpen_interior.measurableSet]
    exact measure_mono (preimage_mono interior_subset)
  have h2 : P' (X_lim ⁻¹' R) ≤ (P'.map X_lim) (closure R) := by
    rw [Measure.map_apply_of_aemeasurable hX isClosed_closure.measurableSet]
    exact measure_mono (preimage_mono subset_closure)
  exact le_antisymm (h2.trans_eq hcl_eq.symm) (hint_eq.symm.trans_le h1)

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {X_lim : Ω' → EuclideanSpace ℝ (Fin D)}
  {R_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin D))} {R : Set (EuclideanSpace ℝ (Fin D))}

/-- Metric-squeeze version of `lemma:convergent-set` in positive dimension `D > 0` without
requiring convexity of `R_seq n ω`. -/
theorem tendsto_measureReal_mem_of_tendstoInDistribution_of_squeeze (hD : 0 < D)
    (hX : TendstoInDistribution X atTop X_lim (fun _ ↦ P) P')
    (hmem_meas : ∀ n, MeasurableSet {ω | X n ω ∈ R_seq n ω})
    (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞)
    (hR_frontier : (P'.map X_lim) (frontier R) = 0)
    (hsqueeze : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      squeezeInnerSet R ε ⊆ R_seq n ω ∧ R_seq n ω ⊆ squeezeOuterSet R ε) :
    Tendsto (fun n ↦ P.real {ω | X n ω ∈ R_seq n ω}) atTop
      (𝓝 (P'.real {ω' | X_lim ω' ∈ R})) := by
  obtain ⟨hR_ne, hRc_ne⟩ := nonempty_and_compl_nonempty_of_volume hD hR_pos hR_lt_top
  have hX_meas : ∀ n, AEMeasurable (X n) P := hX.forall_aemeasurable
  set E_seq : ℕ → Set Ω := fun n ↦ {ω | X n ω ∈ R_seq n ω}
  set A_k : ℕ → Set (EuclideanSpace ℝ (Fin D)) := fun k ↦ squeezeInnerSet R (1 / ((k : ℝ) + 1))
  set B_k : ℕ → Set (EuclideanSpace ℝ (Fin D)) := fun k ↦ squeezeOuterSet R (1 / ((k : ℝ) + 1))
  have h_lower_k : ∀ k : ℕ, (P'.map X_lim) (A_k k) ≤ liminf (fun n ↦ P (E_seq n)) atTop := by
    intro k
    have hport := (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hX.tendsto
      (isOpen_squeezeInnerSet R (1 / ((k : ℝ) + 1)))).trans
      (liminf_le_liminf (Eventually.of_forall fun n ↦ by
        rw [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable (hX_meas n)
          (isOpen_squeezeInnerSet _ _).measurableSet]))
    have hdiff0 : Tendsto (fun n ↦ P (X n ⁻¹' A_k k \ E_seq n)) atTop (𝓝 0) :=
      tendsto_measure_diff_eq_zero_of_ae_eventually_subset
        (fun n ↦ (hX_meas n).nullMeasurableSet_preimage (isOpen_squeezeInnerSet _ _).measurableSet)
        (fun n ↦ (hmem_meas n).nullMeasurableSet)
        ((hsqueeze _ (by positivity)).mono fun ω hω ↦ hω.mono fun n hn hA ↦ hn.1 hA)
    exact hport.trans ((liminf_le_liminf (Eventually.of_forall fun n ↦
      (measure_mono fun ω hω ↦ by
        by_cases hE : ω ∈ E_seq n; exacts [Or.inl hE, Or.inr ⟨hω, hE⟩]).trans
        (measure_union_le _ _))).trans_eq
      (ENNReal.liminf_add_of_right_tendsto_zero hdiff0 (fun n ↦ P (E_seq n))))
  have h_upper_k : ∀ k : ℕ, limsup (fun n ↦ P (E_seq n)) atTop ≤ (P'.map X_lim) (B_k k) := by
    intro k
    have hport := (limsup_le_limsup (Eventually.of_forall fun n ↦ by
      rw [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable (hX_meas n)
        (isClosed_squeezeOuterSet R (1 / ((k : ℝ) + 1))).measurableSet])).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto
        (isClosed_squeezeOuterSet R (1 / ((k : ℝ) + 1))))
    have hdiff0 : Tendsto (fun n ↦ P (E_seq n \ X n ⁻¹' B_k k)) atTop (𝓝 0) :=
      tendsto_measure_diff_eq_zero_of_ae_eventually_subset
        (fun n ↦ (hmem_meas n).nullMeasurableSet)
        (fun n ↦ (hX_meas n).nullMeasurableSet_preimage
          (isClosed_squeezeOuterSet _ _).measurableSet)
        ((hsqueeze _ (by positivity)).mono fun ω hω ↦ hω.mono fun n hn hE ↦ hn.2 hE)
    exact ((limsup_le_limsup (Eventually.of_forall fun n ↦
      (measure_mono fun ω hω ↦ by
        by_cases hB : ω ∈ X n ⁻¹' B_k k; exacts [Or.inl hB, Or.inr ⟨hω, hB⟩]).trans
        (measure_union_le _ _))).trans_eq
      (ENNReal.limsup_add_of_right_tendsto_zero hdiff0 (fun n ↦ P (X n ⁻¹' B_k k)))).trans hport
  have hA_tendsto : Tendsto (fun k ↦ (P'.map X_lim) (A_k k)) atTop
      (𝓝 ((P'.map X_lim) (interior R))) :=
    iUnion_squeezeInnerSet_eq_interior hRc_ne ▸ tendsto_measure_iUnion_atTop fun j k hjk ↦
      squeezeInnerSet_anti R (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hjk 1))
  have hB_tendsto : Tendsto (fun k ↦ (P'.map X_lim) (B_k k)) atTop
      (𝓝 ((P'.map X_lim) (closure R))) :=
    iInter_squeezeOuterSet_eq_closure hR_ne ▸ tendsto_measure_iInter_atTop
      (fun _ ↦ (isClosed_squeezeOuterSet _ _).measurableSet.nullMeasurableSet)
      (fun j k hjk ↦ squeezeOuterSet_mono R (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hjk 1))) ⟨0, measure_ne_top _ _⟩
  obtain ⟨hint_eq, hcl_eq⟩ :=
    measure_interior_eq_measure_eq_measure_closure_of_frontier_null hR_frontier
  have hpre_eq := preimage_measure_eq_map_of_frontier_null hX.aemeasurable_limit hR_frontier
  have h_enn : Tendsto (fun n ↦ P (E_seq n)) atTop (𝓝 (P' {ω' | X_lim ω' ∈ R})) :=
    tendsto_of_le_liminf_of_limsup_le
      (by rw [hpre_eq, ← hint_eq]; exact le_of_tendsto' hA_tendsto h_lower_k)
      (by rw [hpre_eq, hcl_eq]; exact ge_of_tendsto' hB_tendsto h_upper_k)
  simpa only [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top P' _)).comp h_enn

/-- If `X n` converges in distribution to `X_lim` and random convex sets `R_seq n ω` converge
indicator-pointwise almost surely to `R` with `0 < volume R < ∞` and
`(P'.map X_lim) (frontier R) = 0`, then `P.real {ω | X n ω ∈ R_seq n ω}` converges to
`P'.real {ω' | X_lim ω' ∈ R}`. -/
theorem tendsto_measureReal_mem_of_tendstoInDistribution_of_tendstoIndicator
    (hX : TendstoInDistribution X atTop X_lim (fun _ ↦ P) P')
    (hconv : ∀ n ω, Convex ℝ (R_seq n ω))
    (hmem_meas : ∀ n, MeasurableSet {ω | X n ω ∈ R_seq n ω})
    (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞)
    (hR_frontier : (P'.map X_lim) (frontier R) = 0)
    (hR_lim : ∀ᵐ ω ∂P, TendstoIndicator (fun n ↦ R_seq n ω) R) :
    Tendsto (fun n ↦ P.real {ω | X n ω ∈ R_seq n ω}) atTop
      (𝓝 (P'.real {ω' | X_lim ω' ∈ R})) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hR_univ : R = Set.univ :=
      Subsingleton.eq_univ_of_nonempty (nonempty_of_measure_ne_zero hR_pos.ne')
    have hdiff0 : Tendsto (fun n ↦ P (Set.univ \ {ω | X n ω ∈ R_seq n ω})) atTop (𝓝 0) :=
      tendsto_measure_diff_eq_zero_of_ae_eventually_subset
        (fun _ ↦ MeasurableSet.univ.nullMeasurableSet)
        (fun n ↦ (hmem_meas n).nullMeasurableSet)
        (hR_lim.mono fun ω hω ↦
          (hω.eventually_mem (by simp [hR_univ] : (0 : EuclideanSpace ℝ (Fin 0)) ∈ R)).mono
            fun n hn _ ↦ by simpa [Subsingleton.elim (X n ω) 0] using hn)
    have henn : Tendsto (fun n ↦ P {ω | X n ω ∈ R_seq n ω}) atTop (𝓝 1) := by
      have hcomp : ∀ n, P {ω | X n ω ∈ R_seq n ω} =
          1 - P (Set.univ \ {ω | X n ω ∈ R_seq n ω}) := fun n ↦ by
        rw [← Set.compl_eq_univ_sdiff]
        exact ENNReal.eq_sub_of_add_eq (measure_ne_top P _)
          ((measure_add_measure_compl (hmem_meas n)).trans measure_univ)
      simp_rw [hcomp]
      simpa only [Function.comp_def, tsub_zero] using
        (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp hdiff0
    rw [show P'.real {ω' | X_lim ω' ∈ R} = 1 by simp [hR_univ], ← ENNReal.toReal_one]
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp henn
  · exact tendsto_measureReal_mem_of_tendstoInDistribution_of_squeeze hD hX hmem_meas
      hR_pos hR_lt_top hR_frontier fun _ hε ↦ hR_lim.mono fun ω hω ↦
        convex_squeeze_of_tendstoIndicator (fun n ↦ hconv n ω) hR_pos hR_lt_top hω hε

end

end ConvergentSetLemma

section TotalVariationSup

/-- The set of real-valued event-probability discrepancies `|μ.real A - ν.real A|` over measurable
events `A` is bounded above for any finite measures `μ` and `ν`. -/
theorem bddAbove_abs_measureReal_sub_image {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove ((fun A ↦ |μ.real A - ν.real A|) '' {A : Set α | MeasurableSet A}) :=
  ⟨tvDist μ ν, by rintro _ ⟨A, hA, rfl⟩; exact MeasureTheory.abs_measureReal_sub_le_tvDist hA⟩

private lemma two_mul_measureReal_sub_le_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ)
    {A : Set α} (hA : MeasurableSet A) : 2 * (μ.real A - ν.real A) ≤ tvDist μ ν := by
  rcases le_or_gt (ν.real A) (μ.real A) with hle | hlt
  · have hetv : 2 * (μ A - ν A) ≤ etvDist μ ν := by
      rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub hmass]; gcongr
      exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ μ B - ν B) A hA
    have hA_le : ν A ≤ μ A := by
      rw [← ofReal_measureReal (μ := ν), ← ofReal_measureReal (μ := μ)]
      exact ENNReal.ofReal_le_ofReal hle
    simpa [tvDist, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hA_le (measure_ne_top μ A),
      Measure.real] using ENNReal.toReal_mono (etvDist_ne_top μ ν) hetv
  · linarith [tvDist_nonneg (μ := μ) (ν := ν)]

/-- For finite measures `μ` and `ν` with equal total mass, Mathlib's `tvDist μ ν` equals twice the
supremum `sSup` of `|μ.real A - ν.real A|` over measurable events `A`. -/
theorem tvDist_eq_two_mul_sSup_abs_measureReal_sub {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    tvDist μ ν = 2 * sSup ((fun A ↦ |μ.real A - ν.real A|) '' {A : Set α | MeasurableSet A}) := by
  set S : Set ℝ := (fun A ↦ |μ.real A - ν.real A|) '' {A : Set α | MeasurableSet A}
  have hS_ne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hS_bdd : BddAbove S := bddAbove_abs_measureReal_sub_image μ ν
  have hc_nonneg : 0 ≤ sSup S := le_csSup hS_bdd ⟨∅, MeasurableSet.empty, by simp⟩
  apply le_antisymm
  · have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal (sSup S) := by
      rw [MeasureTheory.etvDist_le_two_mul_iff hmass]; intro A hA
      have hle : μ.real A - ν.real A ≤ sSup S :=
        (le_abs_self _).trans (le_csSup hS_bdd ⟨A, hA, rfl⟩)
      rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
        ← ENNReal.ofReal_add measureReal_nonneg hc_nonneg]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simpa [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg] using
      ENNReal.toReal_mono (by finiteness) hetv
  · have hbound : sSup S ≤ tvDist μ ν / 2 := by
      refine csSup_le hS_ne ?_; rintro _ ⟨A, hA, rfl⟩; dsimp only; rw [abs_le]
      have hm' : μ.real Set.univ = ν.real Set.univ := congrArg ENNReal.toReal hmass
      have hcompl : ν.real A - μ.real A = μ.real Aᶜ - ν.real Aᶜ := by
        linarith [measureReal_compl (μ := μ) hA, measureReal_compl (μ := ν) hA]
      exact ⟨by linarith [two_mul_measureReal_sub_le_tvDist hmass hA.compl],
        by linarith [two_mul_measureReal_sub_le_tvDist hmass hA]⟩
    linarith

/-- For probability measures `μ_seq n` and `ν`, convergence `tvDist (μ_seq n) ν → 0` is equivalent
to `sup_A |(μ_seq n).real A - ν.real A| → 0` over measurable events `A`. -/
theorem tendsto_tvDist_nhds_zero_iff_sSup {α : Type*} [MeasurableSpace α]
    {μ_seq : ℕ → Measure α} [∀ n, IsProbabilityMeasure (μ_seq n)]
    {ν : Measure α} [IsProbabilityMeasure ν] :
    Tendsto (fun n ↦ tvDist (μ_seq n) ν) atTop (𝓝 0) ↔ Tendsto (fun n ↦
      sSup ((fun A ↦ |(μ_seq n).real A - ν.real A|) '' {A : Set α | MeasurableSet A}))
      atTop (𝓝 0) := by
  simp_rw [fun n ↦ tvDist_eq_two_mul_sSup_abs_measureReal_sub (μ_seq n) ν (by simp)]
  exact ⟨fun h ↦ by simpa using h.const_mul (2 : ℝ)⁻¹, fun h ↦ by simpa using h.const_mul 2⟩
end TotalVariationSup

section CoverageTheorem
private def rescaleEquiv {D : ℕ} {c : ℝ} (hc : c ≠ 0) (center : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) ≃ᵐ EuclideanSpace ℝ (Fin D) :=
  { toFun := fun θ ↦ c • (θ - center), invFun := fun x ↦ c⁻¹ • x + center
    left_inv := fun θ ↦ by simp [inv_smul_smul₀ hc]
    right_inv := fun x ↦ by simp [smul_inv_smul₀ hc]
    measurable_toFun := by dsimp; fun_prop, measurable_invFun := by dsimp; fun_prop }

private lemma convex_rescaled_image {D : ℕ} {S : Set (EuclideanSpace ℝ (Fin D))}
    (hS : Convex ℝ S) (c : ℝ) (center : EuclideanSpace ℝ (Fin D)) :
    Convex ℝ ((fun θ ↦ c • (θ - center)) '' S) := by
  let f : EuclideanSpace ℝ (Fin D) →ᵃ[ℝ] EuclideanSpace ℝ (Fin D) :=
    (c • LinearMap.id).toAffineMap + AffineMap.const ℝ _ (-(c • center))
  exact (show (fun θ ↦ c • (θ - center)) = ⇑f by ext θ i; simp [f, sub_eq_add_neg]) ▸
    hS.affine_image f

private lemma tendsto_indicator_of_squeeze_notMem_frontier {D : ℕ}
    {R_seq : ℕ → Set (EuclideanSpace ℝ (Fin D))} {R : Set (EuclideanSpace ℝ (Fin D))}
    (hR : R.Nonempty) (hRc : Rᶜ.Nonempty)
    (hsqueeze : ∀ k : ℕ, ∀ᶠ n in atTop, squeezeInnerSet R (1 / ((k : ℝ) + 1)) ⊆ R_seq n ∧
      R_seq n ⊆ squeezeOuterSet R (1 / ((k : ℝ) + 1)))
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∉ frontier R) :
    Tendsto (fun n ↦ (R_seq n).indicator (1 : EuclideanSpace ℝ (Fin D) → ℝ≥0∞) x) atTop
      (𝓝 (R.indicator 1 x)) := by
  by_cases hxi : x ∈ interior R
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_squeezeInnerSet_eq_interior hRc ▸ hxi)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsqueeze k] with n hn; simp [interior_subset hxi, hn.1 hk]
  · have hxcl : x ∉ closure R := fun hcl ↦ hx ⟨hcl, hxi⟩
    have hxR : x ∉ R := fun h ↦ hxcl (subset_closure h)
    rw [← iInter_squeezeOuterSet_eq_closure hR, mem_iInter, not_forall] at hxcl
    obtain ⟨k, hk⟩ := hxcl; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsqueeze k] with n hn
    have hnot : x ∉ R_seq n := fun hm ↦ hk (hn.2 hm); simp [hxR, hnot]

/-- When `Q` is absolutely continuous with respect to Lebesgue measure on `ℝ^D` and `R` is the
pointwise indicator limit of convex sets, `Q (frontier R) = 0` holds automatically. -/
theorem measure_frontier_eq_zero_of_absolutelyContinuous_of_tendstoIndicator {D : ℕ}
    {R_seq : ℕ → Set (EuclideanSpace ℝ (Fin D))} (hconv : ∀ n, Convex ℝ (R_seq n))
    {R : Set (EuclideanSpace ℝ (Fin D))} (hlim : TendstoIndicator R_seq R)
    {Q : Measure (EuclideanSpace ℝ (Fin D))} (hQ_ac : Q ≪ volume) : Q (frontier R) = 0 :=
  hQ_ac ((hlim.convex hconv).addHaar_frontier volume)

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {θ_n : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {θ₀ : EuclideanSpace ℝ (Fin D)}
  {Pi_n : ℕ → Ω → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
  {S_n : ℕ → Ω → Set (EuclideanSpace ℝ (Fin D))} {ρ : ℝ}
  {Q : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure Q]
  {R : Set (EuclideanSpace ℝ (Fin D))}

/-- Non-convex strengthening of the generalized posterior coverage theorem: if `S_n` are random
measurable credible sets (not necessarily convex) whose rescaled versions `R_n` satisfy the uniform
metric-squeeze condition around `R` almost surely, then `P.real {ω | θ₀ ∈ S_n n ω} → ρ`. -/
theorem tendsto_coverage_generalizedPosterior_of_squeeze
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hS_meas : ∀ n ω, MeasurableSet (S_n n ω))
    (hθ₀_meas : ∀ n, MeasurableSet {ω | θ₀ ∈ S_n n ω}) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hPi : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Pi_n n ω : Measure _).real (S_n n ω)) atTop (𝓝 ρ))
    {X_lim : Ω' → EuclideanSpace ℝ (Fin D)} (hX_law : P'.map X_lim = Q)
    (hθ_dist : TendstoInDistribution (fun (n : ℕ) ω ↦ -(√(n : ℝ) • (θ_n n ω - θ₀))) atTop
      X_lim (fun _ ↦ P) P')
    (hQ_tv : ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
      tvDist ((Pi_n n ω : Measure _).map (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω))) Q) atTop (𝓝 0))
    (hR_squeeze : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in atTop,
      squeezeInnerSet R ε ⊆ (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω)) '' S_n n ω ∧
        (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω)) '' S_n n ω ⊆ squeezeOuterSet R ε)
    (hQ_frontier : Q (frontier R) = 0) (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ S_n n ω}) atTop (𝓝 ρ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · obtain ⟨ω, hω⟩ := hPi.exists
    have hmem01 : ∀ n, (Pi_n n ω : Measure (EuclideanSpace ℝ (Fin 0))).real (S_n n ω) ∈
        ({0, 1} : Set ℝ) := fun n ↦ by
      rcases (S_n n ω).eq_empty_or_nonempty with h_emp | h_ne
      · exact Or.inl (by simp [h_emp])
      · exact Or.inr (by simp [Subsingleton.eq_univ_of_nonempty h_ne])
    have hclosed : IsClosed ({0, 1} : Set ℝ) := isClosed_singleton.union isClosed_singleton
    rcases hclosed.mem_of_tendsto hω (Eventually.of_forall hmem01) with h0 | h1
    · linarith [hρ.1]
    · simp only [mem_singleton_iff] at h1; linarith [hρ.2]
  obtain ⟨hR_ne, hRc_ne⟩ := nonempty_and_compl_nonempty_of_volume hD hR_pos hR_lt_top
  set Q_n : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin D)) :=
    fun n ω ↦ (Pi_n n ω : Measure _).map (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω))
  set R_n : ℕ → Ω → Set (EuclideanSpace ℝ (Fin D)) :=
    fun n ω ↦ (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω)) '' S_n n ω
  have hRn_meas : ∀ n, 0 < n → ∀ ω, MeasurableSet (R_n n ω) := fun n hn ω ↦
    (rescaleEquiv (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)).ne'
      (θ_n n ω)).measurableSet_image.mpr (hS_meas n ω)
  have hQn_Rn : ∀ n, 0 < n → ∀ ω,
      (Q_n n ω).real (R_n n ω) = (Pi_n n ω : Measure _).real (S_n n ω) := fun n hn ω ↦ by
    let e := rescaleEquiv (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)).ne' (θ_n n ω)
    change ((Pi_n n ω : Measure _).map e).real (e '' S_n n ω) = _
    simp only [Measure.real, Measure.map_apply e.measurable
      (e.measurableSet_image.mpr (hS_meas n ω)), e.injective.preimage_image]
  have hsq_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop,
      squeezeInnerSet R (1 / ((k : ℝ) + 1)) ⊆ R_n n ω ∧
        R_n n ω ⊆ squeezeOuterSet R (1 / ((k : ℝ) + 1)) :=
    ae_all_iff.mpr fun k ↦ hR_squeeze (1 / ((k : ℝ) + 1)) (by positivity)
  have hQR_eq_ρ : Q.real R = ρ := by
    obtain ⟨ω, ⟨hPiω, htvω⟩, hsqω⟩ := ((hPi.and hQ_tv).and hsq_all).exists
    have hQ_Rn_tendsto : Tendsto (fun m ↦ Q.real (R_n (m + 1) ω)) atTop (𝓝 (Q.real R)) := by
      have hsq_shift : ∀ k : ℕ, ∀ᶠ m in atTop,
          squeezeInnerSet R (1 / ((k : ℝ) + 1)) ⊆ R_n (m + 1) ω ∧
            R_n (m + 1) ω ⊆ squeezeOuterSet R (1 / ((k : ℝ) + 1)) :=
        fun k ↦ (tendsto_add_atTop_nat 1).eventually (hsqω k)
      have henn : Tendsto (fun m ↦ Q (R_n (m + 1) ω)) atTop (𝓝 (Q R)) := by
        have h1 : ∀ m, Q (R_n (m + 1) ω) =
            ∫⁻ x, (R_n (m + 1) ω).indicator (1 : EuclideanSpace ℝ (Fin D) → ℝ≥0∞) x ∂Q := fun m ↦
          (lintegral_indicator_one (hRn_meas (m + 1) (Nat.succ_pos m) ω)).symm
        obtain ⟨hint_Q, _⟩ :=
          measure_interior_eq_measure_eq_measure_closure_of_frontier_null hQ_frontier
        have h2 : Q R = ∫⁻ x, R.indicator (1 : EuclideanSpace ℝ (Fin D) → ℝ≥0∞) x ∂Q := by
          rw [← hint_Q, ← lintegral_indicator_one isOpen_interior.measurableSet]
          refine lintegral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr hQ_frontier] with x hx
          by_cases hxi : x ∈ interior R
          · simp [hxi, interior_subset hxi]
          · have hxR : x ∉ R := fun h ↦ hx ⟨subset_closure h, hxi⟩; simp [hxi, hxR]
        simp_rw [h1, h2]
        refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
          (fun m ↦ measurable_const.indicator (hRn_meas (m + 1) (Nat.succ_pos m) ω))
          (fun m ↦ Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ R_n (m + 1) ω <;> simp [hx]) (by simp) ?_
        filter_upwards [compl_mem_ae_iff.mpr hQ_frontier] with x hx
        exact tendsto_indicator_of_squeeze_notMem_frontier hR_ne hRc_ne hsq_shift hx
      simpa only [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal (measure_ne_top Q R)).comp henn
    have hdiff_zero : Tendsto
        (fun m ↦ (Q_n (m + 1) ω).real (R_n (m + 1) ω) - Q.real (R_n (m + 1) ω)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m ↦ by
        rw [Real.norm_eq_abs]
        exact MeasureTheory.abs_measureReal_sub_le_tvDist (hRn_meas (m + 1) (Nat.succ_pos m) ω))
        (htvω.comp (tendsto_add_atTop_nat 1))
    have hQn_tendsto : Tendsto (fun m ↦ (Pi_n (m + 1) ω : Measure _).real (S_n (m + 1) ω)) atTop
        (𝓝 (Q.real R)) := by
      simpa [funext fun m ↦ hQn_Rn (m + 1) (Nat.succ_pos m) ω] using
        hdiff_zero.add hQ_Rn_tendsto
    exact tendsto_nhds_unique hQn_tendsto (hPiω.comp (tendsto_add_atTop_nat 1))
  set X_n : ℕ → Ω → EuclideanSpace ℝ (Fin D) := fun n ω ↦ -(√(n : ℝ) • (θ_n n ω - θ₀))
  let R'_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin D)) := fun n ω ↦
    if n = 0 then {_x | θ₀ ∈ S_n 0 ω} else R_n n ω
  have hmem_eq : ∀ n, {ω | X_n n ω ∈ R'_seq n ω} = {ω | θ₀ ∈ S_n n ω} := fun n ↦ by
    ext ω; by_cases hn0 : n = 0
    · subst hn0; simp [R'_seq]
    · let e := rescaleEquiv
        (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).ne' (θ_n n ω)
      have hXn : X_n n ω = e θ₀ := by dsimp [X_n, e, rescaleEquiv]; rw [← smul_neg, neg_sub]
      simp only [Set.mem_ofPred_eq, R'_seq, hn0, ↓reduceIte, hXn]; exact e.injective.mem_set_image
  have hR'_squeeze : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      squeezeInnerSet R ε ⊆ R'_seq n ω ∧ R'_seq n ω ⊆ squeezeOuterSet R ε := fun ε hε ↦ by
    filter_upwards [hR_squeeze ε hε] with ω hω
    filter_upwards [hω, eventually_ne_atTop 0] with n hn hn0
    simp only [R'_seq, hn0, ↓reduceIte]; exact hn
  have hfrontier' : (P'.map X_lim) (frontier R) = 0 := hX_law.symm ▸ hQ_frontier
  have hlim := tendsto_measureReal_mem_of_tendstoInDistribution_of_squeeze hD hθ_dist
    (fun n ↦ hmem_eq n ▸ hθ₀_meas n) hR_pos hR_lt_top hfrontier' hR'_squeeze
  have hP'_eq : P'.real {ω' | X_lim ω' ∈ R} = Q.real R := congrArg ENNReal.toReal
    ((preimage_measure_eq_map_of_frontier_null hθ_dist.aemeasurable_limit hfrontier').trans
      (by rw [hX_law]))
  simp_rw [hmem_eq] at hlim; rwa [hP'_eq, hQR_eq_ρ] at hlim

/-- Asymptotic frequentist coverage of generalized posteriors (with general limit random vector
`X_lim` having law `Q`). -/
theorem tendsto_coverage_generalizedPosterior_of_hasLaw
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hS_conv : ∀ n ω, Convex ℝ (S_n n ω)) (hS_meas : ∀ n ω, MeasurableSet (S_n n ω))
    (hθ₀_meas : ∀ n, MeasurableSet {ω | θ₀ ∈ S_n n ω}) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hPi : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Pi_n n ω : Measure _).real (S_n n ω)) atTop (𝓝 ρ))
    {X_lim : Ω' → EuclideanSpace ℝ (Fin D)} (hX_law : P'.map X_lim = Q)
    (hθ_dist : TendstoInDistribution (fun (n : ℕ) ω ↦ -(√(n : ℝ) • (θ_n n ω - θ₀))) atTop
      X_lim (fun _ ↦ P) P')
    (hQ_tv : ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
      tvDist ((Pi_n n ω : Measure _).map (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω))) Q) atTop (𝓝 0))
    (hR_lim : ∀ᵐ ω ∂P,
      TendstoIndicator (fun (n : ℕ) ↦ (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω)) '' S_n n ω) R)
    (hQ_frontier : Q (frontier R) = 0) (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ S_n n ω}) atTop (𝓝 ρ) :=
  tendsto_coverage_generalizedPosterior_of_squeeze hS_meas hθ₀_meas hρ hPi hX_law hθ_dist hQ_tv
    (fun _ hε ↦ hR_lim.mono fun ω hω ↦ convex_squeeze_of_tendstoIndicator
      (fun n ↦ convex_rescaled_image (hS_conv n ω) (√(n : ℝ)) (θ_n n ω)) hR_pos hR_lt_top hω hε)
    hQ_frontier hR_pos hR_lt_top

/-- Asymptotic frequentist coverage of generalized posteriors: if `Pi_n(S_n) → ρ` almost surely for
random convex measurable credible sets `S_n`, `-√n • (θ_n - θ₀)` converges in distribution to `Q`,
the centered-and-scaled posteriors `Q_n` converge almost surely to `Q` in total variation, and the
centered-and-scaled credible sets `R_n` converge indicator-pointwise almost surely to `R` with
`Q (frontier R) = 0` and `0 < volume R < ∞`, then `P.real {ω | θ₀ ∈ S_n n ω} → ρ`. -/
theorem tendsto_coverage_generalizedPosterior
    (hS_conv : ∀ n ω, Convex ℝ (S_n n ω)) (hS_meas : ∀ n ω, MeasurableSet (S_n n ω))
    (hθ₀_meas : ∀ n, MeasurableSet {ω | θ₀ ∈ S_n n ω}) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hPi : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Pi_n n ω : Measure _).real (S_n n ω)) atTop (𝓝 ρ))
    (hθ_dist : TendstoInDistribution (fun (n : ℕ) ω ↦ -(√(n : ℝ) • (θ_n n ω - θ₀))) atTop
      (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (fun _ ↦ P) Q)
    (hQ_tv : ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
      tvDist ((Pi_n n ω : Measure _).map (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω))) Q) atTop (𝓝 0))
    (hR_lim : ∀ᵐ ω ∂P,
      TendstoIndicator (fun (n : ℕ) ↦ (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω)) '' S_n n ω) R)
    (hQ_frontier : Q (frontier R) = 0) (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ S_n n ω}) atTop (𝓝 ρ) :=
  tendsto_coverage_generalizedPosterior_of_hasLaw hS_conv hS_meas hθ₀_meas hρ hPi Measure.map_id
    hθ_dist hQ_tv hR_lim hQ_frontier hR_pos hR_lt_top

/-- Specialization of `tendsto_coverage_generalizedPosterior` when `Q ≪ volume`, discharging
`Q (frontier R) = 0` automatically via convexity of `R`. -/
theorem tendsto_coverage_generalizedPosterior_of_absolutelyContinuous
    (hS_conv : ∀ n ω, Convex ℝ (S_n n ω)) (hS_meas : ∀ n ω, MeasurableSet (S_n n ω))
    (hθ₀_meas : ∀ n, MeasurableSet {ω | θ₀ ∈ S_n n ω}) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hPi : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Pi_n n ω : Measure _).real (S_n n ω)) atTop (𝓝 ρ))
    (hQ_ac : Q ≪ volume)
    (hθ_dist : TendstoInDistribution (fun (n : ℕ) ω ↦ -(√(n : ℝ) • (θ_n n ω - θ₀))) atTop
      (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (fun _ ↦ P) Q)
    (hQ_tv : ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
      tvDist ((Pi_n n ω : Measure _).map (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω))) Q) atTop (𝓝 0))
    (hR_lim : ∀ᵐ ω ∂P,
      TendstoIndicator (fun (n : ℕ) ↦ (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω)) '' S_n n ω) R)
    (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ S_n n ω}) atTop (𝓝 ρ) := by
  obtain ⟨ω, hω⟩ := hR_lim.exists
  exact tendsto_coverage_generalizedPosterior hS_conv hS_meas hθ₀_meas hρ hPi hθ_dist hQ_tv hR_lim
    (measure_frontier_eq_zero_of_absolutelyContinuous_of_tendstoIndicator
      (fun n ↦ convex_rescaled_image (hS_conv n ω) (√(n : ℝ)) (θ_n n ω)) hω hQ_ac)
    hR_pos hR_lt_top
end
end CoverageTheorem

section GaussianWitness

/-- Concrete estimator sequence on `EuclideanSpace ℝ (Fin 2)` centered around `θ₀` with
`√n`-standardized Gaussian fluctuations `ω ∼ stdGaussian`. -/
def gaussianWitnessEstimator (θ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if n = 0 then θ₀ else θ₀ - (√(n : ℝ))⁻¹ • ω

theorem gaussianWitnessEstimator_def (θ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    gaussianWitnessEstimator θ₀ n ω = if n = 0 then θ₀ else θ₀ - (√(n : ℝ))⁻¹ • ω := rfl

@[simp, grind =] theorem gaussianWitnessEstimator_zero (θ₀ ω : EuclideanSpace ℝ (Fin 2)) :
    gaussianWitnessEstimator θ₀ 0 ω = θ₀ := rfl

@[simp, grind =] theorem gaussianWitnessEstimator_of_ne_zero {n : ℕ} (hn : n ≠ 0)
    (θ₀ ω : EuclideanSpace ℝ (Fin 2)) :
    gaussianWitnessEstimator θ₀ n ω = θ₀ - (√(n : ℝ))⁻¹ • ω := by
  simp [gaussianWitnessEstimator, hn]

/-- Concrete generalized posterior family `N(θ_n, n⁻¹ • 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def gaussianWitnessPosterior (θ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 2)) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  if n = 0 then ⟨stdGaussian (EuclideanSpace ℝ (Fin 2)), inferInstance⟩
  else ⟨multivariateGaussian (gaussianWitnessEstimator θ₀ n ω)
    ((n : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)), inferInstance⟩

theorem gaussianWitnessPosterior_def (θ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    gaussianWitnessPosterior θ₀ n ω =
      if n = 0 then ⟨stdGaussian (EuclideanSpace ℝ (Fin 2)), inferInstance⟩
      else ⟨multivariateGaussian (gaussianWitnessEstimator θ₀ n ω)
        ((n : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)), inferInstance⟩ := rfl

@[simp, grind =] theorem gaussianWitnessPosterior_of_ne_zero {n : ℕ} (hn : n ≠ 0)
    (θ₀ ω : EuclideanSpace ℝ (Fin 2)) :
    (gaussianWitnessPosterior θ₀ n ω : Measure (EuclideanSpace ℝ (Fin 2))) =
      multivariateGaussian (gaussianWitnessEstimator θ₀ n ω)
        ((n : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by simp [gaussianWitnessPosterior, hn]

/-- Shrinking convex credible balls of radius `(√n)⁻¹` around `gaussianWitnessEstimator θ₀ n ω`. -/
def gaussianWitnessCredibleSet (θ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if n = 0 then Metric.closedBall θ₀ 1
  else Metric.closedBall (gaussianWitnessEstimator θ₀ n ω) ((√(n : ℝ))⁻¹)

theorem gaussianWitnessCredibleSet_def (θ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    gaussianWitnessCredibleSet θ₀ n ω =
      if n = 0 then Metric.closedBall θ₀ 1
      else Metric.closedBall (gaussianWitnessEstimator θ₀ n ω) ((√(n : ℝ))⁻¹) := rfl

@[simp, grind =] theorem gaussianWitnessCredibleSet_of_ne_zero {n : ℕ} (hn : n ≠ 0)
    (θ₀ ω : EuclideanSpace ℝ (Fin 2)) :
    gaussianWitnessCredibleSet θ₀ n ω =
      Metric.closedBall (gaussianWitnessEstimator θ₀ n ω) ((√(n : ℝ))⁻¹) := by
  simp [gaussianWitnessCredibleSet, hn]

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the Gaussian
posterior family `N(θ_n, n⁻¹ • 1)` and shrinking credible balls `gaussianWitnessCredibleSet`
satisfy every hypothesis of `tendsto_coverage_generalizedPosterior`, with asymptotic credible and
frequentist coverage `ρ = (stdGaussian (EuclideanSpace ℝ (Fin 2))).real (closedBall 0 1) ∈ (0, 1)`.
-/
theorem tendsto_coverage_gaussianBallWitness (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    let P := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let ρ := P.real (Metric.closedBall 0 1)
    ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ P.real {ω | θ₀ ∈ gaussianWitnessCredibleSet θ₀ n ω}) atTop (𝓝 ρ) := by
  set P : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  set R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set ρ : ℝ := P.real R
  have hsupp : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ U ∈ 𝓝 x, 0 < P U := fun x ↦
    (Measure.mem_support_iff_forall x).mp (by simp [P, TauCeti.Probability.support_stdGaussian])
  have hρ_pos : 0 < ρ := ENNReal.toReal_pos
    (lt_of_lt_of_le (hsupp 0 _ (Metric.ball_mem_nhds 0 zero_lt_one))
      (measure_mono Metric.ball_subset_closedBall)).ne' (measure_ne_top P R)
  have hρ_lt1 : ρ < 1 := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    have hp_out : p ∈ Rᶜ := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      have hsq : ‖p‖ ^ 2 = 4 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p]; norm_num
      nlinarith [norm_nonneg p]
    have hRc_pos : 0 < P Rᶜ := hsupp p Rᶜ (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp_out)
    have hPR_lt1 : P R < 1 := lt_of_le_of_ne (prob_le_one (μ := P)) fun h1 ↦ by
      have hsum : P R + P Rᶜ = 1 :=
        (measure_add_measure_compl measurableSet_closedBall).trans measure_univ
      rw [h1] at hsum
      exact hRc_pos.ne' (nonpos_iff_eq_zero.mp
        ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hsum.le)))
    simpa [ρ, Measure.real] using
      (ENNReal.toReal_lt_toReal (measure_ne_top P R) ENNReal.one_ne_top).mpr hPR_lt1
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ_pos, hρ_lt1⟩
  refine ⟨hρ_mem, ?_⟩
  have hQn_eq : ∀ (n : ℕ), n ≠ 0 → ∀ ω : EuclideanSpace ℝ (Fin 2),
      ((gaussianWitnessPosterior θ₀ n ω : Measure (EuclideanSpace ℝ (Fin 2))).map
        (fun θ ↦ √(n : ℝ) • (θ - gaussianWitnessEstimator θ₀ n ω))) = P := fun n hn ω ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [gaussianWitnessPosterior_of_ne_zero hn]
    have hpsd : (((n : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (inv_nonneg.mpr hn_pos.le)
    let L : Matrix (Fin 2) (Fin 2) ℝ := √(n : ℝ) • 1
    let c : EuclideanSpace ℝ (Fin 2) := -(√(n : ℝ) • gaussianWitnessEstimator θ₀ n ω)
    have hfun : (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        √(n : ℝ) • (θ - gaussianWitnessEstimator θ₀ n ω)) = fun θ ↦ L.toEuclideanLin θ + c := by
      ext θ i; simp [L, c, sub_eq_add_neg]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ hpsd L c]
    have hmean : L.toEuclideanLin (gaussianWitnessEstimator θ₀ n ω) + c = 0 := by ext i; simp [L, c]
    have hsq : √(n : ℝ) * ((n : ℝ)⁻¹ * √(n : ℝ)) = 1 := by
      rw [mul_left_comm, ← sq, Real.sq_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
    rw [hmean, show L * ((n : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * L.transpose = 1 by
      simp [L, smul_smul, hsq], multivariateGaussian_zero_one]
  have hRn_eq : ∀ (n : ℕ), n ≠ 0 → ∀ ω : EuclideanSpace ℝ (Fin 2),
      (fun θ ↦ √(n : ℝ) • (θ - gaussianWitnessEstimator θ₀ n ω)) ''
        gaussianWitnessCredibleSet θ₀ n ω = R := fun n hn ω ↦ by
    have hc_pos : 0 < √(n : ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    let e := rescaleEquiv hc_pos.ne' (gaussianWitnessEstimator θ₀ n ω)
    ext x; refine ⟨?_, fun hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩⟩
    · rintro ⟨θ, hθ, rfl⟩
      rw [gaussianWitnessCredibleSet_of_ne_zero hn, Metric.mem_closedBall, dist_eq_norm] at hθ
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_mul_of_nonneg_left hθ hc_pos.le).trans_eq (mul_inv_cancel₀ hc_pos.ne')
    · rw [gaussianWitnessCredibleSet_of_ne_zero hn, Metric.mem_closedBall, dist_eq_norm]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [show e.symm x - gaussianWitnessEstimator θ₀ n ω = (√(n : ℝ))⁻¹ • x by
        simp [e, rescaleEquiv], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc_pos.le)).trans_eq (mul_one _)
  have hS_conv : ∀ n ω, Convex ℝ (gaussianWitnessCredibleSet θ₀ n ω) := fun n ω ↦ by
    by_cases hn : n = 0 <;> simp [gaussianWitnessCredibleSet_def, hn, convex_closedBall]
  have hS_meas : ∀ n ω, MeasurableSet (gaussianWitnessCredibleSet θ₀ n ω) := fun n ω ↦ by
    by_cases hn : n = 0 <;> simp [gaussianWitnessCredibleSet_def, hn, measurableSet_closedBall]
  have hθ₀_meas : ∀ n, MeasurableSet {ω | θ₀ ∈ gaussianWitnessCredibleSet θ₀ n ω} := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; exact (show {ω | θ₀ ∈ gaussianWitnessCredibleSet θ₀ 0 ω} = Set.univ by
        ext ω; simp [gaussianWitnessCredibleSet_def]) ▸ MeasurableSet.univ
    · simp only [gaussianWitnessCredibleSet_of_ne_zero hn, gaussianWitnessEstimator_of_ne_zero hn,
        Metric.mem_closedBall]
      exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hPi_lim : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (gaussianWitnessPosterior θ₀ n ω : Measure (EuclideanSpace ℝ (Fin 2))).real
        (gaussianWitnessCredibleSet θ₀ n ω)) atTop (𝓝 ρ) :=
    Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <|
      (eventually_ne_atTop 0).mono fun n hn ↦ by
        dsimp only
        let e := rescaleEquiv (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
          (gaussianWitnessEstimator θ₀ n ω)
        have hpost_eq : (gaussianWitnessPosterior θ₀ n ω :
            Measure (EuclideanSpace ℝ (Fin 2))).real (gaussianWitnessCredibleSet θ₀ n ω) =
            ((gaussianWitnessPosterior θ₀ n ω : Measure (EuclideanSpace ℝ (Fin 2))).map e).real
              (e '' gaussianWitnessCredibleSet θ₀ n ω) := by
          simp only [Measure.real, Measure.map_apply e.measurable
            (e.measurableSet_image.mpr (hS_meas n ω)), e.injective.preimage_image]
        rw [hpost_eq, show (gaussianWitnessPosterior θ₀ n ω :
            Measure (EuclideanSpace ℝ (Fin 2))).map e = P from hQn_eq n hn ω,
          show e '' gaussianWitnessCredibleSet θ₀ n ω = R from hRn_eq n hn ω]
  have hθ_dist : TendstoInDistribution
      (fun (n : ℕ) ω ↦ -(√(n : ℝ) • (gaussianWitnessEstimator θ₀ n ω - θ₀))) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P) P := by
    refine ⟨fun n ↦ ?_, measurable_id.aemeasurable, tendsto_const_nhds.congr' ?_⟩
    · by_cases hn : n = 0
      · subst hn; simp only [gaussianWitnessEstimator_zero, sub_self, smul_zero, neg_zero]
        exact aemeasurable_const
      · simp only [gaussianWitnessEstimator_of_ne_zero hn]; fun_prop
    · filter_upwards [eventually_ne_atTop 0] with n hn
      ext1; simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
      have hid : (fun ω : EuclideanSpace ℝ (Fin 2) ↦
          -(√(n : ℝ) • (gaussianWitnessEstimator θ₀ n ω - θ₀))) = id := by
        ext ω i; simp [gaussianWitnessEstimator_of_ne_zero hn, smul_smul,
          mul_inv_cancel₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne']
      simp [hid]
  have hQ_tv : ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
      tvDist ((gaussianWitnessPosterior θ₀ n ω : Measure (EuclideanSpace ℝ (Fin 2))).map
        (fun θ ↦ √(n : ℝ) • (θ - gaussianWitnessEstimator θ₀ n ω))) P) atTop (𝓝 0) :=
    Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <|
      (eventually_ne_atTop 0).mono fun n hn ↦ by dsimp only; rw [hQn_eq n hn ω, tvDist_self]
  have hR_lim : ∀ᵐ ω ∂P, TendstoIndicator
      (fun (n : ℕ) ↦ (fun θ ↦ √(n : ℝ) • (θ - gaussianWitnessEstimator θ₀ n ω)) ''
        gaussianWitnessCredibleSet θ₀ n ω) R :=
    Eventually.of_forall fun ω ↦ tendstoIndicator_iff_eventually_iff.mpr fun x ↦
      (eventually_ne_atTop 0).mono fun n hn ↦ by rw [hRn_eq n hn ω]
  have hP_ac : P ≪ volume := by
    dsimp [P]; rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _
  exact tendsto_coverage_generalizedPosterior hS_conv hS_meas hθ₀_meas hρ_mem hPi_lim hθ_dist hQ_tv
    hR_lim (hP_ac ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).addHaar_frontier volume))
    (lt_of_lt_of_le (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall))
    isBounded_closedBall.measure_lt_top
end GaussianWitness
end Papers.arxiv_1907_09611
