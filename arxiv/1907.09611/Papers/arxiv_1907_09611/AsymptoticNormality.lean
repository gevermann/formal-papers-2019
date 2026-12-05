module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1907_09611.BernsteinVonMises
public import Papers.arxiv_1907_09611.DerivativeConvergence
public import Papers.arxiv_1907_09611.ExponentialFamilies

import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete asymptotic normality, Laplace approximation, and concentration (`theorem:altogether`)

This module formalizes the concrete sufficient conditions (`theorem:altogether`) for generalized
posterior concentration, Laplace approximation, and asymptotic normality in `ℝ^D` from Jeffrey W.
Miller, *Asymptotic normality, concentration, and coverage of generalized posteriors*
(`arXiv:1907.09611`, v2), together with their exponential-family specialization and planar
Rademacher witness, under standard Lean axioms.

## Main declarations
* `AltogetherAsymptotics`, `altogetherAsymptotics_iff`: bundled asymptotic normality, Laplace
  approximation, and posterior concentration conclusion of `theorem:altogether`.
* `altogether_liminf_of_convex`: implication `2 ⇒ 1` showing that segmentwise convexity and a
  stationary positive-definite Hessian at `θ₀` yield a compact neighborhood `K ⊆ E` with strict
  minimum of `f` and an exterior `liminf` lower-bound gap on `Θ \ K`.
* `altogether_of_liminf`, `altogether`, `altogether_of_convex`: concrete asymptotic normality,
  Laplace approximation, and posterior concentration theorems on arbitrary bounded open sets
  `E ⊆ Θ` (not assumed convex) under either compact exterior separation or convexity.
* `expFamily_bvm_laplace_and_concentration`: almost sure Laplace approximation, `L¹` and total
  variation asymptotic normality, and ball concentration for natural exponential families.
* `rademacherExpFamily_altogether_witness`: joint non-vacuity witness on `ℝ²` combining
  `rademacherExpFamily_witness` with a standard Gaussian Lebesgue prior.

## Source correspondence
* `section:BVM`, `section:BVM-proof` (`arXiv:1907.09611v2`).
* `theorem:altogether` — `altogether_liminf_of_convex`, `altogether_of_liminf`, `altogether`,
  `altogether_of_convex`.
* `section:exponential-families` (`theorem:expfams`) — `expFamily_bvm_laplace_and_concentration`,
  `rademacherExpFamily_altogether_witness`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_1907_09611

/-! ### 1. Convexity implies the compact exterior `liminf` condition (`2 ⇒ 1`) -/

section ConvexToLiminf

/-- Implication `2 ⇒ 1` of `theorem:altogether`: on an open bounded neighborhood `E ⊆ Θ` (`θ₀ ∈ E`),
if `f_n` are `C³` on `E` with uniformly bounded third derivatives, `f_n → f` pointwise on `Θ`,
each `f_n` is segmentwise convex on `Θ`, `coordGradient f θ₀ = 0`, and `(coordHessian f θ₀).PosDef`,
then there is a compact neighborhood `K ⊆ E` of `θ₀` (`θ₀ ∈ interior K`) on which `f` has a strict
minimum at `θ₀` and `(f θ₀ : EReal) < liminf_n ⨅ θ ∈ Θ \ K, (f_n n θ : EReal)`. -/
theorem altogether_liminf_of_convex {D : ℕ} {Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_sub : E ⊆ Θ) (hE_open : IsOpen E) (hE_bdd : Bornology.IsBounded E)
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀ : θ₀ ∈ E)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_cd : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_lim : ∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hH₀_pos : (coordHessian f θ₀).PosDef)
    (hf3 : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (f_n n) θ ≤ C)
    (hf_conv : ∀ n, SegmentConvexOn Θ (f_n n)) (hf_grad₀ : coordGradient f θ₀ = 0) :
    ∃ K ⊆ E, IsCompact K ∧ θ₀ ∈ interior K ∧ (∀ θ ∈ K, θ ≠ θ₀ → f θ₀ < f θ) ∧
      (f θ₀ : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ Θ \ K, (f_n n θ : EReal)) atTop := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hE_open θ₀ hθ₀
  set E' : Set (EuclideanSpace ℝ (Fin D)) := Metric.ball θ₀ r
  have hE'_Θ : E' ⊆ Θ := hr_sub.trans hE_sub
  have hE'_open : IsOpen E' := Metric.isOpen_ball
  have hE'_conv : Convex ℝ E' := convex_ball θ₀ r
  have hE'_bdd : Bornology.IsBounded E' := hE_bdd.subset hr_sub
  have hθ₀' : θ₀ ∈ E' := Metric.mem_ball_self hr_pos
  have hf_cd' : ∀ n, ContDiffOn ℝ 3 (f_n n) E' := fun n ↦ (hf_cd n).mono hr_sub
  have hcvg' : ∀ θ ∈ E', Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)) :=
    fun θ hθ ↦ hf_lim θ (hE'_Θ hθ)
  obtain ⟨C, hC⟩ := hf3
  have hf_c2' : ContDiffOn ℝ 2 f E' :=
    (regular_convergence_coord_of_contDiffOn_three hE'_open hE'_conv hE'_bdd hf_cd' hcvg'
      ⟨C, fun n θ hθ ↦ hC n θ (hr_sub hθ)⟩).1
  have hf_c2_at : ContDiffAt ℝ 2 f θ₀ := hf_c2'.contDiffAt (hE'_open.mem_nhds hθ₀')
  have hf_fderiv₀ : fderiv ℝ f θ₀ = 0 := (coordGradient_eq_zero_iff f θ₀).mp hf_grad₀
  have hH₀_pos' : (Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀).PosDef := by
    simpa only [← coordHessian_def] using hH₀_pos
  have hmin_E' : ∀ θ ∈ E', θ ≠ θ₀ → f θ₀ < f θ :=
    strictMin_of_segmentConvexOn_tendsto_of_posDef hE'_Θ hE'_conv hE'_open hθ₀' hf_conv hcvg'
      hf_c2_at hf_fderiv₀ hH₀_pos'
  set K : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall θ₀ (r / 2)
  have hK_E' : K ⊆ E' := Metric.closedBall_subset_ball (half_lt_self hr_pos)
  have hball_liminf : (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ Θ \ Metric.ball θ₀ (r / 2), (f_n n θ : EReal)) atTop :=
    liminf_iInf_compl_ball_gt_of_segmentConvexOn_tendsto hE'_Θ hE'_conv hE'_open hθ₀' hf_conv
      hcvg' hmin_E' (half_pos hr_pos)
  refine ⟨K, hK_E'.trans hr_sub, isCompact_closedBall θ₀ (r / 2),
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (half_pos hr_pos)),
    fun θ hθ hne ↦ hmin_E' θ (hK_E' hθ) hne, ?_⟩
  obtain ⟨β, hβ_pos, hβ_ev⟩ := coe_lt_liminf_biInf_iff.mp hball_liminf
  refine coe_lt_liminf_biInf_iff.mpr ⟨β, hβ_pos, hβ_ev.mono fun n hn θ hθ ↦ ?_⟩
  exact hn θ ⟨hθ.1, fun hm ↦ hθ.2 (Metric.ball_subset_closedBall hm)⟩

end ConvexToLiminf

/-! ### 2. Concrete asymptotic normality, Laplace approximation, and concentration -/

section AltogetherProof

private lemma exists_stationary_on_ball_of_strictMin {D : ℕ}
    {E' K : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : EuclideanSpace ℝ (Fin D)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hE'_eq : E' = Metric.ball θ₀ r₀) (hcb_K : Metric.closedBall θ₀ r₀ ⊆ K)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_cd : ∀ n, ContDiffOn ℝ 3 (f_n n) E')
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_contK : ContinuousOn f K)
    (hf_unifK : TendstoUniformlyOn f_n f atTop K)
    (hf_lim₀ : Tendsto (fun n ↦ f_n n θ₀) atTop (𝓝 (f θ₀)))
    (hf_minK : ∀ θ ∈ K, θ ≠ θ₀ → f θ₀ < f θ)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ r₀ / 2) :
    ∀ᶠ n in atTop, ∃ z ∈ Metric.ball θ₀ ε, z ∈ E' ∧ coordGradient (f_n n) z = 0 := by
  have hε_lt : ε < r₀ := hε_le.trans_lt (half_lt_self hr₀)
  have hcb_E' : Metric.closedBall θ₀ ε ⊆ E' := by
    rw [hE'_eq]; exact Metric.closedBall_subset_ball hε_lt
  have hball_E' : Metric.ball θ₀ ε ⊆ E' := Metric.ball_subset_closedBall.trans hcb_E'
  have hmin_at_ball : ∀ n, ∃ z ∈ Metric.closedBall θ₀ ε,
      ∀ y ∈ Metric.closedBall θ₀ ε, f_n n z ≤ f_n n y := fun n ↦ by
    have hf_cont_cb : ContinuousOn (f_n n) (Metric.closedBall θ₀ ε) :=
      ((hf_cd n).continuousOn).mono hcb_E'
    exact (isCompact_closedBall θ₀ ε).exists_isMinOn ⟨θ₀, Metric.mem_closedBall_self hε_pos.le⟩
      hf_cont_cb
  have havoid : ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall θ₀ ε,
      (∀ y ∈ Metric.closedBall θ₀ ε, f_n n z ≤ f_n n y) → z ∈ Metric.ball θ₀ ε := by
    by_cases hS : (Metric.sphere θ₀ ε).Nonempty
    · have hS_K : Metric.sphere θ₀ ε ⊆ K :=
        Metric.sphere_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall hε_lt.le).trans hcb_K)
      obtain ⟨s₀, hs₀_S, hs₀_min⟩ :=
        (isCompact_sphere θ₀ ε).exists_isMinOn hS (hf_contK.mono hS_K)
      have hs₀_ne : s₀ ≠ θ₀ := fun heq ↦ by
        have hd : dist s₀ θ₀ = ε := hs₀_S
        rw [heq, dist_self] at hd; linarith
      set η : ℝ := f s₀ - f θ₀
      have hη_pos : 0 < η := sub_pos.mpr (hf_minK s₀ (hS_K hs₀_S) hs₀_ne)
      filter_upwards [Metric.tendsto_nhds.mp hf_lim₀ (η / 3) (by positivity),
        Metric.tendstoUniformlyOn_iff.mp hf_unifK (η / 3) (by positivity)]
        with n hn₀ hnK z hz hz_min
      have hz_ne_sphere : z ∉ Metric.sphere θ₀ ε := fun hz_S ↦ by
        have h0_lt : f_n n θ₀ < f θ₀ + η / 3 := by
          rw [Real.dist_eq] at hn₀; linarith [(abs_lt.mp hn₀).2]
        have hs_gt : f z - η / 3 < f_n n z := by
          have hd := hnK z (hS_K hz_S)
          rw [Real.dist_eq, abs_sub_comm] at hd; linarith [(abs_lt.mp hd).1]
        have hfs_le : f s₀ ≤ f z := hs₀_min hz_S
        have hmin0 : f_n n z ≤ f_n n θ₀ := hz_min θ₀ (Metric.mem_closedBall_self hε_pos.le)
        linarith
      rw [Metric.mem_ball]
      exact lt_of_le_of_ne (Metric.mem_closedBall.mp hz) fun heq ↦ hz_ne_sphere heq
    · refine Filter.Eventually.of_forall fun n z hz _ ↦ ?_
      rw [Metric.mem_ball]
      exact lt_of_le_of_ne (Metric.mem_closedBall.mp hz) fun heq ↦ hS ⟨z, heq⟩
  filter_upwards [havoid] with n hnav
  obtain ⟨z, hz_cb, hz_min⟩ := hmin_at_ball n
  have hz_ball : z ∈ Metric.ball θ₀ ε := hnav z hz_cb hz_min
  have hz_E' : z ∈ E' := hball_E' hz_ball
  have hf_diff : DifferentiableOn ℝ (f_n n) (Metric.ball θ₀ ε) :=
    ((hf_cd n).differentiableOn (by norm_num)).mono hball_E'
  have hgrad := (coordGradient_eq_zero_of_isMinOn_open Metric.isOpen_ball hf_diff hz_ball
    fun y hy ↦ hz_min y (Metric.ball_subset_closedBall hy)).2.1
  exact ⟨z, hz_ball, hz_E', hgrad⟩

private def monotoneThreshold (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | k + 1 => max (monotoneThreshold N k + 1) (N (k + 1))

private lemma exists_seq_tendsto_coordGradient_zero {D : ℕ}
    {E' K : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : EuclideanSpace ℝ (Fin D)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hE'_eq : E' = Metric.ball θ₀ r₀) (hcb_K : Metric.closedBall θ₀ r₀ ⊆ K)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_cd : ∀ n, ContDiffOn ℝ 3 (f_n n) E')
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_contK : ContinuousOn f K)
    (hf_unifK : TendstoUniformlyOn f_n f atTop K)
    (hf_lim₀ : Tendsto (fun n ↦ f_n n θ₀) atTop (𝓝 (f θ₀)))
    (hf_minK : ∀ θ ∈ K, θ ≠ θ₀ → f θ₀ < f θ) :
    ∃ θ_n : ℕ → EuclideanSpace ℝ (Fin D),
      Tendsto θ_n atTop (𝓝 θ₀) ∧
        ∀ᶠ n in atTop, θ_n n ∈ E' ∧ coordGradient (f_n n) (θ_n n) = 0 := by
  let ε : ℕ → ℝ := fun k ↦ (r₀ / 2) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_le : ∀ k, ε k ≤ r₀ / 2 := fun k ↦
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ z ∈ Metric.ball θ₀ (ε k), z ∈ E' ∧ coordGradient (f_n n) z = 0 := fun k ↦
    eventually_atTop.mp (exists_stationary_on_ball_of_strictMin hr₀ hE'_eq hcb_K hf_cd hf_contK
      hf_unifK hf_lim₀ hf_minK (hε_pos k) (hε_le k))
  choose N hN using hN_ex
  let M : ℕ → ℕ := monotoneThreshold N
  have hM_step : ∀ k, M k < M (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ hM_step
  have hN_le_M : ∀ k, N k ≤ M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let S : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter (fun k ↦ M k ≤ n)
  have hS_ne : ∀ {n : ℕ}, M 0 ≤ n → (S n).Nonempty := fun {n} hn ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩⟩
  let idx : ℕ → ℕ := fun n ↦ if h : M 0 ≤ n then (S n).max' (hS_ne h) else 0
  have hidx_lim : Tendsto idx atTop (atTop : Filter ℕ) :=
    Filter.tendsto_atTop.mpr fun K₀ ↦ Filter.eventually_atTop.mpr ⟨M K₀, fun n hn ↦ by
      have hM0 : M 0 ≤ n := (hM_strict.monotone (Nat.zero_le K₀)).trans hn
      have hK₀_mem : K₀ ∈ S n := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hM_strict.id_le K₀).trans hn)), hn⟩
      dsimp only [idx]
      rw [dite_eq_left hM0]
      exact Finset.le_max' (S n) K₀ hK₀_mem⟩
  have hpick : ∀ n : ℕ, M 0 ≤ n →
      ∃ z ∈ Metric.ball θ₀ (ε (idx n)), z ∈ E' ∧ coordGradient (f_n n) z = 0 := fun n hn ↦ by
    have hmem : idx n ∈ S n := by
      dsimp only [idx]
      rw [dite_eq_left hn]
      exact Finset.max'_mem (S n) (hS_ne hn)
    exact hN (idx n) n ((hN_le_M (idx n)).trans (Finset.mem_filter.mp hmem).2)
  let θ_n : ℕ → EuclideanSpace ℝ (Fin D) :=
    fun n ↦ if h : M 0 ≤ n then Classical.choose (hpick n h) else θ₀
  refine ⟨θ_n, Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (M 0),
      Metric.tendsto_nhds.mp (hε_lim.comp hidx_lim) δ hδ] with n hn hε_lt
    have hspec := Classical.choose_spec (hpick n hn)
    have hθ_eq : θ_n n = Classical.choose (hpick n hn) := dite_eq_left hn
    rw [hθ_eq]
    have hdist_lt : dist (Classical.choose (hpick n hn)) θ₀ < ε (idx n) := hspec.1
    have hε_nonneg : 0 ≤ ε (idx n) := (hε_pos (idx n)).le
    have hε_abs : ε (idx n) < δ := by simpa [Real.dist_eq, abs_of_nonneg hε_nonneg] using hε_lt
    exact hdist_lt.trans hε_abs
  · filter_upwards [eventually_ge_atTop (M 0)] with n hn
    have hspec := Classical.choose_spec (hpick n hn)
    have hθ_eq : θ_n n = Classical.choose (hpick n hn) := dite_eq_left hn
    rw [hθ_eq]; exact hspec.2

private lemma liminf_f_ext_compl_ball_pos {D : ℕ}
    {Θ K : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hK_cpt : IsCompact K)
    {f_n f_ext : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_ext_mem : ∀ n, ∀ θ ∈ Θ, f_ext n θ = f_n n θ)
    (hf_ext_notMem : ∀ n, ∀ θ ∉ Θ, f_ext n θ = f θ₀ + 1)
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} (hθ_n_lim : Tendsto θ_n atTop (𝓝 θ₀))
    (hf_ext_lim : Tendsto (fun n ↦ f_ext n (θ_n n)) atTop (𝓝 (f θ₀)))
    (hf_contK : ContinuousOn f K) (hf_unifK : TendstoUniformlyOn f_n f atTop K)
    (hf_minK : ∀ θ ∈ K, θ ≠ θ₀ → f θ₀ < f θ)
    (hmin_compl : (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ Θ \ K, (f_n n θ : EReal)) atTop) :
    ∀ ε > 0, (0 : EReal) < Filter.liminf (fun n ↦
      ⨅ θ ∈ (Metric.ball (θ_n n) ε)ᶜ, ((f_ext n θ - f_ext n (θ_n n) : ℝ) : EReal)) atTop := by
  intro ε hε
  obtain ⟨β₃, hβ₃_pos, hβ₃_ev⟩ := coe_lt_liminf_biInf_iff.mp hmin_compl
  set S : Set (EuclideanSpace ℝ (Fin D)) := K \ Metric.ball θ₀ (ε / 2)
  have hS_gap : ∃ β₂ : ℝ, 0 < β₂ ∧ ∀ᶠ n in atTop, ∀ θ ∈ S, f θ₀ + β₂ ≤ f_n n θ := by
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · exact ⟨1, zero_lt_one, Filter.Eventually.of_forall fun _ θ hθ ↦ by simp [hS_empty] at hθ⟩
    · obtain ⟨θ_min, hθ_min_S, hθ_min_isMin⟩ :=
        (hK_cpt.diff Metric.isOpen_ball).exists_isMinOn hS_ne (hf_contK.mono sdiff_subset)
      have hθ_min_ne : θ_min ≠ θ₀ := fun heq ↦
        hθ_min_S.2 (by simpa [heq] using half_pos hε)
      set α : ℝ := f θ_min - f θ₀
      have hα_pos : 0 < α := sub_pos.mpr (hf_minK θ_min hθ_min_S.1 hθ_min_ne)
      refine ⟨α / 2, half_pos hα_pos, ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf_unifK (α / 2) (half_pos hα_pos)]
        with n hn θ hθ
      have hd : |f_n n θ - f θ| < α / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using hn θ hθ.1
      linarith [(abs_lt.mp hd).1, (show f θ_min ≤ f θ from hθ_min_isMin hθ)]
  obtain ⟨β₂, hβ₂_pos, hβ₂_ev⟩ := hS_gap
  set β : ℝ := min (1 / 2) (min (β₂ / 2) (β₃ / 2))
  have hβ_pos : 0 < β := lt_min (by norm_num) (lt_min (half_pos hβ₂_pos) (half_pos hβ₃_pos))
  have hev_gap : ∀ᶠ n in atTop, ∀ θ ∈ (Metric.ball (θ_n n) ε)ᶜ,
      β ≤ f_ext n θ - f_ext n (θ_n n) := by
    filter_upwards [Metric.tendsto_nhds.mp hθ_n_lim (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp hf_ext_lim β (hβ_pos), hβ₂_ev, hβ₃_ev]
      with n hθ_dist hval_dist hn₂ hn₃ θ hθ_out
    have hf_ext_upper : f_ext n (θ_n n) < f θ₀ + β := by
      rw [Real.dist_eq] at hval_dist; linarith [(abs_lt.mp hval_dist).2]
    have hθ_out_half : θ ∉ Metric.ball θ₀ (ε / 2) := fun hmem ↦ hθ_out <| by
      rw [Metric.mem_ball] at hmem ⊢
      linarith [dist_triangle θ θ₀ (θ_n n), dist_comm θ₀ (θ_n n)]
    by_cases hθΘ : θ ∈ Θ
    · rw [hf_ext_mem n θ hθΘ]
      by_cases hθK : θ ∈ K
      · have h2 := hn₂ θ ⟨hθK, hθ_out_half⟩
        have hle : β ≤ β₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · have h3 := hn₃ θ ⟨hθΘ, hθK⟩
        have hle : β ≤ β₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
    · rw [hf_ext_notMem n θ hθΘ]
      have hle : β ≤ 1 / 2 := min_le_left _ _
      linarith
  have hle_liminf : (β : EReal) ≤ Filter.liminf (fun n ↦
      ⨅ θ ∈ (Metric.ball (θ_n n) ε)ᶜ, ((f_ext n θ - f_ext n (θ_n n) : ℝ) : EReal)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) (hev_gap.mono fun n hn ↦ ?_)
    exact le_iInf₂ fun θ hθ ↦ EReal.coe_le_coe_iff.mpr (hn θ hθ)
  exact (EReal.coe_lt_coe_iff.mpr hβ_pos).trans_le hle_liminf

private lemma withDensity_indicator_ofReal_eq_restrict {D : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin D))} (hΘ_meas : MeasurableSet Θ)
    (π : EuclideanSpace ℝ (Fin D) → ℝ) :
    volume.withDensity (fun θ ↦ ENNReal.ofReal (Θ.indicator π θ)) =
      (volume.restrict Θ).withDensity (fun θ ↦ ENNReal.ofReal (π θ)) := by
  have hind : (fun θ ↦ ENNReal.ofReal (Θ.indicator π θ)) =
      Θ.indicator (fun θ ↦ ENNReal.ofReal (π θ)) := funext fun θ ↦ by
    by_cases h : θ ∈ Θ <;> simp [h]
  rw [hind, withDensity_indicator hΘ_meas]

private lemma ae_mem_withDensity_restrict {D : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin D))} (hΘ_meas : MeasurableSet Θ)
    (π : EuclideanSpace ℝ (Fin D) → ℝ) :
    ∀ᵐ θ ∂((volume.restrict Θ).withDensity (fun θ ↦ ENNReal.ofReal (π θ))), θ ∈ Θ := by
  refine ae_iff.mpr ?_
  change ((volume.restrict Θ).withDensity fun θ ↦ ENNReal.ofReal (π θ)) Θᶜ = 0
  rw [withDensity_apply _ hΘ_meas.compl, Measure.restrict_restrict hΘ_meas.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

end AltogetherProof

/-! ### 3. Main theorem (`theorem:altogether`) and convex convenience wrapper -/

section AltogetherMain

/-- Joint conclusion of `theorem:altogether`: existence of a sequence `θ_n → θ₀` of eventually
interior stationary points of `f_n` with `f_n(θ_n) → f(θ₀)`, normalizable posterior densities,
ball concentration around `θ₀`, Laplace approximation of the marginal likelihood, and `L¹`/`tvDist`
asymptotic normality with covariance `(coordHessian f θ₀)⁻¹`. -/
def AltogetherAsymptotics {D : ℕ} (Θ E : Set (EuclideanSpace ℝ (Fin D)))
    (θ₀ : EuclideanSpace ℝ (Fin D)) (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  let μ : Measure (EuclideanSpace ℝ (Fin D)) :=
    (volume.restrict Θ).withDensity (fun θ ↦ ENNReal.ofReal (π θ))
  let H₀ : Matrix (Fin D) (Fin D) ℝ := coordHessian f θ₀
  ∃ θ_n : ℕ → EuclideanSpace ℝ (Fin D),
    Tendsto θ_n atTop (𝓝 θ₀) ∧
      (∀ᶠ n in atTop, θ_n n ∈ E ∧ coordGradient (f_n n) (θ_n n) = 0) ∧
      Tendsto (fun n ↦ f_n n (θ_n n)) atTop (𝓝 (f θ₀)) ∧
      (∀ᶠ n : ℕ in atTop,
        0 < ∫ θ in Θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ ∧
          IntegrableOn (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) Θ volume ∧
          posteriorPartitionLIntegral μ f_n n < ∞) ∧
      (∀ ε > 0, Tendsto (fun n ↦
        ∫ θ in Metric.ball θ₀ ε, posteriorDensity (Θ.indicator π) f_n n θ) atTop (𝓝 1)) ∧
      (∀ ε > 0, Tendsto (fun n ↦
        (generalizedPosteriorMeasure μ f_n n).real (Metric.ball θ₀ ε)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ (∫ θ in Θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) /
        ((Real.exp (-(n : ℝ) * f_n n (θ_n n)) * π θ₀ / |H₀.det| ^ (1 / 2 : ℝ)) *
          (2 * Real.pi / (n : ℝ)) ^ ((D : ℝ) / 2))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity (Θ.indicator π) f_n θ_n n x -
        TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ tvDist
        ((generalizedPosteriorMeasure μ f_n n).map (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
        (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0)

theorem altogetherAsymptotics_iff {D : ℕ} (Θ E : Set (EuclideanSpace ℝ (Fin D)))
    (θ₀ : EuclideanSpace ℝ (Fin D)) (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    AltogetherAsymptotics Θ E θ₀ π f_n f ↔
      let μ : Measure (EuclideanSpace ℝ (Fin D)) :=
        (volume.restrict Θ).withDensity (fun θ ↦ ENNReal.ofReal (π θ))
      let H₀ : Matrix (Fin D) (Fin D) ℝ := coordHessian f θ₀
      ∃ θ_n : ℕ → EuclideanSpace ℝ (Fin D),
        Tendsto θ_n atTop (𝓝 θ₀) ∧
          (∀ᶠ n in atTop, θ_n n ∈ E ∧ coordGradient (f_n n) (θ_n n) = 0) ∧
          Tendsto (fun n ↦ f_n n (θ_n n)) atTop (𝓝 (f θ₀)) ∧
          (∀ᶠ n : ℕ in atTop,
            0 < ∫ θ in Θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ ∧
              IntegrableOn (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) Θ volume ∧
              posteriorPartitionLIntegral μ f_n n < ∞) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            ∫ θ in Metric.ball θ₀ ε, posteriorDensity (Θ.indicator π) f_n n θ) atTop (𝓝 1)) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            (generalizedPosteriorMeasure μ f_n n).real (Metric.ball θ₀ ε)) atTop (𝓝 1)) ∧
          Tendsto (fun n : ℕ ↦ (∫ θ in Θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) /
            ((Real.exp (-(n : ℝ) * f_n n (θ_n n)) * π θ₀ / |H₀.det| ^ (1 / 2 : ℝ)) *
              (2 * Real.pi / (n : ℝ)) ^ ((D : ℝ) / 2))) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity (Θ.indicator π) f_n θ_n n x -
            TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ tvDist
            ((generalizedPosteriorMeasure μ f_n n).map (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
            (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0) :=
  Iff.rfl

/-- Case 1 of `theorem:altogether`: on an arbitrary bounded open subset `E ⊆ Θ` (`θ₀ ∈ E`), if
`f_n` are `C³` on `E` with uniformly bounded third derivatives, `f_n → f` pointwise on `Θ`,
`(coordHessian f θ₀).PosDef`, `f` has a strict minimum at `θ₀` on a compact neighborhood `K ⊆ E`,
and `(f θ₀ : EReal) < liminf_n ⨅ θ ∈ Θ \ K, (f_n n θ : EReal)`, then there exists `θ_n → θ₀`
with eventually vanishing gradients `coordGradient (f_n n) (θ_n n) = 0` and `f_n n (θ_n n) → f θ₀`
satisfying posterior concentration, the Laplace approximation, and `L¹`/`tvDist` asymptotic
normality with limit `multivariateGaussian 0 (coordHessian f θ₀)⁻¹`. -/
theorem altogether_of_liminf {D : ℕ} {Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hΘ_meas : MeasurableSet Θ) (hE_sub : E ⊆ Θ) (hE_open : IsOpen E)
    (hE_bdd : Bornology.IsBounded E) {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀ : θ₀ ∈ E)
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ ∈ Θ, 0 ≤ π θ) (hπ_int1 : ∫ θ in Θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (f_n n))
    (hf_cd : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_lim : ∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hH₀_pos : (coordHessian f θ₀).PosDef)
    (hf3 : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (f_n n) θ ≤ C)
    (hcase1 : ∃ K ⊆ E, IsCompact K ∧ θ₀ ∈ interior K ∧ (∀ θ ∈ K, θ ≠ θ₀ → f θ₀ < f θ) ∧
      (f θ₀ : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ Θ \ K, (f_n n θ : EReal)) atTop) :
    AltogetherAsymptotics Θ E θ₀ π f_n f := by
  dsimp only [AltogetherAsymptotics]
  let μ : Measure (EuclideanSpace ℝ (Fin D)) :=
    (volume.restrict Θ).withDensity (fun θ ↦ ENNReal.ofReal (π θ))
  let H₀ : Matrix (Fin D) (Fin D) ℝ := coordHessian f θ₀
  obtain ⟨K, hKE, hK_cpt, hθ₀_intK, hf_minK, hmin_compl⟩ := hcase1
  obtain ⟨C, hC⟩ := hf3
  obtain ⟨C_iter, hC_iter⟩ :=
    (exists_frobeniusNormThree_le_iff_iteratedFDeriv hE_open hf_cd).mp ⟨C, hC⟩
  obtain ⟨hf_c2_E, hreg_cpt⟩ := ContDiff.regular_convergence_on_compact_of_isOpen hE_open hf_cd
    (fun θ hθ ↦ hf_lim θ (hE_sub hθ)) ⟨C_iter, hC_iter⟩
  have hf_contK : ContinuousOn f K := (hf_c2_E.continuousOn).mono hKE
  have hf_unifK : TendstoUniformlyOn f_n f atTop K := (hreg_cpt K hKE hK_cpt).1
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀_intK
  set r₀ : ℝ := R / 2
  have hr₀_pos : 0 < r₀ := half_pos hR_pos
  have hcb_intK : Metric.closedBall θ₀ r₀ ⊆ interior K :=
    (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
  have hcb_K : Metric.closedBall θ₀ r₀ ⊆ K := hcb_intK.trans interior_subset
  set E' : Set (EuclideanSpace ℝ (Fin D)) := Metric.ball θ₀ r₀
  have hE'_K : E' ⊆ K := Metric.ball_subset_closedBall.trans hcb_K
  have hE'_E : E' ⊆ E := hE'_K.trans hKE
  have hE'_Θ : E' ⊆ Θ := hE'_E.trans hE_sub
  have hE'_open : IsOpen E' := Metric.isOpen_ball
  have hE'_conv : Convex ℝ E' := convex_ball θ₀ r₀
  have hE'_bdd : Bornology.IsBounded E' := hE_bdd.subset hE'_E
  have hθ₀_E' : θ₀ ∈ E' := Metric.mem_ball_self hr₀_pos
  have hf_cd' : ∀ n, ContDiffOn ℝ 3 (f_n n) E' := fun n ↦ (hf_cd n).mono hE'_E
  have hf_lim' : ∀ θ ∈ E', Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)) :=
    fun θ hθ ↦ hf_lim θ (hE'_Θ hθ)
  have hf3' : ∃ C' : ℝ, ∀ n, ∀ θ ∈ E', frobeniusNormThree (f_n n) θ ≤ C' :=
    ⟨C, fun n θ hθ ↦ hC n θ (hE'_E hθ)⟩
  obtain ⟨_, hunif_E', _, hunif_hess_E', _, _, _⟩ :=
    regular_convergence_coord_of_contDiffOn_three hE'_open hE'_conv hE'_bdd hf_cd' hf_lim' hf3'
  have hH₀_lim : Tendsto (fun n ↦ coordHessian (f_n n) θ₀) atTop (𝓝 H₀) :=
    hunif_hess_E'.tendsto_at hθ₀_E'
  obtain ⟨θ_n, hθ_n_lim, hθ_n_E'_grad⟩ := exists_seq_tendsto_coordGradient_zero hr₀_pos rfl hcb_K
    hf_cd' hf_contK hf_unifK (hf_lim θ₀ (hE_sub hθ₀)) hf_minK
  have hθ_n_fn_lim : Tendsto (fun n ↦ f_n n (θ_n n)) atTop (𝓝 (f θ₀)) := by
    have hdiff_zero : Tendsto (fun n ↦ f_n n (θ_n n) - f (θ_n n)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [hθ_n_E'_grad,
        Metric.tendstoUniformlyOn_iff.mp hunif_E' ε hε] with n hnE' hunif_n
      simpa [Real.dist_eq, abs_sub_comm] using hunif_n (θ_n n) hnE'.1
    have hf_cont_at0 : ContinuousAt f θ₀ :=
      (hf_c2_E.continuousOn).continuousAt (hE_open.mem_nhds hθ₀)
    have hf_lim_θn : Tendsto (fun n ↦ f (θ_n n)) atTop (𝓝 (f θ₀)) :=
      (hf_cont_at0.tendsto).comp hθ_n_lim
    simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hf_lim_θn
  obtain ⟨H_n, r_n, hH_symm, _, hH_lim, hrep_fn, hr_n⟩ :
      ∃ (H_n : ℕ → Matrix (Fin D) (Fin D) ℝ) (r_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ),
        (∀ᶠ n in atTop, (H_n n).IsSymm) ∧ (∀ᶠ n in atTop, (H_n n).PosDef) ∧
          Tendsto H_n atTop (𝓝 H₀) ∧
          (∀ n θ, f_n n θ = f_n n (θ_n n) +
            (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_n n (θ - θ_n n)) ∧
          (∃ ε₀ > 0, ∃ c₀ > 0, ∀ᶠ n in atTop,
            ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀, |r_n n x| ≤ c₀ * ‖x‖ ^ 3) :=
    ⟨fun n ↦ coordHessian (f_n n) (θ_n n),
      fun n x ↦ f_n n (θ_n n + x) - f_n n (θ_n n) -
        (1 / 2 : ℝ) * ⟪x, (coordHessian (f_n n) (θ_n n)).toEuclideanLin x⟫_ℝ,
      quadratic_expansion_of_contDiffOn_three hE'_open hE'_conv hθ₀_E' hf_cd' hθ_n_lim
        hθ_n_E'_grad hH₀_lim hH₀_pos hf3'⟩
  classical
  let π_ext : EuclideanSpace ℝ (Fin D) → ℝ := Θ.indicator π
  let f_ext : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n ↦ Θ.piecewise (f_n n) (fun _ ↦ f θ₀ + 1)
  have hf_ext_mem : ∀ n, ∀ θ ∈ Θ, f_ext n θ = f_n n θ := fun n θ hθ ↦
    Set.piecewise_eq_of_mem _ _ _ hθ
  have hf_ext_notMem : ∀ n, ∀ θ ∉ Θ, f_ext n θ = f θ₀ + 1 := fun n θ hθ ↦
    Set.piecewise_eq_of_notMem _ _ _ hθ
  have hπ_ext_meas : Measurable π_ext := hπ_meas.indicator hΘ_meas
  have hπ_ext_nn : ∀ θ, 0 ≤ π_ext θ := Set.indicator_nonneg fun θ hθ ↦ hπ_nn θ hθ
  have hπ_ext_int1 : ∫ θ, π_ext θ = 1 := by
    dsimp [π_ext]; rw [integral_indicator hΘ_meas, hπ_int1]
  have hπ_ext_cont : ContinuousAt π_ext θ₀ := by
    have hmem_nhds : Θ ∈ 𝓝 θ₀ := Filter.mem_of_superset (hE_open.mem_nhds hθ₀) hE_sub
    exact hπ_cont.congr (Filter.eventually_of_mem hmem_nhds fun θ hθ ↦
      (Set.indicator_of_mem hθ π).symm)
  have hπ_ext_pos : 0 < π_ext θ₀ := by
    simpa [π_ext, Set.indicator_of_mem (hE_sub hθ₀)] using hπ_pos
  have hf_ext_meas : ∀ n, Measurable (f_ext n) :=
    fun n ↦ (hf_meas n).piecewise hΘ_meas measurable_const
  have hf_ext_θn_eq : ∀ᶠ n in atTop, f_ext n (θ_n n) = f_n n (θ_n n) :=
    hθ_n_E'_grad.mono fun n hn ↦ hf_ext_mem n (θ_n n) (hE'_Θ hn.1)
  have hf_ext_lim : Tendsto (fun n ↦ f_ext n (θ_n n)) atTop (𝓝 (f θ₀)) :=
    hθ_n_fn_lim.congr' (hf_ext_θn_eq.mono fun _ h ↦ h.symm)
  let r_ext : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n x ↦
    f_ext n (θ_n n + x) - f_ext n (θ_n n) - (1 / 2 : ℝ) * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ
  have hrep_ext : ∀ᶠ n in atTop, ∀ θ, f_ext n θ = f_ext n (θ_n n) +
      (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_ext n (θ - θ_n n) :=
    Filter.Eventually.of_forall fun n θ ↦ by dsimp [r_ext]; rw [add_sub_cancel]; ring
  obtain ⟨ε₀, hε₀_pos, c₀, hc₀_pos, hr_ev⟩ := hr_n
  have hr_ext : ∃ ε₀' > 0, ∃ c₀' > 0, ∀ᶠ n in atTop,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀', |r_ext n x| ≤ c₀' * ‖x‖ ^ 3 := by
    refine ⟨min ε₀ (r₀ / 2), lt_min hε₀_pos (half_pos hr₀_pos), c₀, hc₀_pos, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp hθ_n_lim (r₀ / 2) (half_pos hr₀_pos),
      hθ_n_E'_grad, hr_ev] with n hθ_half hnE' hr_b x hx
    have hx_ε₀ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀ :=
      Metric.ball_subset_ball (min_le_left _ _) hx
    have hx_half : ‖x‖ < r₀ / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using
        (Metric.ball_subset_ball (min_le_right _ _) hx)
    have hθ_x_E' : θ_n n + x ∈ E' := by
      change θ_n n + x ∈ Metric.ball θ₀ r₀
      rw [Metric.mem_ball, dist_eq_norm, show θ_n n + x - θ₀ = (θ_n n - θ₀) + x by abel]
      have h1 : ‖θ_n n - θ₀‖ < r₀ / 2 := by simpa [dist_eq_norm] using hθ_half
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hre_eq : r_ext n x = r_n n x := by
      dsimp [r_ext]
      rw [hf_ext_mem n (θ_n n + x) (hE'_Θ hθ_x_E'), hf_ext_mem n (θ_n n) (hE'_Θ hnE'.1)]
      have h := hrep_fn n (θ_n n + x)
      simp only [add_sub_cancel_left] at h
      linarith
    rw [hre_eq]; exact hr_b x hx_ε₀
  have hliminf_ext : ∀ ε > 0, (0 : EReal) < Filter.liminf (fun n ↦
      ⨅ θ ∈ (Metric.ball (θ_n n) ε)ᶜ, ((f_ext n θ - f_ext n (θ_n n) : ℝ) : EReal)) atTop :=
    liminf_f_ext_compl_ball_pos hK_cpt hf_ext_mem hf_ext_notMem hθ_n_lim hf_ext_lim hf_contK
      hf_unifK hf_minK hmin_compl
  obtain ⟨hbvm_part, hbvm_conc_dens, hbvm_conc_meas, hbvm_laplace, hbvm_l1, hbvm_tv⟩ :=
    bvm_and_laplace_of_quadratic_expansion hπ_ext_meas hπ_ext_nn hπ_ext_int1 hπ_ext_cont
      hπ_ext_pos hf_ext_meas hθ_n_lim hH_symm hH_lim hH₀_pos hrep_ext hr_ext hliminf_ext
  have hμ_eq : volume.withDensity (fun θ ↦ ENNReal.ofReal (π_ext θ)) = μ :=
    withDensity_indicator_ofReal_eq_restrict hΘ_meas π
  have hμ_ae : ∀ᵐ θ ∂μ, θ ∈ Θ := ae_mem_withDensity_restrict hΘ_meas π
  have hpart_eq : ∀ n, posteriorPartitionLIntegral μ f_ext n =
      posteriorPartitionLIntegral μ f_n n := fun n ↦ by
    rw [posteriorPartitionLIntegral_def, posteriorPartitionLIntegral_def]
    exact lintegral_congr_ae (hμ_ae.mono fun θ hθ ↦ by dsimp only; rw [hf_ext_mem n θ hθ])
  have hpost_eq : ∀ n, generalizedPosteriorMeasure μ f_ext n =
      generalizedPosteriorMeasure μ f_n n := fun n ↦ by
    rw [generalizedPosteriorMeasure_def, generalizedPosteriorMeasure_def, hpart_eq]
    congr 1
    exact withDensity_congr_ae (hμ_ae.mono fun θ hθ ↦ by dsimp only; rw [hf_ext_mem n θ hθ])
  have hind_fn_eq : ∀ (n : ℕ) θ, Real.exp (-(n : ℝ) * f_ext n θ) * π_ext θ =
      Θ.indicator (fun η ↦ Real.exp (-(n : ℝ) * f_n n η) * π η) θ := fun n θ ↦ by
    by_cases hθ : θ ∈ Θ
    · simp [π_ext, hθ, hf_ext_mem n θ hθ]
    · simp [π_ext, hθ]
  have hind_fn_eq' : ∀ (n : ℕ) θ, Real.exp (-(n : ℝ) * f_n n θ) * π_ext θ =
      Θ.indicator (fun η ↦ Real.exp (-(n : ℝ) * f_n n η) * π η) θ := fun n θ ↦ by
    by_cases hθ : θ ∈ Θ
    · simp [π_ext, hθ]
    · simp [π_ext, hθ]
  have hint_eq : ∀ (n : ℕ), ∫ θ, Real.exp (-(n : ℝ) * f_ext n θ) * π_ext θ =
      ∫ θ in Θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ := fun n ↦ by
    simp_rw [hind_fn_eq n]; exact integral_indicator hΘ_meas
  have hint_eq' : ∀ (n : ℕ), ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π_ext θ =
      ∫ θ in Θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ := fun n ↦ by
    simp_rw [hind_fn_eq' n]; exact integral_indicator hΘ_meas
  have hdens_eq : ∀ n θ, posteriorDensity π_ext f_ext n θ =
      posteriorDensity π_ext f_n n θ := fun n θ ↦ by
    rw [posteriorDensity_apply, posteriorDensity_apply, hind_fn_eq, ← hind_fn_eq',
      hint_eq, hint_eq']
  have hrescaled_eq : ∀ n x, rescaledPosteriorDensity π_ext f_ext θ_n n x =
      rescaledPosteriorDensity π_ext f_n θ_n n x := fun n x ↦ by
    rw [rescaledPosteriorDensity_apply, rescaledPosteriorDensity_apply, hdens_eq]
  refine ⟨θ_n, hθ_n_lim, hθ_n_E'_grad.mono fun n hn ↦ ⟨hE'_E hn.1, hn.2⟩,
    hθ_n_fn_lim, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hbvm_part.mono fun n ⟨hpos, hint, hfin⟩ ↦ ?_
    refine ⟨(hint_eq n).symm ▸ hpos, ?_, ?_⟩
    · have hint_ind : Integrable
          (Θ.indicator fun η ↦ Real.exp (-(n : ℝ) * f_n n η) * π η) volume := by
        have heq : (Θ.indicator fun η ↦ Real.exp (-(n : ℝ) * f_n n η) * π η) =
            fun θ ↦ Real.exp (-(n : ℝ) * f_ext n θ) * π_ext θ :=
          funext fun θ ↦ (hind_fn_eq n θ).symm
        rw [heq]; exact hint
      exact (integrable_indicator_iff hΘ_meas).mp hint_ind
    · rwa [hμ_eq, hpart_eq] at hfin
  · intro ε hε
    simpa only [hdens_eq] using hbvm_conc_dens ε hε
  · intro ε hε
    simpa only [hμ_eq, hpost_eq] using hbvm_conc_meas ε hε
  · refine hbvm_laplace.congr' ?_
    filter_upwards [hf_ext_θn_eq] with n hn
    rw [hint_eq n, hn, show π_ext θ₀ = π θ₀ from Set.indicator_of_mem (hE_sub hθ₀) π]
  · simpa only [hrescaled_eq] using hbvm_l1
  · simpa only [hμ_eq, hpost_eq] using hbvm_tv

/-- **Concrete Bernstein–von Mises, Laplace approximation, and concentration
(`theorem:altogether`)**:
on an arbitrary bounded open subset `E ⊆ Θ` (`θ₀ ∈ E`), if `π` is a Lebesgue probability density on
`Θ` continuous and positive at `θ₀`, `f_n` are measurable and `C³` on `E` with uniformly bounded
third derivatives, `f_n → f` pointwise on `Θ`, `(coordHessian f θ₀).PosDef`, and either:
1. `f` attains a strict minimum at `θ₀` on a compact neighborhood `K ⊆ E` with
   `(f θ₀ : EReal) < liminf_n ⨅ θ ∈ Θ \ K, (f_n n θ : EReal)`, or
2. each `f_n` is segmentwise convex on `Θ` and `coordGradient f θ₀ = 0`,
then there exists `θ_n → θ₀` with eventually vanishing gradients `coordGradient (f_n n) (θ_n n) = 0`
and `f_n n (θ_n n) → f θ₀` satisfying posterior concentration, the Laplace approximation, and
`L¹`/`tvDist` asymptotic normality with limit `multivariateGaussian 0 (coordHessian f θ₀)⁻¹`. -/
theorem altogether {D : ℕ} {Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hΘ_meas : MeasurableSet Θ) (hE_sub : E ⊆ Θ) (hE_open : IsOpen E)
    (hE_bdd : Bornology.IsBounded E) {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀ : θ₀ ∈ E)
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ ∈ Θ, 0 ≤ π θ) (hπ_int1 : ∫ θ in Θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (f_n n))
    (hf_cd : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_lim : ∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hH₀_pos : (coordHessian f θ₀).PosDef)
    (hf3 : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (f_n n) θ ≤ C)
    (hcond : (∃ K ⊆ E, IsCompact K ∧ θ₀ ∈ interior K ∧ (∀ θ ∈ K, θ ≠ θ₀ → f θ₀ < f θ) ∧
        (f θ₀ : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ Θ \ K, (f_n n θ : EReal)) atTop) ∨
      ((∀ n, SegmentConvexOn Θ (f_n n)) ∧ coordGradient f θ₀ = 0)) :
    AltogetherAsymptotics Θ E θ₀ π f_n f := by
  rcases hcond with hcase1 | ⟨hf_conv, hf_grad₀⟩
  · exact altogether_of_liminf hΘ_meas hE_sub hE_open hE_bdd hθ₀ hπ_meas hπ_nn hπ_int1
      hπ_cont hπ_pos hf_meas hf_cd hf_lim hH₀_pos hf3 hcase1
  · exact altogether_of_liminf hΘ_meas hE_sub hE_open hE_bdd hθ₀ hπ_meas hπ_nn hπ_int1
      hπ_cont hπ_pos hf_meas hf_cd hf_lim hH₀_pos hf3
      (altogether_liminf_of_convex hE_sub hE_open hE_bdd hθ₀ hf_cd hf_lim hH₀_pos hf3
        hf_conv hf_grad₀)

/-- Convex convenience wrapper for `altogether`, taking `∀ n, ConvexOn ℝ Θ (f_n n)` and
`coordGradient f θ₀ = 0`. -/
theorem altogether_of_convex {D : ℕ} {Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hΘ_meas : MeasurableSet Θ) (hE_sub : E ⊆ Θ) (hE_open : IsOpen E)
    (hE_bdd : Bornology.IsBounded E) {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀ : θ₀ ∈ E)
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ ∈ Θ, 0 ≤ π θ) (hπ_int1 : ∫ θ in Θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (f_n n))
    (hf_cd : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_lim : ∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hH₀_pos : (coordHessian f θ₀).PosDef)
    (hf3 : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (f_n n) θ ≤ C)
    (hf_conv : ∀ n, ConvexOn ℝ Θ (f_n n)) (hf_grad₀ : coordGradient f θ₀ = 0) :
    AltogetherAsymptotics Θ E θ₀ π f_n f :=
  altogether hΘ_meas hE_sub hE_open hE_bdd hθ₀ hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos hf_meas
    hf_cd hf_lim hH₀_pos hf3 (Or.inr ⟨fun n ↦ (hf_conv n).segmentConvexOn, hf_grad₀⟩)

end AltogetherMain

/-! ### 3. Exponential family corollary and planar Rademacher witness -/

section ExponentialFamilyCorollary

/-- **Exponential families Bernstein–von Mises, Laplace, and concentration corollary**: for an
identifiable natural exponential family on an open natural parameter space `Θ = expFamilyDomain ν s`
with i.i.d. observations `Y : ℕ → Ω → 𝒴` matching `∫ s dQ_{θ₀}` at `θ₀ ∈ E` (`closure E ⊆ Θ`),
and any Lebesgue probability density `π` on `Θ` continuous and positive at `θ₀`, almost surely the
empirical posterior exhibits stationary convergence `θ_n → θ₀`, posterior concentration on open
balls around `θ₀`, the Laplace approximation, and `L¹`/`tvDist` asymptotic normality with limit
`multivariateGaussian 0 (coordHessian f θ₀)⁻¹`. -/
theorem expFamily_bvm_laplace_and_concentration
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω] {k : ℕ}
    {ν : Measure 𝒴} {s : 𝒴 → EuclideanSpace ℝ (Fin k)}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → 𝒴}
    {θ₀ : EuclideanSpace ℝ (Fin k)} {E : Set (EuclideanSpace ℝ (Fin k))}
    {π : EuclideanSpace ℝ (Fin k) → ℝ}
    (hs : Measurable s)
    (hℰ_open : IsOpen (expFamilyDomain ν s))
    (hQ_inj : Set.InjOn (expFamilyMeasure ν s) (expFamilyDomain ν s))
    (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hθ₀_E : θ₀ ∈ E)
    (hs_int : Integrable (fun ω ↦ s (Y 0 ω)) P)
    (hmom : ∫ ω, s (Y 0 ω) ∂P = ∫ y, s y ∂(expFamilyMeasure ν s θ₀))
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin k), ∃ r > 0, E = Metric.ball c r)
    (hE_sub : closure E ⊆ expFamilyDomain ν s)
    (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ ∈ expFamilyDomain ν s, 0 ≤ π θ)
    (hπ_int1 : ∫ θ in expFamilyDomain ν s, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀)
    (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics (expFamilyDomain ν s) E θ₀ π
      (fun n θ ↦ expFamilyEmpiricalLoss ν s Y n θ ω)
      (expFamilyPopulationLoss ν s P (Y 0)) := by
  have ⟨c_E, r_E, _, hE_eq⟩ := hE_ball
  have hE_sub_Θ : E ⊆ expFamilyDomain ν s := subset_closure.trans hE_sub
  have hE_open : IsOpen E := hE_eq ▸ Metric.isOpen_ball
  have hE_bdd : Bornology.IsBounded E := hE_eq ▸ Metric.isBounded_ball
  have hθ₀ : θ₀ ∈ expFamilyDomain ν s := hE_sub_Θ hθ₀_E
  filter_upwards [expFamily_satisfies_altogether hs hℰ_open hQ_inj hindep hident hθ₀ hs_int hmom
    hE_ball hE_sub] with ω hω
  rcases hω with ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3⟩
  exact altogether_of_convex hℰ_open.measurableSet hE_sub_Θ hE_open hE_bdd hθ₀_E hπ_meas hπ_nn
    hπ_int1 hπ_cont hπ_pos hmeas hcd hlim hpd hf3 hconv hgrad

/-- **Planar Rademacher exponential-family `theorem:altogether` witness**: instantiates
`expFamily_bvm_laplace_and_concentration` on the two-dimensional Rademacher square family
(`rademacherExpFamily_witness`) with the standard Gaussian Lebesgue prior density
`TauCeti.Probability.multivariateGaussianPDFReal 0 1` (`stdGaussian (EuclideanSpace ℝ (Fin 2))`),
yielding almost sure stationary convergence, ball concentration, Laplace approximation, and
`L¹`/`tvDist` asymptotic normality. -/
theorem rademacherExpFamily_altogether_witness (θ₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) :
    let ν := rademacherSquareMeasure
    let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let Q₀ := mvTilt ν θ₀
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi fun _ : ℕ ↦ Q₀
    let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
    let E := Metric.ball θ₀ r
    let π : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let f_n : (ℕ → EuclideanSpace ℝ (Fin 2)) → ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ω n θ ↦ expFamilyEmpiricalLoss ν s Y n θ ω
    let f := expFamilyPopulationLoss ν s P (Y 0)
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := coordHessian f θ₀
    expFamilyDomain ν s = Set.univ ∧
      IsProbabilityMeasure P ∧
      ∀ᵐ ω ∂P, ∃ θ_n : ℕ → EuclideanSpace ℝ (Fin 2),
        Tendsto θ_n atTop (𝓝 θ₀) ∧
          (∀ᶠ n in atTop, θ_n n ∈ E ∧ coordGradient (f_n ω n) (θ_n n) = 0) ∧
          Tendsto (fun n ↦ f_n ω n (θ_n n)) atTop (𝓝 (f θ₀)) ∧
          (∀ᶠ n : ℕ in atTop,
            0 < ∫ θ, Real.exp (-(n : ℝ) * f_n ω n θ) * π θ ∧
              Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n ω n θ) * π θ) volume ∧
              posteriorPartitionLIntegral μ (f_n ω) n < ∞) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            ∫ θ in Metric.ball θ₀ ε, posteriorDensity π (f_n ω) n θ) atTop (𝓝 1)) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            (generalizedPosteriorMeasure μ (f_n ω) n).real (Metric.ball θ₀ ε)) atTop (𝓝 1)) ∧
          Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp (-(n : ℝ) * f_n ω n θ) * π θ) /
            ((Real.exp (-(n : ℝ) * f_n ω n (θ_n n)) * π θ₀ / |H₀.det| ^ (1 / 2 : ℝ)) *
              (2 * Real.pi / (n : ℝ)) ^ ((2 : ℝ) / 2))) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity π (f_n ω) θ_n n x -
            TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ tvDist
            ((generalizedPosteriorMeasure μ (f_n ω) n).map
              (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
            (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨hdom, hP, hae_wit⟩ := rademacherExpFamily_witness θ₀ hr
  set ν := rademacherSquareMeasure
  set π : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
  have hπ_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      π x = (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
    fun x ↦ by
      dsimp only [π]; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
      have hlin : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (x - 0) = x := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [inv_one, hlin, Matrix.det_one, Real.one_rpow, mul_one, sub_zero,
        real_inner_self_eq_norm_sq]
  have hμ_std : (volume.restrict (expFamilyDomain ν id)).withDensity
      (fun θ ↦ ENNReal.ofReal (π θ)) = stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    rw [hdom, Measure.restrict_univ, TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hπ_eq x])
  have hπ_meas : Measurable π := TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1
  have hπ_nn : ∀ θ ∈ expFamilyDomain ν id, 0 ≤ π θ :=
    fun θ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 θ
  have hπ_cont : ContinuousAt π θ₀ :=
    (show Continuous π by rw [funext hπ_eq]; fun_prop).continuousAt
  have hπ_pos : 0 < π θ₀ :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp : (0 : ℝ) <
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det) 0 θ₀
  have hπ_int1 : ∫ θ in expFamilyDomain ν id, π θ = 1 := by
    rw [hdom, setIntegral_univ]
    have h1 : (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) Set.univ = 1 := by
      have hstd_eq := hμ_std; rw [hdom, Measure.restrict_univ] at hstd_eq
      rw [hstd_eq]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hπ_nn_all : ∀ θ, 0 ≤ π θ := fun θ ↦ hπ_nn θ (by rw [hdom]; trivial)
    have hπ_int : Integrable π volume := ⟨hπ_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hπ_nn_all), h1]
      exact ENNReal.one_lt_top⟩
    have h2 := ofReal_integral_eq_lintegral_ofReal hπ_int (Filter.Eventually.of_forall hπ_nn_all)
    rw [h1] at h2
    simpa [ENNReal.toReal_ofReal (integral_nonneg hπ_nn_all)] using congrArg ENNReal.toReal h2
  have hE_sub : Metric.ball θ₀ r ⊆ expFamilyDomain ν id := by rw [hdom]; exact subset_univ _
  refine ⟨hdom, hP, hae_wit.mono fun ω ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3⟩ ↦ ?_⟩
  obtain ⟨θ_n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    altogether_of_convex (hdom ▸ MeasurableSet.univ) hE_sub Metric.isOpen_ball
      Metric.isBounded_ball (Metric.mem_ball_self hr) hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos
      hmeas hcd hlim hpd hf3 hconv hgrad
  refine ⟨θ_n, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h4.mono fun n ⟨ha, hb, hc⟩ ↦ ?_
    rw [hdom, setIntegral_univ] at ha; rw [hdom, integrableOn_univ] at hb; rw [hμ_std] at hc
    exact ⟨ha, hb, hc⟩
  · simpa only [hdom, Set.indicator_univ] using h5
  · simpa only [hμ_std] using h6
  · simpa only [hdom, setIntegral_univ, Nat.cast_ofNat] using h7
  · simpa only [hdom, Set.indicator_univ] using h8
  · simpa only [hμ_std] using h9

end ExponentialFamilyCorollary

end Papers.arxiv_1907_09611
