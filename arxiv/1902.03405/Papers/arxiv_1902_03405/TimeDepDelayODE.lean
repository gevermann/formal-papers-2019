module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayvant Patade, Sachin Bhalekar, "A new
   class of special functions arising from the solution of differential equations involving
   multiple proportional delays", arXiv:1902.03405, https://arxiv.org/abs/1902.03405. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_1902_03405.TimeDepDelayDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.ODE.Gronwall

/-!
# Time-Dependent Delay Differential Equations: Grönwall Bounds and Well-Posedness

Grönwall comparison bounds and local/global Lipschitz existence and uniqueness theorems for
autonomous delay differential equations with time-dependent delays:
$$y'(x) = g\bigl(y(x), y(x - \tau_1(x)), \dots, y(x - \tau_n(x))\bigr),$$
building on `Papers.arxiv_1902_03405.TimeDepDelayDef`.

## Main declarations

* **Grönwall comparison and a priori exit bound**:
  `Papers.arxiv_1902_03405.gronwall_timeDep_diff_le`,
  `Papers.arxiv_1902_03405.solIcc_mem_closedBall_of_lt`.
* **Local and global Lipschitz well-posedness**:
  `Papers.arxiv_1902_03405.exists_unique_solIcc_of_localLipschitz`,
  `Papers.arxiv_1902_03405.exists_unique_solOn_of_localLipschitz`,
  `Papers.arxiv_1902_03405.exists_unique_globalSol_of_lipschitz`.

## Source correspondence

* `main.tex` (, `arXiv:1902.03405`):
  Well-posedness and comparison bounds supporting the Section 4 stability results in
  `Papers.arxiv-1902.03405.Stability`.

## Formalization Notes

None in this well-posedness module (Section 4 finite-time stability counterexamples and repairs
live in `Papers.arxiv-1902.03405.Stability`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_1902_03405

/-! ### 1. Local Continuity, Running Supremum, and Grönwall Comparison -/

private lemma localLipschitz_continuousOn_ball {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {yStar R₀ : ℝ} {L : Fin (n + 1) → ℝ} (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, (∀ i, |u i - yStar| ≤ R₀) → (∀ i, |v i - yStar| ≤ R₀) →
      |g u - g v| ≤ ∑ i, L i * |u i - v i|) :
    ContinuousOn g {u | ∀ i, |u i - yStar| ≤ R₀} := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  let M : ℝ := (∑ i, L i) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hL i) one_pos
  refine ⟨ε / M, div_pos hε hM, fun v hv hdist ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hg_lip v u hv hu).trans_lt ?_
  have hpt : ∀ i, |v i - u i| < ε / M := fun i ↦ by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist v u i).trans_lt hdist
  have hsum : ∑ i, L i * |v i - u i| ≤ (∑ i, L i) * (ε / M) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i).le (hL i)
  refine hsum.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ hM]
  have hlt : ∑ i, L i < M := by linarith
  nlinarith [hε]

private lemma delayState_mem_closedBall {n : ℕ} {τ : Fin n → ℝ → ℝ} {yStar R₀ : ℝ}
    {u : ℝ → ℝ} {s : ℝ} (hτ_nn : ∀ i, 0 ≤ τ i s)
    (hu : ∀ r ≤ s, |u r - yStar| ≤ R₀) (j : Fin (n + 1)) :
    |delayState τ u s j - yStar| ≤ R₀ := by
  refine Fin.cases (hu s le_rfl) (fun i ↦ hu (s - τ i s) (sub_le_self s (hτ_nn i))) j

private lemma continuousOn_runningSup {h : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hh : ContinuousOn h (Icc t₀ t₁)) :
    ContinuousOn (fun t ↦ sSup (h '' Icc t₀ t)) (Icc t₀ t₁) := by
  have hunif : UniformContinuousOn h (Icc t₀ t₁) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh
  rw [Metric.continuousOn_iff]
  intro t ht_mem ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t' ht'_mem hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hbdd_all : BddAbove (h '' Icc t₀ t₁) := isCompact_Icc.bddAbove_image hh
  have hbdd_of : ∀ r ∈ Icc t₀ t₁, BddAbove (h '' Icc t₀ r) :=
    fun r hr ↦ hbdd_all.mono (image_mono (Icc_subset_Icc_right hr.2))
  have hne_of : ∀ r ∈ Icc t₀ t₁, (h '' Icc t₀ r).Nonempty :=
    fun r hr ↦ ⟨h t₀, t₀, ⟨le_rfl, hr.1⟩, rfl⟩
  have hstep : ∀ u v : ℝ, u ∈ Icc t₀ t₁ → v ∈ Icc t₀ t₁ → u ≤ v → |v - u| < δ →
      sSup (h '' Icc t₀ u) ≤ sSup (h '' Icc t₀ v) ∧
        sSup (h '' Icc t₀ v) ≤ sSup (h '' Icc t₀ u) + ε / 2 := by
    intro u v hu hv huv hduv
    refine ⟨csSup_le_csSup (hbdd_of v hv) (hne_of u hu) (image_mono (Icc_subset_Icc_right huv)),
      csSup_le (hne_of v hv) ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt s u with hsu | hus
    · exact (le_csSup (hbdd_of u hu) ⟨s, ⟨hs.1, hsu⟩, rfl⟩).trans (by linarith)
    · have hs_mem : s ∈ Icc t₀ t₁ := Icc_subset_Icc_right hv.2 hs
      have hds : dist s u < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hus)]
        exact (sub_le_sub_right hs.2 u).trans_lt
          (by rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hduv)
      have hdiff := hδ_unif s hs_mem u hu hds
      rw [Real.dist_eq] at hdiff
      have hhu : h u ≤ sSup (h '' Icc t₀ u) :=
        le_csSup (hbdd_of u hu) ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩
      linarith [(abs_sub_le_iff.mp hdiff.le).1]
  rcases le_total t t' with hle | hle
  · have ⟨h1, h2⟩ := hstep t t' ht_mem ht'_mem hle hdist
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  · have hdist' : |t - t'| < δ := by rwa [abs_sub_comm] at hdist
    have ⟨h1, h2⟩ := hstep t' t ht'_mem ht_mem hle hdist'
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith

/-- **Grönwall comparison bound for time-dependent DDEs**: if `y` solves the equation with delay
`τ₁` and initial value `y₀`, `z` solves the equation with delay `τ₂` and initial value `z₀`, both
remain in the `R₀`-box around `yStar` where `g` is Lipschitz with constants `L`, and the
delay-mismatch perturbation `|g (delayState τ₁ y s) - g (delayState τ₂ y s)|` is bounded by
`M_err` on `[t₀, t₁]`, then
`|y x - z x| ≤ (|y₀ - z₀| + M_err * (t₁ - t₀)) * exp ((∑ L) * (x - t₀))` for all `x ∈ [t₀, t₁]`.
-/
theorem gronwall_timeDep_diff_le {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ₁ τ₂ : Fin n → ℝ → ℝ} {t₀ t₁ y₀ z₀ yStar R₀ M_err : ℝ}
    {L : Fin (n + 1) → ℝ} (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, (∀ i, |u i - yStar| ≤ R₀) → (∀ i, |v i - yStar| ≤ R₀) →
      |g u - g v| ≤ ∑ i, L i * |u i - v i|)
    (hτ₁_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ₁ i t)
    (hτ₂_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ₂ i t)
    (hτ₁_cont : ∀ i, ContinuousOn (τ₁ i) (Icc t₀ t₁))
    (hτ₂_cont : ∀ i, ContinuousOn (τ₂ i) (Icc t₀ t₁))
    {y z : ℝ → ℝ}
    (hy : IsTimeDepDelaySolIcc g τ₁ t₀ t₁ y₀ y)
    (hz : IsTimeDepDelaySolIcc g τ₂ t₀ t₁ z₀ z)
    (hy_mem : ∀ t ≤ t₁, |y t - yStar| ≤ R₀)
    (hz_mem : ∀ t ≤ t₁, |z t - yStar| ≤ R₀)
    (herr : ∀ s ∈ Icc t₀ t₁,
      |g (Fin.cons (y s) fun i ↦ y (s - τ₁ i s)) -
        g (Fin.cons (y s) fun i ↦ y (s - τ₂ i s))| ≤ M_err) :
    ∀ x ∈ Icc t₀ t₁,
      |y x - z x| ≤ (|y₀ - z₀| + M_err * (t₁ - t₀)) * Real.exp ((∑ i, L i) * (x - t₀)) := by
  intro x hx
  have ht : t₀ ≤ t₁ := hx.1.trans hx.2
  have hg_cont : ContinuousOn g {u | ∀ i, |u i - yStar| ≤ R₀} :=
    localLipschitz_continuousOn_ball hL hg_lip
  have hgy_cont : ContinuousOn (fun s ↦ g (delayState τ₁ y s)) (Icc t₀ t₁) := by
    refine hg_cont.comp (continuousOn_delayState hτ₁_nn hτ₁_cont (fun s hs ↦ ?_) hy.continuousOn)
      fun s hs ↦ ?_
    · rw [hy.init hs, hy.init le_rfl]
    · exact delayState_mem_closedBall (fun i ↦ hτ₁_nn i s hs) (fun r hr ↦ hy_mem r (hr.trans hs.2))
  have hgz_cont : ContinuousOn (fun s ↦ g (delayState τ₂ z s)) (Icc t₀ t₁) := by
    refine hg_cont.comp (continuousOn_delayState hτ₂_nn hτ₂_cont (fun s hs ↦ ?_) hz.continuousOn)
      fun s hs ↦ ?_
    · rw [hz.init hs, hz.init le_rfl]
    · exact delayState_mem_closedBall (fun i ↦ hτ₂_nn i s hs) (fun r hr ↦ hz_mem r (hr.trans hs.2))
  let h : ℝ → ℝ := fun r ↦ |y r - z r|
  have hh_cont : ContinuousOn h (Icc t₀ t₁) := (hy.continuousOn.sub hz.continuousOn).abs
  let φ : ℝ → ℝ := fun t ↦ sSup (h '' Icc t₀ t)
  have hφ_cont : ContinuousOn φ (Icc t₀ t₁) := continuousOn_runningSup hh_cont
  have hbdd_all : BddAbove (h '' Icc t₀ t₁) := isCompact_Icc.bddAbove_image hh_cont
  have hbdd_of : ∀ t ∈ Icc t₀ t₁, BddAbove (h '' Icc t₀ t) :=
    fun t ht_mem ↦ hbdd_all.mono (image_mono (Icc_subset_Icc_right ht_mem.2))
  have hne_of : ∀ t ∈ Icc t₀ t₁, (h '' Icc t₀ t).Nonempty :=
    fun t ht_mem ↦ ⟨h t₀, t₀, ⟨le_rfl, ht_mem.1⟩, rfl⟩
  have hφ_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ φ t := fun t ht_mem ↦
    (abs_nonneg (y t - z t)).trans (le_csSup (hbdd_of t ht_mem) ⟨t, ⟨ht_mem.1, le_rfl⟩, rfl⟩)
  have hM_nn : 0 ≤ M_err :=
    (abs_nonneg _).trans (herr t₀ ⟨le_rfl, ht⟩)
  let S : ℝ := ∑ i, L i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hL i
  have hφ_int_bound : ∀ t ∈ Icc t₀ t₁,
      φ t ≤ (|y₀ - z₀| + M_err * (t₁ - t₀)) + S * ∫ s in t₀..t, φ s := by
    intro t ht_mem
    refine csSup_le (hne_of t ht_mem) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr1 : r ∈ Icc t₀ t₁ := Icc_subset_Icc_right ht_mem.2 hr
    have hint_diff : IntervalIntegrable
        (fun s ↦ g (delayState τ₁ y s) - g (delayState τ₂ z s)) volume t₀ r := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
      exact ((hgy_cont.sub hgz_cont).mono (Icc_subset_Icc_right hr1.2)).integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1
      ((hy.continuousOn.sub hz.continuousOn).mono (Icc_subset_Icc_right hr1.2))
      (fun s hs ↦
        (((hy.hasDerivWithinAt (Icc_subset_Icc_right hr1.2 (Ioo_subset_Icc_self hs))).sub
          (hz.hasDerivWithinAt (Icc_subset_Icc_right hr1.2 (Ioo_subset_Icc_self hs)))).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le hr1.2))).hasDerivWithinAt) hint_diff
    have hyz_r : y r - z r = (y₀ - z₀) +
        ∫ s in t₀..r, (g (delayState τ₁ y s) - g (delayState τ₂ z s)) := by
      change ∫ s in t₀..r, (g (delayState τ₁ y s) - g (delayState τ₂ z s)) =
          (y r - z r) - (y t₀ - z t₀) at hftc
      rw [hy.init le_rfl, hz.init le_rfl] at hftc
      linarith
    have hpt_bound : ∀ s ∈ Icc t₀ r,
        ‖g (delayState τ₁ y s) - g (delayState τ₂ z s)‖ ≤ M_err + S * φ s := by
      intro s hs
      have hs1 : s ∈ Icc t₀ t₁ := Icc_subset_Icc_right hr1.2 hs
      rw [Real.norm_eq_abs]
      have htri : |g (delayState τ₁ y s) - g (delayState τ₂ z s)| ≤
          |g (delayState τ₁ y s) - g (delayState τ₂ y s)| +
            |g (delayState τ₂ y s) - g (delayState τ₂ z s)| :=
        abs_sub_le _ _ _
      have herr_s : |g (delayState τ₁ y s) - g (delayState τ₂ y s)| ≤ M_err := by
        simpa [delayState_def] using herr s hs1
      have hLip_s : |g (delayState τ₂ y s) - g (delayState τ₂ z s)| ≤ S * φ s := by
        refine (hg_lip _ _
          (delayState_mem_closedBall (fun i ↦ hτ₂_nn i s hs1)
            (fun u hu ↦ hy_mem u (hu.trans hs1.2)))
          (delayState_mem_closedBall (fun i ↦ hτ₂_nn i s hs1)
            (fun u hu ↦ hz_mem u (hu.trans hs1.2)))
          ).trans ?_
        have hcomp : ∀ j : Fin (n + 1),
            |delayState τ₂ y s j - delayState τ₂ z s j| ≤ φ s := by
          intro j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact le_csSup (hbdd_of s hs1) ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
          · dsimp only [delayState_succ]
            rcases le_or_gt (s - τ₂ i s) t₀ with hle | hgt
            · have hle_eq : |y (s - τ₂ i s) - z (s - τ₂ i s)| = |y t₀ - z t₀| := by
                rw [hy.init hle, hz.init hle, hy.init le_rfl, hz.init le_rfl]
              rw [hle_eq]
              exact le_csSup (hbdd_of s hs1) ⟨t₀, ⟨le_rfl, hs.1⟩, rfl⟩
            · exact le_csSup (hbdd_of s hs1)
                ⟨s - τ₂ i s, ⟨hgt.le, sub_le_self s (hτ₂_nn i s hs1)⟩, rfl⟩
        calc ∑ i, L i * |delayState τ₂ y s i - delayState τ₂ z s i|
            ≤ ∑ i, L i * φ s :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcomp i) (hL i)
          _ = S * φ s := (Finset.sum_mul _ _ _).symm
      exact htri.trans (add_le_add herr_s hLip_s)
    have hint_rhs : IntervalIntegrable (fun s ↦ M_err + S * φ s) volume t₀ r := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
      exact (continuousOn_const.add (continuousOn_const.mul
        (hφ_cont.mono (Icc_subset_Icc_right hr1.2)))).integrableOn_Icc
    have hint_norm : |∫ s in t₀..r, (g (delayState τ₁ y s) - g (delayState τ₂ z s))| ≤
        ∫ s in t₀..r, (M_err + S * φ s) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
      exact intervalIntegral.integral_mono_on_of_le_Ioo hr.1 hint_diff.norm hint_rhs
        (fun s hs ↦ hpt_bound s (Ioo_subset_Icc_self hs))
    have hint_split : ∫ s in t₀..r, (M_err + S * φ s) =
        M_err * (r - t₀) + S * ∫ s in t₀..r, φ s := by
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ M_err) volume t₀ r := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun s ↦ S * φ s) volume t₀ r := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
        exact (continuousOn_const.mul (hφ_cont.mono (Icc_subset_Icc_right hr1.2))).integrableOn_Icc
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
        mul_comm (r - t₀) M_err, intervalIntegral.integral_const_mul]
    have hint_φ_mono : ∫ s in t₀..r, φ s ≤ ∫ s in t₀..t, φ s := by
      have hi_t : IntervalIntegrable φ volume t₀ t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_mem.1]
        exact (hφ_cont.mono (Icc_subset_Icc_right ht_mem.2)).integrableOn_Icc
      have hi_r : IntervalIntegrable φ volume t₀ r :=
        hi_t.mono_set (by
          rw [uIcc_of_le ht_mem.1, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)
      have hi_rt : IntervalIntegrable φ volume r t :=
        hi_t.mono_set (by rw [uIcc_of_le ht_mem.1, uIcc_of_le hr.2]; exact Icc_subset_Icc_left hr.1)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi_r hi_rt
      have hrt_nn : 0 ≤ ∫ s in r..t, φ s :=
        intervalIntegral.integral_nonneg hr.2 fun s hs ↦
          hφ_nn s ⟨hr.1.trans hs.1, hs.2.trans ht_mem.2⟩
      linarith
    have hMr : M_err * (r - t₀) ≤ M_err * (t₁ - t₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hr1.2 t₀) hM_nn
    calc h r = |y r - z r| := rfl
      _ ≤ |y₀ - z₀| + |∫ s in t₀..r, (g (delayState τ₁ y s) - g (delayState τ₂ z s))| := by
          rw [hyz_r]; exact abs_add_le _ _
      _ ≤ |y₀ - z₀| + (M_err * (r - t₀) + S * ∫ s in t₀..r, φ s) := by
          gcongr; exact hint_norm.trans_eq hint_split
      _ ≤ (|y₀ - z₀| + M_err * (t₁ - t₀)) + S * ∫ s in t₀..t, φ s := by
          have := mul_le_mul_of_nonneg_left hint_φ_mono hS_nn
          linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hS_nn hφ_int_bound x hx
  exact (le_csSup (hbdd_of x hx) ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩).trans hgron

/-- Strict `R₀`-ball a priori bound on `[t₀, t₁]` for a compact-interval solution starting within
`2 * |y₀ - yStar| * exp ((∑ L) * (t₁ - t₀)) ≤ R₀`. -/
theorem solIcc_mem_closedBall_of_lt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ t₁ y₀ yStar R₀ : ℝ} {L : Fin (n + 1) → ℝ}
    (ht : t₀ ≤ t₁) (hR₀ : 0 < R₀) (hg0 : g (fun _ ↦ yStar) = 0)
    (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, (∀ i, |u i - yStar| ≤ R₀) → (∀ i, |v i - yStar| ≤ R₀) →
      |g u - g v| ≤ ∑ i, L i * |u i - v i|)
    (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ t₁))
    (hy₀ : 2 * |y₀ - yStar| * Real.exp ((∑ i, L i) * (t₁ - t₀)) ≤ R₀)
    {y : ℝ → ℝ} (hy : IsTimeDepDelaySolIcc g τ t₀ t₁ y₀ y) :
    ∀ x ∈ Icc t₀ t₁, |y x - yStar| < R₀ := by
  by_contra hnot
  push Not at hnot
  let E : Set ℝ := {x ∈ Icc t₀ t₁ | R₀ ≤ |y x - yStar|}
  have hE_ne : E.Nonempty := hnot
  have hE_closed : IsClosed E := by
    have hcont : ContinuousOn (fun x ↦ |y x - yStar|) (Icc t₀ t₁) :=
      (hy.continuousOn.sub continuousOn_const).abs
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hE_bdd : BddBelow E := ⟨t₀, fun _ hx ↦ hx.1.1⟩
  let tExit : ℝ := sInf E
  have htExit_mem : tExit ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  have htExit_Icc : tExit ∈ Icc t₀ t₁ := htExit_mem.1
  have hS_nn : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ ↦ hL i
  have hexp_ge1 : 1 ≤ Real.exp ((∑ i, L i) * (t₁ - t₀)) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg hS_nn (sub_nonneg.mpr ht)
  have hy₀_half : |y₀ - yStar| ≤ R₀ / 2 := by
    have : 2 * |y₀ - yStar| ≤ 2 * |y₀ - yStar| * Real.exp ((∑ i, L i) * (t₁ - t₀)) :=
      le_mul_of_one_le_right (by positivity) hexp_ge1
    linarith
  have ht₀_lt : t₀ < tExit := by
    refine lt_of_le_of_ne htExit_Icc.1 ?_
    intro heq
    have := htExit_mem.2
    rw [← heq, hy.init le_rfl] at this
    linarith
  have hIco_lt : ∀ s ∈ Ico t₀ tExit, |y s - yStar| < R₀ := by
    intro s hs
    by_contra hs_ge
    push Not at hs_ge
    have hs_E : s ∈ E := ⟨Icc_subset_Icc_right htExit_Icc.2 (Ico_subset_Icc_self hs), hs_ge⟩
    exact (not_lt_of_ge (csInf_le hE_bdd hs_E)) hs.2
  have htExit_le : |y tExit - yStar| ≤ R₀ := by
    have hcont : ContinuousOn (fun s ↦ |y s - yStar|) (Icc t₀ tExit) :=
      ((hy.continuousOn.mono (Icc_subset_Icc_right htExit_Icc.2)).sub continuousOn_const).abs
    have hlim : Tendsto (fun s ↦ |y s - yStar|) (𝓝[Ico t₀ tExit] tExit) (𝓝 |y tExit - yStar|) :=
      (hcont tExit ⟨ht₀_lt.le, le_rfl⟩).mono_left
        (nhdsWithin_mono tExit Ico_subset_Icc_self)
    have hne : (𝓝[Ico t₀ tExit] tExit).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀_lt.ne]
      exact ⟨ht₀_lt.le, le_rfl⟩
    exact le_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco_lt s hs).le)
  have hy_mem_exit : ∀ s ≤ tExit, |y s - yStar| ≤ R₀ := by
    intro s hs
    rcases le_or_gt s t₀ with hs0 | hs0
    · rw [hy.init hs0]; linarith
    · rcases lt_or_eq_of_le hs with hlt | rfl
      · exact (hIco_lt s ⟨hs0.le, hlt⟩).le
      · exact htExit_le
  have hz : IsTimeDepDelaySolIcc g τ t₀ tExit yStar (fun _ ↦ yStar) :=
    ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ by
      simpa [delayState_const, hg0] using hasDerivWithinAt_const t (Icc t₀ tExit) yStar⟩
  have hgr := gronwall_timeDep_diff_le (R₀ := R₀) hL hg_lip
    (fun i s hs ↦ hτ_nn i s (Icc_subset_Icc_right htExit_Icc.2 hs))
    (fun i s hs ↦ hτ_nn i s (Icc_subset_Icc_right htExit_Icc.2 hs))
    (fun i ↦ (hτ_cont i).mono (Icc_subset_Icc_right htExit_Icc.2))
    (fun i ↦ (hτ_cont i).mono (Icc_subset_Icc_right htExit_Icc.2))
    (hy.mono htExit_Icc.2) hz hy_mem_exit (fun _ _ ↦ by simpa using hR₀.le)
    (fun s _ ↦ by simp only [sub_self, abs_zero]; exact le_rfl) tExit ⟨ht₀_lt.le, le_rfl⟩
  simp only [zero_mul, add_zero] at hgr
  have hexp_le : Real.exp ((∑ i, L i) * (tExit - t₀)) ≤ Real.exp ((∑ i, L i) * (t₁ - t₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right htExit_Icc.2 t₀) hS_nn)
  have hlt_R₀ : |y tExit - yStar| ≤ R₀ / 2 := by
    calc |y tExit - yStar| ≤ |y₀ - yStar| * Real.exp ((∑ i, L i) * (tExit - t₀)) := hgr
      _ ≤ |y₀ - yStar| * Real.exp ((∑ i, L i) * (t₁ - t₀)) :=
          mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
      _ ≤ R₀ / 2 := by linarith
  linarith [htExit_mem.2]

/-! ### 2. Weighted Picard Contraction and Local/Global Well-Posedness -/

private noncomputable def evalCurve (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (yStar K : ℝ)
    (v : C(Icc t₀ t₁, ℝ)) (x : ℝ) : ℝ :=
  yStar + Real.exp (K * (projIcc t₀ t₁ ht x - t₀)) * v (projIcc t₀ t₁ ht x)

private lemma continuous_evalCurve (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (yStar K : ℝ)
    (v : C(Icc t₀ t₁, ℝ)) : Continuous (evalCurve t₀ t₁ ht yStar K v) := by
  unfold evalCurve
  have h1 : Continuous fun x : ℝ ↦ (projIcc t₀ t₁ ht x : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have h2 : Continuous fun x : ℝ ↦ Real.exp (K * (projIcc t₀ t₁ ht x - t₀)) :=
    Real.continuous_exp.comp (continuous_const.mul (h1.sub continuous_const))
  have h3 : Continuous fun x : ℝ ↦ v (projIcc t₀ t₁ ht x) :=
    v.continuous.comp continuous_projIcc
  exact continuous_const.add (h2.mul h3)

private lemma evalCurve_le (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (yStar K : ℝ)
    (v : C(Icc t₀ t₁, ℝ)) {x : ℝ} (hx : x ≤ t₀) :
    evalCurve t₀ t₁ ht yStar K v x = yStar + v ⟨t₀, left_mem_Icc.mpr ht⟩ := by
  simp [evalCurve, projIcc_of_le_left ht hx]

private lemma abs_evalCurve_sub_le (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (yStar K : ℝ) (hK : 0 ≤ K)
    (v : C(Icc t₀ t₁, ℝ)) {M₀ : ℝ} (hM : ∀ t, |v t| ≤ M₀) {s : Icc t₀ t₁} {r : ℝ}
    (hr : r ≤ s.1) :
    |evalCurve t₀ t₁ ht yStar K v r - yStar| ≤ M₀ * Real.exp (K * (s.1 - t₀)) := by
  have hproj_le : (projIcc t₀ t₁ ht r : ℝ) ≤ s.1 := by
    rcases le_total r t₀ with hr0 | hr0
    · rw [projIcc_of_le_left ht hr0]
      exact s.2.1
    · rw [projIcc_of_mem ht ⟨hr0, hr.trans s.2.2⟩]
      exact hr
  have hexp_le : Real.exp (K * (projIcc t₀ t₁ ht r - t₀)) ≤ Real.exp (K * (s.1 - t₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hproj_le t₀) hK)
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM ⟨t₀, left_mem_Icc.mpr ht⟩)
  rw [evalCurve, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (K * (projIcc t₀ t₁ ht r - t₀)) * |v (projIcc t₀ t₁ ht r)|
      ≤ Real.exp (K * (projIcc t₀ t₁ ht r - t₀)) * M₀ :=
        mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le
    _ ≤ Real.exp (K * (s.1 - t₀)) * M₀ :=
        mul_le_mul_of_nonneg_right hexp_le hM₀_nn
    _ = M₀ * Real.exp (K * (s.1 - t₀)) := mul_comm _ _

private lemma abs_evalCurve_sub_evalCurve_le (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (yStar K : ℝ)
    (hK : 0 ≤ K) (v₁ v₂ : C(Icc t₀ t₁, ℝ)) {s : Icc t₀ t₁} {r : ℝ} (hr : r ≤ s.1) :
    |evalCurve t₀ t₁ ht yStar K v₁ r - evalCurve t₀ t₁ ht yStar K v₂ r| ≤
      dist v₁ v₂ * Real.exp (K * (s.1 - t₀)) := by
  have hproj_le : (projIcc t₀ t₁ ht r : ℝ) ≤ s.1 := by
    rcases le_total r t₀ with hr0 | hr0
    · rw [projIcc_of_le_left ht hr0]
      exact s.2.1
    · rw [projIcc_of_mem ht ⟨hr0, hr.trans s.2.2⟩]
      exact hr
  have hexp_le : Real.exp (K * (projIcc t₀ t₁ ht r - t₀)) ≤ Real.exp (K * (s.1 - t₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hproj_le t₀) hK)
  have hdiff : evalCurve t₀ t₁ ht yStar K v₁ r - evalCurve t₀ t₁ ht yStar K v₂ r =
      Real.exp (K * (projIcc t₀ t₁ ht r - t₀)) *
        (v₁ (projIcc t₀ t₁ ht r) - v₂ (projIcc t₀ t₁ ht r)) := by
    simp only [evalCurve]
    ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpt : |v₁ (projIcc t₀ t₁ ht r) - v₂ (projIcc t₀ t₁ ht r)| ≤ dist v₁ v₂ :=
    (Real.dist_eq _ _).symm ▸ ContinuousMap.dist_apply_le_dist _
  calc Real.exp (K * (projIcc t₀ t₁ ht r - t₀)) *
        |v₁ (projIcc t₀ t₁ ht r) - v₂ (projIcc t₀ t₁ ht r)|
      ≤ Real.exp (K * (projIcc t₀ t₁ ht r - t₀)) * dist v₁ v₂ :=
        mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
    _ ≤ Real.exp (K * (s.1 - t₀)) * dist v₁ v₂ :=
        mul_le_mul_of_nonneg_right hexp_le dist_nonneg
    _ = dist v₁ v₂ * Real.exp (K * (s.1 - t₀)) := mul_comm _ _

private lemma continuous_picardWeightedMap {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (y₀ yStar K : ℝ)
    (hg : Continuous g)
    (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ t₁))
    (v : C(Icc t₀ t₁, ℝ)) :
    Continuous fun t : Icc t₀ t₁ ↦
      Real.exp (-K * (t.1 - t₀)) *
        ((y₀ - yStar) + ∫ s in t₀..t.1, g (delayState τ (evalCurve t₀ t₁ ht yStar K v) s)) := by
  have hy_cont : Continuous (evalCurve t₀ t₁ ht yStar K v) :=
    continuous_evalCurve t₀ t₁ ht yStar K v
  have hds_cont : ContinuousOn (delayState τ (evalCurve t₀ t₁ ht yStar K v)) (Icc t₀ t₁) :=
    continuousOn_delayState hτ_nn hτ_cont (fun s hs ↦ by
      rw [evalCurve_le t₀ t₁ ht yStar K v hs, evalCurve_le t₀ t₁ ht yStar K v le_rfl])
      hy_cont.continuousOn
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ ∫ s in t₀..t, g (delayState τ (evalCurve t₀ t₁ ht yStar K v) s))
      (Icc t₀ t₁) := by
    have hcomp : ContinuousOn (fun s ↦ g (delayState τ (evalCurve t₀ t₁ ht yStar K v) s))
        (Icc t₀ t₁) :=
      hg.comp_continuousOn hds_cont
    have hInt : IntervalIntegrable
        (fun s ↦ g (delayState τ (evalCurve t₀ t₁ ht yStar K v) s)) volume t₀ t₁ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact hcomp.integrableOn_Icc
    simpa [uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hInt (left_mem_uIcc)
  have hint_sub : Continuous fun t : Icc t₀ t₁ ↦
      ∫ s in t₀..t.1, g (delayState τ (evalCurve t₀ t₁ ht yStar K v) s) :=
    hint_cont.comp_continuous continuous_subtype_val (fun t ↦ t.2)
  have hexp_sub : Continuous fun t : Icc t₀ t₁ ↦ Real.exp (-K * (t.1 - t₀)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.sub continuous_const))
  exact hexp_sub.mul (continuous_const.add hint_sub)

private lemma picard_integral_exp_bound {K : ℝ} (hK : 0 < K) {t₀ t : ℝ} :
    Real.exp (-K * (t - t₀)) * ∫ s in t₀..t, Real.exp (K * (s - t₀)) ≤ 1 / K := by
  have hint : ∫ s in t₀..t, Real.exp (K * (s - t₀)) =
      (Real.exp (K * (t - t₀)) - 1) / K := by
    have hderiv : ∀ s ∈ uIcc t₀ t,
        HasDerivAt (fun r ↦ Real.exp (K * (r - t₀)) / K) (Real.exp (K * (s - t₀))) s := by
      intro s _
      have hd : HasDerivAt (fun r ↦ K * (r - t₀)) K s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul K
      convert (hd.exp).div_const K using 1
      field_simp [hK.ne']
    have hcont : ContinuousOn (fun s ↦ Real.exp (K * (s - t₀))) (uIcc t₀ t) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [sub_div]
  rw [hint]
  have hpos : 0 < Real.exp (-K * (t - t₀)) := Real.exp_pos _
  have hsub : Real.exp (K * (t - t₀)) - 1 ≤ Real.exp (K * (t - t₀)) := by linarith
  calc Real.exp (-K * (t - t₀)) * ((Real.exp (K * (t - t₀)) - 1) / K)
      ≤ Real.exp (-K * (t - t₀)) * (Real.exp (K * (t - t₀)) / K) := by
        gcongr
    _ = 1 / K := by
        rw [mul_div_assoc', ← Real.exp_add]
        have hexp_zero : -K * (t - t₀) + K * (t - t₀) = 0 := by ring
        rw [hexp_zero, Real.exp_zero]

private lemma weighted_picard_lip_step {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {y₀ yStar K : ℝ} (hK : 0 < K)
    (L : Fin (n + 1) → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hK_ge : 2 * (∑ i, L i) + 1 ≤ K)
    (hg_cont : Continuous g)
    (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ t₁))
    {v₁ v₂ : C(Icc t₀ t₁, ℝ)}
    (hLip : ∀ s ∈ Icc t₀ t₁,
      |g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s) -
          g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s)| ≤
        ∑ i, L i * |delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s i -
          delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s i|)
    (t : Icc t₀ t₁) :
    |Real.exp (-K * (t.1 - t₀)) *
        ((y₀ - yStar) + ∫ s in t₀..t.1, g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s)) -
      Real.exp (-K * (t.1 - t₀)) *
        ((y₀ - yStar) + ∫ s in t₀..t.1, g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s))| ≤
      (1 / 2 : ℝ) * dist v₁ v₂ := by
  have hy₁_cont : Continuous (evalCurve t₀ t₁ ht yStar K v₁) :=
    continuous_evalCurve t₀ t₁ ht yStar K v₁
  have hy₂_cont : Continuous (evalCurve t₀ t₁ ht yStar K v₂) :=
    continuous_evalCurve t₀ t₁ ht yStar K v₂
  have hc₁ : ContinuousOn (fun s ↦ g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s))
      (Icc t₀ t₁) :=
    hg_cont.comp_continuousOn (continuousOn_delayState hτ_nn hτ_cont (fun s hs ↦ by
      rw [evalCurve_le t₀ t₁ ht yStar K v₁ hs, evalCurve_le t₀ t₁ ht yStar K v₁ le_rfl])
      hy₁_cont.continuousOn)
  have hc₂ : ContinuousOn (fun s ↦ g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s))
      (Icc t₀ t₁) :=
    hg_cont.comp_continuousOn (continuousOn_delayState hτ_nn hτ_cont (fun s hs ↦ by
      rw [evalCurve_le t₀ t₁ ht yStar K v₂ hs, evalCurve_le t₀ t₁ ht yStar K v₂ le_rfl])
      hy₂_cont.continuousOn)
  have hi₁ : IntervalIntegrable (fun s ↦ g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s))
      volume t₀ t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1]
    exact (hc₁.mono (Icc_subset_Icc_right t.2.2)).integrableOn_Icc
  have hi₂ : IntervalIntegrable (fun s ↦ g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s))
      volume t₀ t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1]
    exact (hc₂.mono (Icc_subset_Icc_right t.2.2)).integrableOn_Icc
  have hsub_eq :
      Real.exp (-K * (t.1 - t₀)) *
          ((y₀ - yStar) +
            ∫ s in t₀..t.1, g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s)) -
        Real.exp (-K * (t.1 - t₀)) *
          ((y₀ - yStar) +
            ∫ s in t₀..t.1, g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s)) =
      Real.exp (-K * (t.1 - t₀)) *
        ∫ s in t₀..t.1,
          (g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s) -
            g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s)) := by
    rw [intervalIntegral.integral_sub hi₁ hi₂]
    ring
  rw [hsub_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpt_bd : ∀ s ∈ Icc t₀ t.1,
      ‖g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s) -
          g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s)‖ ≤
        (∑ i, L i) * dist v₁ v₂ * Real.exp (K * (s - t₀)) := by
    intro s hs
    have hs1 : s ∈ Icc t₀ t₁ := Icc_subset_Icc_right t.2.2 hs
    rw [Real.norm_eq_abs]
    refine (hLip s hs1).trans ?_
    have hcomp_le : ∀ j : Fin (n + 1),
        |delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s j -
          delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s j| ≤
          dist v₁ v₂ * Real.exp (K * (s - t₀)) := by
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact abs_evalCurve_sub_evalCurve_le t₀ t₁ ht yStar K hK.le v₁ v₂ (s := ⟨s, hs1⟩) le_rfl
      · exact abs_evalCurve_sub_evalCurve_le t₀ t₁ ht yStar K hK.le v₁ v₂ (s := ⟨s, hs1⟩)
          (sub_le_self s (hτ_nn i s hs1))
    calc ∑ i, L i * |delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s i -
            delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s i|
        ≤ ∑ i, L i * (dist v₁ v₂ * Real.exp (K * (s - t₀))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hcomp_le i) (hL i)
      _ = (∑ i, L i) * dist v₁ v₂ * Real.exp (K * (s - t₀)) := by
          rw [← Finset.sum_mul, mul_assoc]
  have hint_exp : IntervalIntegrable
      (fun s ↦ (∑ i, L i) * dist v₁ v₂ * Real.exp (K * (s - t₀))) volume t₀ t.1 :=
    (Continuous.intervalIntegrable (by fun_prop) t₀ t.1)
  have hint_mono := intervalIntegral.integral_mono_on_of_le_Ioo t.2.1 (hi₁.sub hi₂).norm hint_exp
    (fun s hs ↦ hpt_bd s (Ioo_subset_Icc_self hs))
  have hnorm_int : |∫ s in t₀..t.1,
      (g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s) -
        g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s))| ≤
      (∑ i, L i) * dist v₁ v₂ * ∫ s in t₀..t.1, Real.exp (K * (s - t₀)) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans ?_
    refine hint_mono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
  have hS_nn : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ ↦ hL i
  have h2S_le : (∑ i, L i) / K ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    linarith
  calc Real.exp (-K * (t.1 - t₀)) * |∫ s in t₀..t.1,
          (g (delayState τ (evalCurve t₀ t₁ ht yStar K v₁) s) -
            g (delayState τ (evalCurve t₀ t₁ ht yStar K v₂) s))|
      ≤ Real.exp (-K * (t.1 - t₀)) *
          ((∑ i, L i) * dist v₁ v₂ * ∫ s in t₀..t.1, Real.exp (K * (s - t₀))) :=
        mul_le_mul_of_nonneg_left hnorm_int (Real.exp_pos _).le
    _ = (∑ i, L i) * dist v₁ v₂ *
          (Real.exp (-K * (t.1 - t₀)) * ∫ s in t₀..t.1, Real.exp (K * (s - t₀))) := by
        ring
    _ ≤ (∑ i, L i) * dist v₁ v₂ * (1 / K) := by
        gcongr
        exact picard_integral_exp_bound hK
    _ = ((∑ i, L i) / K) * dist v₁ v₂ := by ring
    _ ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
        gcongr

private lemma abs_projIcc_sub_projIcc {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |(projIcc a b hab x : ℝ) - projIcc a b hab y| ≤ |x - y| := by
  have h1 : ∀ u v : ℝ, (projIcc a b hab u : ℝ) - (projIcc a b hab v : ℝ) ≤ |u - v| := by
    intro u v
    rcases le_total u a with hua | hua
    · rw [projIcc_of_le_left hab hua]
      have hva : a ≤ (projIcc a b hab v : ℝ) := (projIcc a b hab v).2.1
      have hpos : (a : ℝ) - (projIcc a b hab v : ℝ) ≤ 0 := by linarith
      exact hpos.trans (abs_nonneg _)
    · rcases le_total u b with hub | hub
      · rw [projIcc_of_mem hab ⟨hua, hub⟩]
        rcases le_total v a with hva | hva
        · rw [projIcc_of_le_left hab hva]
          have : u - a ≤ u - v := by linarith
          exact this.trans (le_abs_self _)
        · rcases le_total v b with hvb | hvb
          · rw [projIcc_of_mem hab ⟨hva, hvb⟩]
            exact le_abs_self _
          · rw [projIcc_of_right_le hab hvb]
            have hpos : u - b ≤ 0 := by linarith
            exact hpos.trans (abs_nonneg _)
      · rw [projIcc_of_right_le hab hub]
        rcases le_total v a with hva | hva
        · rw [projIcc_of_le_left hab hva]
          have : b - a ≤ u - v := by linarith
          exact this.trans (le_abs_self _)
        · rcases le_total v b with hvb | hvb
          · rw [projIcc_of_mem hab ⟨hva, hvb⟩]
            have : b - v ≤ u - v := by linarith
            exact this.trans (le_abs_self _)
          · rw [projIcc_of_right_le hab hvb]
            simp
  exact abs_sub_le_iff.mpr ⟨h1 x y, abs_sub_comm x y ▸ h1 y x⟩

/-- **Local Lipschitz existence and uniqueness on `[t₀, t₁]`**: if `0 < R₀`,
`g (fun _ ↦ yStar) = 0`, `g` is Lipschitz with constants `L` on the `R₀`-box around `yStar`,
`τ` is continuous and nonnegative on `[t₀, t₁]`, and
`2 * |y₀ - yStar| * exp ((2 * ∑ L + 1) * (t₁ - t₀)) ≤ R₀`, then there exists a solution `y` on
`[t₀, t₁]` satisfying `|y x - yStar| ≤ R₀` everywhere (in fact `< R₀` on `[t₀, t₁]`), and every
solution on `[t₀, t₁]` with initial value `y₀` agrees with `y` on `(-∞, t₁]`. -/
theorem exists_unique_solIcc_of_localLipschitz {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ t₁ y₀ yStar R₀ : ℝ} {L : Fin (n + 1) → ℝ}
    (ht : t₀ ≤ t₁) (hR₀ : 0 < R₀) (hg0 : g (fun _ ↦ yStar) = 0)
    (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, (∀ i, |u i - yStar| ≤ R₀) → (∀ i, |v i - yStar| ≤ R₀) →
      |g u - g v| ≤ ∑ i, L i * |u i - v i|)
    (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ t₁))
    (hy₀ : 2 * |y₀ - yStar| * Real.exp ((2 * (∑ i, L i) + 1) * (t₁ - t₀)) ≤ R₀) :
    ∃ y : ℝ → ℝ,
      (IsTimeDepDelaySolIcc g τ t₀ t₁ y₀ y ∧ ∀ x : ℝ, |y x - yStar| ≤ R₀) ∧
      ∀ y', IsTimeDepDelaySolIcc g τ t₀ t₁ y₀ y' → ∀ x ≤ t₁, y' x = y x := by
  let S : ℝ := ∑ i, L i
  let K : ℝ := 2 * S + 1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hL i
  have hK : 0 < K := by positivity
  let M₀ : ℝ := 2 * |y₀ - yStar|
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hbox_ab : yStar - R₀ ≤ yStar + R₀ := by linarith
  let projBox : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun u i ↦ projIcc (yStar - R₀) (yStar + R₀) hbox_ab (u i)
  have hproj_mem : ∀ u i, |projBox u i - yStar| ≤ R₀ := fun u i ↦ by
    have hmem := (projIcc (yStar - R₀) (yStar + R₀) hbox_ab (u i)).2
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hproj_eq : ∀ u, (∀ i, |u i - yStar| ≤ R₀) → projBox u = u := fun u hu ↦ by
    ext i
    have hmem := abs_sub_le_iff.mp (hu i)
    exact congrArg Subtype.val
      (projIcc_of_mem hbox_ab ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
  let gExt : (Fin (n + 1) → ℝ) → ℝ := fun u ↦ g (projBox u)
  have hgExt_lip : ∀ u v, |gExt u - gExt v| ≤ ∑ i, L i * |u i - v i| := fun u v ↦ by
    refine (hg_lip (projBox u) (projBox v) (hproj_mem u) (hproj_mem v)).trans ?_
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (abs_projIcc_sub_projIcc hbox_ab (u i) (v i)) (hL i)
  have hgExt_cont : Continuous gExt := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / K, div_pos hε hK, fun v hdist ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hgExt_lip v u).trans_lt ?_
    have hsum : ∑ i, L i * |v i - u i| ≤ S * (ε / K) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hL i)
      exact (dist_le_pi_dist v u i).trans_lt hdist |>.le
    refine hsum.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hK]
    nlinarith
  let t₀Icc : Icc t₀ t₁ := ⟨t₀, left_mem_Icc.mpr ht⟩
  let B : Set C(Icc t₀ t₁, ℝ) := {v | v t₀Icc = y₀ - yStar ∧ ∀ t, |v t| ≤ M₀}
  have hB_closed : IsClosed B := by
    have heval : ∀ t : Icc t₀ t₁, Continuous fun v : C(Icc t₀ t₁, ℝ) ↦ v t :=
      fun t ↦ (continuous_apply t).comp continuous_coeFun
    have h1 : IsClosed {v : C(Icc t₀ t₁, ℝ) | v t₀Icc = y₀ - yStar} :=
      isClosed_eq (heval t₀Icc) continuous_const
    have h2 : IsClosed {v : C(Icc t₀ t₁, ℝ) | ∀ t, |v t| ≤ M₀} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun t ↦ ?_
      exact isClosed_le (continuous_abs.comp (heval t)) continuous_const
    exact h1.inter h2
  have hB_complete : IsComplete B := hB_closed.isComplete
  let v₀ : C(Icc t₀ t₁, ℝ) := ContinuousMap.const _ (y₀ - yStar)
  have hv₀_mem : v₀ ∈ B := ⟨rfl, fun _ ↦ by dsimp [v₀]; linarith [abs_nonneg (y₀ - yStar)]⟩
  let Pfun : C(Icc t₀ t₁, ℝ) → C(Icc t₀ t₁, ℝ) := fun v ↦
    ⟨fun t ↦ Real.exp (-K * (t.1 - t₀)) *
      ((y₀ - yStar) + ∫ s in t₀..t.1, gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) s)),
      continuous_picardWeightedMap ht y₀ yStar K hgExt_cont hτ_nn hτ_cont v⟩
  have hP_lip : ∀ v₁ v₂ : C(Icc t₀ t₁, ℝ), dist (Pfun v₁) (Pfun v₂) ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
    intro v₁ v₂
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    exact weighted_picard_lip_step ht hK L hL le_rfl hgExt_cont hτ_nn hτ_cont
      (fun s _ ↦ hgExt_lip _ _) t
  have hP_contract : ContractingWith (1 / 2 : NNReal) Pfun :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul hP_lip⟩
  have hP_maps : MapsTo Pfun B B := by
    intro v hv
    refine ⟨?_, fun t ↦ ?_⟩
    · simp [Pfun, t₀Icc]
    · have hg0_ext : gExt (fun _ ↦ yStar) = 0 := by
        dsimp [gExt]
        rw [hproj_eq _ (fun _ ↦ by simpa using hR₀.le)]
        exact hg0
      have hds_bd : ∀ r ∈ Icc t₀ t.1,
          |gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) r)| ≤
            S * M₀ * Real.exp (K * (r - t₀)) := by
        intro r hr
        have hr1 : r ∈ Icc t₀ t₁ := Icc_subset_Icc_right t.2.2 hr
        rw [← sub_zero (gExt _), ← hg0_ext]
        refine (hgExt_lip _ _).trans ?_
        have hcomp : ∀ j : Fin (n + 1),
            |delayState τ (evalCurve t₀ t₁ ht yStar K v) r j - yStar| ≤
              M₀ * Real.exp (K * (r - t₀)) := by
          intro j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact abs_evalCurve_sub_le t₀ t₁ ht yStar K hK.le v hv.2 (s := ⟨r, hr1⟩) le_rfl
          · exact abs_evalCurve_sub_le t₀ t₁ ht yStar K hK.le v hv.2 (s := ⟨r, hr1⟩)
              (sub_le_self r (hτ_nn i r hr1))
        calc ∑ i, L i * |delayState τ (evalCurve t₀ t₁ ht yStar K v) r i - yStar|
            ≤ ∑ i, L i * (M₀ * Real.exp (K * (r - t₀))) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcomp i) (hL i)
          _ = S * M₀ * Real.exp (K * (r - t₀)) := by
              rw [← Finset.sum_mul]; dsimp [S, M₀]; ring
      have hc_v : ContinuousOn
          (fun r ↦ gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) r)) (Icc t₀ t₁) :=
        hgExt_cont.comp_continuousOn (continuousOn_delayState hτ_nn hτ_cont (fun r hr ↦ by
          rw [evalCurve_le t₀ t₁ ht yStar K v hr, evalCurve_le t₀ t₁ ht yStar K v le_rfl])
          (continuous_evalCurve t₀ t₁ ht yStar K v).continuousOn)
      have hi_v : IntervalIntegrable
          (fun r ↦ gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) r)) volume t₀ t.1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1]
        exact (hc_v.mono (Icc_subset_Icc_right t.2.2)).integrableOn_Icc
      have hint_bd : |∫ r in t₀..t.1,
            gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) r)| ≤
          S * M₀ * ∫ r in t₀..t.1, Real.exp (K * (r - t₀)) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans ?_
        have hint_exp : IntervalIntegrable
            (fun r ↦ S * M₀ * Real.exp (K * (r - t₀))) volume t₀ t.1 :=
          Continuous.intervalIntegrable (by fun_prop) t₀ t.1
        have hm := intervalIntegral.integral_mono_on_of_le_Ioo t.2.1 hi_v.norm hint_exp
          (fun r hr ↦ by simpa [Real.norm_eq_abs] using hds_bd r (Ioo_subset_Icc_self hr))
        refine hm.trans_eq ?_
        rw [intervalIntegral.integral_const_mul]
      have hexp_le1 : Real.exp (-K * (t.1 - t₀)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [t.2.1]
      have hS_div : S / K ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hK (by norm_num)]
        linarith
      have hP_eq : |Pfun v t| = Real.exp (-K * (t.1 - t₀)) *
          |(y₀ - yStar) + ∫ r in t₀..t.1,
            gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) r)| := by
        dsimp [Pfun]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [hP_eq]
      calc Real.exp (-K * (t.1 - t₀)) * |(y₀ - yStar) + ∫ r in t₀..t.1,
              gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) r)|
          ≤ Real.exp (-K * (t.1 - t₀)) * (|y₀ - yStar| +
              |∫ r in t₀..t.1, gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) r)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
        _ ≤ Real.exp (-K * (t.1 - t₀)) * |y₀ - yStar| +
              S * M₀ *
                (Real.exp (-K * (t.1 - t₀)) * ∫ r in t₀..t.1, Real.exp (K * (r - t₀))) := by
            rw [mul_add]
            have h1 : Real.exp (-K * (t.1 - t₀)) *
                |∫ r in t₀..t.1, gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v) r)| ≤
                Real.exp (-K * (t.1 - t₀)) *
                  (S * M₀ * ∫ r in t₀..t.1, Real.exp (K * (r - t₀))) :=
              mul_le_mul_of_nonneg_left hint_bd (Real.exp_pos _).le
            linarith
        _ ≤ 1 * |y₀ - yStar| + S * M₀ * (1 / K) := by
            gcongr; exact picard_integral_exp_bound hK
        _ = |y₀ - yStar| + (S / K) * M₀ := by ring
        _ ≤ |y₀ - yStar| + (1 / 2) * M₀ := by gcongr
        _ = M₀ := by dsimp [M₀]; ring
  obtain ⟨⟨v, hv_mem⟩, hv_fix, _, _⟩ :=
    hP_contract.restrict hP_maps |>.exists_fixedPoint ⟨v₀, hv₀_mem⟩ (edist_ne_top _ _)
  have hv_pt : Pfun v = v := Subtype.ext_iff.mp hv_fix
  let y : ℝ → ℝ := evalCurve t₀ t₁ ht yStar K v
  have hy_mem_all : ∀ x : ℝ, |y x - yStar| ≤ R₀ := fun x ↦ by
    have hbd : ∀ r ≤ t₁, |evalCurve t₀ t₁ ht yStar K v r - yStar| ≤ M₀ * Real.exp (K * (t₁ - t₀)) :=
      fun r hr ↦ abs_evalCurve_sub_le t₀ t₁ ht yStar K hK.le v hv_mem.2
        (s := ⟨t₁, right_mem_Icc.mpr ht⟩) hr
    rcases le_total x t₁ with hle | hge
    · exact (hbd x hle).trans hy₀
    · have hyx : y x = y t₁ := by
        simp [y, evalCurve, projIcc_of_right_le ht hge]
      rw [hyx]
      exact (hbd t₁ le_rfl).trans hy₀
  have hy_init : ∀ x ≤ t₀, y x = y₀ := fun x hx ↦ by
    dsimp [y]
    rw [evalCurve_le t₀ t₁ ht yStar K v hx, hv_mem.1]
    ring
  have hy_int_ext : ∀ x ∈ Icc t₀ t₁, y x = y₀ +
      ∫ s in t₀..x, gExt (delayState τ y s) := fun x hx ↦ by
    have hpt := congrArg (fun w : C(Icc t₀ t₁, ℝ) ↦ w ⟨x, hx⟩) hv_pt
    dsimp [Pfun] at hpt
    have hmul := congrArg (fun z ↦ Real.exp (K * (x - t₀)) * z) hpt
    have hexp_id : Real.exp (K * (x - t₀)) * Real.exp (-K * (x - t₀)) = 1 := by
      rw [← Real.exp_add]
      have : K * (x - t₀) + -K * (x - t₀) = 0 := by ring
      rw [this, Real.exp_zero]
    rw [← mul_assoc, hexp_id, one_mul] at hmul
    have hyx : y x = yStar + Real.exp (K * (x - t₀)) * v ⟨x, hx⟩ := by
      simp [y, evalCurve, projIcc_of_mem ht hx]
    rw [hyx, ← hmul]
    ring
  have hy_sol_ext : IsTimeDepDelaySolIcc gExt τ t₀ t₁ y₀ y :=
    (isTimeDepDelaySolIcc_iff_integral ht hgExt_cont hτ_nn hτ_cont).mpr
      ⟨hy_init, (continuous_evalCurve t₀ t₁ ht yStar K v).continuousOn, hy_int_ext⟩
  have hgExt_eq_y : ∀ s ∈ Icc t₀ t₁, gExt (delayState τ y s) = g (delayState τ y s) := by
    intro s hs
    dsimp [gExt]
    rw [hproj_eq _ (delayState_mem_closedBall (fun i ↦ hτ_nn i s hs) (fun r _ ↦ hy_mem_all r))]
  have hy_sol : IsTimeDepDelaySolIcc g τ t₀ t₁ y₀ y :=
    ⟨hy_sol_ext.1, hy_sol_ext.2.1, fun s hs ↦ by
      rw [← hgExt_eq_y s hs]
      exact hy_sol_ext.2.2 s hs⟩
  refine ⟨y, ⟨hy_sol, hy_mem_all⟩, fun y' hy' x hx ↦ ?_⟩
  have hy₀_lt : 2 * |y₀ - yStar| * Real.exp (S * (t₁ - t₀)) ≤ R₀ := by
    have hle_exp : Real.exp (S * (t₁ - t₀)) ≤ Real.exp (K * (t₁ - t₀)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr ht))
      dsimp [K]; linarith
    calc 2 * |y₀ - yStar| * Real.exp (S * (t₁ - t₀))
        ≤ 2 * |y₀ - yStar| * Real.exp (K * (t₁ - t₀)) := by gcongr
      _ ≤ R₀ := hy₀
  have hy'_bd : ∀ s ∈ Icc t₀ t₁, |y' s - yStar| < R₀ :=
    solIcc_mem_closedBall_of_lt ht hR₀ hg0 hL hg_lip hτ_nn hτ_cont hy₀_lt hy'
  have hy'_mem_le : ∀ s ≤ t₁, |y' s - yStar| ≤ R₀ := fun s hs ↦ by
    rcases le_or_gt s t₀ with hs0 | hs0
    · rw [hy'.init hs0]
      have hexp1 : 1 ≤ Real.exp (K * (t₁ - t₀)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hK.le (sub_nonneg.mpr ht))
      have : 2 * |y₀ - yStar| ≤ R₀ :=
        le_trans (le_mul_of_one_le_right (by positivity) hexp1) hy₀
      linarith [abs_nonneg (y₀ - yStar)]
    · exact (hy'_bd s ⟨hs0.le, hs⟩).le
  have hy'_sol_ext : IsTimeDepDelaySolIcc gExt τ t₀ t₁ y₀ y' := by
    refine ⟨hy'.1, hy'.2.1, fun s hs ↦ ?_⟩
    have heq : gExt (delayState τ y' s) = g (delayState τ y' s) := by
      dsimp [gExt]
      rw [hproj_eq _ (delayState_mem_closedBall (fun i ↦ hτ_nn i s hs)
        (fun r hr ↦ hy'_mem_le r (hr.trans hs.2)))]
    rw [heq]
    exact hy'.2.2 s hs
  have hy'_int : ∀ t ∈ Icc t₀ t₁, y' t = y₀ + ∫ s in t₀..t, gExt (delayState τ y' s) :=
    fun t ht_mem ↦ hy'_sol_ext.eq_integral hgExt_cont hτ_nn hτ_cont ht_mem
  have hv'_cont : Continuous fun t : Icc t₀ t₁ ↦ Real.exp (-K * (t.1 - t₀)) * (y' t.1 - yStar) := by
    have h1 : Continuous fun t : Icc t₀ t₁ ↦ Real.exp (-K * (t.1 - t₀)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.sub continuous_const))
    have h2 : Continuous fun t : Icc t₀ t₁ ↦ y' t.1 - yStar :=
      (hy'.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2).sub continuous_const
    exact h1.mul h2
  let v' : C(Icc t₀ t₁, ℝ) := ⟨_, hv'_cont⟩
  have heval_v' : ∀ r ≤ t₁, evalCurve t₀ t₁ ht yStar K v' r = y' r := fun r hr ↦ by
    rcases le_or_gt r t₀ with hr0 | hr0
    · rw [evalCurve_le t₀ t₁ ht yStar K v' hr0, hy'.init hr0]
      dsimp [v']
      rw [hy'.init le_rfl]
      simp
    · have hmem : r ∈ Icc t₀ t₁ := ⟨hr0.le, hr⟩
      simp only [evalCurve, projIcc_of_mem ht hmem]
      dsimp [v']
      have hexp_id : Real.exp (K * (r - t₀)) * Real.exp (-K * (r - t₀)) = 1 := by
        rw [← Real.exp_add]
        have : K * (r - t₀) + -K * (r - t₀) = 0 := by ring
        rw [this, Real.exp_zero]
      calc yStar + Real.exp (K * (r - t₀)) * (Real.exp (-K * (r - t₀)) * (y' r - yStar))
          = yStar + (Real.exp (K * (r - t₀)) * Real.exp (-K * (r - t₀))) * (y' r - yStar) := by
            ring
        _ = y' r := by rw [hexp_id, one_mul]; ring
  have hv'_fix : Pfun v' = v' := by
    ext t
    dsimp [Pfun, v']
    have hcongr : ∫ s in t₀..t.1, gExt (delayState τ (evalCurve t₀ t₁ ht yStar K v') s) =
        ∫ s in t₀..t.1, gExt (delayState τ y' s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.2.1] at hs
      have hs1 : s ≤ t₁ := hs.2.trans t.2.2
      congr 1
      ext j
      refine Fin.cases (heval_v' s hs1) (fun i ↦ ?_) j
      exact heval_v' (s - τ i s) ((sub_le_self s (hτ_nn i s ⟨hs.1, hs1⟩)).trans hs1)
    have hsub : y₀ - yStar + ∫ s in t₀..t.1, gExt (delayState τ y' s) = y' t.1 - yStar := by
      linarith [hy'_int t.1 t.2]
    rw [hcongr, hsub]
  have hv'_eq : v' = v := hP_contract.fixedPoint_unique' hv'_fix hv_pt
  rw [← heval_v' x hx]
  rcases le_or_gt x t₀ with hx0 | hx0
  · rw [evalCurve_le t₀ t₁ ht yStar K v' hx0, hy_init x hx0, hv'_eq, hv_mem.1]
    ring
  · simp [y, evalCurve, projIcc_of_mem ht ⟨hx0.le, hx⟩, hv'_eq]

/-- **Local Lipschitz existence and uniqueness on `[t₀, t₁)`**: for `t₀ < t₁`, under the same
local Lipschitz and smallness hypotheses on `[t₀, t₁]`, there exists a solution `y` on `[t₀, t₁)`
remaining in `|y x - yStar| ≤ R₀`, and every solution on `[t₀, t₁)` agrees with `y` on
`(-∞, t₁)`. -/
theorem exists_unique_solOn_of_localLipschitz {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ t₁ y₀ yStar R₀ : ℝ} {L : Fin (n + 1) → ℝ}
    (ht : t₀ < t₁) (hR₀ : 0 < R₀) (hg0 : g (fun _ ↦ yStar) = 0)
    (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, (∀ i, |u i - yStar| ≤ R₀) → (∀ i, |v i - yStar| ≤ R₀) →
      |g u - g v| ≤ ∑ i, L i * |u i - v i|)
    (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ t₁))
    (hy₀ : 2 * |y₀ - yStar| * Real.exp ((2 * (∑ i, L i) + 1) * (t₁ - t₀)) ≤ R₀) :
    ∃ y : ℝ → ℝ,
      (IsTimeDepDelaySolOn g τ t₀ t₁ y₀ y ∧ ∀ x : ℝ, |y x - yStar| ≤ R₀) ∧
      ∀ y', IsTimeDepDelaySolOn g τ t₀ t₁ y₀ y' → ∀ x < t₁, y' x = y x := by
  obtain ⟨y, ⟨hy_sol, hy_mem⟩, _⟩ :=
    exists_unique_solIcc_of_localLipschitz ht.le hR₀ hg0 hL hg_lip hτ_nn hτ_cont hy₀
  refine ⟨y, ⟨hy_sol.toSolOn, hy_mem⟩, fun y' hy' x hx ↦ ?_⟩
  obtain ⟨t₂, ht₂_gt, ht₂_lt⟩ := exists_between (max_lt ht hx)
  have ht₀t₂ : t₀ ≤ t₂ := (le_max_left t₀ x).trans ht₂_gt.le
  have hx_le : x ≤ t₂ := (le_max_right t₀ x).trans ht₂_gt.le
  have hy'_Icc : IsTimeDepDelaySolIcc g τ t₀ t₂ y₀ y' :=
    ⟨hy'.1, hy'.2.1.mono (Icc_subset_Ico_right ht₂_lt),
      fun s hs ↦ (hy'.2.2 s (Icc_subset_Ico_right ht₂_lt hs)).mono (Icc_subset_Ico_right ht₂_lt)⟩
  have hy₀_t₂ : 2 * |y₀ - yStar| * Real.exp ((2 * (∑ i, L i) + 1) * (t₂ - t₀)) ≤ R₀ := by
    have hS_nn : 0 ≤ 2 * (∑ i, L i) + 1 := by
      have : 0 ≤ ∑ i : Fin (n + 1), L i := Finset.sum_nonneg fun i _ ↦ hL i
      linarith
    have hexp_le : Real.exp ((2 * (∑ i, L i) + 1) * (t₂ - t₀)) ≤
        Real.exp ((2 * (∑ i, L i) + 1) * (t₁ - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht₂_lt.le t₀) hS_nn)
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hy₀
  obtain ⟨y₂, ⟨hy₂_sol, _⟩, hy₂_uniq⟩ :=
    exists_unique_solIcc_of_localLipschitz ht₀t₂ hR₀ hg0 hL hg_lip
      (fun i s hs ↦ hτ_nn i s (Icc_subset_Icc_right ht₂_lt.le hs))
      (fun i ↦ (hτ_cont i).mono (Icc_subset_Icc_right ht₂_lt.le)) hy₀_t₂
  have hy_sub : IsTimeDepDelaySolIcc g τ t₀ t₂ y₀ y := hy_sol.mono ht₂_lt.le
  rw [hy₂_uniq y' hy'_Icc x hx_le, hy₂_uniq y hy_sub x hx_le]

private lemma exists_unique_solIcc_of_globalLipschitz {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ t₁ y₀ : ℝ} {L : Fin (n + 1) → ℝ}
    (ht : t₀ ≤ t₁) (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, |g u - g v| ≤ ∑ i, L i * |u i - v i|)
    (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ t₁)) :
    ∃ y : ℝ → ℝ, IsTimeDepDelaySolIcc g τ t₀ t₁ y₀ y ∧
      ∀ y', IsTimeDepDelaySolIcc g τ t₀ t₁ y₀ y' → ∀ x ≤ t₁, y' x = y x := by
  let S : ℝ := ∑ i, L i
  let K : ℝ := 2 * S + 1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hL i
  have hK : 0 < K := by positivity
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / K, div_pos hε hK, fun v hdist ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hg_lip v u).trans_lt ?_
    have hsum : ∑ i, L i * |v i - u i| ≤ S * (ε / K) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hL i)
      exact (dist_le_pi_dist v u i).trans_lt hdist |>.le
    refine hsum.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hK]
    nlinarith
  let t₀Icc : Icc t₀ t₁ := ⟨t₀, left_mem_Icc.mpr ht⟩
  let Pfun : C(Icc t₀ t₁, ℝ) → C(Icc t₀ t₁, ℝ) := fun v ↦
    ⟨fun t ↦ Real.exp (-K * (t.1 - t₀)) *
      ∫ s in t₀..t.1, g (delayState τ (evalCurve t₀ t₁ ht y₀ K v) s), by
      simpa using continuous_picardWeightedMap ht y₀ y₀ K hg_cont hτ_nn hτ_cont v⟩
  have hP_lip : ∀ v₁ v₂ : C(Icc t₀ t₁, ℝ), dist (Pfun v₁) (Pfun v₂) ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
    intro v₁ v₂
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have hres := weighted_picard_lip_step (y₀ := y₀) (yStar := y₀) ht hK L hL le_rfl hg_cont
      hτ_nn hτ_cont (v₁ := v₁) (v₂ := v₂)
      (fun s _ ↦ hg_lip (delayState τ (evalCurve t₀ t₁ ht y₀ K v₁) s)
        (delayState τ (evalCurve t₀ t₁ ht y₀ K v₂) s)) t
    simpa [Pfun, Real.dist_eq, sub_self, zero_add] using hres
  have hP_contract : ContractingWith (1 / 2 : NNReal) Pfun :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul hP_lip⟩
  let v := hP_contract.fixedPoint Pfun
  have hv_pt : Pfun v = v := hP_contract.fixedPoint_isFixedPt
  have hv0 : v t₀Icc = 0 := by
    have h := congrArg (fun w : C(Icc t₀ t₁, ℝ) ↦ w t₀Icc) hv_pt
    simpa [Pfun, t₀Icc] using h.symm
  let y : ℝ → ℝ := evalCurve t₀ t₁ ht y₀ K v
  have hy_init : ∀ x ≤ t₀, y x = y₀ := fun x hx ↦ by
    dsimp [y]
    rw [evalCurve_le t₀ t₁ ht y₀ K v hx, hv0, add_zero]
  have hy_int : ∀ x ∈ Icc t₀ t₁, y x = y₀ + ∫ s in t₀..x, g (delayState τ y s) := fun x hx ↦ by
    have hpt := congrArg (fun w : C(Icc t₀ t₁, ℝ) ↦ w ⟨x, hx⟩) hv_pt
    dsimp [Pfun] at hpt
    have hmul := congrArg (fun z ↦ Real.exp (K * (x - t₀)) * z) hpt
    have hexp_id : Real.exp (K * (x - t₀)) * Real.exp (-K * (x - t₀)) = 1 := by
      rw [← Real.exp_add]
      have : K * (x - t₀) + -K * (x - t₀) = 0 := by ring
      rw [this, Real.exp_zero]
    rw [← mul_assoc, hexp_id, one_mul] at hmul
    have hyx : y x = y₀ + Real.exp (K * (x - t₀)) * v ⟨x, hx⟩ := by
      simp [y, evalCurve, projIcc_of_mem ht hx]
    rw [hyx, ← hmul]
  have hy_sol : IsTimeDepDelaySolIcc g τ t₀ t₁ y₀ y :=
    (isTimeDepDelaySolIcc_iff_integral ht hg_cont hτ_nn hτ_cont).mpr
      ⟨hy_init, (continuous_evalCurve t₀ t₁ ht y₀ K v).continuousOn, hy_int⟩
  refine ⟨y, hy_sol, fun y' hy' x hx ↦ ?_⟩
  have hy'_int : ∀ t ∈ Icc t₀ t₁, y' t = y₀ + ∫ s in t₀..t, g (delayState τ y' s) :=
    fun t ht_mem ↦ hy'.eq_integral hg_cont hτ_nn hτ_cont ht_mem
  have hv'_cont : Continuous fun t : Icc t₀ t₁ ↦ Real.exp (-K * (t.1 - t₀)) * (y' t.1 - y₀) := by
    have h1 : Continuous fun t : Icc t₀ t₁ ↦ Real.exp (-K * (t.1 - t₀)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.sub continuous_const))
    have h2 : Continuous fun t : Icc t₀ t₁ ↦ y' t.1 - y₀ :=
      (hy'.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2).sub continuous_const
    exact h1.mul h2
  let v' : C(Icc t₀ t₁, ℝ) := ⟨_, hv'_cont⟩
  have heval_v' : ∀ r ≤ t₁, evalCurve t₀ t₁ ht y₀ K v' r = y' r := fun r hr ↦ by
    rcases le_or_gt r t₀ with hr0 | hr0
    · rw [evalCurve_le t₀ t₁ ht y₀ K v' hr0, hy'.init hr0]
      dsimp [v']
      rw [hy'.init le_rfl]
      simp
    · have hmem : r ∈ Icc t₀ t₁ := ⟨hr0.le, hr⟩
      simp only [evalCurve, projIcc_of_mem ht hmem]
      dsimp [v']
      have hexp_id : Real.exp (K * (r - t₀)) * Real.exp (-K * (r - t₀)) = 1 := by
        rw [← Real.exp_add]
        have : K * (r - t₀) + -K * (r - t₀) = 0 := by ring
        rw [this, Real.exp_zero]
      calc y₀ + Real.exp (K * (r - t₀)) * (Real.exp (-K * (r - t₀)) * (y' r - y₀))
          = y₀ + (Real.exp (K * (r - t₀)) * Real.exp (-K * (r - t₀))) * (y' r - y₀) := by
            ring
        _ = y' r := by rw [hexp_id, one_mul]; ring
  have hv'_fix : Pfun v' = v' := by
    ext t
    dsimp [Pfun, v']
    have hcongr : ∫ s in t₀..t.1, g (delayState τ (evalCurve t₀ t₁ ht y₀ K v') s) =
        ∫ s in t₀..t.1, g (delayState τ y' s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.2.1] at hs
      have hs1 : s ≤ t₁ := hs.2.trans t.2.2
      congr 1
      ext j
      refine Fin.cases (heval_v' s hs1) (fun i ↦ ?_) j
      exact heval_v' (s - τ i s) ((sub_le_self s (hτ_nn i s ⟨hs.1, hs1⟩)).trans hs1)
    have hsub : ∫ s in t₀..t.1, g (delayState τ y' s) = y' t.1 - y₀ := by
      linarith [hy'_int t.1 t.2]
    rw [hcongr, hsub]
  have hv'_eq : v' = v := hP_contract.fixedPoint_unique hv'_fix
  rw [← heval_v' x hx]
  rcases le_or_gt x t₀ with hx0 | hx0
  · rw [evalCurve_le t₀ t₁ ht y₀ K v' hx0, hy_init x hx0, hv'_eq, hv0, add_zero]
  · simp [y, evalCurve, projIcc_of_mem ht ⟨hx0.le, hx⟩, hv'_eq]

/-- **Global Lipschitz existence and uniqueness on `[t₀, ∞)`**: if `g` is globally Lipschitz
and `τ` is continuous and nonnegative on `[t₀, ∞)`, then for every initial value `y₀ : ℝ` there
exists a unique global solution `y` to the time-dependent DDE. -/
theorem exists_unique_globalSol_of_lipschitz {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ y₀ : ℝ} {L : Fin (n + 1) → ℝ}
    (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, |g u - g v| ≤ ∑ i, L i * |u i - v i|)
    (hτ_nn : ∀ i, ∀ t ∈ Ici t₀, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Ici t₀)) :
    ∃! y : ℝ → ℝ, IsGlobalTimeDepDelaySol g τ t₀ y₀ y := by
  have hex : ∀ k : ℕ, ∃ y : ℝ → ℝ,
      IsTimeDepDelaySolIcc g τ t₀ (t₀ + (k : ℝ)) y₀ y ∧
      ∀ y', IsTimeDepDelaySolIcc g τ t₀ (t₀ + (k : ℝ)) y₀ y' →
        ∀ x ≤ t₀ + (k : ℝ), y' x = y x := fun k ↦
    exists_unique_solIcc_of_globalLipschitz (by linarith [Nat.cast_nonneg (α := ℝ) k]) hL hg_lip
      (fun i t ht ↦ hτ_nn i t ht.1) (fun i ↦ (hτ_cont i).mono Icc_subset_Ici_self)
  choose yN hyN_sol hyN_uniq using hex
  let y : ℝ → ℝ := fun x ↦ yN (Nat.ceil (max 0 (x - t₀))) x
  have hy_agree : ∀ (N : ℕ) {x : ℝ}, x ≤ t₀ + (N : ℝ) → y x = yN N x := by
    intro N x hx
    let k : ℕ := Nat.ceil (max 0 (x - t₀))
    have hk_le : k ≤ N := Nat.ceil_le.mpr (max_le (Nat.cast_nonneg N) (by linarith))
    have hx_le_k : x ≤ t₀ + (k : ℝ) := by
      have : max 0 (x - t₀) ≤ (k : ℝ) := Nat.le_ceil _
      linarith [le_max_right 0 (x - t₀)]
    have hsub : IsTimeDepDelaySolIcc g τ t₀ (t₀ + (k : ℝ)) y₀ (yN N) :=
      (hyN_sol N).mono (by gcongr)
    exact (hyN_uniq k (yN N) hsub x hx_le_k).symm
  have hy_init : ∀ x ≤ t₀, y x = y₀ := fun x hx ↦ by
    rw [hy_agree 0 (by linarith), (hyN_sol 0).init hx]
  have hy_cont : ContinuousOn y (Ici t₀) := by
    intro t ht
    let N : ℕ := Nat.ceil (t - t₀) + 1
    have ht_lt : t < t₀ + (N : ℝ) := by
      have : t - t₀ ≤ (Nat.ceil (t - t₀) : ℝ) := Nat.le_ceil _
      push_cast [N]
      linarith
    have hcongr : EqOn y (yN N) (Icc t₀ (t₀ + (N : ℝ))) :=
      fun s hs ↦ hy_agree N hs.2
    have hmem : Icc t₀ (t₀ + (N : ℝ)) ∈ 𝓝[Ici t₀] t :=
      mem_nhdsWithin.mpr ⟨Iio (t₀ + (N : ℝ)), isOpen_Iio, mem_Iio.mpr ht_lt,
        fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂, hs₁.le⟩⟩
    have hc := ((hyN_sol N).continuousOn.congr hcongr) t ⟨ht, ht_lt.le⟩
    exact hc.mono_left (nhdsWithin_le_iff.mpr hmem)
  have hy_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt y (g (delayState τ y t)) (Ici t₀) t := by
    intro t ht
    let N : ℕ := Nat.ceil (t - t₀) + 1
    have ht_lt : t < t₀ + (N : ℝ) := by
      have : t - t₀ ≤ (Nat.ceil (t - t₀) : ℝ) := Nat.le_ceil _
      push_cast [N]
      linarith
    have hcongr : EqOn y (yN N) (Icc t₀ (t₀ + (N : ℝ))) :=
      fun s hs ↦ hy_agree N hs.2
    have hds_eq : delayState τ (yN N) t = delayState τ y t := by
      ext j
      refine Fin.cases (hy_agree N ht_lt.le).symm (fun i ↦ ?_) j
      exact (hy_agree N ((sub_le_self t (hτ_nn i t ht)).trans ht_lt.le)).symm
    have hd := ((hyN_sol N).hasDerivWithinAt ⟨ht, ht_lt.le⟩).congr
      (fun s hs ↦ hcongr hs) (hy_agree N ht_lt.le)
    rw [hds_eq] at hd
    have hmem : Icc t₀ (t₀ + (N : ℝ)) ∈ 𝓝[Ici t₀] t :=
      mem_nhdsWithin.mpr ⟨Iio (t₀ + (N : ℝ)), isOpen_Iio, mem_Iio.mpr ht_lt,
        fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂, hs₁.le⟩⟩
    exact hd.mono_of_mem_nhdsWithin hmem
  refine ⟨y, ⟨hy_init, hy_cont, hy_deriv⟩, fun y' hy' ↦ ?_⟩
  ext x
  rcases le_or_gt x t₀ with hx0 | hx0
  · rw [hy'.init hx0, hy_init x hx0]
  · let N : ℕ := Nat.ceil (x - t₀) + 1
    have hx_le : x ≤ t₀ + (N : ℝ) := by
      have : x - t₀ ≤ (Nat.ceil (x - t₀) : ℝ) := Nat.le_ceil _
      push_cast [N]
      linarith
    rw [hy_agree N hx_le]
    exact hyN_uniq N y' (hy'.toSolIcc (t₀ + (N : ℝ))) x hx_le

end Papers.arxiv_1902_03405
