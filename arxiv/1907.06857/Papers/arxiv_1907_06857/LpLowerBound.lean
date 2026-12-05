module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06857.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Papers.arxiv_1907_06857.LpIsometry
import Papers.arxiv_1907_06857.LpSphereCover
import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric

/-!
# Section 3 (Lower Bounds, Part 2): Prioritized $\ell_p \to \ell_\infty$ Dimension Lower Bound

This file formalizes **Theorem 3.3** (`thm:L2toLinftyPriorLB`) of Filtser, Gottlieb, and
Krauthgamer (`arXiv:1907.06857`): for every $\varepsilon \in (0, 1)$ and every $p \in [1, \infty]$,
there exist a finite point set $X \subseteq \ell_p^M$ and a priority ordering $\pi$ on $X$ such
that every $(1 + \varepsilon)$-distortion embedding of $X$ into $\ell_\infty$ (finite-dimensional
`LinfSpace D` or sequence space `LinfSeq`) fails to achieve prioritized dimension
$\beta(j) \le j^{1 / (6\varepsilon)}$.

## Proof strategy (unified for all $\varepsilon \in (0, 1)$ and $p \in [1, \infty]$)

1. **Analytic exponent gap** (`exponent_gap_of_mem_Ioo`): for every $\varepsilon \in (0, 1)$ with
   $D = 1 + \varepsilon$,
   $\frac{1}{6\varepsilon}\log D < -\frac{1}{2}\log(1 - D^{-2})$.
2. **Sphere net & greedy cap cover in $\ell_2^{k+1}$** (`LpSphereCover.lean`): construct a symmetric
   $\gamma$-net $A \subset S^k$ and a symmetric set $Y = c \cdot N \subset c S^k$ of size
   $O_\varepsilon((k + 1) (s')^{-k})$ covering $A$ by spherical caps of sine $s < 1/D$.
3. **Isodiametric active-coordinate lower bound** (`card_active_coords_ge`): any
   $(1 + \varepsilon)$-distortion coordinate vanishing on $Y$ fails every antipodal pair in $A$;
   extending each active coordinate via finite McShane extension and applying `TauCeti`'s Euclidean
   isodiametric inequality to shells $S_i^\pm \subseteq B_2^{k+1} \setminus B_2^{k+1}(1 - \delta)$
   forces more than $|Y|^{1/(6\varepsilon)}$ coordinates active on $Y$ for sufficiently large $k$.
4. **Transfer to all $\ell_p$, $p \in [1, \infty]$**: compose with the exact finite isometric
   embedding $\ell_2^{k+1} \hookrightarrow \ell_p^M$ (`LpIsometry.exists_lp_isometry_of_euclidean`).
-/

namespace Papers.arxiv_1907_06857

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace BigOperators Topology

/-! ### Section 1: Analytic exponent gap for all $\varepsilon \in (0, 1)$ -/

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  have h2 := inv_anti₀ hpos h1
  simpa using h2

/-- Fundamental analytic gap for Theorem 3.3: for every `ε ∈ (0, 1)` with `D = 1 + ε`,
`(1 / (6 * ε)) * log D < -(1 / 2) * log (1 - 1 / D ^ 2)`. -/
private lemma exponent_gap_of_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 / (6 * ε)) * Real.log (1 + ε) <
      -(1 / 2) * Real.log (1 - 1 / (1 + ε) ^ 2) := by
  set D : ℝ := 1 + ε
  have hD1 : 1 < D := by dsimp only [D]; linarith
  have hD2 : D < 2 := by dsimp only [D]; linarith
  have hDpos : 0 < D := by linarith
  have hsub_pos : 0 < 1 - 1 / D ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hDpos)]; nlinarith
  have hrew : -(1 / 2) * Real.log (1 - 1 / D ^ 2) =
      (1 / 2) * Real.log (D ^ 2 / (D ^ 2 - 1)) := by
    have hinv : (1 - 1 / D ^ 2)⁻¹ = D ^ 2 / (D ^ 2 - 1) := by
      have hden : D ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hDpos.ne', hden]
    rw [← hinv, Real.log_inv]; ring
  rw [hrew]
  -- Suffices to show `Real.log D < 3 * ε * Real.log (D ^ 2 / (D ^ 2 - 1))`.
  suffices hmain : Real.log D < 3 * ε * Real.log (D ^ 2 / (D ^ 2 - 1)) by
    have hmul := mul_lt_mul_of_pos_left hmain (by positivity : (0 : ℝ) < 1 / (6 * ε))
    have hlhs : 1 / (6 * ε) * (3 * ε * Real.log (D ^ 2 / (D ^ 2 - 1))) =
        1 / 2 * Real.log (D ^ 2 / (D ^ 2 - 1)) := by
      field_simp [hε0.ne']; ring
    linarith
  have hratio_eq : D ^ 2 / (D ^ 2 - 1) = 1 + 1 / (2 * ε + ε ^ 2) := by
    have hden : D ^ 2 - 1 = 2 * ε + ε ^ 2 := by dsimp only [D]; ring
    rw [hden]
    have hpos : 0 < 2 * ε + ε ^ 2 := by positivity
    field_simp [hpos.ne']
    dsimp only [D]; ring
  rcases le_or_gt ε (1 / 2) with hle | hgt
  · have hlogD : Real.log D ≤ ε := by
      have := Real.log_le_sub_one_of_pos hDpos
      dsimp only [D] at this ⊢; linarith
    have hden_le : 2 * ε + ε ^ 2 ≤ 5 / 4 := by nlinarith
    have hrat_ge : (9 / 5 : ℝ) ≤ D ^ 2 / (D ^ 2 - 1) := by
      rw [hratio_eq]
      have hinv : (4 / 5 : ℝ) ≤ 1 / (2 * ε + ε ^ 2) := by
        rw [one_div]; exact (le_inv_comm₀ (by positivity) (by norm_num)).mp (by linarith)
      linarith
    have hexp_lt : Real.exp (1 / 3) < 9 / 5 := by
      have h1 := exp_le_inv_one_sub (by norm_num : (1 / 3 : ℝ) < 1)
      have h2 : ((1 - 1 / 3 : ℝ)⁻¹) < 9 / 5 := by norm_num
      linarith
    have hlog_gt : (1 / 3 : ℝ) < Real.log (D ^ 2 / (D ^ 2 - 1)) := by
      have h1 : (1 / 3 : ℝ) < Real.log (9 / 5) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact hexp_lt
      exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hrat_ge)
    nlinarith
  · have hlogD : Real.log D < (5 / 6 : ℝ) * ε := by
      rw [Real.log_lt_iff_lt_exp hDpos]
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (5 / 6) * ε) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, div_one,
        pow_one, Nat.cast_one, zero_add] at hsum
      have hquad : D < 1 + (5 / 6) * ε + ((5 / 6) * ε) ^ 2 / 2 := by
        dsimp only [D]; nlinarith
      linarith
    have hden_lt : 2 * ε + ε ^ 2 < 3 := by nlinarith
    have hrat_gt : (4 / 3 : ℝ) < D ^ 2 / (D ^ 2 - 1) := by
      rw [hratio_eq]
      have hinv : (1 / 3 : ℝ) < 1 / (2 * ε + ε ^ 2) := by
        rw [one_div, one_div]; exact inv_strictAnti₀ (by positivity) hden_lt
      linarith
    have hexp_lt : Real.exp (5 / 18) < 4 / 3 := by
      have hstep := exp_le_inv_one_sub (by norm_num : (1 / 18 : ℝ) < 1)
      have hpow : Real.exp (5 / 18) = (Real.exp (1 / 18)) ^ 5 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hpow]
      have hle5 : (Real.exp (1 / 18)) ^ 5 ≤ ((1 - 1 / 18 : ℝ)⁻¹) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hstep 5
      have hnum : ((1 - 1 / 18 : ℝ)⁻¹) ^ 5 < 4 / 3 := by norm_num
      linarith
    have hlog_gt : (5 / 18 : ℝ) < Real.log (D ^ 2 / (D ^ 2 - 1)) := by
      have h1 : (5 / 18 : ℝ) < Real.log (4 / 3) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact hexp_lt
      exact h1.trans (Real.log_lt_log (by norm_num) hrat_gt)
    nlinarith

/-- Choose concrete positive constants `(s', s, γ, δ)` depending only on `ε ∈ (0, 1)` preserving
a strict exponential gap between the spherical cap cover and the isodiametric shell bound. -/
private lemma exists_sphere_params {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (s' s γ δ : ℝ),
      0 < s' ∧ s' < s ∧ s < 1 / (1 + ε) ∧
      0 < γ ∧ (1 + ε) * γ < 1 ∧
      0 < δ ∧ δ < 1 ∧
      let D' := (1 + ε) / (1 - (1 + ε) * γ)
      0 < 1 - 1 / D' ^ 2 + δ ^ 2 / 4 ∧
      1 - 1 / D' ^ 2 + δ ^ 2 / 4 < 1 ∧
      (1 / (6 * ε)) * Real.log (1 / s') <
        -(1 / 2) * Real.log (1 - 1 / D' ^ 2 + δ ^ 2 / 4) := by
  set D : ℝ := 1 + ε
  have hD1 : 1 < D := by dsimp only [D]; linarith
  have hDpos : 0 < D := by linarith
  have hgap_strict := exponent_gap_of_mem_Ioo hε0 hε1
  set rhs0 : ℝ := -(1 / 2) * Real.log (1 - 1 / D ^ 2)
  set lhs0 : ℝ := (1 / (6 * ε)) * Real.log D
  set mid : ℝ := (lhs0 + rhs0) / 2
  have hlhs_lt : lhs0 < mid := by dsimp only [mid]; linarith
  have hmid_lt : mid < rhs0 := by dsimp only [mid]; linarith
  -- Choose `s' < s < 1 / D` close enough to `1 / D` so `(1 / (6 * ε)) * log (1 / s') < mid`.
  have hcont_s : ContinuousAt (fun x : ℝ ↦ (1 / (6 * ε)) * Real.log (1 / x)) (1 / D) := by
    have h1 : (1 / D : ℝ) ≠ 0 := by positivity
    have h2 : (1 / (1 / D) : ℝ) ≠ 0 := by positivity
    exact continuousAt_const.mul ((Real.continuousAt_log h2).comp (continuousAt_const.div
      continuousAt_id h1))
  have hval_s : (1 / (6 * ε)) * Real.log (1 / (1 / D)) = lhs0 := by simp [lhs0]
  have hev_s : ∀ᶠ x in 𝓝 (1 / D), (1 / (6 * ε)) * Real.log (1 / x) < mid := by
    have := hcont_s.tendsto.eventually (Iio_mem_nhds (by rwa [hval_s] : _ < mid))
    exact this
  rw [Metric.eventually_nhds_iff] at hev_s
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev_s
  let step_s : ℝ := min (r₁ / 2) (1 / (4 * D))
  have hstep_s_pos : 0 < step_s := lt_min (by positivity) (by positivity)
  let s' : ℝ := 1 / D - step_s
  let s : ℝ := 1 / D - step_s / 2
  have hs'_pos : 0 < s' := by
    have h1 : step_s ≤ 1 / (4 * D) := min_le_right _ _
    have h2 : 1 / (4 * D) < 1 / D := by
      rw [div_lt_div_iff₀ (by positivity) hDpos]; linarith
    dsimp only [s']; linarith
  have hs'_lt_s : s' < s := by dsimp only [s', s]; linarith
  have hs_lt : s < 1 / D := by dsimp only [s]; linarith
  have hs'_bound : (1 / (6 * ε)) * Real.log (1 / s') < mid := by
    refine hr₁ ?_
    rw [Real.dist_eq, show s' - 1 / D = -step_s by dsimp only [s']; ring, abs_neg,
      abs_of_pos hstep_s_pos]
    have : step_s ≤ r₁ / 2 := min_le_left _ _
    linarith
  -- Choose `γ` and `δ` small enough so `mid < -(1 / 2) * log (1 - 1 / D'² + δ² / 4)`.
  let φ : ℝ → ℝ := fun t ↦
    1 - 1 / (D / (1 - D * t)) ^ 2 + t ^ 2 / 4
  have hφ0 : φ 0 = 1 - 1 / D ^ 2 := by simp [φ]
  have hφ0_pos : 0 < φ 0 := by
    rw [hφ0, sub_pos, div_lt_one (sq_pos_of_pos hDpos)]; nlinarith
  have hφ0_lt1 : φ 0 < 1 := by
    rw [hφ0]; linarith [show (0 : ℝ) < 1 / D ^ 2 by positivity]
  have hcont_φ : ContinuousAt φ 0 := by
    dsimp only [φ]
    have hden1 : (1 - D * (0 : ℝ)) ≠ 0 := by norm_num
    have hden2 : (D / (1 - D * (0 : ℝ))) ^ 2 ≠ 0 := by simp [hDpos.ne']
    have hinner : ContinuousAt (fun t : ℝ ↦ (D / (1 - D * t)) ^ 2) 0 :=
      (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        hden1).pow 2
    exact (continuousAt_const.sub (continuousAt_const.div hinner hden2)).add
      ((continuousAt_id.pow 2).div_const 4)
  have hcont_rhs : ContinuousAt (fun t : ℝ ↦ -(1 / 2) * Real.log (φ t)) 0 :=
    continuousAt_const.mul ((Real.continuousAt_log hφ0_pos.ne').comp hcont_φ)
  have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < φ t ∧ φ t < 1 ∧ mid < -(1 / 2) * Real.log (φ t) := by
    have h1 := hcont_φ.tendsto.eventually (Ioi_mem_nhds hφ0_pos)
    have h2 := hcont_φ.tendsto.eventually (Iio_mem_nhds hφ0_lt1)
    have h3 := hcont_rhs.tendsto.eventually (Ioi_mem_nhds (by simpa [hφ0, rhs0] using hmid_lt))
    exact h1.and (h2.and h3)
  rw [Metric.eventually_nhds_iff] at hev_t
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hev_t
  let t : ℝ := min (r₂ / 2) (1 / (2 * D))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt1 : t < 1 := by
    have h1 : t ≤ 1 / (2 * D) := min_le_right _ _
    have h2 : 1 / (2 * D) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hDt_lt1 : D * t < 1 := by
    have h1 : t ≤ 1 / (2 * D) := min_le_right _ _
    have h2 : D * t ≤ D * (1 / (2 * D)) := mul_le_mul_of_nonneg_left h1 hDpos.le
    have h3 : D * (1 / (2 * D)) = 1 / 2 := by field_simp [hDpos.ne']
    linarith
  have ht_good := hr₂ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    have : t ≤ r₂ / 2 := min_le_left _ _
    linarith)
  refine ⟨s', s, t, t, hs'_pos, hs'_lt_s, hs_lt, ht_pos, hDt_lt1, ht_pos, ht_lt1,
    ht_good.1, ht_good.2.1, hs'_bound.trans ht_good.2.2⟩

/-! ### Section 2: Isodiametric active-coordinate lower bound on $A \cup Y$ -/

/-- For a `(1 + ε)`-distortion embedding `f : ↥(A ∪ Y) → LinfSpace M` where `A` is a symmetric
`γ`-net of `S^k` and `Y = c • N` covers `A` with sine `s < 1 / (1 + ε)`, the number of coordinates
non-vanishing on `Y` is at least
`((1 - (1 - δ) ^ (k + 1)) / 2) * (1 - 1 / D' ^ 2 + δ ^ 2 / 4) ^ (-(k + 1) / 2)`. -/
private lemma card_active_coords_ge {k M : ℕ} {D s γ δ : ℝ}
    (hD1 : 1 < D) (hs0 : 0 < s) (hDs : D * s < 1)
    (hDγ : D * γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A N : Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (hA_ne : A.Nonempty) (hA_norm : ∀ a ∈ A, ‖a‖ = 1) (hA_sym : ∀ a ∈ A, -a ∈ A)
    (hA_cov : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), ‖x‖ = 1 → ∃ a ∈ A, ‖x - a‖ < γ)
    (hN_norm : ∀ u ∈ N, ‖u‖ = 1) (hN_sym : ∀ u ∈ N, -u ∈ N)
    (hN_cov : ∀ a ∈ A, ∃ u ∈ N, √(1 - s ^ 2) ≤ ⟪a, u⟫)
    (f : ↥(A ∪ N.image (fun u ↦ √(1 - s ^ 2) • u)) → LinfSpace M)
    (hf : HasDistortion f D) :
    let Y := N.image (fun u ↦ √(1 - s ^ 2) • u)
    let I_act := Finset.univ.filter fun i : Fin M ↦
      ∃ y : ↥(A ∪ Y), y.1 ∈ Y ∧ f y i ≠ 0
    let D' := D / (1 - D * γ)
    1 - (1 - δ) ^ (k + 1) ≤
      2 * (I_act.card : ℝ) * (√(1 - 1 / D' ^ 2 + δ ^ 2 / 4)) ^ (k + 1) := by
  classical
  intro Y I_act D'
  rw [hasDistortion_iff] at hf
  let c : ℝ := √(1 - s ^ 2)
  have hDpos : 0 < D := by linarith
  have hs1 : s < 1 := by nlinarith
  have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hD'_pos : 0 < D' := div_pos hDpos (by linarith)
  -- Step 1: Any coordinate vanishing on all of `Y` cannot achieve `≥ 2` on any antipodal pair in
  -- `A`.
  have hvanish_fails : ∀ (i : Fin M), i ∉ I_act → ∀ a (ha : a ∈ A),
      |f ⟨a, Finset.mem_union_left Y ha⟩ i -
        f ⟨-a, Finset.mem_union_left Y (hA_sym a ha)⟩ i| < 2 := by
    intro i hi a ha
    have hzeroY : ∀ u (hu : u ∈ N), f ⟨c • u, Finset.mem_union_right A
        (Finset.mem_image_of_mem _ hu)⟩ i = 0 := by
      intro u hu
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        ⟨c • u, Finset.mem_union_right A (Finset.mem_image_of_mem _ hu)⟩,
        Finset.mem_image_of_mem _ hu, hne⟩)
    obtain ⟨u, huN, hcu⟩ := hN_cov a ha
    have hdist_au : ‖a - c • u‖ ≤ s := by
      have hsq : ‖a - c • u‖ ^ 2 ≤ s ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          hA_norm a ha, hN_norm u huN, real_inner_smul_right, one_pow, mul_one, hc_sq]
        nlinarith [Real.sqrt_nonneg (1 - s ^ 2)]
      nlinarith [norm_nonneg (a - c • u)]
    have hdist_neg : ‖(-a) - c • (-u)‖ ≤ s := by
      have hrew : (-a) - c • (-u) = -(a - c • u) := by rw [smul_neg]; abel
      rw [hrew, norm_neg]; exact hdist_au
    have hlip : ∀ (p q : ↥(A ∪ Y)), |f p i - f q i| ≤ D * ‖p.1 - q.1‖ := fun p q ↦ by
      have h1 : |f p i - f q i| ≤ dist (f p) (f q) := by
        rw [dist_eq_norm, PiLp.norm_eq_ciSup]
        have hle := le_ciSup (f := fun r : Fin M ↦ ‖(f p - f q) r‖) (Set.finite_range _).bddAbove i
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using hle
      have h2 := (hf p q).2
      rw [Subtype.dist_eq, dist_eq_norm p.1 q.1] at h2
      linarith
    let pa : ↥(A ∪ Y) := ⟨a, Finset.mem_union_left Y ha⟩
    let pna : ↥(A ∪ Y) := ⟨-a, Finset.mem_union_left Y (hA_sym a ha)⟩
    let pu : ↥(A ∪ Y) := ⟨c • u, Finset.mem_union_right A (Finset.mem_image_of_mem _ huN)⟩
    let pnu : ↥(A ∪ Y) :=
      ⟨c • (-u), Finset.mem_union_right A (Finset.mem_image_of_mem _ (hN_sym u huN))⟩
    have h1 := hlip pa pu
    have h2 := hlip pnu pna
    have hfu : f pu i = 0 := hzeroY u huN
    have hfnu : f pnu i = 0 := hzeroY (-u) (hN_sym u huN)
    have htri : |f pa i - f pna i| ≤ |f pa i - f pu i| + |f pnu i - f pna i| := by
      calc |f pa i - f pna i|
          = |(f pa i - f pu i) + (f pnu i - f pna i)| := by rw [hfu, hfnu]; ring_nf
        _ ≤ |f pa i - f pu i| + |f pnu i - f pna i| := abs_add_le _ _
    have hD1' : D * ‖a - c • u‖ ≤ D * s := mul_le_mul_of_nonneg_left hdist_au hDpos.le
    have hD2' : D * ‖c • (-u) - (-a)‖ ≤ D * s := by
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hdist_neg hDpos.le
    change |f pa i - f pna i| < 2
    linarith
  -- Step 2: Finite McShane `D`-Lipschitz extension `g i : ℝ^{k+1} → ℝ` of `f · i` from `A`.
  let g (i : Fin M) (x : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
    A.inf' hA_ne fun a ↦
      (if ha : a ∈ A then f ⟨a, Finset.mem_union_left Y ha⟩ i else 0) + D * ‖x - a‖
  have hg_agree : ∀ (i : Fin M) (a : EuclideanSpace ℝ (Fin (k + 1))) (ha : a ∈ A),
      g i a = f ⟨a, Finset.mem_union_left Y ha⟩ i := by
    intro i a ha
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le (f := fun b ↦
        (if hb : b ∈ A then f ⟨b, Finset.mem_union_left Y hb⟩ i else 0) + D * ‖a - b‖) ha
      simpa [ha] using hle
    · refine Finset.le_inf' hA_ne _ fun b hb ↦ ?_
      simp only [hb, ↓reduceDIte]
      have hlip : |f ⟨a, Finset.mem_union_left Y ha⟩ i - f ⟨b, Finset.mem_union_left Y hb⟩ i| ≤
          D * ‖a - b‖ := by
        have h1 : |f ⟨a, Finset.mem_union_left Y ha⟩ i - f ⟨b, Finset.mem_union_left Y hb⟩ i| ≤
            dist (f ⟨a, Finset.mem_union_left Y ha⟩) (f ⟨b, Finset.mem_union_left Y hb⟩) := by
          rw [dist_eq_norm, PiLp.norm_eq_ciSup]
          have hle := le_ciSup
            (f := fun r : Fin M ↦ ‖(f ⟨a, Finset.mem_union_left Y ha⟩ -
              f ⟨b, Finset.mem_union_left Y hb⟩) r‖)
            (Set.finite_range _).bddAbove i
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using hle
        have h2 := (hf ⟨a, Finset.mem_union_left Y ha⟩ ⟨b, Finset.mem_union_left Y hb⟩).2
        rw [Subtype.dist_eq, dist_eq_norm a b] at h2
        linarith
      linarith [(abs_le.mp hlip).2]
  have hg_lip : ∀ (i : Fin M) (x y : EuclideanSpace ℝ (Fin (k + 1))),
      |g i x - g i y| ≤ D * ‖x - y‖ := by
    have hone : ∀ (i : Fin M) (x y : EuclideanSpace ℝ (Fin (k + 1))),
        g i x - g i y ≤ D * ‖x - y‖ := by
      intro i x y
      obtain ⟨b, hb, hby⟩ := Finset.exists_mem_eq_inf' hA_ne
        (fun a ↦ (if ha : a ∈ A then f ⟨a, Finset.mem_union_left Y ha⟩ i else 0) + D * ‖y - a‖)
      have hgx : g i x ≤ (if hb' : b ∈ A then f ⟨b, Finset.mem_union_left Y hb'⟩ i else 0) +
          D * ‖x - b‖ := Finset.inf'_le _ hb
      have htri : ‖x - b‖ ≤ ‖x - y‖ + ‖y - b‖ := norm_sub_le_norm_sub_add_norm_sub x y b
      have hmul : D * ‖x - b‖ ≤ D * ‖x - y‖ + D * ‖y - b‖ := by nlinarith
      dsimp only [g] at hby ⊢
      linarith
    intro i x y
    rw [abs_le]
    exact ⟨by have := hone i y x; rw [norm_sub_rev] at this; linarith, hone i x y⟩
  -- Step 3: Every `x ∈ S^k` lies in `Bpos i` or `Bneg i` for some `i ∈ I_act`.
  let Bpos (i : Fin M) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {x | ‖x‖ = 1 ∧ 2 * (1 - D * γ) ≤ g i x - g i (-x)}
  let Bneg (i : Fin M) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {x | ‖x‖ = 1 ∧ 2 * (1 - D * γ) ≤ g i (-x) - g i x}
  have hsphere_cov : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), ‖x‖ = 1 →
      ∃ i ∈ I_act, x ∈ Bpos i ∨ x ∈ Bneg i := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hA_cov x hx
    have hna : -a ∈ A := hA_sym a ha
    have hdist_aa : 2 ≤ dist (f ⟨a, Finset.mem_union_left Y ha⟩)
        (f ⟨-a, Finset.mem_union_left Y hna⟩) := by
      have h1 := (hf ⟨a, Finset.mem_union_left Y ha⟩ ⟨-a, Finset.mem_union_left Y hna⟩).1
      rw [Subtype.dist_eq, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ a, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hA_norm a ha, mul_one] at h1
      exact h1
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · have h0 : dist (f ⟨a, Finset.mem_union_left Y ha⟩)
          (f ⟨-a, Finset.mem_union_left Y hna⟩) = 0 := by
        rw [dist_eq_norm, PiLp.norm_eq_ciSup]; simp
      linarith
    have hneM : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hM_pos⟩⟩
    obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image Finset.univ
      (fun r : Fin M ↦ |f ⟨a, Finset.mem_union_left Y ha⟩ r -
        f ⟨-a, Finset.mem_union_left Y hna⟩ r|) hneM
    have hge2 : 2 ≤ |f ⟨a, Finset.mem_union_left Y ha⟩ i -
        f ⟨-a, Finset.mem_union_left Y hna⟩ i| := by
      have : Nonempty (Fin M) := ⟨i⟩
      refine hdist_aa.trans ?_
      rw [dist_eq_norm, PiLp.norm_eq_ciSup]
      refine ciSup_le fun r ↦ ?_
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using hi_max r (Finset.mem_univ r)
    have hi_act : i ∈ I_act := by
      by_contra hnot
      linarith [hvanish_fails i hnot a ha]
    have hgx_lip : |g i x - g i a| ≤ D * γ :=
      (hg_lip i x a).trans (mul_le_mul_of_nonneg_left hxa.le hDpos.le)
    have hgneg_lip : |g i (-x) - g i (-a)| ≤ D * γ := by
      have h1 := hg_lip i (-x) (-a)
      have h2 : ‖-x - (-a)‖ = ‖x - a‖ := by rw [show -x - (-a) = -(x - a) by abel, norm_neg]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hxa.le hDpos.le)
    rw [← hg_agree i a ha, ← hg_agree i (-a) hna] at hge2
    have hdiff_ge : 2 * (1 - D * γ) ≤ |g i x - g i (-x)| := by
      have htri : |g i a - g i (-a)| ≤
          |g i a - g i x| + |g i x - g i (-x)| + |g i (-x) - g i (-a)| := by
        have h1 := abs_add_le (g i a - g i x) (g i x - g i (-a))
        have h2 := abs_add_le (g i x - g i (-x)) (g i (-x) - g i (-a))
        have heq1 : g i a - g i x + (g i x - g i (-a)) = g i a - g i (-a) := by ring
        have heq2 : g i x - g i (-x) + (g i (-x) - g i (-a)) = g i x - g i (-a) := by ring
        rw [heq1] at h1; rw [heq2] at h2; linarith
      rw [abs_sub_comm (g i a) (g i x)] at htri
      linarith
    refine ⟨i, hi_act, ?_⟩
    rcases le_or_gt 0 (g i x - g i (-x)) with hnn | hneg
    · left; refine ⟨hx, ?_⟩; rwa [abs_of_nonneg hnn] at hdiff_ge
    · right; refine ⟨hx, ?_⟩; rw [abs_of_neg hneg] at hdiff_ge; linarith
  -- Step 4: Diameter bound on shells `S(B) = {t • x | t ∈ Icc (1 - δ) 1, x ∈ B}`.
  let shell (B : Set (EuclideanSpace ℝ (Fin (k + 1)))) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {z | ∃ t ∈ Icc (1 - δ) 1, ∃ x ∈ B, z = t • x}
  have hshell_vol : ∀ (B : Set (EuclideanSpace ℝ (Fin (k + 1)))),
      (∀ x ∈ B, ‖x‖ = 1) →
      (∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ^ 2 ≤ 4 * (1 - 1 / D' ^ 2)) →
      volume.real (shell B) ≤
        (√(1 - 1 / D' ^ 2 + δ ^ 2 / 4)) ^ (k + 1) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
    intro B hB_norm hB_diam
    have hbdd : Bornology.IsBounded (shell B) := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (k + 1))))
        (r := 1)).subset ?_
      rintro z ⟨t, ht, x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.1]), hB_norm x hx, mul_one]
      exact ht.2
    have hdiam_le : Metric.diam (shell B) ≤ 2 * √(1 - 1 / D' ^ 2 + δ ^ 2 / 4) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro z₁ ⟨t₁, ht₁, x₁, hx₁, rfl⟩ z₂ ⟨t₂, ht₂, x₂, hx₂, rfl⟩
      rw [dist_eq_norm]
      have hsq : ‖t₁ • x₁ - t₂ • x₂‖ ^ 2 ≤ (2 * √(1 - 1 / D' ^ 2 + δ ^ 2 / 4)) ^ 2 := by
        have hident : ‖t₁ • x₁ - t₂ • x₂‖ ^ 2 = (t₁ - t₂) ^ 2 + t₁ * t₂ * ‖x₁ - x₂‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg (by linarith [ht₁.1]),
            Real.norm_of_nonneg (by linarith [ht₂.1]),
            hB_norm x₁ hx₁, hB_norm x₂ hx₂, mul_one, mul_one,
            real_inner_smul_left, real_inner_smul_right,
            norm_sub_sq_real, hB_norm x₁ hx₁, hB_norm x₂ hx₂]
          ring
        rw [hident]
        have hdt : (t₁ - t₂) ^ 2 ≤ δ ^ 2 := by
          have h1 : |t₁ - t₂| ≤ δ :=
            abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
          have := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at this
        have htprod : t₁ * t₂ ≤ 1 := by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        have hxy := hB_diam x₁ hx₁ x₂ hx₂
        have hnn_rad : 0 ≤ 1 - 1 / D' ^ 2 + δ ^ 2 / 4 := by
          have : 0 ≤ 4 * (1 - 1 / D' ^ 2) := (sq_nonneg _).trans hxy
          nlinarith [sq_nonneg δ]
        rw [mul_pow, Real.sq_sqrt hnn_rad]
        nlinarith [sq_nonneg ‖x₁ - x₂‖, mul_nonneg (by linarith [ht₁.1] : 0 ≤ t₁)
          (by linarith [ht₂.1] : 0 ≤ t₂)]
      nlinarith [norm_nonneg (t₁ • x₁ - t₂ • x₂), Real.sqrt_nonneg (1 - 1 / D' ^ 2 + δ ^ 2 / 4)]
    have hiso := MeasureTheory.Measure.addHaar_real_le_diam_div_two_pow_mul_addHaar_real_ball
      (μ := volume) hbdd
    rw [finrank_euclideanSpace_fin] at hiso
    refine hiso.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    refine pow_le_pow_left₀ (div_nonneg Metric.diam_nonneg (by norm_num)) ?_ (k + 1)
    linarith
  have hBpos_diam : ∀ i : Fin M, ∀ x ∈ Bpos i, ∀ y ∈ Bpos i,
      ‖x - y‖ ^ 2 ≤ 4 * (1 - 1 / D' ^ 2) := by
    intro i x hx y hy
    have hsum : (g i x - g i (-y)) + (g i y - g i (-x)) ≥ 4 * (1 - D * γ) := by
      linarith [hx.2, hy.2]
    have hadd_norm : 2 / D' ≤ ‖x + y‖ := by
      have hcases : 2 * (1 - D * γ) ≤ g i x - g i (-y) ∨
          2 * (1 - D * γ) ≤ g i y - g i (-x) := by
        by_contra hnot; push Not at hnot; linarith
      rcases hcases with h1 | h2
      · have hlip := (abs_le.mp (hg_lip i x (-y))).2
        rw [sub_neg_eq_add] at hlip
        have h3 : 2 * (1 - D * γ) ≤ D * ‖x + y‖ := by linarith
        dsimp only [D']
        rw [div_div_eq_mul_div, div_le_iff₀ hDpos]
        linarith
      · have hlip := (abs_le.mp (hg_lip i y (-x))).2
        rw [sub_neg_eq_add, add_comm y x] at hlip
        have h3 : 2 * (1 - D * γ) ≤ D * ‖x + y‖ := by linarith
        dsimp only [D']
        rw [div_div_eq_mul_div, div_le_iff₀ hDpos]
        linarith
    have hpar : ‖x - y‖ ^ 2 + ‖x + y‖ ^ 2 = 4 := by
      rw [norm_sub_sq_real, norm_add_sq_real, hx.1, hy.1]; ring
    have hsq : (2 / D') ^ 2 ≤ ‖x + y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hadd_norm 2
    rw [div_pow] at hsq
    have h4 : 4 * (1 - 1 / D' ^ 2) = 4 - 2 ^ 2 / D' ^ 2 := by ring
    linarith
  have hBneg_diam : ∀ i : Fin M, ∀ x ∈ Bneg i, ∀ y ∈ Bneg i,
      ‖x - y‖ ^ 2 ≤ 4 * (1 - 1 / D' ^ 2) := by
    intro i x hx y hy
    have hnx : -x ∈ Bpos i := ⟨by rw [norm_neg]; exact hx.1, by rw [neg_neg]; exact hx.2⟩
    have hny : -y ∈ Bpos i := ⟨by rw [norm_neg]; exact hy.1, by rw [neg_neg]; exact hy.2⟩
    have h1 := hBpos_diam i (-x) hnx (-y) hny
    rwa [show -x - (-y) = -(x - y) by abel, norm_neg] at h1
  -- Step 5: Cover the annulus `ball 0 1 \ closedBall 0 (1 - δ)` by `⋃_{i ∈ I_act} (shell Bpos ∪
  -- shell Bneg)`.
  let Ann : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    Metric.ball 0 1 \ Metric.closedBall 0 (1 - δ)
  have hAnn_sub : Ann ⊆ ⋃ i ∈ I_act, (shell (Bpos i) ∪ shell (Bneg i)) := by
    intro z hz
    rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hz_pos : 0 < ‖z‖ := lt_trans (by linarith) hz.2
    let x : EuclideanSpace ℝ (Fin (k + 1)) := ‖z‖⁻¹ • z
    have hx_norm : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hz_pos.ne']
    obtain ⟨i, hi, hBx⟩ := hsphere_cov x hx_norm
    rw [Set.mem_iUnion₂]
    refine ⟨i, hi, ?_⟩
    have hz_eq : z = ‖z‖ • x := by
      simp [x, smul_smul, mul_inv_cancel₀ hz_pos.ne']
    have ht_mem : ‖z‖ ∈ Icc (1 - δ) 1 := ⟨hz.2.le, hz.1.le⟩
    rcases hBx with hBp | hBn
    · exact Or.inl ⟨‖z‖, ht_mem, x, hBp, hz_eq⟩
    · exact Or.inr ⟨‖z‖, ht_mem, x, hBn, hz_eq⟩
  have hB_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hAnn_vol : volume.real Ann =
      (1 - (1 - δ) ^ (k + 1)) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 - δ) ⊆
        Metric.ball 0 1 := Metric.closedBall_subset_ball (by linarith)
    rw [measureReal_def, measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)),
      ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
      MeasureTheory.Measure.addHaar_closedBall volume 0 (by linarith),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) _), ← measureReal_def]
    ring
  have hunion_fin : ∀ i ∈ I_act,
      volume (shell (Bpos i) ∪ shell (Bneg i)) ≠ ⊤ := fun i _ ↦ by
    have hsub1 : shell (Bpos i) ⊆ Metric.closedBall 0 1 := by
      rintro z ⟨t, ht, x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.1]), hx.1, mul_one]
      exact ht.2
    have hsub2 : shell (Bneg i) ⊆ Metric.closedBall 0 1 := by
      rintro z ⟨t, ht, x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.1]), hx.1, mul_one]
      exact ht.2
    exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono (Set.union_subset hsub1 hsub2))
  have hbound_vol : volume.real Ann ≤
      2 * (I_act.card : ℝ) * (√(1 - 1 / D' ^ 2 + δ ^ 2 / 4)) ^ (k + 1) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
    have hfin_tot : volume (⋃ i ∈ I_act, (shell (Bpos i) ∪ shell (Bneg i))) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.sum_lt_top.mpr fun i hi ↦ (hunion_fin i hi).lt_top).ne
        (measure_biUnion_finset_le _ _)
    have h1 : volume.real Ann ≤
        volume.real (⋃ i ∈ I_act, (shell (Bpos i) ∪ shell (Bneg i))) :=
      measureReal_mono hAnn_sub hfin_tot
    have h2 : volume.real (⋃ i ∈ I_act, (shell (Bpos i) ∪ shell (Bneg i))) ≤
        ∑ i ∈ I_act, volume.real (shell (Bpos i) ∪ shell (Bneg i)) :=
      measureReal_biUnion_finset_le I_act (fun i ↦ shell (Bpos i) ∪ shell (Bneg i))
    have h3 : ∑ i ∈ I_act, volume.real (shell (Bpos i) ∪ shell (Bneg i)) ≤
        ∑ _i ∈ I_act, (2 * (√(1 - 1 / D' ^ 2 + δ ^ 2 / 4)) ^ (k + 1) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hu : volume.real (shell (Bpos i) ∪ shell (Bneg i)) ≤
          volume.real (shell (Bpos i)) + volume.real (shell (Bneg i)) :=
        measureReal_union_le _ _
      have hp := hshell_vol (Bpos i) (fun _ h ↦ h.1) (hBpos_diam i)
      have hn := hshell_vol (Bneg i) (fun _ h ↦ h.1) (hBneg_diam i)
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    linarith
  rw [hAnn_vol] at hbound_vol
  exact le_of_mul_le_mul_right hbound_vol hB_pos

/-! ### Section 3: Main Theorem 3.3 (`thm:L2toLinftyPriorLB`) for all $\varepsilon \in (0, 1)$,
  $p \in [1, \infty]$ -/

/-- Elementary growth lemma: for `0 < r` and `0 < C`, eventually `C * (n + 1) < exp (r * n)`. -/
private lemma exists_nat_mul_add_one_lt_exp {r C : ℝ} (hr : 0 < r) (hC : 0 < C) :
    ∃ n : ℕ, C * ((n : ℝ) + 1) < Real.exp (r * (n : ℝ)) := by
  let n : ℕ := ⌈4 * C / r ^ 2⌉₊ + 1
  refine ⟨n, ?_⟩
  have hn_ge : 4 * C / r ^ 2 ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (4 * C / r ^ 2)
    have h2 : (⌈4 * C / r ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by dsimp only [n]; push_cast; linarith
    exact h1.trans h2
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by dsimp only [n]; push_cast; linarith
  have hexp_ge : 1 + r * (n : ℝ) + (r * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (r * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ r * (n : ℝ)) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, div_one,
      pow_one, Nat.cast_one, zero_add] at hsum
    linarith
  have hquad : 4 * C * (n : ℝ) ≤ (r * (n : ℝ)) ^ 2 := by
    have h1 : 4 * C ≤ (n : ℝ) * r ^ 2 := (div_le_iff₀ (sq_pos_of_pos hr)).mp hn_ge
    nlinarith
  nlinarith

/-- Pick a large dimension index `k0` simultaneously ensuring `(1 - δ) ^ (k0 + 1) ≤ 1 / 2` and
`4 * ((C_Y * (k0 + 1)) ^ α_exp + 1) < (√R)⁻¹ * exp (gap * k0)`. -/
private lemma exists_large_k_for_sphere {δ R α_exp gap C_Y : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR0 : 0 < R) (hα : 0 < α_exp)
    (hgap : 0 < gap) (hCY : 0 < C_Y) :
    ∃ k0 : ℕ, (1 - δ) ^ (k0 + 1) ≤ 1 / 2 ∧
      4 * ((C_Y * ((k0 : ℝ) + 1)) ^ α_exp + 1) < (√R)⁻¹ * Real.exp (gap * (k0 : ℝ)) := by
  have hk1_ex : ∃ k₁ : ℕ, (1 - δ) ^ (k₁ + 1) ≤ 1 / 2 := by
    obtain ⟨m, hm⟩ := exists_nat_mul_add_one_lt_exp hδ0 (by norm_num : (0 : ℝ) < 2)
    refine ⟨m, ?_⟩
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hpow : (1 - δ) ^ (m + 1) ≤ Real.exp (-(δ * (m : ℝ))) := by
      calc (1 - δ) ^ (m + 1) ≤ (1 - δ) ^ m :=
            pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ m)
        _ ≤ (Real.exp (-δ)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp (-(δ * (m : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-(δ * (m : ℝ))) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    exact hpow.trans h2
  obtain ⟨k₁, hk₁⟩ := hk1_ex
  let r' : ℝ := gap / (2 * α_exp)
  have hr'_pos : 0 < r' := by positivity
  let B₀ : ℝ := Real.exp (α_exp * Real.log (C_Y / r') + gap / 2)
  have hB₀_pos : 0 < B₀ := Real.exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_mul_add_one_lt_exp (by positivity : 0 < gap / 2)
    (by positivity : 0 < 4 * √R * (B₀ + 1))
  let k' : ℕ := max k₁ n
  refine ⟨k', ?_, ?_⟩
  · exact (pow_le_pow_of_le_one (by linarith) (by linarith)
      (Nat.add_le_add_right (le_max_left k₁ n) 1)).trans hk₁
  · have hpow_ub : (C_Y * ((k' : ℝ) + 1)) ^ α_exp ≤ B₀ * Real.exp ((gap / 2) * (k' : ℝ)) := by
      have harg_pos : 0 < C_Y * ((k' : ℝ) + 1) := by positivity
      rw [Real.rpow_def_of_pos harg_pos]
      have hsplit : C_Y * ((k' : ℝ) + 1) = (C_Y / r') * (r' * ((k' : ℝ) + 1)) := by
        field_simp [hr'_pos.ne']
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
      have hlog_le : Real.log (r' * ((k' : ℝ) + 1)) ≤ r' * ((k' : ℝ) + 1) := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < r' * ((k' : ℝ) + 1))
        linarith
      have hexp_le : (Real.log (C_Y / r') + Real.log (r' * ((k' : ℝ) + 1))) * α_exp ≤
          (α_exp * Real.log (C_Y / r') + gap / 2) + (gap / 2) * (k' : ℝ) := by
        have h1 : r' * α_exp = gap / 2 := by dsimp only [r']; field_simp [hα.ne']
        nlinarith
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_le
    have h1_le_exp : (1 : ℝ) ≤ Real.exp ((gap / 2) * (k' : ℝ)) :=
      Real.one_le_exp (by positivity)
    have hlhs_le : 4 * ((C_Y * ((k' : ℝ) + 1)) ^ α_exp + 1) ≤
        4 * (B₀ + 1) * Real.exp ((gap / 2) * (k' : ℝ)) := by nlinarith
    have hnk' : (n : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right k₁ n
    have hB_lt : 4 * √R * (B₀ + 1) < Real.exp ((gap / 2) * (k' : ℝ)) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hexp_mono : Real.exp ((gap / 2) * (n : ℝ)) ≤ Real.exp ((gap / 2) * (k' : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnk' (by positivity))
      nlinarith
    have hsqrtR_pos : 0 < √R := Real.sqrt_pos.mpr hR0
    have hmul := mul_lt_mul_of_pos_right hB_lt (Real.exp_pos ((gap / 2) * (k' : ℝ)))
    rw [← Real.exp_add, show (gap / 2) * (k' : ℝ) + (gap / 2) * (k' : ℝ) = gap * (k' : ℝ) by ring]
      at hmul
    have hlhs_sqrt : 4 * ((C_Y * ((k' : ℝ) + 1)) ^ α_exp + 1) * √R ≤
        4 * √R * (B₀ + 1) * Real.exp ((gap / 2) * (k' : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hlhs_le hsqrtR_pos.le
      linarith
    have hdiv := (lt_div_iff₀ hsqrtR_pos).mpr (lt_of_le_of_lt hlhs_sqrt hmul)
    rwa [div_eq_inv_mul] at hdiv

/-- Build a priority ordering `π : Fin X.card ≃ ↥X` placing a subset `Y ⊆ X` in the first `Y.card`
positions. -/
private lemma exists_priority_prefix_equiv {α : Type*} {X Y : Finset α}
    (hY_sub : Y ⊆ X) :
    ∃ π : Fin X.card ≃ ↥X, ∀ y : ↥X, y.1 ∈ Y → (π.symm y).val < Y.card := by
  classical
  let Z : Finset α := X \ Y
  have hcard_split : Y.card + Z.card = X.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hY_sub
  let eY : Fin Y.card ≃ ↥Y := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let eZ : Fin Z.card ≃ ↥Z := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let eSum : Fin X.card ≃ Fin Y.card ⊕ Fin Z.card :=
    (finCongr hcard_split.symm).trans finSumFinEquiv.symm
  let eXY : Fin Y.card ⊕ Fin Z.card ≃ ↥X :=
    { toFun := fun s ↦ match s with
        | .inl i => ⟨(eY i).1, hY_sub (eY i).2⟩
        | .inr j => ⟨(eZ j).1, (Finset.sdiff_subset (eZ j).2)⟩
      invFun := fun x ↦ if hx : x.1 ∈ Y then .inl (eY.symm ⟨x.1, hx⟩)
        else .inr (eZ.symm ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
      left_inv := fun s ↦ by
        cases s with
        | inl i => simp [(eY i).2]
        | inr j =>
            have hnot : (eZ j).1 ∉ Y := (Finset.mem_sdiff.mp (eZ j).2).2
            simp [hnot]
      right_inv := fun x ↦ by
        by_cases hx : x.1 ∈ Y
        · simp [hx]
        · simp [hx] }
  refine ⟨eSum.trans eXY, fun y hy ↦ ?_⟩
  have h1 : eXY.symm y = .inl (eY.symm ⟨y.1, hy⟩) := by simp [eXY, hy]
  change (finCongr hcard_split (finSumFinEquiv (eXY.symm y))).val < Y.card
  rw [h1]
  simp [finSumFinEquiv_apply_left]

/-- Euclidean (`p = 2`) core of **Theorem 3.3 (`thm:L2toLinftyPriorLB`)**: for every `ε ∈ (0, 1)`,
there exist a dimension `d : ℕ`, a finite set `X ⊆ EuclideanSpace ℝ (Fin d)`, and a priority
ordering `π : Fin X.card ≃ ↥X` such that NO `(1 + ε)`-distortion embedding into `LinfSpace M`
has prioritized dimension `β` satisfying `β j ≤ j ^ (1 / (6 * ε))` for all `j`. -/
private lemma thm_l2_to_linfty_priority_lb {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) (π : Fin X.card ≃ ↥X),
      ∀ (M : ℕ) (f : ↥X → LinfSpace M),
        HasDistortion f (1 + ε) →
        ∀ β : ℕ → ℕ, HasPrioritizedDim f π β →
          ∃ j : Fin X.card, ((j.val + 1 : ℝ) ^ (1 / (6 * ε))) < (β (j.val + 1) : ℝ) := by
  classical
  set D : ℝ := 1 + ε
  have hD1 : 1 < D := by dsimp only [D]; linarith
  obtain ⟨s', s, γ, δ, hs'0, hs's, hs_lt, hγ0, hDγ, hδ0, hδ1, hrad_pos, hrad_lt1, hexp_gap⟩ :=
    exists_sphere_params hε0 hε1
  set c : ℝ := √(1 - s ^ 2)
  set D' : ℝ := D / (1 - D * γ)
  set R : ℝ := 1 - 1 / D' ^ 2 + δ ^ 2 / 4
  have hDs : D * s < 1 := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < D)).mp hs_lt
    linarith
  have hs1 : s < 1 := by nlinarith
  have hcs_pos : 0 < √(1 - s' ^ 2) - c := by
    have : c < √(1 - s' ^ 2) := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    linarith
  set α_exp : ℝ := 1 / (6 * ε)
  have hα_pos : 0 < α_exp := by positivity
  set gap : ℝ := (-(1 / 2) * Real.log R) - α_exp * Real.log (1 / s')
  have hgap_pos : 0 < gap := by dsimp only [gap, α_exp, R, D', D]; linarith
  let c₀ : ℝ := (√(1 - s' ^ 2) - c) / 4
  have hc₀_pos : 0 < c₀ := by positivity
  let L_net : ℝ := Real.log (4 / γ + 1) + 4
  have hL_pos : 0 < L_net := by
    have h1 : (1 : ℝ) ≤ 4 / γ + 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hγ0]
    linarith [Real.log_nonneg h1]
  let C_Y : ℝ := 2 * (L_net / c₀ + 2)
  have hCY_pos : 0 < C_Y := by positivity
  obtain ⟨k0, h1mδ, hk0_ineq⟩ :=
    exists_large_k_for_sphere hδ0 hδ1 hrad_pos hα_pos hgap_pos hCY_pos
  -- Construct `A`, `N`, `Y = c • N`, and `X = A ∪ Y` in `EuclideanSpace ℝ (Fin (k0 + 1))`.
  obtain ⟨A, hA_ne, hA_norm, hA_sym, hA_cov, hA_card⟩ := exists_sym_net_sphere (k := k0) hγ0
  let p_cap : ℝ := c₀ * s' ^ k0
  have hp_cap_pos : 0 < p_cap := by positivity
  obtain ⟨N, hN_norm, hN_sym, hN_cov, hN_card⟩ :=
    exists_sym_cap_cover (k := k0) (c := c) hp_cap_pos A
      (fun x hx ↦ volume_cap_ge hs'0 hs's hs1 (hA_norm x hx))
  let Y : Finset (EuclideanSpace ℝ (Fin (k0 + 1))) := N.image (fun u ↦ c • u)
  let X : Finset (EuclideanSpace ℝ (Fin (k0 + 1))) := A ∪ Y
  have hY_sub : Y ⊆ X := Finset.subset_union_right
  -- Bound `Y.card ≤ C_Y * (k0 + 1) * (1 / s') ^ k0`.
  have hY_card_ub : (Y.card : ℝ) ≤ C_Y * ((k0 : ℝ) + 1) * (1 / s') ^ k0 := by
    have hY_le_N : (Y.card : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hN_cast : (N.card : ℝ) ≤ 2 * ((⌈(Real.log ((A.card : ℝ) + 1) + 1) / p_cap⌉₊ : ℝ) + 1) := by
      exact_mod_cast hN_card
    have hlogA : Real.log ((A.card : ℝ) + 1) + 1 ≤ L_net * ((k0 : ℝ) + 1) := by
      have h1 : (A.card : ℝ) + 1 ≤ 3 * (4 / γ + 1) ^ (k0 + 1) := by
        have hpow_ge : (1 : ℝ) ≤ (4 / γ + 1) ^ (k0 + 1) :=
          one_le_pow₀ (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hγ0])
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      dsimp only [L_net]
      push_cast at h2
      nlinarith [Nat.cast_nonneg (α := ℝ) k0]
    have hceil_le : (⌈(Real.log ((A.card : ℝ) + 1) + 1) / p_cap⌉₊ : ℝ) ≤
        (Real.log ((A.card : ℝ) + 1) + 1) / p_cap + 1 :=
      (Nat.ceil_lt_add_one (by
        have hln : 0 ≤ Real.log ((A.card : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) A.card])
        positivity)).le
    have hp_inv : 1 / p_cap = (1 / c₀) * (1 / s') ^ k0 := by
      dsimp only [p_cap]; rw [div_pow, one_pow]; field_simp [hc₀_pos.ne', (pow_pos hs'0 k0).ne']
    have hge1_pow : (1 : ℝ) ≤ (1 / s') ^ k0 :=
      one_le_pow₀ ((one_le_div hs'0).mpr (by linarith))
    have hge1_k : (1 : ℝ) ≤ (k0 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k0]
    have hdiv_le : (Real.log ((A.card : ℝ) + 1) + 1) / p_cap ≤
        (L_net / c₀) * ((k0 : ℝ) + 1) * (1 / s') ^ k0 := by
      rw [div_eq_mul_one_div, hp_inv]
      have hmul := mul_le_mul_of_nonneg_right hlogA
        (mul_nonneg (by positivity : 0 ≤ 1 / c₀) (pow_nonneg (by positivity : 0 ≤ 1 / s') k0))
      calc (Real.log ((A.card : ℝ) + 1) + 1) * (1 / c₀ * (1 / s') ^ k0)
          ≤ L_net * ((k0 : ℝ) + 1) * (1 / c₀ * (1 / s') ^ k0) := hmul
        _ = (L_net / c₀) * ((k0 : ℝ) + 1) * (1 / s') ^ k0 := by ring
    have hprod1 : (1 : ℝ) ≤ ((k0 : ℝ) + 1) * (1 / s') ^ k0 := by
      simpa using mul_le_mul hge1_k hge1_pow zero_le_one (by linarith)
    dsimp only [C_Y]
    linarith
  obtain ⟨π, hπ_Y⟩ := exists_priority_prefix_equiv hY_sub
  refine ⟨k0 + 1, X, π, fun M f hf β hβ ↦ ?_⟩
  rw [hasPrioritizedDim_iff] at hβ
  by_contra hall
  push Not at hall
  -- Every coordinate active on `Y` has index `< ⌊|Y| ^ α_exp⌋₊`.
  let I_act := Finset.univ.filter fun i : Fin M ↦ ∃ y : ↥X, y.1 ∈ Y ∧ f y i ≠ 0
  have hI_bound : (I_act.card : ℝ) ≤ (Y.card : ℝ) ^ α_exp := by
    have hsub_idx : I_act.image Fin.val ⊆ Finset.range (⌊(Y.card : ℝ) ^ α_exp⌋₊) := by
      intro idx hidx
      rcases Finset.mem_image.mp hidx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      obtain ⟨_, y, hyY, hfy⟩ := hi
      let j : Fin X.card := π.symm y
      have hj_lt : j.val < Y.card := hπ_Y y hyY
      have hi_lt : i.val < β (j.val + 1) := by
        by_contra hge
        push Not at hge
        have h0 := hβ j i hge
        rw [Equiv.apply_symm_apply] at h0
        exact hfy h0
      have hβ_le : (β (j.val + 1) : ℝ) ≤ ((j.val + 1 : ℝ) ^ α_exp) := hall j
      have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hj_lt
      have hpow_le : ((j.val + 1 : ℝ) ^ α_exp) ≤ (Y.card : ℝ) ^ α_exp :=
        Real.rpow_le_rpow (by positivity) (by push_cast at hj_le; exact hj_le) hα_pos.le
      have hi_real : (i.val : ℝ) + 1 ≤ (Y.card : ℝ) ^ α_exp := by
        have hnat : i.val + 1 ≤ β (j.val + 1) := hi_lt
        have hcast : ((i.val + 1 : ℕ) : ℝ) ≤ (β (j.val + 1) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      rw [Finset.mem_range]
      have hfl : i.val + 1 ≤ ⌊(Y.card : ℝ) ^ α_exp⌋₊ :=
        Nat.le_floor (by push_cast; exact hi_real)
      omega
    have hcard_img : I_act.card = (I_act.image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    have hcard_le : I_act.card ≤ ⌊(Y.card : ℝ) ^ α_exp⌋₊ := by
      rw [hcard_img]
      exact (Finset.card_le_card hsub_idx).trans (by simp)
    exact (Nat.cast_le (α := ℝ).mpr hcard_le).trans (Nat.floor_le (by positivity))
  -- Compare with the isodiametric lower bound `card_active_coords_ge`.
  have hiso := card_active_coords_ge hD1 (lt_trans hs'0 hs's) hDs hDγ hδ0 hδ1
    A N hA_ne hA_norm hA_sym hA_cov hN_norm hN_sym hN_cov f hf
  have hR_pos : 0 < √R := Real.sqrt_pos.mpr hrad_pos
  have hI_lb : (1 / 4) * (√R)⁻¹ ^ (k0 + 1) ≤ (I_act.card : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ 2 * (I_act.card : ℝ) * (√R) ^ (k0 + 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hR_pos.le) (k0 + 1))
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR_pos.ne', one_pow, mul_one] at h2
    linarith
  -- Show `(Y.card : ℝ) ^ α_exp < (1 / 4) * (√R)⁻¹ ^ (k0 + 1)`, contradiction!
  have hY_pow : (Y.card : ℝ) ^ α_exp ≤
      (C_Y * ((k0 : ℝ) + 1)) ^ α_exp * Real.exp (α_exp * Real.log (1 / s') * (k0 : ℝ)) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hY_card_ub hα_pos.le
    have hnn1 : 0 ≤ C_Y * ((k0 : ℝ) + 1) := mul_nonneg hCY_pos.le (by positivity)
    have hnn2 : 0 ≤ (1 / s') ^ k0 := pow_nonneg (div_nonneg zero_le_one hs'0.le) k0
    rw [Real.mul_rpow hnn1 hnn2] at h1
    refine h1.trans_eq ?_
    congr 1
    rw [Real.rpow_def_of_pos (pow_pos (div_pos zero_lt_one hs'0) k0), Real.log_pow]
    congr 1; ring
  have hR_pow : (√R)⁻¹ ^ (k0 + 1) = (√R)⁻¹ * Real.exp ((-(1 / 2) * Real.log R) * (k0 : ℝ)) := by
    rw [pow_succ', inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hR_pos, ← Real.exp_neg]
    congr 2; rw [Real.log_sqrt hrad_pos.le]; ring
  have hcontra : (Y.card : ℝ) ^ α_exp < (1 / 4) * (√R)⁻¹ ^ (k0 + 1) := by
    rw [hR_pow]
    have h1 : 4 * (C_Y * ((k0 : ℝ) + 1)) ^ α_exp < (√R)⁻¹ * Real.exp (gap * (k0 : ℝ)) := by
      linarith
    have h2 := mul_lt_mul_of_pos_right h1
      (Real.exp_pos (α_exp * Real.log (1 / s') * (k0 : ℝ)))
    rw [mul_assoc (√R)⁻¹, ← Real.exp_add] at h2
    have hexp_eq : gap * (k0 : ℝ) + α_exp * Real.log (1 / s') * (k0 : ℝ) =
        (-(1 / 2) * Real.log R) * (k0 : ℝ) := by
      dsimp only [gap]; ring
    rw [hexp_eq] at h2
    linarith
  linarith

/-- **Theorem 3.3 (`thm:L2toLinftyPriorLB`, finite-dimensional `LinfSpace D`)**: for every
`ε ∈ (0, 1)` and every `p ∈ [1, ∞]`, there exist a dimension `M : ℕ`, a finite point set
`X ⊆ ℓ_p^M`, and a priority ordering `π : Fin X.card ≃ ↥X` such that every `(1 + ε)`-distortion
embedding of `X` into `LinfSpace D` with prioritized dimension `β` must satisfy
`β (j + 1) > (j + 1) ^ (1 / (6 * ε))` for some `j`. -/
theorem thm_lp_to_linfty_priority_lb {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : ENNReal} [Fact (1 ≤ p)] :
    ∃ (M : ℕ) (X : Finset (LpSpace p M)) (π : Fin X.card ≃ ↥X),
      ∀ (D : ℕ) (f : ↥X → LinfSpace D),
        HasDistortion f (1 + ε) →
        ∀ β : ℕ → ℕ, HasPrioritizedDim f π β →
          ∃ j : Fin X.card, ((j.val + 1 : ℝ) ^ (1 / (6 * ε))) < (β (j.val + 1) : ℝ) := by
  classical
  obtain ⟨d, X₂, π₂, hlb₂⟩ := thm_l2_to_linfty_priority_lb hε0 hε1
  obtain ⟨M, φ, hφ⟩ := exists_lp_isometry_of_euclidean (p := p) (fun k : Fin X₂.card ↦ (π₂ k).1)
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have h0 : dist (π₂ i) (π₂ j) = 0 := by
      rw [Subtype.dist_eq, ← hφ i j, hij, dist_self]
    exact π₂.injective (dist_eq_zero.mp h0)
  let X : Finset (LpSpace p M) := Finset.univ.image φ
  have hcard : X.card = X₂.card := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin X.card ≃ ↥X :=
    { toFun := fun k ↦ ⟨φ (finCongr hcard k), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
      invFun := fun x ↦ finCongr hcard.symm (Finset.mem_image.mp x.2).choose
      left_inv := fun k ↦ by
        have hspec := (Finset.mem_image.mp (Finset.mem_image_of_mem φ
          (Finset.mem_univ (finCongr hcard k)))).choose_spec.2
        have heq := hφ_inj hspec
        ext; simpa using congrArg Fin.val heq
      right_inv := fun x ↦ by
        have hspec := (Finset.mem_image.mp x.2).choose_spec.2
        exact Subtype.ext (by simpa using hspec) }
  refine ⟨M, X, e, fun D f hf β hβ ↦ ?_⟩
  let f₂ : ↥X₂ → LinfSpace D := fun u ↦ f (e (finCongr hcard.symm (π₂.symm u)))
  have hf₂ : HasDistortion f₂ (1 + ε) := by
    rw [hasDistortion_iff] at hf ⊢
    intro u v
    have h := hf (e (finCongr hcard.symm (π₂.symm u))) (e (finCongr hcard.symm (π₂.symm v)))
    have hdist : dist (e (finCongr hcard.symm (π₂.symm u)))
        (e (finCongr hcard.symm (π₂.symm v))) = dist u v := by
      rw [Subtype.dist_eq]
      dsimp only [e]
      simp only [Equiv.coe_fn_mk, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      rw [hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Subtype.dist_eq]
    simpa only [f₂, hdist] using h
  have hβ₂ : HasPrioritizedDim f₂ π₂ β := by
    rw [hasPrioritizedDim_iff] at hβ ⊢
    intro k i hi
    have h1 := hβ (finCongr hcard.symm k) i (by simpa using hi)
    simpa only [f₂, Equiv.symm_apply_apply] using h1
  obtain ⟨j₂, hj₂⟩ := hlb₂ D f₂ hf₂ β hβ₂
  exact ⟨finCongr hcard.symm j₂, by simpa using hj₂⟩

/-- **Theorem 3.3 (`thm:L2toLinftyPriorLB`, sequence space `LinfSeq`)**: sequence-space version
of `thm_lp_to_linfty_priority_lb`. -/
theorem thm_lp_to_linfty_priority_lb_seq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : ENNReal} [Fact (1 ≤ p)] :
    ∃ (M : ℕ) (X : Finset (LpSpace p M)) (π : Fin X.card ≃ ↥X),
      ∀ (f : ↥X → LinfSeq),
        HasDistortion f (1 + ε) →
        ∀ β : ℕ → ℕ, HasPrioritizedDimLp f π β →
          ∃ j : Fin X.card, ((j.val + 1 : ℝ) ^ (1 / (6 * ε))) < (β (j.val + 1) : ℝ) := by
  obtain ⟨M, X, π, hlb⟩ := thm_lp_to_linfty_priority_lb (p := p) hε0 hε1
  refine ⟨M, X, π, fun f hf β hβ ↦ ?_⟩
  obtain ⟨D, g, hdist, hdim⟩ := exists_piLp_of_hasPrioritizedDimLp hβ
  have hg : HasDistortion g (1 + ε) := by
    rw [hasDistortion_iff] at hf ⊢
    intro u v
    rw [hdist u v]
    exact hf u v
  exact hlb D g hg β hdim

end

end Papers.arxiv_1907_06857
