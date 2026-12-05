module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_1901_00833.KaplanMeierIntegrals

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Two-Sample and Degree-Two Kaplan–Meier $U$-Statistics & Efron Tail Correction

Convergence in probability of two-sample and one-sample degree-two Kaplan–Meier $V$- and
$U$-statistics (both unnormalized and weight-normalized) under independent atomless right censoring,
together with Efron's maximum-observation tail-weight correction, proved in Lean under standard Lean
axioms in support of Section 5.1, Section 5.3.2, and Section 7 of Marcos Matabuena, *"Energy
distance and kernel mean embedding for two sample survival test"*, `arXiv:1901.00833v1`.

## Main declarations

- `Papers.arxiv_1901_00833.integrable_uncurry_censoredLimitMeasure_of_le_add`: product-measure
  integrability of continuous bivariate kernels dominated by additive integrable envelopes on
  `censoredLimitMeasure`.
- `Papers.arxiv_1901_00833.tendstoInMeasure_twoSample_kmUStat`,
  `Papers.arxiv_1901_00833.tendstoInMeasure_normalized_twoSample_kmUStat_cond`: convergence in
  probability along `atTop ×ˢ atTop` of unnormalized and weight-normalized two-sample Kaplan–Meier
  $U$-statistics toward iterated integrals under `censoredLimitMeasure` and `censoredCondMeasure`.
- `Papers.arxiv_1901_00833.tendstoInMeasure_vStat_kmUStat`,
  `Papers.arxiv_1901_00833.tendstoInMeasure_offDiag_kmUStat`,
  `Papers.arxiv_1901_00833.tendstoInMeasure_normalized_offDiag_kmUStat_cond`: convergence in
  probability along `atTop` of one-sample bivariate Kaplan–Meier $V$-statistics and unnormalized or
  weight-normalized off-diagonal degree-two $U$-statistics.
- `Papers.arxiv_1901_00833.efronIndicator`,
  `Papers.arxiv_1901_00833.sum_kmWeight_efronIndicator_eq_one`: tie-safe, permutation-invariant
  Efron maximum-observation uncensoring indicator and exact unit total Kaplan–Meier weight identity
  $\sum_i W_i^{\mathrm{Efron}} = 1$ on every nonempty finite sample.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`):
- Section 5.1, lines 863–942 (Eqs. 19–26) and Section 5.3.2, lines 1292–1377 (Theorem 2,
  Eqs. 32–35): consistency in probability of two-sample and off-diagonal degree-two Kaplan–Meier
  $V$- and $U$-statistics (`tendstoInMeasure_twoSample_kmUStat`,
  `tendstoInMeasure_normalized_twoSample_kmUStat_cond`, `tendstoInMeasure_vStat_kmUStat`,
  `tendstoInMeasure_offDiag_kmUStat`, `tendstoInMeasure_normalized_offDiag_kmUStat_cond`).
- Section 7, line 1778: Efron tail-weight correction $\delta_{(n:n)} = 1$ (`efronIndicator`,
  `kaplanMeier_efronIndicator_eq_zero_of_forall_le`, `sum_kmWeight_efronIndicator_eq_one`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### 1. Product-Filter Lifting & Rank-One Tensor Step Approximation -/

section BivariateApproximation

/-- Continuous bivariate kernels dominated by an additive envelope $|h(x, y)| \le g_0(x) + g_1(y)$
with `g₀` integrable under `censoredLimitMeasure P₀ Q₀` and `g₁` integrable under
`censoredLimitMeasure P₁ Q₁` are integrable with respect to the product measure. -/
theorem integrable_uncurry_censoredLimitMeasure_of_le_add
    {P₀ Q₀ P₁ Q₁ : Measure ℝ} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {h : ℝ → ℝ → ℝ} {g₀ g₁ : ℝ → ℝ}
    (hh : Continuous (Function.uncurry h))
    (hg₀ : Integrable g₀ (censoredLimitMeasure P₀ Q₀))
    (hg₁ : Integrable g₁ (censoredLimitMeasure P₁ Q₁))
    (hle : ∀ x y, |h x y| ≤ g₀ x + g₁ y) :
    Integrable (Function.uncurry h)
      ((censoredLimitMeasure P₀ Q₀).prod (censoredLimitMeasure P₁ Q₁)) :=
  ((hg₀.comp_fst (censoredLimitMeasure P₁ Q₁)).add
      (hg₁.comp_snd (censoredLimitMeasure P₀ Q₀))).mono'
    hh.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      simp only [Function.uncurry, Real.norm_eq_abs]
      exact hle q.1 q.2)

private lemma icc_rank_one_step_approx {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h))
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ (N : ℕ) (c : Fin N → Fin N → ℝ) (cell : Fin N → Set ℝ),
      (∀ a : Fin N, MeasurableSet (cell a)) ∧
      ∀ x y : ℝ,
        |(Set.Icc (-L) L ×ˢ Set.Icc (-L) L).indicator (Function.uncurry h) (x, y) -
          ∑ a : Fin N, ∑ b : Fin N,
            c a b * (cell a).indicator (1 : ℝ → ℝ) x * (cell b).indicator (1 : ℝ → ℝ) y| ≤ η := by
  let K : Set ℝ := Set.Icc (-L) L
  have huc : UniformContinuousOn (Function.uncurry h) (K ×ˢ K) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hh.continuousOn
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  let N : ℕ := Nat.ceil ((2 * L) / ρ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let stepLen : ℝ := (2 * L) / (N : ℝ)
  have hstep_pos : 0 < stepLen := div_pos (by positivity) (Nat.cast_pos.mpr hN_pos)
  have hstep_lt : stepLen < ρ := by
    have h1 : (2 * L) / ρ < (N : ℝ) := by
      have hceil : (2 * L) / ρ ≤ (Nat.ceil ((2 * L) / ρ) : ℝ) := Nat.le_ceil _
      dsimp [N]; push_cast; linarith
    have h2 : 2 * L < ρ * (N : ℝ) := by
      have := (div_lt_iff₀ hρ_pos).mp h1; linarith
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr h2
  let t : ℕ → ℝ := fun k ↦ -L + (k : ℝ) * stepLen
  have ht_mono : StrictMono t := fun k₁ k₂ hk ↦ by
    dsimp [t]; have hk' : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk
    nlinarith
  have ht_0 : t 0 = -L := by simp [t]
  have ht_N : t N = L := by
    dsimp [t, stepLen]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  let cell : Fin N → Set ℝ := fun a ↦
    if a.1 = 0 then Set.Icc (t 0) (t 1) else Set.Ioc (t a.1) (t (a.1 + 1))
  let c : Fin N → Fin N → ℝ := fun a b ↦ h (t (a.1 + 1)) (t (b.1 + 1))
  have hcell_meas : ∀ a : Fin N, MeasurableSet (cell a) := fun a ↦ by
    dsimp [cell]; split_ifs; exacts [measurableSet_Icc, measurableSet_Ioc]
  have hcell_bounds : ∀ {a : Fin N} {x : ℝ}, x ∈ cell a → t a.1 ≤ x ∧ x ≤ t (a.1 + 1) := by
    intro a x hx; dsimp [cell] at hx; split_ifs at hx with h0
    · rw [h0]; exact hx
    · exact ⟨hx.1.le, hx.2⟩
  have hcell_mem_K : ∀ {a : Fin N} {x : ℝ}, x ∈ cell a → x ∈ K := fun {a x} hx ↦ by
    obtain ⟨h1, h2⟩ := hcell_bounds hx
    exact ⟨(ht_0 ▸ ht_mono.monotone (Nat.zero_le a.1)).trans h1,
      h2.trans (ht_N ▸ ht_mono.monotone a.2)⟩
  have hcell_disj : ∀ {a b : Fin N} {x : ℝ}, x ∈ cell a → x ∈ cell b → a = b := by
    intro a b x hxa hxb
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have hb0 : b.1 ≠ 0 := by omega
      dsimp [cell] at hxb; rw [ite_eq_right hb0] at hxb
      have hle : t (a.1 + 1) ≤ t b.1 := ht_mono.monotone (by omega)
      exact False.elim ((hxb.1.trans_le ((hcell_bounds hxa).2.trans hle)).false)
    · exact Fin.ext heq
    · have ha0 : a.1 ≠ 0 := by omega
      dsimp [cell] at hxa; rw [ite_eq_right ha0] at hxa
      have hle : t (b.1 + 1) ≤ t a.1 := ht_mono.monotone (by omega)
      exact False.elim ((hxa.1.trans_le ((hcell_bounds hxb).2.trans hle)).false)
  have hcell_cover : ∀ {x : ℝ}, x ∈ K → ∃ a : Fin N, x ∈ cell a := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · refine ⟨⟨0, hN_pos⟩, ?_⟩
      dsimp [cell]
      exact ⟨ht_0.le, ht_0 ▸ ht_mono.monotone (Nat.zero_le 1)⟩
    · let S_fin : Finset (Fin N) := Finset.univ.filter fun a : Fin N ↦ x ≤ t (a.1 + 1)
      have hS_ne : S_fin.Nonempty := by
        refine ⟨⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        change x ≤ t ((N - 1) + 1)
        rw [Nat.sub_add_cancel hN_pos, ht_N]; exact hx.2
      let a₀ : Fin N := S_fin.min' hS_ne
      have ha₀_le : x ≤ t (a₀.1 + 1) := (Finset.mem_filter.mp (S_fin.min'_mem hS_ne)).2
      have ha₀_gt : t a₀.1 < x := by
        rcases Nat.eq_zero_or_pos a₀.1 with h0 | hpos
        · rw [h0, ht_0]; exact hgt
        · by_contra hle; rw [not_lt] at hle
          let a_prev : Fin N := ⟨a₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a₀.2⟩
          have hmem : a_prev ∈ S_fin := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [a_prev, Nat.sub_add_cancel hpos] using hle⟩
          exact (show a_prev < a₀ from Nat.sub_lt hpos zero_lt_one).not_ge
            (S_fin.min'_le a_prev hmem)
      refine ⟨a₀, ?_⟩
      dsimp [cell]; split_ifs with h0
      · rw [h0] at ha₀_gt ha₀_le; exact ⟨ha₀_gt.le, ha₀_le⟩
      · exact ⟨ha₀_gt, ha₀_le⟩
  refine ⟨N, c, cell, hcell_meas, fun x y ↦ ?_⟩
  by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
  · obtain ⟨a₀, hxa₀⟩ := hcell_cover hxK
    obtain ⟨b₀, hyb₀⟩ := hcell_cover hyK
    have hsum_eq : (∑ a : Fin N, ∑ b : Fin N,
        c a b * (cell a).indicator (1 : ℝ → ℝ) x * (cell b).indicator (1 : ℝ → ℝ) y) =
        c a₀ b₀ := by
      rw [Finset.sum_eq_single a₀
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
          have hnot : x ∉ cell a := fun hx ↦ ha (hcell_disj hx hxa₀)
          simp [Set.indicator_of_notMem hnot])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ a₀)))]
      rw [Finset.sum_eq_single b₀
        (fun b _ hb ↦ by
          have hnot : y ∉ cell b := fun hy ↦ hb (hcell_disj hy hyb₀)
          simp [Set.indicator_of_notMem hnot])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ b₀)))]
      simp [Set.indicator_of_mem hxa₀, Set.indicator_of_mem hyb₀]
    have hta_K : t (a₀.1 + 1) ∈ K :=
      ⟨ht_0 ▸ ht_mono.monotone (Nat.zero_le _), ht_N ▸ ht_mono.monotone a₀.2⟩
    have htb_K : t (b₀.1 + 1) ∈ K :=
      ⟨ht_0 ▸ ht_mono.monotone (Nat.zero_le _), ht_N ▸ ht_mono.monotone b₀.2⟩
    have hdist_x : dist x (t (a₀.1 + 1)) < ρ := by
      obtain ⟨h1, h2⟩ := hcell_bounds hxa₀
      have hdiff : t (a₀.1 + 1) - t a₀.1 = stepLen := by dsimp [t]; push_cast; ring
      rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
    have hdist_y : dist y (t (b₀.1 + 1)) < ρ := by
      obtain ⟨h1, h2⟩ := hcell_bounds hyb₀
      have hdiff : t (b₀.1 + 1) - t b₀.1 = stepLen := by dsimp [t]; push_cast; ring
      rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
    have hxy_KK : (x, y) ∈ K ×ˢ K := ⟨hxK, hyK⟩
    have htab_KK : (t (a₀.1 + 1), t (b₀.1 + 1)) ∈ K ×ˢ K := ⟨hta_K, htb_K⟩
    rw [Set.indicator_of_mem hxy_KK, hsum_eq]
    exact (hρ (x, y) hxy_KK (t (a₀.1 + 1), t (b₀.1 + 1)) htab_KK (max_lt hdist_x hdist_y)).le
  · have hnot : (x, y) ∉ K ×ˢ K := fun h ↦ hyK h.2
    have hzero : ∀ b : Fin N, (cell b).indicator (1 : ℝ → ℝ) y = 0 := fun b ↦
      Set.indicator_of_notMem (fun hy ↦ hyK (hcell_mem_K hy)) (1 : ℝ → ℝ)
    rw [Set.indicator_of_notMem hnot]
    simp only [hzero, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
    exact hη.le
  · have hnot : (x, y) ∉ K ×ˢ K := fun h ↦ hxK h.1
    have hzero : ∀ a : Fin N, (cell a).indicator (1 : ℝ → ℝ) x = 0 := fun a ↦
      Set.indicator_of_notMem (fun hx ↦ hxK (hcell_mem_K hx)) (1 : ℝ → ℝ)
    rw [Set.indicator_of_notMem hnot]
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero]
    exact hη.le
  · have hnot : (x, y) ∉ K ×ˢ K := fun h ↦ hxK h.1
    have hzero : ∀ a : Fin N, (cell a).indicator (1 : ℝ → ℝ) x = 0 := fun a ↦
      Set.indicator_of_notMem (fun hx ↦ hxK (hcell_mem_K hx)) (1 : ℝ → ℝ)
    rw [Set.indicator_of_notMem hnot]
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero]
    exact hη.le

private lemma tendsto_integral_compl_Icc_zero {ν : Measure ℝ}
    {g : ℝ → ℝ} (hg_nn : ∀ u, 0 ≤ g u) (hg_int : Integrable g ν) :
    Tendsto (fun R : ℕ ↦ ∫ u, (Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1))ᶜ.indicator g u ∂ν)
      atTop (𝓝 0) := by
  let B : ℕ → Set ℝ := fun R ↦ Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1)
  have hBc_meas : ∀ R : ℕ, MeasurableSet (B R)ᶜ := fun _ ↦ measurableSet_Icc.compl
  rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂ν by simp]
  refine tendsto_integral_of_dominated_convergence g
    (fun R ↦ (hg_int.indicator (hBc_meas R)).aestronglyMeasurable) hg_int
    (fun R ↦ ae_of_all _ fun u ↦ by
      by_cases hu : u ∈ (B R)ᶜ
      · rw [Set.indicator_of_mem hu, Real.norm_of_nonneg (hg_nn u)]
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact hg_nn u)
    (ae_of_all _ fun u ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt |u|
  refine eventually_atTop.mpr ⟨R₀, fun R hR ↦ ?_⟩
  have huB : u ∈ B R := by
    have hle : |u| ≤ (R : ℝ) + 1 := by
      have hR_cast : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    exact abs_le.mp hle
  exact (Set.indicator_of_notMem (not_not_intro huB) g).symm

private lemma tendstoInMeasure_double_sum_of_marginals {κ Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter κ} {ν₀ ν₁ : Measure ℝ} [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁]
    {m₀ m₁ : κ → ℕ} {X₀ W₀ : ∀ k, Fin (m₀ k) → Ω → ℝ} {X₁ W₁ : ∀ k, Fin (m₁ k) → Ω → ℝ}
    (hW₀_nn : ∀ k i ω, 0 ≤ W₀ k i ω) (hW₁_nn : ∀ k j ω, 0 ≤ W₁ k j ω)
    (hW₀_tend : ∀ {φ : ℝ → ℝ}, Integrable φ ν₀ →
      TendstoInMeasure μ (fun k ω ↦ ∑ i : Fin (m₀ k), W₀ k i ω * φ (X₀ k i ω)) l
        (fun _ ↦ ∫ x, φ x ∂ν₀))
    (hW₁_tend : ∀ {ψ : ℝ → ℝ}, Integrable ψ ν₁ →
      TendstoInMeasure μ (fun k ω ↦ ∑ j : Fin (m₁ k), W₁ k j ω * ψ (X₁ k j ω)) l
        (fun _ ↦ ∫ y, ψ y ∂ν₁))
    {h : ℝ → ℝ → ℝ} (hh_cont : Continuous (Function.uncurry h))
    {g₀ g₁ : ℝ → ℝ} (hg₀ : Integrable g₀ ν₀) (hg₁ : Integrable g₁ ν₁)
    (hh_le : ∀ x y, |h x y| ≤ g₀ x + g₁ y) :
    TendstoInMeasure μ
      (fun k ω ↦ ∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k), W₀ k i ω * W₁ k j ω * h (X₀ k i ω) (X₁ k j ω))
      l (fun _ ↦ ∫ x, ∫ y, h x y ∂ν₁ ∂ν₀) := by
  let ψ₀ : ℝ → ℝ := fun x ↦ |g₀ x|
  let ψ₁ : ℝ → ℝ := fun y ↦ |g₁ y|
  have hψ₀_nn : ∀ x, 0 ≤ ψ₀ x := fun x ↦ abs_nonneg _
  have hψ₁_nn : ∀ y, 0 ≤ ψ₁ y := fun y ↦ abs_nonneg _
  have hψ₀_int : Integrable ψ₀ ν₀ := hg₀.norm
  have hψ₁_int : Integrable ψ₁ ν₁ := hg₁.norm
  have hh_abs_le : ∀ x y, |h x y| ≤ ψ₀ x + ψ₁ y := fun x y ↦
    (hh_le x y).trans (add_le_add (le_abs_self _) (le_abs_self _))
  have hh_int : Integrable (Function.uncurry h) (ν₀.prod ν₁) :=
    ((hψ₀_int.comp_fst ν₁).add (hψ₁_int.comp_snd ν₀)).mono'
      hh_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ by
        simp only [Function.uncurry, Real.norm_eq_abs]
        exact hh_abs_le q.1 q.2)
  let B : ℕ → Set ℝ := fun R ↦ Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1)
  have hBc_meas : ∀ R : ℕ, MeasurableSet (B R)ᶜ := fun _ ↦ measurableSet_Icc.compl
  let t₀_ψ : ℕ → ℝ → ℝ := fun R ↦ (B R)ᶜ.indicator ψ₀
  let t₀_1 : ℕ → ℝ → ℝ := fun R ↦ (B R)ᶜ.indicator (1 : ℝ → ℝ)
  let t₁_ψ : ℕ → ℝ → ℝ := fun R ↦ (B R)ᶜ.indicator ψ₁
  let t₁_1 : ℕ → ℝ → ℝ := fun R ↦ (B R)ᶜ.indicator (1 : ℝ → ℝ)
  have ht₀_ψ_int : ∀ R, Integrable (t₀_ψ R) ν₀ := fun R ↦ hψ₀_int.indicator (hBc_meas R)
  have ht₀_1_int : ∀ R, Integrable (t₀_1 R) ν₀ := fun R ↦
    (integrable_const (1 : ℝ)).indicator (hBc_meas R)
  have ht₁_ψ_int : ∀ R, Integrable (t₁_ψ R) ν₁ := fun R ↦ hψ₁_int.indicator (hBc_meas R)
  have ht₁_1_int : ∀ R, Integrable (t₁_1 R) ν₁ := fun R ↦
    (integrable_const (1 : ℝ)).indicator (hBc_meas R)
  let Err : ℕ → ℝ := fun R ↦
    (∫ x, t₀_ψ R x ∂ν₀) * (∫ _, (1 : ℝ) ∂ν₁) +
      (∫ x, ψ₀ x ∂ν₀) * (∫ y, t₁_1 R y ∂ν₁) +
      (∫ x, t₀_1 R x ∂ν₀) * (∫ y, ψ₁ y ∂ν₁) +
      (∫ _, (1 : ℝ) ∂ν₀) * (∫ y, t₁_ψ R y ∂ν₁)
  have hErr_tend : Tendsto Err atTop (𝓝 0) := by
    have h1 := tendsto_integral_compl_Icc_zero hψ₀_nn hψ₀_int
    have h2 := tendsto_integral_compl_Icc_zero (ν := ν₁) (fun _ ↦ zero_le_one) (integrable_const 1)
    have h3 := tendsto_integral_compl_Icc_zero (ν := ν₀) (fun _ ↦ zero_le_one) (integrable_const 1)
    have h4 := tendsto_integral_compl_Icc_zero hψ₁_nn hψ₁_int
    simpa [Err, t₀_ψ, t₀_1, t₁_ψ, t₁_1, B] using
      (((h1.mul tendsto_const_nhds).add (tendsto_const_nhds.mul h2)).add
        (h3.mul tendsto_const_nhds)).add (tendsto_const_nhds.mul h4)
  have htail_pt : ∀ (R : ℕ) (x y : ℝ),
      |(B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (x, y)| ≤
        t₀_ψ R x * 1 + ψ₀ x * t₁_1 R y + t₀_1 R x * ψ₁ y + 1 * t₁_ψ R y := by
    intro R x y
    have h1_nn : 0 ≤ t₀_ψ R x := Set.indicator_nonneg (fun _ _ ↦ hψ₀_nn _) _
    have h2_nn : 0 ≤ ψ₀ x * t₁_1 R y :=
      mul_nonneg (hψ₀_nn _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have h3_nn : 0 ≤ t₀_1 R x * ψ₁ y :=
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hψ₁_nn _)
    have h4_nn : 0 ≤ t₁_ψ R y := Set.indicator_nonneg (fun _ _ ↦ hψ₁_nn _) _
    by_cases hxB : x ∈ B R <;> by_cases hyB : y ∈ B R
    · have hnot : (x, y) ∉ (B R ×ˢ B R)ᶜ := not_not_intro ⟨hxB, hyB⟩
      rw [Set.indicator_of_notMem hnot, abs_zero]; linarith
    · have hmem : (x, y) ∈ (B R ×ˢ B R)ᶜ := fun hxy ↦ hyB hxy.2
      have ht1 : t₁_1 R y = 1 := Set.indicator_of_mem hyB (1 : ℝ → ℝ)
      have htψ : t₁_ψ R y = ψ₁ y := Set.indicator_of_mem hyB ψ₁
      rw [Set.indicator_of_mem hmem, ht1, htψ]; change |h x y| ≤ _; linarith [hh_abs_le x y]
    · have hmem : (x, y) ∈ (B R ×ˢ B R)ᶜ := fun hxy ↦ hxB hxy.1
      have ht1 : t₀_1 R x = 1 := Set.indicator_of_mem hxB (1 : ℝ → ℝ)
      have htψ : t₀_ψ R x = ψ₀ x := Set.indicator_of_mem hxB ψ₀
      rw [Set.indicator_of_mem hmem, ht1, htψ]; change |h x y| ≤ _; linarith [hh_abs_le x y]
    · have hmem : (x, y) ∈ (B R ×ˢ B R)ᶜ := fun hxy ↦ hxB hxy.1
      have ht0 : t₀_ψ R x = ψ₀ x := Set.indicator_of_mem hxB ψ₀
      have ht1 : t₁_ψ R y = ψ₁ y := Set.indicator_of_mem hyB ψ₁
      rw [Set.indicator_of_mem hmem, ht0, ht1]; change |h x y| ≤ _; linarith [hh_abs_le x y]
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ₀ hδ₀
  rcases eq_top_or_lt_top δ₀ with rfl | hδ₀_top
  · exact Eventually.of_forall fun _ ↦ le_top
  let mMass : ℝ := max ((∫ _, (1 : ℝ) ∂ν₀) * (∫ _, (1 : ℝ) ∂ν₁)) 1
  have hmMass_ge : 1 ≤ mMass := le_max_right _ _
  have hmMass_pos : 0 < mMass := zero_lt_one.trans_le hmMass_ge
  let η : ℝ := ε / (16 * mMass)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hη_le : η ≤ ε / 16 := by
    dsimp [η]
    exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
  obtain ⟨R, hR_lt⟩ := (hErr_tend.eventually (gt_mem_nhds hη_pos)).exists
  obtain ⟨N, c, cell, hcell_meas, hstep_approx⟩ :=
    icc_rank_one_step_approx hh_cont (L := (R : ℝ) + 1) (by positivity) hη_pos
  let S : ℝ → ℝ → ℝ := fun x y ↦ ∑ a : Fin N, ∑ b : Fin N,
    c a b * (cell a).indicator (1 : ℝ → ℝ) x * (cell b).indicator (1 : ℝ → ℝ) y
  have hpt_err : ∀ x y : ℝ, |h x y - S x y| ≤
      η * (1 : ℝ) * (1 : ℝ) + t₀_ψ R x * 1 + ψ₀ x * t₁_1 R y +
        t₀_1 R x * ψ₁ y + 1 * t₁_ψ R y := fun x y ↦ by
    have hsplit : h x y - S x y =
        ((B R ×ˢ B R).indicator (Function.uncurry h) (x, y) - S x y) +
          (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (x, y) := by
      have hadd := congrFun (Set.indicator_self_add_compl (B R ×ˢ B R) (Function.uncurry h)) (x, y)
      simp only [Pi.add_apply, Function.uncurry] at hadd
      linarith
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith [hstep_approx x y, htail_pt R x y])
  have hS_int : Integrable (Function.uncurry S) (ν₀.prod ν₁) := by
    refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
    have ha : Integrable (fun x ↦ c a b * (cell a).indicator (1 : ℝ → ℝ) x) ν₀ :=
      ((integrable_const (1 : ℝ)).indicator (hcell_meas a)).const_mul _
    have hb : Integrable (fun y ↦ (cell b).indicator (1 : ℝ → ℝ) y) ν₁ :=
      (integrable_const (1 : ℝ)).indicator (hcell_meas b)
    exact (ha.mul_prod hb).congr (ae_of_all _ fun q ↦ by simp [mul_assoc])
  have hrank1 : ∀ {m₀' m₁' : ℕ} (w₀ u : Fin m₀' → ℝ) (w₁ v : Fin m₁' → ℝ),
      (∑ i : Fin m₀', ∑ j : Fin m₁', w₀ i * w₁ j * (u i * v j)) =
        (∑ i : Fin m₀', w₀ i * u i) * (∑ j : Fin m₁', w₁ j * v j) := fun w₀ u w₁ v ↦ by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let cS : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    c a b * (∫ x, (cell a).indicator (1 : ℝ → ℝ) x ∂ν₀) *
      (∫ y, (cell b).indicator (1 : ℝ → ℝ) y ∂ν₁)
  have hcS_eq : ∫ q, Function.uncurry S q ∂(ν₀.prod ν₁) = cS := by
    have hcell0 : ∀ a : Fin N, Integrable ((cell a).indicator (1 : ℝ → ℝ)) ν₀ := fun a ↦
      (integrable_const (1 : ℝ)).indicator (hcell_meas a)
    have hcell1 : ∀ b : Fin N, Integrable ((cell b).indicator (1 : ℝ → ℝ)) ν₁ := fun b ↦
      (integrable_const (1 : ℝ)).indicator (hcell_meas b)
    have hfun : ∀ q : ℝ × ℝ, Function.uncurry S q = ∑ a : Fin N, ∑ b : Fin N,
        (c a b * (cell a).indicator (1 : ℝ → ℝ) q.1) * (cell b).indicator (1 : ℝ → ℝ) q.2 :=
      fun q ↦ by simp only [Function.uncurry, S, mul_assoc]
    simp_rw [hfun]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      ((hcell0 a).const_mul (c a b)).mul_prod (hcell1 b)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ ((hcell0 a).const_mul (c a b)).mul_prod (hcell1 b)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_prod_mul (f := fun x ↦ c a b * (cell a).indicator (1 : ℝ → ℝ) x)
      (g := fun y ↦ (cell b).indicator (1 : ℝ → ℝ) y), integral_const_mul]
  let cErr : ℝ := η * (∫ _, (1 : ℝ) ∂ν₀) * (∫ _, (1 : ℝ) ∂ν₁) + Err R
  have hcErr_le : cErr ≤ ε / 8 := by
    have h1 : η * (∫ _, (1 : ℝ) ∂ν₀) * (∫ _, (1 : ℝ) ∂ν₁) ≤ ε / 16 := by
      have hprod_le : (∫ _, (1 : ℝ) ∂ν₀) * (∫ _, (1 : ℝ) ∂ν₁) ≤ mMass := le_max_left _ _
      calc η * (∫ _, (1 : ℝ) ∂ν₀) * (∫ _, (1 : ℝ) ∂ν₁)
          = η * ((∫ _, (1 : ℝ) ∂ν₀) * (∫ _, (1 : ℝ) ∂ν₁)) := by ring
        _ ≤ η * mMass := mul_le_mul_of_nonneg_left hprod_le hη_pos.le
        _ = ε / 16 := by dsimp [η]; field_simp [hmMass_pos.ne']
    dsimp [cErr]; linarith [hR_lt.le, hη_le]
  have hpop_diff : |cS - ∫ x, ∫ y, h x y ∂ν₁ ∂ν₀| ≤ cErr := by
    rw [abs_sub_comm, integral_integral hh_int]
    change |∫ q, Function.uncurry h q ∂(ν₀.prod ν₁) - cS| ≤ cErr
    rw [← hcS_eq, ← integral_sub hh_int hS_int]
    let dom : ℝ × ℝ → ℝ := fun q ↦
      (η * (1 : ℝ)) * (1 : ℝ) + t₀_ψ R q.1 * (1 : ℝ) + ψ₀ q.1 * t₁_1 R q.2 +
        t₀_1 R q.1 * ψ₁ q.2 + (1 : ℝ) * t₁_ψ R q.2
    have hi0 : Integrable (fun q : ℝ × ℝ ↦ (η * (1 : ℝ)) * (1 : ℝ)) (ν₀.prod ν₁) :=
      ((integrable_const (1 : ℝ)).const_mul η).mul_prod (integrable_const (1 : ℝ))
    have hi1 : Integrable (fun q : ℝ × ℝ ↦ t₀_ψ R q.1 * (1 : ℝ)) (ν₀.prod ν₁) :=
      (ht₀_ψ_int R).mul_prod (integrable_const (1 : ℝ))
    have hi2 : Integrable (fun q : ℝ × ℝ ↦ ψ₀ q.1 * t₁_1 R q.2) (ν₀.prod ν₁) :=
      hψ₀_int.mul_prod (ht₁_1_int R)
    have hi3 : Integrable (fun q : ℝ × ℝ ↦ t₀_1 R q.1 * ψ₁ q.2) (ν₀.prod ν₁) :=
      (ht₀_1_int R).mul_prod hψ₁_int
    have hi4 : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * t₁_ψ R q.2) (ν₀.prod ν₁) :=
      (integrable_const (1 : ℝ)).mul_prod (ht₁_ψ_int R)
    have hi01 : Integrable (fun q : ℝ × ℝ ↦ (η * 1) * (1 : ℝ) + t₀_ψ R q.1 * 1) (ν₀.prod ν₁) :=
      hi0.add hi1
    have hi012 : Integrable
        (fun q : ℝ × ℝ ↦ (η * 1) * (1 : ℝ) + t₀_ψ R q.1 * 1 + ψ₀ q.1 * t₁_1 R q.2) (ν₀.prod ν₁) :=
      hi01.add hi2
    have hi0123 : Integrable
        (fun q : ℝ × ℝ ↦ (η * 1) * (1 : ℝ) + t₀_ψ R q.1 * 1 + ψ₀ q.1 * t₁_1 R q.2 +
          t₀_1 R q.1 * ψ₁ q.2) (ν₀.prod ν₁) := hi012.add hi3
    have hdom_int : Integrable dom (ν₀.prod ν₁) := hi0123.add hi4
    have hdom_int_eq : ∫ q, dom q ∂(ν₀.prod ν₁) = cErr := by
      dsimp only [dom]
      rw [integral_add hi0123 hi4, integral_add hi012 hi3, integral_add hi01 hi2,
        integral_add hi0 hi1,
        integral_prod_mul (f := fun _ : ℝ ↦ η * (1 : ℝ)) (g := fun _ : ℝ ↦ (1 : ℝ)),
        integral_prod_mul (f := t₀_ψ R) (g := fun _ : ℝ ↦ (1 : ℝ)),
        integral_prod_mul (f := ψ₀) (g := t₁_1 R),
        integral_prod_mul (f := t₀_1 R) (g := ψ₁),
        integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := t₁_ψ R),
        integral_const_mul]
      dsimp [cErr, Err]; ring
    calc |∫ q, (Function.uncurry h q - Function.uncurry S q) ∂(ν₀.prod ν₁)|
        ≤ ∫ q, |Function.uncurry h q - Function.uncurry S q| ∂(ν₀.prod ν₁) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q, dom q ∂(ν₀.prod ν₁) :=
          integral_mono (hh_int.sub hS_int).abs hdom_int fun q ↦ by
            simpa [Function.uncurry, dom, mul_assoc] using hpt_err q.1 q.2
      _ = cErr := hdom_int_eq
  let Semp : κ → Ω → ℝ := fun k ω ↦
    ∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k), W₀ k i ω * W₁ k j ω * S (X₀ k i ω) (X₁ k j ω)
  have hSemp_tend : TendstoInMeasure μ Semp l (fun _ ↦ cS) := by
    have hSemp_eq : Semp = fun k ω ↦ ∑ a : Fin N, ∑ b : Fin N,
        c a b * (∑ i : Fin (m₀ k), W₀ k i ω * (cell a).indicator (1 : ℝ → ℝ) (X₀ k i ω)) *
          (∑ j : Fin (m₁ k), W₁ k j ω * (cell b).indicator (1 : ℝ → ℝ) (X₁ k j ω)) := by
      ext k ω; dsimp [Semp, S]
      calc (∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k),
              W₀ k i ω * W₁ k j ω *
                ∑ a : Fin N, ∑ b : Fin N,
                  c a b * (cell a).indicator (1 : ℝ → ℝ) (X₀ k i ω) *
                    (cell b).indicator (1 : ℝ → ℝ) (X₁ k j ω))
          = ∑ i : Fin (m₀ k), ∑ a : Fin N, ∑ j : Fin (m₁ k), ∑ b : Fin N,
              W₀ k i ω * W₁ k j ω *
                ((c a b * (cell a).indicator (1 : ℝ → ℝ) (X₀ k i ω)) *
                  (cell b).indicator (1 : ℝ → ℝ) (X₁ k j ω)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k),
              W₀ k i ω * W₁ k j ω *
                ((c a b * (cell a).indicator (1 : ℝ → ℝ) (X₀ k i ω)) *
                  (cell b).indicator (1 : ℝ → ℝ) (X₁ k j ω)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hrank1 (fun i ↦ W₀ k i ω)
              (fun i ↦ c a b * (cell a).indicator (1 : ℝ → ℝ) (X₀ k i ω))
              (fun j ↦ W₁ k j ω)
              (fun j ↦ (cell b).indicator (1 : ℝ → ℝ) (X₁ k j ω))]
            simp_rw [show ∀ i : Fin (m₀ k),
              W₀ k i ω * (c a b * (cell a).indicator (1 : ℝ → ℝ) (X₀ k i ω)) =
                c a b * (W₀ k i ω * (cell a).indicator (1 : ℝ → ℝ) (X₀ k i ω)) from
              fun _ ↦ by ring, ← Finset.mul_sum]
    rw [hSemp_eq]
    refine tendstoInMeasure_finset_sum_const Finset.univ _ _ fun a _ ↦
      tendstoInMeasure_finset_sum_const Finset.univ _ _ fun b _ ↦ ?_
    exact tendstoInMeasure_mul_const
      (tendstoInMeasure_const_mul (c a b)
        (hW₀_tend ((integrable_const (1 : ℝ)).indicator (hcell_meas a))))
      (hW₁_tend ((integrable_const (1 : ℝ)).indicator (hcell_meas b)))
  let Remp : κ → Ω → ℝ := fun k ω ↦
    η * (∑ i : Fin (m₀ k), W₀ k i ω * 1) * (∑ j : Fin (m₁ k), W₁ k j ω * 1) +
      ((∑ i : Fin (m₀ k), W₀ k i ω * t₀_ψ R (X₀ k i ω)) * (∑ j : Fin (m₁ k), W₁ k j ω * 1) +
        (∑ i : Fin (m₀ k), W₀ k i ω * ψ₀ (X₀ k i ω)) *
          (∑ j : Fin (m₁ k), W₁ k j ω * t₁_1 R (X₁ k j ω)) +
        (∑ i : Fin (m₀ k), W₀ k i ω * t₀_1 R (X₀ k i ω)) *
          (∑ j : Fin (m₁ k), W₁ k j ω * ψ₁ (X₁ k j ω)) +
        (∑ i : Fin (m₀ k), W₀ k i ω * 1) * (∑ j : Fin (m₁ k), W₁ k j ω * t₁_ψ R (X₁ k j ω)))
  have hRemp_tend : TendstoInMeasure μ Remp l (fun _ ↦ cErr) := by
    have h0 := tendstoInMeasure_mul_const
      (tendstoInMeasure_const_mul η (hW₀_tend (integrable_const (1 : ℝ))))
      (hW₁_tend (integrable_const (1 : ℝ)))
    have h1 := tendstoInMeasure_mul_const (hW₀_tend (ht₀_ψ_int R))
      (hW₁_tend (integrable_const (1 : ℝ)))
    have h2 := tendstoInMeasure_mul_const (hW₀_tend hψ₀_int) (hW₁_tend (ht₁_1_int R))
    have h3 := tendstoInMeasure_mul_const (hW₀_tend (ht₀_1_int R)) (hW₁_tend hψ₁_int)
    have h4 := tendstoInMeasure_mul_const (hW₀_tend (integrable_const (1 : ℝ)))
      (hW₁_tend (ht₁_ψ_int R))
    exact tendstoInMeasure_add_const h0
      (tendstoInMeasure_add_const
        (tendstoInMeasure_add_const (tendstoInMeasure_add_const h1 h2) h3) h4)
  have hdiff_le : ∀ k ω,
      |(∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k), W₀ k i ω * W₁ k j ω * h (X₀ k i ω) (X₁ k j ω)) -
        Semp k ω| ≤ Remp k ω := fun k ω ↦ by
    dsimp [Semp]
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin (m₀ k), ((∑ j : Fin (m₁ k), W₀ k i ω * W₁ k j ω * h (X₀ k i ω) (X₁ k j ω)) -
            ∑ j : Fin (m₁ k), W₀ k i ω * W₁ k j ω * S (X₀ k i ω) (X₁ k j ω))|
        ≤ ∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k),
            W₀ k i ω * W₁ k j ω * |h (X₀ k i ω) (X₁ k j ω) - S (X₀ k i ω) (X₁ k j ω)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hW₀_nn k i ω) (hW₁_nn k j ω))]
      _ ≤ ∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k),
            W₀ k i ω * W₁ k j ω *
              ((η * 1) * 1 + t₀_ψ R (X₀ k i ω) * 1 + ψ₀ (X₀ k i ω) * t₁_1 R (X₁ k j ω) +
                t₀_1 R (X₀ k i ω) * ψ₁ (X₁ k j ω) + 1 * t₁_ψ R (X₁ k j ω)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hpt_err (X₀ k i ω) (X₁ k j ω))
              (mul_nonneg (hW₀_nn k i ω) (hW₁_nn k j ω))
      _ = Remp k ω := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hrank1 (fun i ↦ W₀ k i ω) (fun _ ↦ η * 1) (fun j ↦ W₁ k j ω) (fun _ ↦ 1),
            hrank1 (fun i ↦ W₀ k i ω) (fun i ↦ t₀_ψ R (X₀ k i ω)) (fun j ↦ W₁ k j ω) (fun _ ↦ 1),
            hrank1 (fun i ↦ W₀ k i ω) (fun i ↦ ψ₀ (X₀ k i ω)) (fun j ↦ W₁ k j ω)
              (fun j ↦ t₁_1 R (X₁ k j ω)),
            hrank1 (fun i ↦ W₀ k i ω) (fun i ↦ t₀_1 R (X₀ k i ω)) (fun j ↦ W₁ k j ω)
              (fun j ↦ ψ₁ (X₁ k j ω)),
            hrank1 (fun i ↦ W₀ k i ω) (fun _ ↦ 1) (fun j ↦ W₁ k j ω)
              (fun j ↦ t₁_ψ R (X₁ k j ω))]
          dsimp [Remp]
          simp_rw [show ∀ i : Fin (m₀ k), W₀ k i ω * (η * 1) = η * (W₀ k i ω * 1) from
            fun i ↦ by ring, ← Finset.mul_sum]
          ring
  rw [tendstoInMeasure_iff_dist] at hSemp_tend hRemp_tend
  have hS_ev := (ENNReal.tendsto_nhds_zero.mp (hSemp_tend (ε / 4) (by positivity)))
    (δ₀ / 2) (ENNReal.half_pos hδ₀.ne')
  have hR_ev := (ENNReal.tendsto_nhds_zero.mp (hRemp_tend (ε / 4) (by positivity)))
    (δ₀ / 2) (ENNReal.half_pos hδ₀.ne')
  filter_upwards [hS_ev, hR_ev] with k hkS hkR
  have hsub : {ω | ε ≤ dist
        (∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k), W₀ k i ω * W₁ k j ω * h (X₀ k i ω) (X₁ k j ω))
        (∫ x, ∫ y, h x y ∂ν₁ ∂ν₀)} ⊆
      {ω | ε / 4 ≤ dist (Semp k ω) cS} ∪ {ω | ε / 4 ≤ dist (Remp k ω) cErr} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    let Hk := ∑ i : Fin (m₀ k), ∑ j : Fin (m₁ k), W₀ k i ω * W₁ k j ω * h (X₀ k i ω) (X₁ k j ω)
    let cT := ∫ x, ∫ y, h x y ∂ν₁ ∂ν₀
    have htri : |Hk - cT| ≤ |Hk - Semp k ω| + |Semp k ω - cS| + |cS - cT| := by
      calc |Hk - cT| = |(Hk - Semp k ω) + (Semp k ω - cS) + (cS - cT)| := by ring_nf
        _ ≤ |(Hk - Semp k ω) + (Semp k ω - cS)| + |cS - cT| := abs_add_le _ _
        _ ≤ |Hk - Semp k ω| + |Semp k ω - cS| + |cS - cT| := by gcongr; exact abs_add_le _ _
    have hR_lt_bound : Remp k ω < cErr + ε / 4 := by
      have := le_abs_self (Remp k ω - cErr); linarith [hnot.2]
    linarith [hdiff_le k ω, hpop_diff, hcErr_le, hnot.1]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hkS hkR).trans_eq (ENNReal.add_halves δ₀))

end BivariateApproximation

/-! ### 2. Two-Sample & One-Sample Degree-Two Kaplan–Meier $U$-Statistics -/

section KmUStatistics

/-- **Two-Sample Kaplan–Meier $U$-Statistic Convergence in Probability**: for i.i.d. atomless
right-censored observations $(T_{0,i}, C_{0,i})$ under $(P_0, Q_0)$ and $(T_{1,j}, C_{1,j})$ under
$(P_1, Q_1)$, and any continuous kernel $h : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ dominated by
$|h(x, y)| \le g_0(x) + g_1(y)$ with `Integrable g₀ (censoredLimitMeasure P₀ Q₀)` and
`Integrable g₁ (censoredLimitMeasure P₁ Q₁)`,
$$\sum_{i=1}^{n_0} \sum_{j=1}^{n_1} W_{i:n_0}^0 W_{j:n_1}^1 h(X_{0,i}, X_{1,j})
  \xrightarrow{\mathbb{P}} \int \int h(x, y)\,\mathrm{d}P_1'(y)\,\mathrm{d}P_0'(x)$$
along `atTop ×ˢ atTop`. -/
theorem tendstoInMeasure_twoSample_kmUStat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) {g₀ g₁ : ℝ → ℝ}
    (hg₀ : Integrable g₀ (censoredLimitMeasure P₀ Q₀))
    (hg₁ : Integrable g₁ (censoredLimitMeasure P₁ Q₁)) (hle : ∀ x y, |h x y| ≤ g₀ x + g₁ y) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ ∑ i : Fin p.1, ∑ j : Fin p.2,
        kmWeight (fun i' : Fin p.1 ↦ censoredTime (T₀ i') (C₀ i') ω)
          (fun i' : Fin p.1 ↦ eventIndicator (T₀ i') (C₀ i') ω) i *
        kmWeight (fun j' : Fin p.2 ↦ censoredTime (T₁ j') (C₁ j') ω)
          (fun j' : Fin p.2 ↦ eventIndicator (T₁ j') (C₁ j') ω) j *
        h (censoredTime (T₀ i) (C₀ i) ω) (censoredTime (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ ∫ x, ∫ y, h x y ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) := by
  have : IsProbabilityMeasure P₀ := (hT₀ 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure P₁ := (hT₁ 0).isProbabilityMeasure_iff.mp inferInstance
  exact tendstoInMeasure_double_sum_of_marginals
    (ν₀ := censoredLimitMeasure P₀ Q₀) (ν₁ := censoredLimitMeasure P₁ Q₁)
    (m₀ := Prod.fst) (m₁ := Prod.snd) (X₀ := fun p i ω ↦ censoredTime (T₀ i) (C₀ i) ω)
    (W₀ := fun p i ω ↦ kmWeight (fun i' : Fin p.1 ↦ censoredTime (T₀ i') (C₀ i') ω)
      (fun i' : Fin p.1 ↦ eventIndicator (T₀ i') (C₀ i') ω) i)
    (X₁ := fun p j ω ↦ censoredTime (T₁ j) (C₁ j) ω)
    (W₁ := fun p j ω ↦ kmWeight (fun j' : Fin p.2 ↦ censoredTime (T₁ j') (C₁ j') ω)
      (fun j' : Fin p.2 ↦ eventIndicator (T₁ j') (C₁ j') ω) j)
    (fun _ _ _ ↦ kmWeight_nonneg _ _ _) (fun _ _ _ ↦ kmWeight_nonneg _ _ _)
    (fun hφ ↦ (tendstoInMeasure_sum_kmWeight_mul hIndep₀ hTC₀ hT₀ hC₀ hφ).comp tendsto_fst)
    (fun hψ ↦ (tendstoInMeasure_sum_kmWeight_mul hIndep₁ hTC₁ hT₁ hC₁ hψ).comp tendsto_snd)
    hh hg₀ hg₁ hle

/-- **Normalized Two-Sample Kaplan–Meier $U$-Statistic Convergence in Probability**: when in
addition both groups have positive observable mass $P_0(\mathrm{posObsSet}(P_0, Q_0)) > 0$ and
$P_1(\mathrm{posObsSet}(P_1, Q_1)) > 0$, the weight-normalized two-sample Kaplan–Meier ratio
converges in probability along `atTop ×ˢ atTop` to the conditional iterated integral
$\int \int h(x, y)\,\mathrm{d}P_1''(y)\,\mathrm{d}P_0''(x)$. -/
theorem tendstoInMeasure_normalized_twoSample_kmUStat_cond {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁))
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) {g₀ g₁ : ℝ → ℝ}
    (hg₀ : Integrable g₀ (censoredLimitMeasure P₀ Q₀))
    (hg₁ : Integrable g₁ (censoredLimitMeasure P₁ Q₁)) (hle : ∀ x y, |h x y| ≤ g₀ x + g₁ y) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦
        (∑ i : Fin p.1, ∑ j : Fin p.2,
          kmWeight (fun i' : Fin p.1 ↦ censoredTime (T₀ i') (C₀ i') ω)
            (fun i' : Fin p.1 ↦ eventIndicator (T₀ i') (C₀ i') ω) i *
          kmWeight (fun j' : Fin p.2 ↦ censoredTime (T₁ j') (C₁ j') ω)
            (fun j' : Fin p.2 ↦ eventIndicator (T₁ j') (C₁ j') ω) j *
          h (censoredTime (T₀ i) (C₀ i) ω) (censoredTime (T₁ j) (C₁ j) ω)) /
        (∑ i : Fin p.1, ∑ j : Fin p.2,
          kmWeight (fun i' : Fin p.1 ↦ censoredTime (T₀ i') (C₀ i') ω)
            (fun i' : Fin p.1 ↦ eventIndicator (T₀ i') (C₀ i') ω) i *
          kmWeight (fun j' : Fin p.2 ↦ censoredTime (T₁ j') (C₁ j') ω)
            (fun j' : Fin p.2 ↦ eventIndicator (T₁ j') (C₁ j') ω) j))
      (atTop ×ˢ atTop)
      (fun _ ↦ ∫ x, ∫ y, h x y ∂(censoredCondMeasure P₁ Q₁) ∂(censoredCondMeasure P₀ Q₀)) := by
  rw [integral_integral_censoredCondMeasure]
  refine tendstoInMeasure_div_const (mul_pos hpos₀ hpos₁).ne'
    (tendstoInMeasure_twoSample_kmUStat hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁ hh hg₀ hg₁ hle)
    ?_
  convert tendstoInMeasure_mul_const
    ((tendstoInMeasure_sum_kmWeight hIndep₀ hTC₀ hT₀ hC₀).comp tendsto_fst)
    ((tendstoInMeasure_sum_kmWeight hIndep₁ hTC₁ hT₁ hC₁).comp tendsto_snd) using 2 with p
  ext ω; dsimp only [Function.comp_apply]; rw [Finset.sum_mul_sum]

/-- **One-Sample Bivariate Kaplan–Meier $V$-Statistic Convergence in Probability**: for i.i.d.
atomless right-censored observations $(T_i, C_i)$ under $(P, Q)$ and any continuous kernel
$h : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ dominated by $|h(x, y)| \le g(x) + g(y)$ with
`Integrable g (censoredLimitMeasure P Q)`,
$$\sum_{i=1}^n \sum_{j=1}^n W_{i:n} W_{j:n} h(X_i, X_j)
  \xrightarrow{\mathbb{P}} \int \int h(x, y)\,\mathrm{d}P'(y)\,\mathrm{d}P'(x).$$ -/
theorem tendstoInMeasure_vStat_kmUStat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ) (hTC : ∀ i, IndepFun (T i) (C i) μ)
    (hT : ∀ i, HasLaw (T i) P μ) (hC : ∀ i, HasLaw (C i) Q μ)
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h))
    {g : ℝ → ℝ} (hg : Integrable g (censoredLimitMeasure P Q)) (hle : ∀ x y, |h x y| ≤ g x + g y) :
    TendstoInMeasure μ
      (fun n ω ↦ ∑ i : Fin n, ∑ j : Fin n,
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i *
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) j *
        h (censoredTime (T i) (C i) ω) (censoredTime (T j) (C j) ω))
      atTop
      (fun _ ↦ ∫ x, ∫ y, h x y ∂(censoredLimitMeasure P Q) ∂(censoredLimitMeasure P Q)) := by
  have : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  exact tendstoInMeasure_double_sum_of_marginals (m₀ := id) (m₁ := id)
    (X₀ := fun n i ω ↦ censoredTime (T i) (C i) ω)
    (W₀ := fun n i ω ↦ kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
      (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i)
    (X₁ := fun n j ω ↦ censoredTime (T j) (C j) ω)
    (W₁ := fun n j ω ↦ kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
      (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) j)
    (fun _ _ _ ↦ kmWeight_nonneg _ _ _) (fun _ _ _ ↦ kmWeight_nonneg _ _ _)
    (fun hφ ↦ tendstoInMeasure_sum_kmWeight_mul hIndep hTC hT hC hφ)
    (fun hψ ↦ tendstoInMeasure_sum_kmWeight_mul hIndep hTC hT hC hψ) hh hg hg hle

/-- **Off-Diagonal Degree-Two Kaplan–Meier $U$-Statistic Convergence in Probability**: under the
same assumptions as `tendstoInMeasure_vStat_kmUStat`,
$$\sum_{i=1}^n \sum_{j \ne i} W_{i:n} W_{j:n} h(X_i, X_j)
  \xrightarrow{\mathbb{P}} \int \int h(x, y)\,\mathrm{d}P'(y)\,\mathrm{d}P'(x).$$ -/
theorem tendstoInMeasure_offDiag_kmUStat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ) (hTC : ∀ i, IndepFun (T i) (C i) μ)
    (hT : ∀ i, HasLaw (T i) P μ) (hC : ∀ i, HasLaw (C i) Q μ)
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h))
    {g : ℝ → ℝ} (hg : Integrable g (censoredLimitMeasure P Q)) (hle : ∀ x y, |h x y| ≤ g x + g y) :
    TendstoInMeasure μ
      (fun n ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i *
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) j *
        h (censoredTime (T i) (C i) ω) (censoredTime (T j) (C j) ω))
      atTop
      (fun _ ↦ ∫ x, ∫ y, h x y ∂(censoredLimitMeasure P Q) ∂(censoredLimitMeasure P Q)) := by
  let φ2 : ℝ → ℝ := fun x ↦ 2 * |g x|
  have hsup : TendstoInMeasure μ
      (fun n ω ↦ sSup (Set.range fun i : Fin n ↦
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_sSup_kmWeight hIndep hTC hT hC
  have hprod_zero := tendstoInMeasure_mul_const hsup
    (tendstoInMeasure_sum_kmWeight_mul hIndep hTC hT hC (hg.norm.const_mul 2 : Integrable φ2 _))
  rw [zero_mul] at hprod_zero
  have hdiag : TendstoInMeasure μ
      (fun n ω ↦ ∑ i : Fin n,
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i *
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i *
        h (censoredTime (T i) (C i) ω) (censoredTime (T i) (C i) ω)) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_const_of_abs_le ?_ hprod_zero
    intro n ω
    let X : Fin n → ℝ := fun k ↦ censoredTime (T k) (C k) ω
    let δ_ind : Fin n → Bool := fun k ↦ eventIndicator (T k) (C k) ω
    let M : ℝ := sSup (Set.range fun i : Fin n ↦ kmWeight X δ_ind i)
    change |(∑ i : Fin n, kmWeight X δ_ind i * kmWeight X δ_ind i * h (X i) (X i)) - 0| ≤
      M * ∑ i : Fin n, kmWeight X δ_ind i * φ2 (X i)
    rw [sub_zero, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hWi_nn : 0 ≤ kmWeight X δ_ind i := kmWeight_nonneg X δ_ind i
    have hWi_le : kmWeight X δ_ind i ≤ M :=
      le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)
    have hh_ii : |h (X i) (X i)| ≤ φ2 (X i) := by
      dsimp [φ2]; linarith [hle (X i) (X i), le_abs_self (g (X i))]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hWi_nn hWi_nn), mul_assoc]
    exact mul_le_mul hWi_le (mul_le_mul_of_nonneg_left hh_ii hWi_nn)
      (mul_nonneg hWi_nn (abs_nonneg _)) (hWi_nn.trans hWi_le)
  rw [show (∫ x, ∫ y, h x y ∂(censoredLimitMeasure P Q) ∂(censoredLimitMeasure P Q)) =
    (∫ x, ∫ y, h x y ∂(censoredLimitMeasure P Q) ∂(censoredLimitMeasure P Q)) - 0 by ring]
  convert tendstoInMeasure_sub_const
    (tendstoInMeasure_vStat_kmUStat hIndep hTC hT hC hh hg hle) hdiag using 2 with n
  ext ω; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring

/-- **Normalized Off-Diagonal Degree-Two Kaplan–Meier $U$-Statistic Convergence in Probability**:
when in addition $P(\mathrm{posObsSet}(P, Q)) > 0$, the off-diagonal weight-normalized ratio
converges in probability along `atTop` to the conditional iterated integral
$\int \int h(x, y)\,\mathrm{d}P''(y)\,\mathrm{d}P''(x)$. -/
theorem tendstoInMeasure_normalized_offDiag_kmUStat_cond {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ) (hTC : ∀ i, IndepFun (T i) (C i) μ)
    (hT : ∀ i, HasLaw (T i) P μ) (hC : ∀ i, HasLaw (C i) Q μ) (hpos : 0 < P.real (posObsSet P Q))
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h))
    {g : ℝ → ℝ} (hg : Integrable g (censoredLimitMeasure P Q)) (hle : ∀ x y, |h x y| ≤ g x + g y) :
    TendstoInMeasure μ
      (fun n ω ↦
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
            (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i *
          kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
            (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) j *
          h (censoredTime (T i) (C i) ω) (censoredTime (T j) (C j) ω)) /
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
            (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i *
          kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
            (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) j))
      atTop
      (fun _ ↦ ∫ x, ∫ y, h x y ∂(censoredCondMeasure P Q) ∂(censoredCondMeasure P Q)) := by
  rw [integral_integral_censoredCondMeasure, ← sq]
  exact tendstoInMeasure_div_const (pow_ne_zero 2 hpos.ne')
    (tendstoInMeasure_offDiag_kmUStat hIndep hTC hT hC hh hg hle)
    (tendstoInMeasure_offDiag_sum_kmWeight hIndep hTC hT hC)

end KmUStatistics

/-! ### 3. Section 7 Efron Maximum-Observation Tail-Weight Correction -/

section EfronTailCorrection

/-- Efron's tail-corrected event indicator: treats every observation attaining the finite-sample
maximum $\max_j X_j$ as uncensored (`true`), matching $\delta_{(n:n)} = 1$ while remaining
permutation-invariant and tie-safe on arbitrary finite index types. -/
noncomputable def efronIndicator {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (i : ι) :
    Bool :=
  δ i || decide (∀ j : ι, X j ≤ X i)

/-- Definitional expansion of `efronIndicator`. -/
theorem efronIndicator_def {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) :
    efronIndicator X δ = fun i ↦ δ i || decide (∀ j : ι, X j ≤ X i) := by rfl

/-- Pointwise evaluation of `efronIndicator X δ` at `i`. -/
theorem efronIndicator_apply {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (i : ι) :
    efronIndicator X δ i = (δ i || decide (∀ j : ι, X j ≤ X i)) := by rfl

/-- Uncensored observations remain uncensored under `efronIndicator`. -/
@[simp, grind =]
theorem efronIndicator_of_true {ι : Type*} [Fintype ι] {X : ι → ℝ} {δ : ι → Bool} {i : ι}
    (hδ : δ i = true) : efronIndicator X δ i = true := by
  simp [efronIndicator_apply, hδ]

/-- Any observation attaining the finite-sample maximum is marked uncensored by
`efronIndicator`. -/
@[simp, grind =]
theorem efronIndicator_of_isMax {ι : Type*} [Fintype ι] {X : ι → ℝ} {δ : ι → Bool} {i : ι}
    (hmax : ∀ j : ι, X j ≤ X i) : efronIndicator X δ i = true := by
  simp [efronIndicator_apply, hmax]

/-- Below the sample maximum, `efronIndicator X δ` coincides with the original censoring indicator
`δ`. -/
theorem efronIndicator_eq_of_lt {ι : Type*} [Fintype ι] {X : ι → ℝ} {δ : ι → Bool} {i j : ι}
    (hlt : X i < X j) : efronIndicator X δ i = δ i := by
  have hnot : ¬ ∀ k : ι, X k ≤ X i := fun h ↦ hlt.not_ge (h j)
  simp [efronIndicator_apply, decide_eq_false hnot]

/-- Permutation invariance of `efronIndicator` under reindexing along `e : ι' ≃ ι`. -/
@[simp]
theorem efronIndicator_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (δ : ι → Bool) (i : ι') :
    efronIndicator (X ∘ e) (δ ∘ e) i = efronIndicator X δ (e i) := by
  rw [efronIndicator_apply, efronIndicator_apply, Function.comp_apply, Function.comp_apply]
  congr 2
  exact propext ⟨fun h j ↦ by simpa using h (e.symm j), fun h j ↦ h (e j)⟩

/-- Under Efron's tail-weight correction on a nonempty finite sample, the Kaplan–Meier survival
curve vanishes at and above every upper bound $t \ge \max_j X_j$. -/
theorem kaplanMeier_efronIndicator_eq_zero_of_forall_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℝ) (δ : ι → Bool) {t : ℝ} (ht : ∀ j : ι, X j ≤ t) :
    kaplanMeier X (efronIndicator X δ) t = 0 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  have hM_le_t : M ≤ t := by
    change Finset.univ.sup' Finset.univ_nonempty X ≤ t
    rw [hi_max]
    exact ht i_max
  have hle_M : ∀ j : ι, X j ≤ M := fun j ↦ Finset.le_sup' X (Finset.mem_univ j)
  have hev_eq_risk : eventCountAt X (efronIndicator X δ) M = atRiskCount X M := by
    rw [eventCountAt_def, atRiskCount_def]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hXj, _⟩ ↦ hXj.ge, fun hMj ↦ ?_⟩
    have hXj : X j = M := le_antisymm (hle_M j) hMj
    exact ⟨hXj, efronIndicator_of_isMax fun k ↦ (hle_M k).trans_eq hXj.symm⟩
  have hrisk_pos : 1 ≤ atRiskCount X M := by
    rw [atRiskCount_def]
    exact Finset.one_le_card.mpr
      ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max.le⟩⟩
  have hKM_M : kaplanMeier X (efronIndicator X δ) M = 0 := by
    rw [kaplanMeier_eq_leftLim_mul X (efronIndicator X δ) M, hev_eq_risk,
      div_self (Nat.cast_ne_zero.mpr (by omega)), sub_self, mul_zero]
  exact le_antisymm
    ((antitone_kaplanMeier X (efronIndicator X δ) hM_le_t).trans_eq hKM_M)
    (kaplanMeier_nonneg X (efronIndicator X δ) t)

/-- **Efron Tail-Weight Normalization**: on any nonempty finite sample `(X, δ)` (allowing arbitrary
ties), Efron's tail-corrected Kaplan–Meier weights sum identically to $1$. -/
theorem sum_kmWeight_efronIndicator_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℝ) (δ : ι → Bool) :
    (∑ i : ι, kmWeight X (efronIndicator X δ) i) = 1 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hle_M : ∀ j : ι, X j ≤ M := fun j ↦ Finset.le_sup' X (Finset.mem_univ j)
  rw [sum_kmWeight_eq_one_sub_kaplanMeier X (efronIndicator X δ) hle_M,
    kaplanMeier_efronIndicator_eq_zero_of_forall_le X δ hle_M, sub_zero]

end EfronTailCorrection

end Papers.arxiv_1901_00833
