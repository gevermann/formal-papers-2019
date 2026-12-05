module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poonam Kesarwani, Pradyuman K. Shukla,
   Joydeep Dutta, and Kalyanmoy Deb, "Approximations for Pareto and Proper Pareto solutions and
   their KKT conditions", arXiv:1909.00714 (v1), https://arxiv.org/abs/1909.00714. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_1909_00714.ApproximateKKT

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Sequential Approximate KKT Conditions under Slater CQ and Convexity

This module formalizes the second half of Section 3 ("Approximate KKT conditions") of Kesarwani,
Shukla, Dutta, and Deb, `arXiv:1909.00714v1`:

- **Sequential approximate KKT necessity for locally Lipschitz problems under Slater CQ**:
  `exists_subseq_approxKKT_of_isLocallyWeaklyEfficient` and
  `exists_subseq_approxKKT_of_isLocallyEfficient`, proving via Tammer's vector Ekeland variational
  principle, the convex normal cone intersection rule, and the Slater normal cone representation
  that every local (weak) Pareto minimizer admits a feasible approximating sequence whose
  subsequence satisfies $\sqrt{\varepsilon_k}$-KKT stationarity and exact complementarity at
  nearby points $\hat{y}^k$.
- **Convex local-to-global efficiency collapse**:
  `isEfficient_of_isLocallyEfficient_convex` and
  `isWeaklyEfficient_of_isLocallyWeaklyEfficient_convex`.
- **Durea–Dutta–Tammer approximate KKT necessity and convex sequential modified
  $\varepsilon_k$-KKT**: `exists_isModifiedEpsKKT_of_isWeakEpsEfficient_convex`,
  `exists_subseq_isModifiedEpsKKT_of_isWeaklyEfficient_convex`, and
  `exists_subseq_isModifiedEpsKKT_of_isEfficient_convex`.

## Main declarations

- `exists_subseq_approxKKT_of_isLocallyWeaklyEfficient`,
  `exists_subseq_approxKKT_of_isLocallyEfficient`.
- `isEfficient_of_isLocallyEfficient_convex`,
  `isWeaklyEfficient_of_isLocallyWeaklyEfficient_convex`.
- `exists_isModifiedEpsKKT_of_isWeakEpsEfficient_convex`,
  `exists_subseq_isModifiedEpsKKT_of_isWeaklyEfficient_convex`,
  `exists_subseq_isModifiedEpsKKT_of_isEfficient_convex`.

## Source correspondence

Anchored to Section 3 of `main.tex` (`arXiv:1909.00714v1`, lines 231–322):

- Theorem 3.6 (sequential approximate KKT necessity under Slater CQ):
  `exists_subseq_approxKKT_of_isLocallyWeaklyEfficient`,
  `exists_subseq_approxKKT_of_isLocallyEfficient`.
- Lemma 3.8 (local-to-global Pareto efficiency under convexity):
  `isEfficient_of_isLocallyEfficient_convex`,
  `isWeaklyEfficient_of_isLocallyWeaklyEfficient_convex`.
- Theorem 3.9 (Durea–Dutta–Tammer Theorem 3.6):
  `exists_isModifiedEpsKKT_of_isWeakEpsEfficient_convex`.
- Theorem 3.10 (sequential modified $\sigma_k$-KKT necessity under convexity):
  `exists_subseq_isModifiedEpsKKT_of_isEfficient_convex`,
  `exists_subseq_isModifiedEpsKKT_of_isWeaklyEfficient_convex`.
-/

@[expose] public section

namespace Papers.arxiv_1909_00714

open Multiobjective
open Filter Set Topology
open scoped InnerProductSpace Pointwise

/-! ### Clarke subgradient of a finite supremum and Slater normal cone representation -/

section Helpers

private lemma isLocallyLipschitzAt_finset_sup' {E ι : Type*} [SeminormedAddCommGroup E]
    [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty) {ψ : ι → E → ℝ} {x₀ : E}
    (hψ : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (ψ i) x₀) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun x ↦ Finset.univ.sup' hne (fun i ↦ ψ i x)) x₀ := by
  choose K hK0 U hU hlip using hψ
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK0 i, ⋂ i, U i,
    Filter.iInter_mem.mpr hU, fun y hy z hz ↦ ?_⟩
  rw [mem_iInter] at hy hz
  have hle : ∀ a b : E, (∀ i, a ∈ U i) → (∀ i, b ∈ U i) →
      Finset.univ.sup' hne (fun i ↦ ψ i a) ≤
        Finset.univ.sup' hne (fun i ↦ ψ i b) + (∑ i, K i) * ‖a - b‖ := by
    intro a b ha hb
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi1 : ψ i a - ψ i b ≤ K i * ‖a - b‖ :=
      (le_abs_self _).trans (hlip i a (ha i) b (hb i))
    have hi2 : K i ≤ ∑ j, K j :=
      Finset.single_le_sum (fun j _ ↦ hK0 j) (Finset.mem_univ i)
    have hi3 : ψ i b ≤ Finset.univ.sup' hne (fun j ↦ ψ j b) :=
      Finset.le_sup' (fun j ↦ ψ j b) (Finset.mem_univ i)
    nlinarith [norm_nonneg (a - b)]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := hle z y hz hy
    rw [norm_sub_rev] at h1
    linarith
  · linarith [hle y z hy hz]

private lemma toReal_clarkeDirDeriv_finset_sup'_le {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    {ψ : ι → E → ℝ} {x₀ : E} (hψ : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (ψ i) x₀)
    (v : E) :
    let M : E → ℝ := fun x ↦ Finset.univ.sup' hne (fun i ↦ ψ i x)
    let I₀ : Finset ι := Finset.univ.filter (fun i ↦ ψ i x₀ = M x₀)
    ∃ hI₀ : I₀.Nonempty,
      (VariationalAnalysis.clarkeDirDeriv M x₀ v).toReal ≤
        I₀.sup' hI₀ (fun i ↦ (VariationalAnalysis.clarkeDirDeriv (ψ i) x₀ v).toReal) := by
  dsimp only
  set M : E → ℝ := fun x ↦ Finset.univ.sup' hne (fun i ↦ ψ i x)
  set I₀ : Finset ι := Finset.univ.filter (fun i ↦ ψ i x₀ = M x₀)
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ ψ i x₀)
  have hI₀ : I₀.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_eq.symm⟩⟩
  refine ⟨hI₀, ?_⟩
  have hM_lip : VariationalAnalysis.IsLocallyLipschitzAt M x₀ :=
    isLocallyLipschitzAt_finset_sup' hne hψ
  obtain ⟨KM, hKM⟩ := hM_lip
  have hM_cont : ContinuousAt M x₀ := hKM.continuousAt
  have h_inactive_nhds : ∀ i : ι, i ∉ I₀ → ∀ᶠ y in 𝓝 x₀, ψ i y < M y := by
    intro i hi
    have hlt : (ψ i - M) x₀ < 0 := by
      have hle : ψ i x₀ ≤ M x₀ := Finset.le_sup' (fun j ↦ ψ j x₀) (Finset.mem_univ i)
      refine sub_neg.mpr (lt_of_le_of_ne hle fun heq ↦ hi ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
    exact (((hψ i).continuousAt.sub hM_cont).tendsto.eventually (gt_mem_nhds hlt)).mono
      fun _ h ↦ sub_neg.mp h
  have hall_inactive : ∀ᶠ y in 𝓝 x₀, ∀ i, i ∉ I₀ → ψ i y < M y := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ I₀
    · exact Eventually.of_forall fun _ hnot ↦ absurd hi hnot
    · exact (h_inactive_nhds i hi).mono fun _ hlt _ ↦ hlt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall_inactive
  let δ₁ : ℝ := r / 2
  let δ₂ : ℝ := r / (2 * (‖v‖ + 1))
  have hδ₁ : 0 < δ₁ := half_pos hr
  have hδ₂ : 0 < δ₂ := div_pos hr (by positivity)
  let S_sup : ℝ := I₀.sup' hI₀ (fun i ↦ (VariationalAnalysis.clarkeDirDeriv (ψ i) x₀ v).toReal)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_i : ∀ i ∈ I₀, ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
      (((ψ i (p.1 + p.2 • v) - ψ i p.1) / p.2 : ℝ) : EReal) <
        (((VariationalAnalysis.clarkeDirDeriv (ψ i) x₀ v).toReal + ε : ℝ) : EReal) := by
    intro i _
    obtain ⟨Ki, hKi⟩ := hψ i
    refine eventually_lt_of_limsup_lt ?_
    rw [← VariationalAnalysis.clarkeDirDeriv_def, ← hKi.coe_toReal_clarkeDirDeriv v,
      EReal.coe_lt_coe_iff]
    exact lt_add_of_pos_right _ hε
  have hev_all : ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
      ∀ i ∈ I₀, (ψ i (p.1 + p.2 • v) - ψ i p.1) / p.2 <
        (VariationalAnalysis.clarkeDirDeriv (ψ i) x₀ v).toReal + ε := by
    refine ((Filter.eventually_all_finset I₀).mpr hev_i).mono fun p hp i hi ↦ ?_
    exact EReal.coe_lt_coe_iff.mp (hp i hi)
  have hev_box : ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
      p.1 ∈ Metric.ball x₀ δ₁ ∧ p.2 ∈ Set.Ioo (0 : ℝ) δ₂ :=
    prod_mem_prod (Metric.ball_mem_nhds x₀ hδ₁) (Ioo_mem_nhdsGT hδ₂)
  have hdir_le : VariationalAnalysis.clarkeDirDeriv M x₀ v ≤ ((S_sup + ε : ℝ) : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_all, hev_box] with p hp ⟨hp1, hp2⟩
    have hpt_ball : p.1 + p.2 • v ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball] at hp1 ⊢
      calc dist (p.1 + p.2 • v) x₀
          ≤ dist (p.1 + p.2 • v) p.1 + dist p.1 x₀ := dist_triangle _ _ _
        _ = p.2 * ‖v‖ + dist p.1 x₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hp2.1]
        _ < δ₂ * ‖v‖ + δ₁ := by
            by_cases hv0 : v = 0
            · subst hv0
              simp only [norm_zero, mul_zero, zero_add]
              exact hp1.trans_le (by dsimp only [δ₁]; linarith)
            · exact add_lt_add
                (mul_lt_mul_of_pos_right hp2.2 (norm_pos_iff.mpr hv0)) hp1
        _ ≤ r := by
            dsimp only [δ₁, δ₂]
            have h1 : r / (2 * (‖v‖ + 1)) * ‖v‖ ≤ r / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [norm_nonneg v]
            linarith
    obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ ψ i (p.1 + p.2 • v))
    have hj_I₀ : j ∈ I₀ := by
      by_contra hj_not
      have hlt := hball hpt_ball j hj_not
      change ψ j (p.1 + p.2 • v) < M (p.1 + p.2 • v) at hlt
      dsimp only [M] at hlt
      linarith
    have hsec_le : (M (p.1 + p.2 • v) - M p.1) / p.2 ≤
        (ψ j (p.1 + p.2 • v) - ψ j p.1) / p.2 := by
      refine div_le_div_of_nonneg_right ?_ hp2.1.le
      have hM_pt : M (p.1 + p.2 • v) = ψ j (p.1 + p.2 • v) := hj_eq
      have hM_p1 : ψ j p.1 ≤ M p.1 := Finset.le_sup' (fun i ↦ ψ i p.1) (Finset.mem_univ j)
      linarith
    have h1 : (M (p.1 + p.2 • v) - M p.1) / p.2 ≤ S_sup + ε := by
      have h2 := hp j hj_I₀
      have h3 : (VariationalAnalysis.clarkeDirDeriv (ψ j) x₀ v).toReal ≤ S_sup :=
        Finset.le_sup' (fun i ↦ (VariationalAnalysis.clarkeDirDeriv (ψ i) x₀ v).toReal) hj_I₀
      linarith
    exact EReal.coe_le_coe_iff.mpr h1
  have hcoe := hdir_le
  rw [← hKM.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at hcoe
  exact hcoe

private lemma exists_convex_weights_clarkeGradSubdiff_finset_sup' {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) {ψ : ι → E → ℝ} {x₀ g : E}
    (hψ : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (ψ i) x₀)
    (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun x ↦ Finset.univ.sup' hne (fun i ↦ ψ i x)) x₀) :
    ∃ (α : ι → ℝ) (u : ι → E),
      (∀ i, 0 ≤ α i) ∧
      ∑ i, α i = 1 ∧
      (∀ i, ψ i x₀ < Finset.univ.sup' hne (fun j ↦ ψ j x₀) → α i = 0) ∧
      (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (ψ i) x₀) ∧
      g = ∑ i, α i • u i := by
  let M : E → ℝ := fun x ↦ Finset.univ.sup' hne (fun i ↦ ψ i x)
  let I₀ : Finset ι := Finset.univ.filter (fun i ↦ ψ i x₀ = M x₀)
  let S : Set E := {w | ∃ (α : ι → ℝ) (u : ι → E),
    (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ (∀ i, ψ i x₀ < M x₀ → α i = 0) ∧
    (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (ψ i) x₀) ∧ w = ∑ i, α i • u i}
  suffices hgS : g ∈ S from hgS
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨α₁, u₁, hα₁, hsum₁, hact₁, hu₁, rfl⟩ _ ⟨α₂, u₂, hα₂, hsum₂, hact₂, hu₂, rfl⟩
      a b ha hb hab
    classical
    let α : ι → ℝ := fun i ↦ a * α₁ i + b * α₂ i
    let u : ι → E := fun i ↦
      if h0 : α i = 0 then u₁ i
      else ((a * α₁ i) / α i) • u₁ i + ((b * α₂ i) / α i) • u₂ i
    refine ⟨α, u, fun i ↦ by dsimp [α]; positivity [hα₁ i, hα₂ i], ?_, ?_, ?_, ?_⟩
    · simp only [α, Finset.sum_add_distrib, ← Finset.mul_sum, hsum₁, hsum₂, mul_one, hab]
    · intro i hlt
      simp only [α, hact₁ i hlt, hact₂ i hlt, mul_zero, add_zero]
    · intro i
      dsimp only [u]
      split_ifs with h0
      · exact hu₁ i
      · have hpos : 0 < α i := lt_of_le_of_ne (by dsimp [α]; positivity [hα₁ i, hα₂ i]) (Ne.symm h0)
        refine (VariationalAnalysis.convex_clarkeGradSubdiff (ψ i) x₀) (hu₁ i) (hu₂ i)
          (div_nonneg (mul_nonneg ha (hα₁ i)) hpos.le)
          (div_nonneg (mul_nonneg hb (hα₂ i)) hpos.le) ?_
        rw [← add_div]
        exact div_self hpos.ne'
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [u]
      split_ifs with h0
      · have h1 : a * α₁ i = 0 :=
          le_antisymm (by dsimp [α] at h0; linarith [mul_nonneg hb (hα₂ i)]) (mul_nonneg ha (hα₁ i))
        have h2 : b * α₂ i = 0 := by dsimp [α] at h0; linarith
        rw [h0, zero_smul, smul_smul, h1, zero_smul, smul_smul, h2, zero_smul, add_zero]
      · rw [smul_add]
        congr 1 <;> rw [← mul_smul, ← mul_smul, mul_div_cancel₀ _ h0]
  have hS_closed : IsClosed S := by
    let Δ : Set (ι → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ∀ i, ψ i x₀ < M x₀ → α i = 0}
    let G : Set (ι → E) := Set.univ.pi fun i ↦ VariationalAnalysis.clarkeGradSubdiff (ψ i) x₀
    have hsum_cont : Continuous (fun α : ι → ℝ ↦ ∑ i : ι, α i) := by
      classical
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (continuous_apply i).add ih
    have hΔ_closed : IsClosed Δ := by
      have heq : Δ = (⋂ i, {α : ι → ℝ | 0 ≤ α i}) ∩ {α : ι → ℝ | ∑ i, α i = 1} ∩
          ⋂ i, {α : ι → ℝ | ψ i x₀ < M x₀ → α i = 0} := by
        ext α; simp only [Δ, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]; tauto
      rw [heq]
      refine ((isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq hsum_cont continuous_const)).inter (isClosed_iInter fun i ↦ ?_)
      by_cases hlt : ψ i x₀ < M x₀
      · simp only [hlt, forall_const]
        exact isClosed_eq (continuous_apply i) continuous_const
      · simp only [hlt, IsEmpty.forall_iff, Set.ofPred_true, isClosed_univ]
    have hΔ_bdd : Bornology.IsBounded Δ :=
      isBounded_iff_forall_norm_le.mpr ⟨1, fun α hα ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        fun i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hα.1 i)]
          calc α i ≤ ∑ j, α j := Finset.single_le_sum (fun j _ ↦ hα.1 j) (Finset.mem_univ i)
            _ = 1 := hα.2.1⟩
    have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
    have hG_comp : IsCompact G := isCompact_univ_pi fun i ↦
      isCompact_clarkeGradSubdiff_of_isLocallyLipschitzAt (hψ i)
    have hS_eq : S = (fun p : (ι → ℝ) × (ι → E) ↦ ∑ i, p.1 i • p.2 i) '' (Δ ×ˢ G) := by
      ext w
      simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Δ, G, Set.mem_pi, mem_univ,
        forall_const]
      exact ⟨fun ⟨α, u, h1, h2, h3, h4, h5⟩ ↦ ⟨(α, u), ⟨⟨h1, h2, h3⟩, h4⟩, h5.symm⟩,
        fun ⟨⟨α, u⟩, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ ↦ ⟨α, u, h1, h2, h3, h4, h5.symm⟩⟩
    have hmap_cont : Continuous (fun p : (ι → ℝ) × (ι → E) ↦ ∑ i : ι, p.1 i • p.2 i) := by
      classical
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (((continuous_apply i).comp continuous_fst).smul
          ((continuous_apply i).comp continuous_snd)).add ih
    rw [hS_eq]
    exact ((hΔ_comp.prod hG_comp).image hmap_cont).isClosed
  by_contra hg_not
  obtain ⟨L, c, hL_lt, hc_lt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hg_not
  let v : E := (InnerProductSpace.toDual ℝ E).symm L
  have hL_eq : ∀ z : E, L z = ⟪z, v⟫_ℝ := fun z ↦ by
    have h1 : (InnerProductSpace.toDual ℝ E) v z = L z :=
      congrArg (fun f : StrongDual ℝ E ↦ f z) ((InnerProductSpace.toDual ℝ E).apply_symm_apply L)
    rw [← h1, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  obtain ⟨hI₀, hdir_sup⟩ := toReal_clarkeDirDeriv_finset_sup'_le hne hψ v
  have hsup_lt :
      I₀.sup' hI₀ (fun i ↦ (VariationalAnalysis.clarkeDirDeriv (ψ i) x₀ v).toReal) < c := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    obtain ⟨Ki, hKi⟩ := hψ i
    obtain ⟨gi, hgi_mem, hgi_eq⟩ := hKi.exists_mem_clarkeGradSubdiff_inner_eq v
    have hgi_S : gi ∈ S := by
      classical
      refine ⟨Pi.single i 1,
        fun j ↦ if hj : j = i then gi else (hψ j).nonempty_clarkeGradSubdiff.some,
        fun j ↦ by simp [Pi.single_apply]; split_ifs <;> norm_num,
        by simp, fun j hlt ↦ ?_, fun j ↦ ?_, ?_⟩
      · have hne_ji : j ≠ i := fun hji ↦ by
          subst hji; linarith [(Finset.mem_filter.mp hi).2]
        simp [hne_ji]
      · dsimp only
        split_ifs with hj
        · subst hj; exact hgi_mem
        · exact (hψ j).nonempty_clarkeGradSubdiff.some_mem
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji]
        · intro hi_not
          exact absurd (Finset.mem_univ i) hi_not
    have h1 := hL_lt gi hgi_S
    rw [hL_eq] at h1
    have h2 : ⟪gi, v⟫_ℝ = (VariationalAnalysis.clarkeDirDeriv (ψ i) x₀ v).toReal := by
      rw [← hgi_eq, EReal.toReal_coe]
    linarith
  have hg_le : ⟪g, v⟫_ℝ ≤ (VariationalAnalysis.clarkeDirDeriv M x₀ v).toReal :=
    (mem_clarkeGradSubdiff_iff_forall_inner_le_toReal (isLocallyLipschitzAt_finset_sup' hne hψ)).mp
      hg v
  rw [hL_eq] at hc_lt
  linarith

private lemma mem_convexNormalCone_ineqFeasibleSet_iff_of_slater {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype κ]
    {g : κ → E → ℝ} (hg_conv : ∀ r, ConvexOn ℝ Set.univ (g r))
    (hslater : SatisfiesSlaterCQ g) {xBar : E} (hxBar : xBar ∈ ineqFeasibleSet g) (η : E) :
    η ∈ VariationalAnalysis.convexNormalCone (ineqFeasibleSet g) xBar ↔
      ∃ (mu : κ → ℝ) (v : κ → E),
        (∀ r, 0 ≤ mu r) ∧
        (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) xBar) ∧
        η = ∑ r, mu r • v r ∧
        ∑ r, mu r * g r xBar = 0 := by
  classical
  refine ⟨fun hη ↦ ?_, ?_⟩
  · cases isEmpty_or_nonempty κ with
    | inl hemp =>
      have huniv : ineqFeasibleSet g = Set.univ := by ext x; simp
      rw [huniv, VariationalAnalysis.convexNormalCone_univ, Set.mem_singleton_iff] at hη
      refine ⟨fun r ↦ isEmptyElim r, fun r ↦ isEmptyElim r,
        fun r ↦ isEmptyElim r, fun r ↦ isEmptyElim r, ?_, ?_⟩
      · simp [hη]
      · simp
    | inr hne =>
      let φ : Option κ → E → ℝ := fun o x ↦ match o with
        | none => -⟪η, x - xBar⟫_ℝ
        | some r => g r x
      have hφ_conv : ∀ o, ConvexOn ℝ Set.univ (φ o) := by
        intro o
        cases o with
        | none =>
          refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
          dsimp only [φ]
          have hlin : (a • x + b • y) - xBar = a • (x - xBar) + b • (y - xBar) := by
            calc (a • x + b • y) - xBar = (a • x + b • y) - (a + b) • xBar := by rw [hab, one_smul]
              _ = a • (x - xBar) + b • (y - xBar) := by rw [add_smul, smul_sub, smul_sub]; abel
          rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
          simp only [smul_eq_mul]
          linarith
        | some r => exact hg_conv r
      have hnot_lt : ¬ ∃ x ∈ (Set.univ : Set E), ∀ o : Option κ, φ o x < 0 := by
        rintro ⟨x, -, hlt⟩
        have hx_feas : x ∈ ineqFeasibleSet g := fun r ↦ (hlt (some r)).le
        have h1 := hη.2 x hx_feas
        have h2 : φ none x < 0 := hlt none
        dsimp only [φ] at h2
        linarith
      obtain ⟨w, hw_nn, hw_sum, hw_ge⟩ :=
        exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt convex_univ hφ_conv hnot_lt
      rw [Fintype.sum_option] at hw_sum
      obtain ⟨xHat, -, hslater_xHat⟩ := hslater
      have hw0_pos : 0 < w none := by
        refine lt_of_le_of_ne (hw_nn none) fun h0 ↦ ?_
        rw [← h0, zero_add] at hw_sum
        have hpos_r : ∃ r₀ : κ, 0 < w (some r₀) := by
          by_contra hall; push Not at hall
          have hle0 : ∑ r : κ, w (some r) ≤ 0 := Finset.sum_nonpos fun r _ ↦ hall r
          linarith
        obtain ⟨r₀, hr₀⟩ := hpos_r
        have h1 := hw_ge xHat (mem_univ xHat)
        rw [Fintype.sum_option, ← h0, zero_mul, zero_add] at h1
        have hsum_neg : ∑ r : κ, w (some r) * g r xHat < 0 := by
          have hsplit : ∑ r : κ, w (some r) * g r xHat =
              w (some r₀) * g r₀ xHat +
                ∑ r ∈ Finset.univ.erase r₀, w (some r) * g r xHat :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ r₀)).symm
          have hrest : ∑ r ∈ Finset.univ.erase r₀, w (some r) * g r xHat ≤ 0 :=
            Finset.sum_nonpos fun r _ ↦
              mul_nonpos_of_nonneg_of_nonpos (hw_nn (some r)) (hslater_xHat r).le
          have hhead : w (some r₀) * g r₀ xHat < 0 :=
            mul_neg_of_pos_of_neg hr₀ (hslater_xHat r₀)
          linarith
        change 0 ≤ ∑ r : κ, w (some r) * g r xHat at h1
        linarith
      let mu : κ → ℝ := fun r ↦ w (some r) / w none
      have hmu_nn : ∀ r, 0 ≤ mu r := fun r ↦ div_nonneg (hw_nn (some r)) hw0_pos.le
      have hlag_ge : ∀ x : E, 0 ≤ -⟪η, x - xBar⟫_ℝ + ∑ r, mu r * g r x := by
        intro x
        have h1 := hw_ge x (mem_univ x)
        rw [Fintype.sum_option] at h1
        have h2 := div_nonneg h1 hw0_pos.le
        rw [add_div, mul_div_cancel_left₀ _ hw0_pos.ne', Finset.sum_div] at h2
        refine h2.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [mu]; ring
      have hslack : ∑ r, mu r * g r xBar = 0 := by
        have hge0 := hlag_ge xBar
        simp only [sub_self, inner_zero_right, neg_zero, zero_add] at hge0
        have hle0 : ∑ r, mu r * g r xBar ≤ 0 :=
          Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmu_nn r) (hxBar r)
        exact le_antisymm hle0 hge0
      let Ψ : E → ℝ := fun x ↦ -⟪η, x - xBar⟫_ℝ + ∑ r, mu r * g r x
      have hsum_conv : ConvexOn ℝ Set.univ (∑ r : κ, (fun x ↦ mu r * g r x)) :=
        Finset.sum_induction (fun r ↦ fun x ↦ mu r * g r x)
          (fun h ↦ ConvexOn ℝ Set.univ h) (fun f₁ f₂ hf₁ hf₂ ↦ hf₁.add hf₂)
          (convexOn_const 0 convex_univ) fun r _ ↦ by
            simpa [Pi.smul_apply, smul_eq_mul] using (hg_conv r).smul (hmu_nn r)
      have hΨ_eq : Ψ = (fun x ↦ -⟪η, x - xBar⟫_ℝ) + ∑ r : κ, (fun x ↦ mu r * g r x) := by
        ext x; simp [Ψ]
      have hΨ_conv : ConvexOn ℝ Set.univ Ψ := by
        rw [hΨ_eq]; exact (hφ_conv none).add hsum_conv
      have hΨ_min : IsMinOn Ψ Set.univ xBar := by
        rw [isMinOn_univ_iff]
        intro x
        have hxb : Ψ xBar = 0 := by simp [Ψ, hslack]
        rw [hxb]
        exact hlag_ge x
      have h0_sub : (0 : E) ∈ convexGradSubdiff Ψ xBar :=
        zero_mem_convexGradSubdiff_iff_isMinOn_univ.mpr hΨ_min
      rw [hΨ_eq, convexGradSubdiff_add (hφ_conv none) hsum_conv xBar] at h0_sub
      obtain ⟨w₀, hw₀, wsum, hwsum, hw0_add⟩ := h0_sub
      have hw₀_eq : w₀ = -η := by
        have h1 := hw₀ (xBar + (w₀ + η))
        have h2 := hw₀ (xBar - (w₀ + η))
        dsimp only [φ] at h1 h2
        simp only [sub_self, inner_zero_right, neg_zero, zero_add, add_sub_cancel_left,
          inner_add_right, inner_neg_right, sub_sub_cancel_left] at h1 h2
        have hle0 : ⟪w₀ + η, w₀ + η⟫_ℝ ≤ 0 := by
          rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm η w₀]
          rw [real_inner_comm η w₀] at h1
          linarith
        have hnorm0 : ⟪w₀ + η, w₀ + η⟫_ℝ = 0 := le_antisymm hle0 real_inner_self_nonneg
        exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hnorm0)
      have hex_v : ∀ s : Finset κ,
          ∀ z ∈ convexGradSubdiff (∑ r ∈ s, (fun x ↦ mu r * g r x)) xBar,
            ∃ v : κ → E, (∀ r, v r ∈ convexGradSubdiff (g r) xBar) ∧
              z = ∑ r ∈ s, mu r • v r := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro z hz
          simp only [Finset.sum_empty] at hz
          have hz0 : z = 0 := by
            have h1 := hz (xBar + z); have h2 := hz (xBar - z)
            simp only [Pi.zero_apply, add_sub_cancel_left, sub_sub_cancel_left,
              inner_neg_right] at h1 h2
            have h0 : ⟪z, z⟫_ℝ = 0 := by linarith
            exact inner_self_eq_zero.mp h0
          exact ⟨fun r ↦ (nonempty_convexGradSubdiff (hg_conv r) xBar).some,
            fun r ↦ (nonempty_convexGradSubdiff (hg_conv r) xBar).some_mem, by simp [hz0]⟩
        | @insert a s' ha ih =>
          intro z hz
          rw [Finset.sum_insert ha] at hz
          have ha_conv : ConvexOn ℝ Set.univ (fun x ↦ mu a * g a x) := by
            simpa [Pi.smul_apply, smul_eq_mul] using (hg_conv a).smul (hmu_nn a)
          have hs'_conv : ConvexOn ℝ Set.univ (∑ r ∈ s', (fun x ↦ mu r * g r x)) :=
            Finset.sum_induction (fun r ↦ fun x ↦ mu r * g r x)
              (fun h ↦ ConvexOn ℝ Set.univ h) (fun f₁ f₂ hf₁ hf₂ ↦ hf₁.add hf₂)
              (convexOn_const 0 convex_univ) fun r _ ↦ by
                simpa [Pi.smul_apply, smul_eq_mul] using (hg_conv r).smul (hmu_nn r)
          rw [convexGradSubdiff_add ha_conv hs'_conv xBar] at hz
          obtain ⟨za, hza, zs', hzs', rfl⟩ := hz
          obtain ⟨v', hv'_mem, rfl⟩ := ih zs' hzs'
          have hex_va : ∃ va ∈ convexGradSubdiff (g a) xBar, za = mu a • va := by
            by_cases hmu0 : mu a = 0
            · have hza0 : za = 0 := by
                have h1 := hza (xBar + za); have h2 := hza (xBar - za)
                simp only [hmu0, zero_mul, add_sub_cancel_left, sub_sub_cancel_left,
                  inner_neg_right] at h1 h2
                have h0 : ⟪za, za⟫_ℝ = 0 := by linarith
                exact inner_self_eq_zero.mp h0
              exact ⟨(nonempty_convexGradSubdiff (hg_conv a) xBar).some,
                (nonempty_convexGradSubdiff (hg_conv a) xBar).some_mem, by simp [hmu0, hza0]⟩
            · have hpos : 0 < mu a := lt_of_le_of_ne (hmu_nn a) (Ne.symm hmu0)
              refine ⟨(mu a)⁻¹ • za, fun y ↦ ?_, (smul_inv_smul₀ hmu0 za).symm⟩
              have h1 := hza y
              dsimp only at h1
              rw [real_inner_smul_left]
              have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
              rw [mul_add, inv_mul_cancel_left₀ hmu0, inv_mul_cancel_left₀ hmu0] at h2
              exact h2
          obtain ⟨va, hva_mem, rfl⟩ := hex_va
          refine ⟨fun r ↦ if r = a then va else v' r, fun r ↦ ?_, ?_⟩
          · dsimp only
            split_ifs with hr
            · subst hr; exact hva_mem
            · exact hv'_mem r
          · rw [Finset.sum_insert ha]
            simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hne_ra : r ≠ a := fun h ↦ ha (h ▸ hr)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_ra]
      obtain ⟨v, hv_mem, rfl⟩ := hex_v Finset.univ wsum hwsum
      refine ⟨mu, v, hmu_nn, fun r ↦ ?_, ?_, hslack⟩
      · rw [clarkeGradSubdiff_eq_convexGradSubdiff (hg_conv r) xBar]
        exact hv_mem r
      · rw [hw₀_eq] at hw0_add
        exact neg_inj.mp (eq_neg_of_add_eq_zero_left hw0_add)
  · rintro ⟨mu, v, hmu_nn, hv_mem, rfl, hslack⟩
    refine ⟨hxBar, fun x hx ↦ ?_⟩
    rw [sum_inner]
    have hle : ∑ r, ⟪mu r • v r, x - xBar⟫_ℝ ≤ ∑ r, mu r * (g r x - g r xBar) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [real_inner_smul_left]
      have hvr : v r ∈ convexGradSubdiff (g r) xBar :=
        clarkeGradSubdiff_eq_convexGradSubdiff (hg_conv r) xBar ▸ hv_mem r
      have h1 := hvr x
      exact mul_le_mul_of_nonneg_left (by linarith) (hmu_nn r)
    have hnonpos : ∑ r, mu r * (g r x - g r xBar) ≤ 0 := by
      have hsplit : ∑ r, mu r * (g r x - g r xBar) =
          ∑ r, mu r * g r x - ∑ r, mu r * g r xBar := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsplit, hslack, sub_zero]
      exact Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmu_nn r) (hx r)
    exact hle.trans hnonpos

end Helpers

/-! ### Sequential approximate KKT necessity for locally Lipschitz problems -/

section LocallyLipschitzSequential

/-- **Sequential approximate KKT necessity under Slater CQ**: for a multiobjective problem with
locally Lipschitz objectives `f i` and convex constraints `g r` satisfying Slater CQ on a
finite-dimensional real inner product space `E`, if `x₀` is a local weak Pareto minimizer and
`ε k > 0` is a decreasing sequence converging to `0`, then there exist a feasible sequence
`x k → x₀` and a subsequence `x (φ k)` such that at each `k`, there is a feasible point `yHat`
within `√(ε k)` of `x (φ k)` satisfying approximate KKT stationarity
`‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ √(ε k)` and exact complementarity
`∑ r, mu r * g r yHat = 0`. -/
theorem exists_subseq_approxKKT_of_isLocallyWeaklyEfficient
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E} {ε : ℕ → ℝ}
    (hf : ∀ i, LocallyLipschitz (fun y ↦ f y i)) (hg : ∀ r, ConvexOn ℝ Set.univ (g r))
    (hslater : SatisfiesSlaterCQ g)
    (hloc : IsLocallyWeaklyEfficient (ineqFeasibleSet g) f x₀)
    (hε_pos : ∀ k, 0 < ε k) (hε_anti : StrictAnti ε) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ x : ℕ → E, (∀ k, x k ∈ ineqFeasibleSet g) ∧ Tendsto x atTop (𝓝 x₀) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ (yHat : E) (u : ι → E) (v : κ → E)
        (lam : ι → ℝ) (mu : κ → ℝ),
        yHat ∈ ineqFeasibleSet g ∧
        ‖x (φ k) - yHat‖ ≤ Real.sqrt (ε k) ∧
        (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (fun z ↦ f z i) yHat) ∧
        (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) yHat) ∧
        (∀ i, 0 ≤ lam i) ∧ ‖WithLp.toLp 2 lam‖ = 1 ∧
        (∀ r, 0 ≤ mu r) ∧
        ‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ Real.sqrt (ε k) ∧
        ∑ r, mu r * g r yHat = 0 := by
  have hx₀_feas : x₀ ∈ ineqFeasibleSet g := hloc.mem
  have hne_ι : Nonempty ι := by
    by_contra hemp
    have hemp' : IsEmpty ι := not_nonempty_iff.mp hemp
    obtain ⟨_, N, hN, hW⟩ := hloc
    rw [isWeaklyEfficient_iff] at hW
    exact hW.2 x₀ ⟨hx₀_feas, mem_of_mem_nhds hN⟩ fun i ↦ (hemp'.false i).elim
  obtain ⟨δ, hδ, hW_ball⟩ :=
    isLocallyWeaklyEfficient_iff_exists_closedBall_pos.mp hloc
  let V : Set E := ineqFeasibleSet g ∩ Metric.closedBall x₀ δ
  have hV_closed : IsClosed V :=
    (isClosed_ineqFeasibleSet fun r ↦ (hg r).locallyLipschitz.continuous).inter
      Metric.isClosed_closedBall
  have hV_comp : IsCompact V :=
    (ProperSpace.isCompact_closedBall x₀ δ).of_isClosed_subset hV_closed Set.inter_subset_right
  have hV_conv : Convex ℝ V :=
    (convex_ineqFeasibleSet hg).inter (convex_closedBall x₀ δ)
  have hx₀_V : x₀ ∈ V := ⟨hx₀_feas, Metric.mem_closedBall_self hδ.le⟩
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (ε k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hε_lim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hsqrt_lim.eventually (gt_mem_nhds (half_pos hδ)))
  let ψ : ℕ → ℕ := fun k ↦ k + N₀
  have hψ_mono : StrictMono ψ := strictMono_id.add_const N₀
  let m : ℝ := (Fintype.card ι : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_pos : 0 < m := by positivity
  refine ⟨fun _ ↦ x₀, fun _ ↦ hx₀_feas, tendsto_const_nhds, ψ, hψ_mono, fun k ↦ ?_⟩
  let epsK : ℝ := ε (ψ k)
  have heps_pos : 0 < epsK := hε_pos (ψ k)
  have hsqrt_lt : Real.sqrt epsK < δ / 2 := hN₀ (ψ k) (Nat.le_add_left N₀ k)
  let ρ : ℝ := epsK / m
  have hρ_pos : 0 < ρ := div_pos heps_pos hm_pos
  have hx₀_epsEff : IsEpsEfficient V f (fun _ ↦ ρ * 1) x₀ := by
    refine ⟨hx₀_V, ?_⟩
    rintro ⟨z, hzV, hle, -⟩
    rw [isWeaklyEfficient_iff] at hW_ball
    exact hW_ball.2 z hzV fun i ↦ by linarith [hle i]
  obtain ⟨yHat, hyHatV, hdist, -, hW_pert⟩ :=
    vector_ekeland_of_isCompact_continuousOn hV_comp
      (fun i ↦ (hf i).continuous.continuousOn) (fun _ ↦ zero_lt_one) hρ_pos hx₀_epsEff
  have hyHat_feas : yHat ∈ ineqFeasibleSet g := hyHatV.1
  have hsqrt_ρ : Real.sqrt ρ ≤ Real.sqrt epsK :=
    Real.sqrt_le_sqrt (div_le_self heps_pos.le hm_ge1)
  have hyHat_openBall : yHat ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [hdist, hsqrt_ρ, hsqrt_lt]
  have hdist_le : ‖x₀ - yHat‖ ≤ Real.sqrt epsK := by
    rw [norm_sub_rev]; exact hdist.trans hsqrt_ρ
  let φᵢ : ι → E → ℝ := fun i z ↦ (f z i - f yHat i) + Real.sqrt ρ * ‖z - yHat‖
  let Φ : E → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φᵢ i z)
  have hΦ_yHat : Φ yHat = 0 := by simp [Φ, φᵢ]
  have hmin_V : IsMinOn Φ V yHat := by
    intro z hzV
    rw [hΦ_yHat]
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    rw [isWeaklyEfficient_iff] at hW_pert
    refine hW_pert.2 z hzV fun i ↦ ?_
    have hi : φᵢ i z < 0 :=
      (Finset.le_sup' (fun j ↦ φᵢ j z) (Finset.mem_univ i)).trans_lt hlt
    dsimp only [φᵢ] at hi
    simp only [sub_self, norm_zero, mul_zero]
    linarith
  have hsub_lip :
      ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ f z i - f yHat i) yHat := by
    intro i
    obtain ⟨Ki, Ui, hUi, hlipi⟩ := hf i yHat
    refine ⟨(Ki : ℝ), Ki.coe_nonneg, Ui, hUi, fun y hy z hz ↦ ?_⟩
    have hdiff : (f y i - f yHat i) - (f z i - f yHat i) = f y i - f z i := by ring
    rw [hdiff]
    have h1 := hlipi hy hz
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact h1
  have hpen_lip : VariationalAnalysis.IsLocallyLipschitzWithAt (Real.sqrt ρ)
      (fun z ↦ Real.sqrt ρ * ‖z - yHat‖) yHat :=
    ⟨Real.sqrt_nonneg ρ, Set.univ, univ_mem, fun y _ z _ ↦ by
      calc |Real.sqrt ρ * ‖y - yHat‖ - Real.sqrt ρ * ‖z - yHat‖|
          = Real.sqrt ρ * |‖y - yHat‖ - ‖z - yHat‖| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ρ)]
        _ ≤ Real.sqrt ρ * ‖(y - yHat) - (z - yHat)‖ :=
            mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg ρ)
        _ = Real.sqrt ρ * ‖y - z‖ := by rw [sub_sub_sub_cancel_right]⟩
  have hφ_lip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (φᵢ i) yHat := fun i ↦
    (hsub_lip i).add hpen_lip.isLocallyLipschitzAt
  have hfermat :=
    VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
      hV_conv hyHatV (isLocallyLipschitzAt_finset_sup' Finset.univ_nonempty hφ_lip)
      hmin_V.isLocalMinOn
  obtain ⟨gTot, hgTot, η, hη_V, hgTot_add⟩ := hfermat
  obtain ⟨lamTil, gφ, hlamTil_nn, hlamTil_sum, -, hgφ_mem, hgTot_eq⟩ :=
    exists_convex_weights_clarkeGradSubdiff_finset_sup' Finset.univ_nonempty hφ_lip hgTot
  have hex_up : ∀ i : ι, ∃ (ui pi : E),
      ui ∈ VariationalAnalysis.clarkeGradSubdiff (fun z ↦ f z i) yHat ∧
      ‖pi‖ ≤ Real.sqrt ρ ∧
      gφ i = ui + pi := by
    intro i
    have hsplit := VariationalAnalysis.clarkeGradSubdiff_add_subset
      (hsub_lip i) hpen_lip.isLocallyLipschitzAt (hgφ_mem i)
    obtain ⟨ui, hui, pi, hpi, hsum_eq⟩ := hsplit
    have hui_f : ui ∈ VariationalAnalysis.clarkeGradSubdiff (fun z ↦ f z i) yHat := by
      have hsub_eq : (fun z ↦ f z i - f yHat i) = (fun z ↦ f z i) + (fun _ ↦ -f yHat i) := by
        ext z; dsimp only [Pi.add_apply]; ring
      rw [hsub_eq, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
        (g := 0) (by simpa using hasStrictFDerivAt_const (-f yHat i) yHat)] at hui
      simp only [Set.add_singleton, add_zero] at hui
      rcases hui with ⟨w, hw, rfl⟩
      exact hw
    exact ⟨ui, pi, hui_f, hpen_lip.norm_le_of_mem_clarkeGradSubdiff hpi, hsum_eq.symm⟩
  choose u p hu_mem hp_norm hgφ_eq using hex_up
  let gPen : E := ∑ i, lamTil i • p i
  have hgTot_split : gTot = (∑ i, lamTil i • u i) + gPen := by
    rw [hgTot_eq]
    simp_rw [hgφ_eq, smul_add]
    rw [Finset.sum_add_distrib]
  rw [hgTot_split] at hgTot_add
  have hgPen_norm : ‖gPen‖ ≤ Real.sqrt ρ := by
    calc ‖∑ i, lamTil i • p i‖
        ≤ ∑ i, ‖lamTil i • p i‖ := norm_sum_le _ _
      _ = ∑ i, lamTil i * ‖p i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlamTil_nn i)]
      _ ≤ ∑ i, lamTil i * Real.sqrt ρ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp_norm i) (hlamTil_nn i)
      _ = Real.sqrt ρ := by rw [← Finset.sum_mul, hlamTil_sum, one_mul]
  have hN_ball : VariationalAnalysis.convexNormalCone (Metric.closedBall x₀ δ) yHat = {0} := by
    ext w
    rw [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun h ↦ by subst h; simp [hyHatV.2]⟩
    have hr_pos : 0 < δ - dist yHat x₀ := sub_pos.mpr (Metric.mem_ball.mp hyHat_openBall)
    by_cases hw0 : w = 0
    · exact hw0
    · exfalso
      have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let t : ℝ := (δ - dist yHat x₀) / (2 * ‖w‖)
      have ht_pos : 0 < t := div_pos hr_pos (by positivity)
      have hz_mem : yHat + t • w ∈ Metric.closedBall x₀ δ := by
        rw [Metric.mem_closedBall]
        calc dist (yHat + t • w) x₀
            ≤ dist (yHat + t • w) yHat + dist yHat x₀ := dist_triangle _ _ _
          _ = t * ‖w‖ + dist yHat x₀ := by
              rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          _ = (δ - dist yHat x₀) / 2 + dist yHat x₀ := by
              dsimp only [t]; field_simp [hwnorm.ne']
          _ ≤ δ := by linarith
      have h1 := hw (yHat + t • w) hz_mem
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have hpos_prod : 0 < t * ‖w‖ ^ 2 := by positivity
      linarith
  have hN_inter : VariationalAnalysis.convexNormalCone V yHat =
      VariationalAnalysis.convexNormalCone (ineqFeasibleSet g) yHat +
        VariationalAnalysis.convexNormalCone (Metric.closedBall x₀ δ) yHat :=
    convexNormalCone_inter_eq_add (convex_ineqFeasibleSet hg) (convex_closedBall x₀ δ) hyHatV
      (by
        rw [hN_ball]; ext z
        simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff, neg_eq_zero]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; simp [hyHatV.1]⟩)
  have hη_feas : η ∈ VariationalAnalysis.convexNormalCone (ineqFeasibleSet g) yHat := by
    rw [hN_inter, hN_ball] at hη_V
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hη_V
    have hw2_eq := Set.mem_singleton_iff.mp hw₂
    subst hw2_eq
    simpa using hw₁
  obtain ⟨muTil, v, hmuTil_nn, hv_mem, rfl, hslack_til⟩ :=
    (mem_convexNormalCone_ineqFeasibleSet_iff_of_slater hg hslater hyHat_feas η).mp hη_feas
  let lamNorm : ℝ := ‖WithLp.toLp 2 lamTil‖
  have hlamNorm_ge : 1 / Real.sqrt m ≤ lamNorm := by
    have hcs : ∑ i : ι, lamTil i ≤
        ‖WithLp.toLp 2 lamTil‖ * ‖WithLp.toLp 2 (constVec ι 1)‖ := by
      have h1 := real_inner_le_norm (WithLp.toLp 2 lamTil) (WithLp.toLp 2 (constVec ι 1))
      rw [EuclideanSpace.inner_eq_star_dotProduct, constVec_def] at h1
      rw [constVec_def]
      simpa only [dotProduct, one_mul, star_trivial] using h1
    have heNorm : ‖WithLp.toLp 2 (constVec ι 1)‖ = Real.sqrt m := by
      rw [EuclideanSpace.norm_eq, constVec_def]
      simp [m]
    rw [hlamTil_sum, heNorm] at hcs
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
    linarith [mul_comm (Real.sqrt m) lamNorm]
  have hlamNorm_pos : 0 < lamNorm := lt_of_lt_of_le (by positivity) hlamNorm_ge
  let lam : ι → ℝ := fun i ↦ lamTil i / lamNorm
  let mu : κ → ℝ := fun r ↦ muTil r / lamNorm
  have hlam_norm : ‖WithLp.toLp 2 lam‖ = 1 := by
    have heq : WithLp.toLp 2 lam = lamNorm⁻¹ • WithLp.toLp 2 lamTil := by
      ext i; simp [lam, div_eq_inv_mul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlamNorm_pos]
    exact inv_mul_cancel₀ hlamNorm_pos.ne'
  have hstat_norm : ‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ Real.sqrt epsK := by
    have heq : ∑ i, lam i • u i + ∑ r, mu r • v r =
        lamNorm⁻¹ • (∑ i, lamTil i • u i + ∑ r, muTil r • v r) := by
      rw [smul_add, Finset.smul_sum, Finset.smul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (Finset.sum_congr rfl fun r _ ↦ ?_)
      · simp [lam, div_eq_inv_mul, mul_smul]
      · simp [mu, div_eq_inv_mul, mul_smul]
    have hsum_norm : ‖∑ i, lamTil i • u i + ∑ r, muTil r • v r‖ ≤ Real.sqrt ρ := by
      dsimp only at hgTot_add
      rw [add_right_comm] at hgTot_add
      have h0 : ∑ i, lamTil i • u i + ∑ r, muTil r • v r = -gPen :=
        eq_neg_of_add_eq_zero_left hgTot_add
      rw [h0, norm_neg]
      exact hgPen_norm
    rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlamNorm_pos]
    have hsqrt_rel : Real.sqrt ρ = Real.sqrt epsK / Real.sqrt m := by
      dsimp only [ρ]
      exact Real.sqrt_div heps_pos.le m
    calc lamNorm⁻¹ * ‖∑ i, lamTil i • u i + ∑ r, muTil r • v r‖
        ≤ (1 / Real.sqrt m)⁻¹ * Real.sqrt ρ :=
          mul_le_mul (inv_anti₀ (by positivity) hlamNorm_ge) hsum_norm
            (norm_nonneg _) (by positivity)
      _ = Real.sqrt m * (Real.sqrt epsK / Real.sqrt m) := by rw [one_div, inv_inv, hsqrt_rel]
      _ = Real.sqrt epsK := mul_div_cancel₀ _ (Real.sqrt_pos.mpr hm_pos).ne'
  have hslack_scaled : ∑ r, mu r * g r yHat = 0 := by
    have heq : ∑ r, mu r * g r yHat = (∑ r, muTil r * g r yHat) / lamNorm := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [mu]; ring
    rw [heq, hslack_til, zero_div]
  have hsqrt_epsK_le : Real.sqrt epsK ≤ Real.sqrt (ε k) :=
    Real.sqrt_le_sqrt (hε_anti.antitone (Nat.le_add_right k N₀))
  refine ⟨yHat, u, v, lam, mu, hyHat_feas, hdist_le.trans hsqrt_epsK_le, hu_mem, hv_mem,
    fun i ↦ div_nonneg (hlamTil_nn i) hlamNorm_pos.le, hlam_norm,
    fun r ↦ div_nonneg (hmuTil_nn r) hlamNorm_pos.le,
    hstat_norm.trans hsqrt_epsK_le, hslack_scaled⟩

/-- **Sequential approximate KKT necessity for local Pareto minimizers under Slater CQ**:
corollary of `exists_subseq_approxKKT_of_isLocallyWeaklyEfficient` for `IsLocallyEfficient`
(with nonempty objective index type `[Nonempty ι]`). -/
theorem exists_subseq_approxKKT_of_isLocallyEfficient
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nonempty ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E} {ε : ℕ → ℝ}
    (hf : ∀ i, LocallyLipschitz (fun y ↦ f y i)) (hg : ∀ r, ConvexOn ℝ Set.univ (g r))
    (hslater : SatisfiesSlaterCQ g)
    (hloc : IsLocallyEfficient (ineqFeasibleSet g) f x₀)
    (hε_pos : ∀ k, 0 < ε k) (hε_anti : StrictAnti ε) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ x : ℕ → E, (∀ k, x k ∈ ineqFeasibleSet g) ∧ Tendsto x atTop (𝓝 x₀) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ (yHat : E) (u : ι → E) (v : κ → E)
        (lam : ι → ℝ) (mu : κ → ℝ),
        yHat ∈ ineqFeasibleSet g ∧
        ‖x (φ k) - yHat‖ ≤ Real.sqrt (ε k) ∧
        (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (fun z ↦ f z i) yHat) ∧
        (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) yHat) ∧
        (∀ i, 0 ≤ lam i) ∧ ‖WithLp.toLp 2 lam‖ = 1 ∧
        (∀ r, 0 ≤ mu r) ∧
        ‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ Real.sqrt (ε k) ∧
        ∑ r, mu r * g r yHat = 0 :=
  exists_subseq_approxKKT_of_isLocallyWeaklyEfficient hf hg hslater
    hloc.isLocallyWeaklyEfficient hε_pos hε_anti hε_lim

end LocallyLipschitzSequential

/-! ### Convex local-to-global efficiency and sequential modified $\varepsilon$-KKT -/

section ConvexSequential

/-- **Local-to-global Pareto efficiency under convexity**: if every objective `f · i` and every
constraint `g r` is convex on `Set.univ`, then every local Pareto minimizer on
`ineqFeasibleSet g` is a global Pareto minimizer on `ineqFeasibleSet g`. -/
theorem isEfficient_of_isLocallyEfficient_convex {E ι κ : Type*} [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i))
    (hg : ∀ r, ConvexOn ℝ Set.univ (g r))
    (hloc : IsLocallyEfficient (ineqFeasibleSet g) f x₀) :
    IsEfficient (ineqFeasibleSet g) f x₀ :=
  hloc.isEfficient_of_convex (convex_ineqFeasibleSet hg) fun i ↦
    (hf i).subset (subset_univ _) (convex_ineqFeasibleSet hg)

/-- **Local-to-global weak Pareto efficiency under convexity**: if every objective `f · i` and
every constraint `g r` is convex on `Set.univ`, then every local weak Pareto minimizer on
`ineqFeasibleSet g` is a global weak Pareto minimizer on `ineqFeasibleSet g`. -/
theorem isWeaklyEfficient_of_isLocallyWeaklyEfficient_convex {E ι κ : Type*} [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i))
    (hg : ∀ r, ConvexOn ℝ Set.univ (g r))
    (hloc : IsLocallyWeaklyEfficient (ineqFeasibleSet g) f x₀) :
    IsWeaklyEfficient (ineqFeasibleSet g) f x₀ :=
  hloc.isWeaklyEfficient_of_convex (convex_ineqFeasibleSet hg) fun i ↦
    (hf i).subset (subset_univ _) (convex_ineqFeasibleSet hg)

private lemma exists_convexGradSubdiff_finset_sum {E ι' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset ι') {c : ι' → ℝ} {h : ι' → E → ℝ} {xHat z : E}
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hz : z ∈ convexGradSubdiff (∑ i ∈ s, (fun x ↦ c i * h i x)) xHat) :
    ∃ u : ι' → E, (∀ i, u i ∈ convexGradSubdiff (h i) xHat) ∧ z = ∑ i ∈ s, c i • u i := by
  classical
  revert z
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    simp only [Finset.sum_empty] at hz
    have hz0 : z = 0 := by
      have h1 := hz (xHat + z); have h2 := hz (xHat - z)
      simp only [Pi.zero_apply, add_sub_cancel_left, sub_sub_cancel_left, inner_neg_right] at h1 h2
      have h0 : ⟪z, z⟫_ℝ = 0 := by linarith
      exact inner_self_eq_zero.mp h0
    exact ⟨fun i ↦ (nonempty_convexGradSubdiff (hh i) xHat).some,
      fun i ↦ (nonempty_convexGradSubdiff (hh i) xHat).some_mem, by simp [hz0]⟩
  | @insert a s' ha ih =>
    intro z hz
    rw [Finset.sum_insert ha] at hz
    have ha_conv : ConvexOn ℝ Set.univ (fun x ↦ c a * h a x) := by
      simpa [Pi.smul_apply, smul_eq_mul] using (hh a).smul (hc a)
    have hs'_conv : ConvexOn ℝ Set.univ (∑ i ∈ s', (fun x ↦ c i * h i x)) :=
      Finset.sum_induction (fun i ↦ fun x ↦ c i * h i x)
        (fun φ' ↦ ConvexOn ℝ Set.univ φ') (fun f₁ f₂ hf₁ hf₂ ↦ hf₁.add hf₂)
        (convexOn_const 0 convex_univ) fun i _ ↦ by
          simpa [Pi.smul_apply, smul_eq_mul] using (hh i).smul (hc i)
    rw [convexGradSubdiff_add ha_conv hs'_conv xHat] at hz
    obtain ⟨za, hza, zs', hzs', rfl⟩ := hz
    obtain ⟨u', hu'_mem, rfl⟩ := ih hzs'
    have hex_ua : ∃ ua ∈ convexGradSubdiff (h a) xHat, za = c a • ua := by
      by_cases hc0 : c a = 0
      · have hza0 : za = 0 := by
          have h1 := hza (xHat + za); have h2 := hza (xHat - za)
          simp only [hc0, zero_mul, add_sub_cancel_left, sub_sub_cancel_left,
            inner_neg_right] at h1 h2
          have h0 : ⟪za, za⟫_ℝ = 0 := by linarith
          exact inner_self_eq_zero.mp h0
        exact ⟨(nonempty_convexGradSubdiff (hh a) xHat).some,
          (nonempty_convexGradSubdiff (hh a) xHat).some_mem, by simp [hc0, hza0]⟩
      · have hpos : 0 < c a := lt_of_le_of_ne (hc a) (Ne.symm hc0)
        refine ⟨(c a)⁻¹ • za, fun y ↦ ?_, (smul_inv_smul₀ hc0 za).symm⟩
        have h1 := hza y
        dsimp only at h1
        rw [real_inner_smul_left]
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
        rw [mul_add, inv_mul_cancel_left₀ hc0, inv_mul_cancel_left₀ hc0] at h2
        exact h2
    obtain ⟨ua, hua_mem, rfl⟩ := hex_ua
    refine ⟨fun i ↦ if i = a then ua else u' i, fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · subst hi; exact hua_mem
      · exact hu'_mem i
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne_ia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_ia]

/-- **Approximate KKT necessity for convex $\varepsilon e$-weak Pareto minimizers under Slater CQ**:
if `x₀` is a `(constVec ι ε)`-weak Pareto minimizer of a convex multiobjective problem
(`0 < ε`) satisfying Slater CQ on a finite-dimensional real inner product space `E`, then `x₀` is a
modified `σ`-KKT point for some `σ ∈ (0, ‖e‖ * ε]`. -/
theorem exists_isModifiedEpsKKT_of_isWeakEpsEfficient_convex
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {ε : ℝ} {x₀ : E}
    (hε : 0 < ε) (hf : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i))
    (hg : ∀ r, ConvexOn ℝ Set.univ (g r)) (hslater : SatisfiesSlaterCQ g)
    (hweff : IsWeakEpsEfficient (ineqFeasibleSet g) f (constVec ι ε) x₀) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ ‖WithLp.toLp 2 (constVec ι 1)‖ * ε ∧
      IsModifiedEpsKKT f g σ x₀ := by
  classical
  have hx₀_feas : x₀ ∈ ineqFeasibleSet g := hweff.mem
  have hne_ι : Nonempty ι := by
    by_contra hemp
    have hemp' : IsEmpty ι := not_nonempty_iff.mp hemp
    obtain ⟨i, -⟩ := (isWeakEpsEfficient_iff_forall_exists_le.mp hweff).2 x₀ hx₀_feas
    exact isEmptyElim i
  let φ : ι ⊕ κ → E → ℝ := fun j x ↦ match j with
    | Sum.inl i => f x i - f x₀ i + ε
    | Sum.inr r => g r x
  have hφ_conv : ∀ j, ConvexOn ℝ Set.univ (φ j) := by
    intro j
    cases j with
    | inl i =>
      have heq : (fun x ↦ f x i - f x₀ i + ε) = (fun x ↦ f x i) + (fun _ ↦ -f x₀ i + ε) := by
        ext x; dsimp only [Pi.add_apply]; ring
      dsimp only [φ]
      rw [heq]
      exact (hf i).add (convexOn_const (-f x₀ i + ε) convex_univ)
    | inr r => exact hg r
  have hnot_lt : ¬ ∃ x ∈ (Set.univ : Set E), ∀ j : ι ⊕ κ, φ j x < 0 := by
    rintro ⟨x, -, hlt⟩
    have hx_feas : x ∈ ineqFeasibleSet g := fun r ↦ (hlt (Sum.inr r)).le
    refine hweff.2 ⟨x, hx_feas, fun i ↦ ?_⟩
    have hi : f x i - f x₀ i + ε < 0 := hlt (Sum.inl i)
    rw [constVec_apply]
    linarith
  obtain ⟨w, hw_nn, hw_sum, hw_ge⟩ :=
    exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt convex_univ hφ_conv hnot_lt
  rw [Fintype.sum_sum_type] at hw_sum
  obtain ⟨xHat, -, hslater_xHat⟩ := hslater
  let Sα : ℝ := ∑ i : ι, w (Sum.inl i)
  have hSα_pos : 0 < Sα := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hw_nn (Sum.inl i)) fun h0 ↦ ?_
    have h0' : Sα = 0 := h0.symm
    have hwinl_zero : ∀ i : ι, w (Sum.inl i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw_nn (Sum.inl j)).mp h0' i
        (Finset.mem_univ i)
    rw [show (∑ i : ι, w (Sum.inl i)) = Sα from rfl, h0', zero_add] at hw_sum
    have hex_r : ∃ r₀ : κ, 0 < w (Sum.inr r₀) := by
      by_contra hall; push Not at hall
      have hle0 : ∑ r : κ, w (Sum.inr r) ≤ 0 := Finset.sum_nonpos fun r _ ↦ hall r
      linarith
    obtain ⟨r₀, hr₀⟩ := hex_r
    have h1 := hw_ge xHat (mem_univ xHat)
    rw [Fintype.sum_sum_type] at h1
    simp only [φ, hwinl_zero, zero_mul, Finset.sum_const_zero, zero_add] at h1
    have hsum_neg : ∑ r : κ, w (Sum.inr r) * g r xHat < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      have hrest : ∑ r ∈ Finset.univ.erase r₀, w (Sum.inr r) * g r xHat ≤ 0 :=
        Finset.sum_nonpos fun r _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hw_nn (Sum.inr r)) (hslater_xHat r).le
      have hhead : w (Sum.inr r₀) * g r₀ xHat < 0 :=
        mul_neg_of_pos_of_neg hr₀ (hslater_xHat r₀)
      linarith
    linarith
  let α : ι → ℝ := fun i ↦ w (Sum.inl i) / Sα
  let muTil : κ → ℝ := fun r ↦ w (Sum.inr r) / Sα
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ div_nonneg (hw_nn (Sum.inl i)) hSα_pos.le
  have hmuTil_nn : ∀ r, 0 ≤ muTil r := fun r ↦ div_nonneg (hw_nn (Sum.inr r)) hSα_pos.le
  have hα_sum : ∑ i, α i = 1 := by
    simp only [α, ← Finset.sum_div]
    exact div_self hSα_pos.ne'
  have hlag_ge : ∀ x : E, 0 ≤ ∑ i, α i * (f x i - f x₀ i + ε) + ∑ r, muTil r * g r x := by
    intro x
    have h1 := hw_ge x (mem_univ x)
    rw [Fintype.sum_sum_type] at h1
    have h2 := div_nonneg h1 hSα_pos.le
    rw [add_div, Finset.sum_div, Finset.sum_div] at h2
    refine h2.trans_eq ?_
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun r _ ↦ ?_)
    · dsimp only [α, φ]; ring
    · dsimp only [muTil, φ]; ring
  have hslack_til : -ε ≤ ∑ r, muTil r * g r x₀ := by
    have h1 := hlag_ge x₀
    simp only [sub_self, zero_add, ← Finset.sum_mul, hα_sum, one_mul] at h1
    linarith
  let m : ℝ := (Fintype.card ι : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_pos : 0 < m := by positivity
  let eNorm : ℝ := ‖WithLp.toLp 2 (constVec ι 1)‖
  have heNorm_eq : eNorm = Real.sqrt m := by
    dsimp only [eNorm, m]
    rw [EuclideanSpace.norm_eq]
    simp [constVec_apply]
  have heNorm_ge1 : 1 ≤ eNorm := by
    rw [heNorm_eq, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hm_ge1
  have heNorm_pos : 0 < eNorm := by positivity
  let αNorm : ℝ := ‖WithLp.toLp 2 α‖
  have hαNorm_ge : 1 / eNorm ≤ αNorm := by
    have hcs : ∑ i : ι, α i ≤
        ‖WithLp.toLp 2 α‖ * ‖WithLp.toLp 2 (constVec ι 1)‖ := by
      have h1 := real_inner_le_norm (WithLp.toLp 2 α) (WithLp.toLp 2 (constVec ι 1))
      rw [EuclideanSpace.inner_eq_star_dotProduct, constVec_def] at h1
      rw [constVec_def]
      simpa only [dotProduct, one_mul, star_trivial] using h1
    rw [hα_sum] at hcs
    rw [div_le_iff₀ heNorm_pos]
    linarith [mul_comm eNorm αNorm]
  have hαNorm_pos : 0 < αNorm := lt_of_lt_of_le (by positivity) hαNorm_ge
  let lam : ι → ℝ := fun i ↦ α i / αNorm
  let mu : κ → ℝ := fun r ↦ muTil r / αNorm
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ div_nonneg (hα_nn i) hαNorm_pos.le
  have hmu_nn : ∀ r, 0 ≤ mu r := fun r ↦ div_nonneg (hmuTil_nn r) hαNorm_pos.le
  have hlam_norm : ‖WithLp.toLp 2 lam‖ = 1 := by
    have heq : WithLp.toLp 2 lam = αNorm⁻¹ • WithLp.toLp 2 α := by
      ext i; simp [lam, div_eq_inv_mul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hαNorm_pos]
    exact inv_mul_cancel₀ hαNorm_pos.ne'
  have hlam_sum_le : ∑ i, lam i ≤ eNorm := by
    have heq : ∑ i, lam i = (∑ i, α i) / αNorm := by
      simp only [lam, ← Finset.sum_div]
    rw [heq, hα_sum]
    calc 1 / αNorm ≤ 1 / (1 / eNorm) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hαNorm_ge
      _ = eNorm := one_div_one_div eNorm
  have hslack_ge : -(eNorm * ε) ≤ ∑ r, mu r * g r x₀ := by
    have heq : ∑ r, mu r * g r x₀ = (∑ r, muTil r * g r x₀) / αNorm := by
      simp only [mu, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [heq]
    calc -(eNorm * ε) = -ε / (1 / eNorm) := by
          rw [one_div, div_inv_eq_mul, neg_mul, mul_comm]
      _ ≤ -ε / αNorm := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hε.le (by positivity) hαNorm_ge
      _ ≤ (∑ r, muTil r * g r x₀) / αNorm :=
          div_le_div_of_nonneg_right hslack_til hαNorm_pos.le
  let L : E → ℝ := fun x ↦ ∑ i, lam i * f x i + ∑ r, mu r * g r x
  have hL_f_conv : ConvexOn ℝ Set.univ (∑ i : ι, (fun x ↦ lam i * f x i)) :=
    Finset.sum_induction (fun i ↦ fun x ↦ lam i * f x i)
      (fun h ↦ ConvexOn ℝ Set.univ h) (fun f₁ f₂ hf₁ hf₂ ↦ hf₁.add hf₂)
      (convexOn_const 0 convex_univ) fun i _ ↦ by
        simpa [Pi.smul_apply, smul_eq_mul] using (hf i).smul (hlam_nn i)
  have hL_g_conv : ConvexOn ℝ Set.univ (∑ r : κ, (fun x ↦ mu r * g r x)) :=
    Finset.sum_induction (fun r ↦ fun x ↦ mu r * g r x)
      (fun h ↦ ConvexOn ℝ Set.univ h) (fun f₁ f₂ hf₁ hf₂ ↦ hf₁.add hf₂)
      (convexOn_const 0 convex_univ) fun r _ ↦ by
        simpa [Pi.smul_apply, smul_eq_mul] using (hg r).smul (hmu_nn r)
  have hL_eq : L = (∑ i : ι, (fun x ↦ lam i * f x i)) + (∑ r : κ, (fun x ↦ mu r * g r x)) := by
    ext x; simp [L]
  have hL_conv : ConvexOn ℝ Set.univ L := by
    rw [hL_eq]; exact hL_f_conv.add hL_g_conv
  have hL_cont : Continuous L := hL_conv.locallyLipschitz.continuous
  have hL_ge : ∀ x : E, L x₀ - eNorm * ε ≤ L x := by
    intro x
    have h1 := div_nonneg (hlag_ge x) hαNorm_pos.le
    rw [add_div, Finset.sum_div, Finset.sum_div] at h1
    have hsplit : ∑ i, (α i * (f x i - f x₀ i + ε)) / αNorm =
        ∑ i, (lam i * f x i - lam i * f x₀ i + lam i * ε) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [lam]; ring
    have hgsplit : ∑ r, (muTil r * g r x) / αNorm = ∑ r, mu r * g r x :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [mu]; ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hgsplit] at h1
    have hg0_le : ∑ r, mu r * g r x₀ ≤ 0 :=
      Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmu_nn r) (hx₀_feas r)
    have hlam_eps : (∑ i, lam i) * ε ≤ eNorm * ε :=
      mul_le_mul_of_nonneg_right hlam_sum_le hε.le
    dsimp only [L]
    linarith
  let σ : ℝ := eNorm * ε
  have hσ_pos : 0 < σ := mul_pos heNorm_pos hε
  let δ : ℝ := Real.sqrt σ
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hσ_pos
  have hδ_eq : δ = σ / δ := by
    dsimp only [δ]
    exact Real.div_sqrt.symm
  have hL_bdd : BddBelow (L '' Set.univ) :=
    ⟨L x₀ - σ, by rintro _ ⟨x, -, rfl⟩; exact hL_ge x⟩
  have hL_min : L x₀ ≤ sInf (L '' Set.univ) + σ := by
    have hle : L x₀ - σ ≤ sInf (L '' Set.univ) :=
      le_csInf ⟨L x₀, mem_image_of_mem L (mem_univ x₀)⟩ (by rintro _ ⟨x, -, rfl⟩; exact hL_ge x)
    linarith
  obtain ⟨xHat, -, _, hdist_ek, hstrict_ek⟩ :=
    TauCeti.ekeland_on_isComplete isClosed_univ.isComplete
      hL_cont.continuousOn.lowerSemicontinuousOn hL_bdd hσ_pos hδ_pos (mem_univ x₀) hL_min
  have hdist_sq : ‖x₀ - xHat‖ ≤ Real.sqrt σ := by
    rw [dist_eq_norm, norm_sub_rev] at hdist_ek
    exact hdist_ek
  have hmin_pen : IsMinOn (fun x ↦ L x + δ * ‖x - xHat‖) Set.univ xHat := by
    intro x _
    by_cases hxe : x = xHat
    · subst hxe; simp
    · have h1 := hstrict_ek x (mem_univ x) hxe
      rw [dist_eq_norm, ← hδ_eq] at h1
      simp only [sub_self, norm_zero, mul_zero, add_zero]
      exact h1.le
  have hpen_conv : ConvexOn ℝ Set.univ (fun x ↦ δ * ‖x - xHat‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hlin : (a • x + b • y) - xHat = a • (x - xHat) + b • (y - xHat) := by
      calc (a • x + b • y) - xHat = (a • x + b • y) - (a + b) • xHat := by rw [hab, one_smul]
        _ = a • (x - xHat) + b • (y - xHat) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hlin]
    have htri : ‖a • (x - xHat) + b • (y - xHat)‖ ≤ a * ‖x - xHat‖ + b * ‖y - xHat‖ := by
      calc ‖a • (x - xHat) + b • (y - xHat)‖
          ≤ ‖a • (x - xHat)‖ + ‖b • (y - xHat)‖ := norm_add_le _ _
        _ = a * ‖x - xHat‖ + b * ‖y - xHat‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
    simp only [smul_eq_mul]
    nlinarith
  have h0_sub : (0 : E) ∈ convexGradSubdiff (L + fun x ↦ δ * ‖x - xHat‖) xHat :=
    zero_mem_convexGradSubdiff_iff_isMinOn_univ.mpr hmin_pen
  rw [convexGradSubdiff_add hL_conv hpen_conv xHat] at h0_sub
  obtain ⟨wL, hwL, wPen, hwPen, hw0_add⟩ := h0_sub
  rw [hL_eq, convexGradSubdiff_add hL_f_conv hL_g_conv xHat] at hwL
  obtain ⟨wf, hwf, wg, hwg, rfl⟩ := hwL
  obtain ⟨u, hu_mem, rfl⟩ :=
    exists_convexGradSubdiff_finset_sum Finset.univ hlam_nn hf hwf
  obtain ⟨v, hv_mem, rfl⟩ :=
    exists_convexGradSubdiff_finset_sum Finset.univ hmu_nn hg hwg
  have hwPen_norm : ‖wPen‖ ≤ δ := by
    have h1 := hwPen (xHat + wPen)
    dsimp only at h1
    simp only [sub_self, norm_zero, mul_zero, add_sub_cancel_left, real_inner_self_eq_norm_sq,
      zero_add] at h1
    by_cases hw0 : wPen = 0
    · simp [hw0, hδ_pos.le]
    · have hpos : 0 < ‖wPen‖ := norm_pos_iff.mpr hw0
      nlinarith [sq_nonneg (‖wPen‖ - δ)]
  have hstat_norm : ‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ Real.sqrt σ := by
    have heq : ∑ i, lam i • u i + ∑ r, mu r • v r = -wPen :=
      eq_neg_of_add_eq_zero_left hw0_add
    rw [heq, norm_neg]
    exact hwPen_norm
  refine ⟨σ, hσ_pos, le_rfl, hx₀_feas, xHat, u, v, lam, mu, hdist_sq,
    fun i ↦ (clarkeGradSubdiff_eq_convexGradSubdiff (hf i) xHat).symm ▸ hu_mem i,
    fun r ↦ (clarkeGradSubdiff_eq_convexGradSubdiff (hg r) xHat).symm ▸ hv_mem r,
    hlam_nn, hlam_norm, hmu_nn, hstat_norm, hslack_ge⟩

/-- **Sequential modified $\sigma_k$-KKT necessity for convex weak Pareto minimizers under
Slater CQ**: if `x₀` is a weak Pareto minimizer of a convex multiobjective problem satisfying
Slater CQ and `ε k > 0` is a decreasing sequence converging to `0`, then there exist a feasible
sequence `x k → x₀` and a subsequence `x (φ k)` such that each `x (φ k)` is a modified `σ k`-KKT
point with `0 < σ k ≤ ‖e‖ * ε k`. -/
theorem exists_subseq_isModifiedEpsKKT_of_isWeaklyEfficient_convex
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E} {ε : ℕ → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i))
    (hg : ∀ r, ConvexOn ℝ Set.univ (g r)) (hslater : SatisfiesSlaterCQ g)
    (hweff : IsWeaklyEfficient (ineqFeasibleSet g) f x₀)
    (hε_pos : ∀ k, 0 < ε k) (_hε_anti : StrictAnti ε) (_hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ x : ℕ → E, (∀ k, x k ∈ ineqFeasibleSet g) ∧ Tendsto x atTop (𝓝 x₀) ∧
      ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ), StrictMono φ ∧
        ∀ k, 0 < σ k ∧ σ k ≤ ‖WithLp.toLp 2 (constVec ι 1)‖ * ε k ∧
          IsModifiedEpsKKT f g (σ k) (x (φ k)) := by
  have hx₀_feas : x₀ ∈ ineqFeasibleSet g := hweff.mem
  have hstep : ∀ k : ℕ, ∃ σk : ℝ, 0 < σk ∧
      σk ≤ ‖WithLp.toLp 2 (constVec ι 1)‖ * ε k ∧ IsModifiedEpsKKT f g σk x₀ := by
    intro k
    have hweps : IsWeakEpsEfficient (ineqFeasibleSet g) f (constVec ι (ε k)) x₀ := by
      rw [isWeaklyEfficient_iff] at hweff
      refine ⟨hx₀_feas, ?_⟩
      rintro ⟨x, hx, hlt⟩
      exact hweff.2 x hx fun i ↦ by
        have h1 := hlt i
        rw [constVec_apply] at h1
        linarith [hε_pos k]
    exact exists_isModifiedEpsKKT_of_isWeakEpsEfficient_convex (hε_pos k) hf hg hslater hweps
  choose σ hσ_pos hσ_le hkkt using hstep
  exact ⟨fun _ ↦ x₀, fun _ ↦ hx₀_feas, tendsto_const_nhds, id, σ, strictMono_id,
    fun k ↦ ⟨hσ_pos k, hσ_le k, hkkt k⟩⟩

/-- **Sequential modified $\sigma_k$-KKT necessity for convex Pareto minimizers under Slater CQ**:
if `x₀` is a Pareto minimizer of a convex multiobjective problem satisfying Slater CQ and `ε k > 0`
is a decreasing sequence converging to `0` (with `[Nonempty ι]`), then there exist a feasible
sequence `x k → x₀` and a subsequence `x (φ k)` such that each `x (φ k)` is a modified `σ k`-KKT
point with `0 < σ k ≤ ‖e‖ * ε k`. -/
theorem exists_subseq_isModifiedEpsKKT_of_isEfficient_convex
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nonempty ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E} {ε : ℕ → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i))
    (hg : ∀ r, ConvexOn ℝ Set.univ (g r)) (hslater : SatisfiesSlaterCQ g)
    (heff : IsEfficient (ineqFeasibleSet g) f x₀)
    (hε_pos : ∀ k, 0 < ε k) (hε_anti : StrictAnti ε) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ x : ℕ → E, (∀ k, x k ∈ ineqFeasibleSet g) ∧ Tendsto x atTop (𝓝 x₀) ∧
      ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ), StrictMono φ ∧
        ∀ k, 0 < σ k ∧ σ k ≤ ‖WithLp.toLp 2 (constVec ι 1)‖ * ε k ∧
          IsModifiedEpsKKT f g (σ k) (x (φ k)) :=
  exists_subseq_isModifiedEpsKKT_of_isWeaklyEfficient_convex hf hg hslater
    heff.isWeaklyEfficient hε_pos hε_anti hε_lim

end ConvexSequential

end Papers.arxiv_1909_00714

end
