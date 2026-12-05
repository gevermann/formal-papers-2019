module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.ImpulsiveSpaces

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Image Precompactness, Integral Continuity, and Semigroup Duhamel/Impulse Sums

Continuity and integrability ingredients for mild solutions of nonlinear impulsive
Volterra–Fredholm integrodifferential equations in Section 3 of Pallavi U. Shikhare, Kishor D.
Kucche, and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive Volterra–Fredholm
Integrodifferential Equations* (`main.tex`, lines 216–320):

1. **Compactness of impulsive images and product/composition closure**:
   `IsImpulsiveContOn.isCompact_closure_image_Icc`,
   `IsImpulsiveContOn.exists_compact_superset_image_Icc`,
   `IsImpulsiveContOn.prodMk`, `IsImpulsiveContOn.comp_continuousOn`, and
   `IsImpulsiveContOn.comp_continuous`.
2. **Bochner integrability and continuity of Volterra/Fredholm inner integrals**:
   `integrableOn_comp_impulsivePC`, `continuousOn_volterra_inner_integral`, and
   `continuousOn_fredholm_inner_integral`.
3. **Semigroup Duhamel continuity and impulsive semigroup sums**:
   `stronglyContinuousSemigroup_integrableOn_realOperator_sub_Icc`,
   `stronglyContinuousSemigroup_continuousOn_duhamelIntegral_Icc`,
   `stronglyContinuousSemigroup_isImpulsiveContOn_impulsiveSum`,
   `stronglyContinuousSemigroup_tendsto_impulsiveSum_right`, and
   `stronglyContinuousSemigroup_tendsto_impulsiveSum_right_Icc`.

## Main declarations

- `Papers.arxiv_1908_09545.IsImpulsiveContOn.isCompact_closure_image_Icc`
- `Papers.arxiv_1908_09545.IsImpulsiveContOn.exists_compact_superset_image_Icc`
- `Papers.arxiv_1908_09545.IsImpulsiveContOn.prodMk`
- `Papers.arxiv_1908_09545.IsImpulsiveContOn.comp_continuousOn`
- `Papers.arxiv_1908_09545.IsImpulsiveContOn.comp_continuous`
- `Papers.arxiv_1908_09545.integrableOn_comp_impulsivePC`
- `Papers.arxiv_1908_09545.continuousOn_volterra_inner_integral`
- `Papers.arxiv_1908_09545.continuousOn_fredholm_inner_integral`
- `Papers.arxiv_1908_09545.nhdsWithin_Icc_inter_Ioi_neBot`
- `Papers.arxiv_1908_09545.stronglyContinuousSemigroup_integrableOn_realOperator_sub_Icc`
- `Papers.arxiv_1908_09545.stronglyContinuousSemigroup_continuousOn_duhamelIntegral_Icc`
- `Papers.arxiv_1908_09545.stronglyContinuousSemigroup_isImpulsiveContOn_impulsiveSum`
- `Papers.arxiv_1908_09545.stronglyContinuousSemigroup_tendsto_impulsiveSum_right`
- `Papers.arxiv_1908_09545.stronglyContinuousSemigroup_tendsto_impulsiveSum_right_Icc`

## Source correspondence

- Mild-solution continuity and jump-condition ingredients in  (Section 3,
  Theorem 3.1): `continuousOn_volterra_inner_integral`, `continuousOn_fredholm_inner_integral`,
  `stronglyContinuousSemigroup_continuousOn_duhamelIntegral_Icc`, and
  `stronglyContinuousSemigroup_isImpulsiveContOn_impulsiveSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

/-! ### 1. Compactness of impulsive images and product/composition closure -/

section CompactnessAndIntegrals

private lemma isImpulsiveContOn_isCompact_closure_aux {X : Type*} [TopologicalSpace X] [T2Space X] :
    ∀ k : ℕ, ∀ (a b : ℝ) (S : Set ℝ) (hS : (S ∩ Set.Icc a b).Finite) (w : ℝ → X),
      hS.toFinset.card ≤ k → IsImpulsiveContOn (Set.Icc a b) S w →
      IsCompact (closure (w '' Set.Icc a b)) := by
  intro k
  induction k with
  | zero =>
    intro a b S hS w hk hw
    have hF_empty : hS.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    have hcont : ContinuousOn w (Set.Icc a b) := fun t ht ↦ by
      have htS : t ∉ S := fun h ↦ by
        have hmem : t ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨h, ht⟩
        simp [hF_empty] at hmem
      exact hw.continuousWithinAt_of_notMem ht htS
    have hcomp : IsCompact (w '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hcont
    rwa [hcomp.isClosed.closure_eq]
  | succ k ih =>
    intro a b S hS w hk hw
    by_cases hne : hS.toFinset.Nonempty
    · let c : ℝ := hS.toFinset.min' hne
      have hc_mem : c ∈ S ∩ Set.Icc a b := hS.mem_toFinset.mp (Finset.min'_mem _ hne)
      have hcS : c ∈ S := hc_mem.1
      have hcI : c ∈ Set.Icc a b := hc_mem.2
      have hsub_ac : Set.Icc a c ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hcI.2
      have hsub_cb : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hcI.1
      have hcont_ac : ContinuousOn w (Set.Icc a c) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with htc | htc
        · have heq : Set.Icc a b ∩ Set.Iic c = Set.Icc a c := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hcI.2⟩, h.2⟩⟩
          have hleft := hw.continuousWithinAt_left_of_mem hcI hcS
          rw [heq] at hleft
          simpa only [htc] using hleft
        · have htS : t ∉ S := fun h ↦ by
            have hle : c ≤ t := Finset.min'_le _ t (hS.mem_toFinset.mpr ⟨h, hsub_ac ht⟩)
            exact not_lt_of_ge hle htc
          exact (hw.continuousWithinAt_of_notMem (hsub_ac ht) htS).mono hsub_ac
      have hK1 : IsCompact (w '' Set.Icc a c) := isCompact_Icc.image_of_continuousOn hcont_ac
      obtain ⟨l, hl⟩ := hw.exists_tendsto_right_of_mem hcI hcS
      let wR : ℝ → X := fun t ↦ if t = c then l else w t
      have hIoi_eq : Set.Icc c b ∩ Set.Ioi c = Set.Icc a b ∩ Set.Ioi c := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi]
        exact ⟨fun h ↦ ⟨⟨hcI.1.trans h.1.1, h.1.2⟩, h.2⟩, fun h ↦ ⟨⟨h.2.le, h.1.2⟩, h.2⟩⟩
      have hwR_pc : IsImpulsiveContOn (Set.Icc c b) (S \ {c}) wR := by
        rw [isImpulsiveContOn_iff]
        refine ⟨fun t ht htS ↦ ?_, fun t ht htS ↦ ?_⟩
        · rcases eq_or_lt_of_le ht.1 with hct | hct
          · have hsplit : Set.Icc c b = insert c (Set.Icc c b ∩ Set.Ioi c) := by
              ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_Ioi]
              refine ⟨fun h ↦ (eq_or_lt_of_le h.1).imp Eq.symm fun hx ↦ ⟨h, hx⟩, ?_⟩
              rintro (rfl | h)
              · exact ⟨le_rfl, hcI.2⟩
              · exact h.1
            have hwRc : wR c = l := ite_eq_left rfl
            have hlR : Tendsto wR (𝓝[Set.Icc c b ∩ Set.Ioi c] c) (𝓝 (wR c)) := by
              rw [hwRc, hIoi_eq]
              exact hl.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
                (ite_eq_right (ne_of_gt hs.2)).symm)
            rw [← hct, ContinuousWithinAt, hsplit, nhdsWithin_insert]
            exact tendsto_sup.mpr ⟨tendsto_pure_nhds wR c, hlR⟩
          · have hne_c : t ≠ c := ne_of_gt hct
            have htS' : t ∉ S := fun h ↦ htS ⟨h, hne_c⟩
            have hev : w =ᶠ[𝓝[Set.Icc c b] t] wR :=
              eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hct)) fun s hs ↦
                (ite_eq_right (ne_of_gt hs)).symm
            exact ((hw.continuousWithinAt_of_notMem (hsub_cb ht) htS').mono
              hsub_cb).congr_of_eventuallyEq hev.symm (ite_eq_right hne_c)
        · have hne_c : t ≠ c := htS.2
          have hct : c < t := lt_of_le_of_ne ht.1 hne_c.symm
          have htS' : t ∈ S := htS.1
          have hev_left : w =ᶠ[𝓝[Set.Icc c b ∩ Set.Iic t] t] wR :=
            eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hct)) fun s hs ↦
              (ite_eq_right (ne_of_gt hs)).symm
          have hleft : ContinuousWithinAt wR (Set.Icc c b ∩ Set.Iic t) t :=
            ((hw.continuousWithinAt_left_of_mem (hsub_cb ht) htS').mono
              (Set.inter_subset_inter_left (Set.Iic t) hsub_cb)).congr_of_eventuallyEq
              hev_left.symm (ite_eq_right hne_c)
          obtain ⟨lt, hlt⟩ := hw.exists_tendsto_right_of_mem (hsub_cb ht) htS'
          have hright : Tendsto wR (𝓝[Set.Icc c b ∩ Set.Ioi t] t) (𝓝 lt) :=
            (hlt.mono_left
              (nhdsWithin_mono t (Set.inter_subset_inter_left (Set.Ioi t) hsub_cb))).congr'
              (eventuallyEq_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hct)) fun s hs ↦
                (ite_eq_right (ne_of_gt hs)).symm)
          exact ⟨hleft, lt, hright⟩
      have hS' : ((S \ {c}) ∩ Set.Icc c b).Finite :=
        hS.subset fun x hx ↦ ⟨hx.1.1, hsub_cb hx.2⟩
      have hsub_fin : hS'.toFinset ⊆ hS.toFinset.erase c := by
        intro x hx
        rw [hS'.mem_toFinset] at hx
        exact Finset.mem_erase.mpr ⟨hx.1.2, hS.mem_toFinset.mpr ⟨hx.1.1, hsub_cb hx.2⟩⟩
      have hcard_le : hS'.toFinset.card ≤ k := by
        have hcF : c ∈ hS.toFinset := hS.mem_toFinset.mpr hc_mem
        have h1 := Finset.card_le_card hsub_fin
        rw [Finset.card_erase_of_mem hcF] at h1
        omega
      have hK2 : IsCompact (closure (wR '' Set.Icc c b)) :=
        ih c b (S \ {c}) hS' wR hcard_le hwR_pc
      have himg_sub : w '' Set.Icc a b ⊆ (w '' Set.Icc a c) ∪ closure (wR '' Set.Icc c b) := by
        rintro _ ⟨t, ht, rfl⟩
        rcases le_or_gt t c with htc | hct
        · exact Or.inl ⟨t, ⟨ht.1, htc⟩, rfl⟩
        · refine Or.inr (subset_closure ⟨t, ⟨hct.le, ht.2⟩, ?_⟩)
          exact ite_eq_right (ne_of_gt hct)
      have hclosed_union : IsClosed ((w '' Set.Icc a c) ∪ closure (wR '' Set.Icc c b)) :=
        hK1.isClosed.union isClosed_closure
      exact IsCompact.of_isClosed_subset (hK1.union hK2) isClosed_closure
        (closure_minimal himg_sub hclosed_union)
    · have hF_empty : hS.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hcont : ContinuousOn w (Set.Icc a b) := fun t ht ↦ by
        have htS : t ∉ S := fun h ↦ by
          have hmem : t ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨h, ht⟩
          simp [hF_empty] at hmem
        exact hw.continuousWithinAt_of_notMem ht htS
      have hcomp : IsCompact (w '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hcont
      rwa [hcomp.isClosed.closure_eq]

/-- For any impulsive piecewise continuous function `w` on `[a, b]` with finitely many jump times
in `[a, b]` into a Hausdorff space, the closure of `w '' Set.Icc a b` is compact. -/
theorem IsImpulsiveContOn.isCompact_closure_image_Icc {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : ℝ} {S : Set ℝ} {w : ℝ → X} (hS : (S ∩ Set.Icc a b).Finite)
    (hw : IsImpulsiveContOn (Set.Icc a b) S w) :
    IsCompact (closure (w '' Set.Icc a b)) :=
  isImpulsiveContOn_isCompact_closure_aux hS.toFinset.card a b S hS w le_rfl hw

/-- Every impulsive piecewise continuous function on `[a, b]` with finitely many jump times
`τ : Fin n → ℝ` maps `[a, b]` into a compact set. -/
theorem IsImpulsiveContOn.exists_compact_superset_image_Icc {X : Type*} [TopologicalSpace X]
    [T2Space X] {a b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {w : ℝ → X}
    (hw : IsImpulsiveContOn (Set.Icc a b) (Set.range τ) w) :
    ∃ K : Set X, IsCompact K ∧ w '' Set.Icc a b ⊆ K :=
  ⟨closure (w '' Set.Icc a b),
    hw.isCompact_closure_image_Icc ((Set.finite_range τ).inter_of_left _), subset_closure⟩

/-- Pairing of two impulsive piecewise continuous functions with common impulse set `S`. -/
theorem IsImpulsiveContOn.prodMk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {J S : Set ℝ} {u : ℝ → X} {v : ℝ → Y}
    (hu : IsImpulsiveContOn J S u) (hv : IsImpulsiveContOn J S v) :
    IsImpulsiveContOn J S (fun t ↦ (u t, v t)) := by
  rw [isImpulsiveContOn_iff]
  refine ⟨fun t ht htS ↦ (hu.continuousWithinAt_of_notMem ht htS).prodMk
    (hv.continuousWithinAt_of_notMem ht htS), fun t ht htS ↦ ?_⟩
  obtain ⟨lu, hlu⟩ := hu.exists_tendsto_right_of_mem ht htS
  obtain ⟨lv, hlv⟩ := hv.exists_tendsto_right_of_mem ht htS
  exact ⟨(hu.continuousWithinAt_left_of_mem ht htS).prodMk
    (hv.continuousWithinAt_left_of_mem ht htS), (lu, lv), hlu.prodMk_nhds hlv⟩

/-- Post-composition of an impulsive piecewise continuous function mapping `J` into a closed set
`K` with a map continuous on `K` preserves `IsImpulsiveContOn`. -/
theorem IsImpulsiveContOn.comp_continuousOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {J S : Set ℝ} {K : Set X} {g : X → Y} {u : ℝ → X}
    (hu : IsImpulsiveContOn J S u) (hg : ContinuousOn g K) (hK : IsClosed K)
    (hmap : ∀ t ∈ J, u t ∈ K) :
    IsImpulsiveContOn J S (fun t ↦ g (u t)) := by
  rw [isImpulsiveContOn_iff]
  refine ⟨fun t ht htS ↦ (hg (u t) (hmap t ht)).comp (hu.continuousWithinAt_of_notMem ht htS)
    (fun _ hx ↦ hmap _ hx), fun t ht htS ↦ ?_⟩
  refine ⟨(hg (u t) (hmap t ht)).comp (hu.continuousWithinAt_left_of_mem ht htS)
    (fun _ hx ↦ hmap _ hx.1), ?_⟩
  obtain ⟨l, hl⟩ := hu.exists_tendsto_right_of_mem ht htS
  rcases eq_or_neBot (𝓝[J ∩ Set.Ioi t] t) with hbot | _
  · exact ⟨g (u t), by simp [hbot]⟩
  · have hlK : l ∈ K :=
      hK.mem_of_tendsto hl (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hmap s hs.1)
    exact ⟨g l, (hg l hlK).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hl
        (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hmap s hs.1))⟩

/-- Post-composition of an impulsive piecewise continuous function with a globally continuous map
preserves `IsImpulsiveContOn`. -/
theorem IsImpulsiveContOn.comp_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {J S : Set ℝ} {g : X → Y} {u : ℝ → X}
    (hu : IsImpulsiveContOn J S u) (hg : Continuous g) :
    IsImpulsiveContOn J S (fun t ↦ g (u t)) :=
  hu.comp_continuousOn hg.continuousOn isClosed_univ fun _ _ ↦ trivial

private lemma exists_bound_comp_impulsivePC {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {X : Type*}
    [NormedAddCommGroup X] {F : ℝ → ℝ → X → X}
    (hF : ContinuousOn (fun p : ℝ × ℝ × X ↦ F p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePC b τ X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ‖F t σ (w σ)‖ ≤ M := by
  have hS_fin : (Set.range τ ∩ Set.Icc 0 b).Finite := (Set.finite_range τ).inter_of_left _
  have hK : IsCompact (closure (w '' Set.Icc 0 b)) :=
    w.isImpulsiveContOn.isCompact_closure_image_Icc hS_fin
  have hProd : IsCompact (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ closure (w '' Set.Icc 0 b)) :=
    isCompact_Icc.prod (isCompact_Icc.prod hK)
  obtain ⟨M₀, hM₀⟩ := hProd.exists_bound_of_continuousOn
    (hF.mono (Set.prod_mono_right (Set.prod_mono_right (Set.subset_univ _))))
  refine ⟨max M₀ 0, le_max_right _ _, fun t ht σ hσ ↦ ?_⟩
  exact (hM₀ (t, σ, w σ) ⟨ht, hσ, subset_closure ⟨σ, hσ, rfl⟩⟩).trans (le_max_left _ _)

/-- Composition of a jointly continuous kernel `F` with an `ImpulsivePC` function is Bochner
integrable on `[0, b]`. -/
theorem integrableOn_comp_impulsivePC {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {X : Type*}
    [NormedAddCommGroup X] {F : ℝ → ℝ → X → X}
    (hF : ContinuousOn (fun p : ℝ × ℝ × X ↦ F p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePC b τ X) {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    IntegrableOn (fun σ ↦ F t σ (w σ)) (Set.Icc 0 b) := by
  obtain ⟨M, _, hM⟩ := exists_bound_comp_impulsivePC hF w
  have hS_fin : (Set.range τ ∩ Set.Icc 0 b).Finite := (Set.finite_range τ).inter_of_left _
  have hdiff_eq : Set.Icc 0 b \ Set.range τ = Set.Icc 0 b \ (Set.range τ ∩ Set.Icc 0 b) := by
    ext σ; simp
  have hmeas_diff : MeasurableSet (Set.Icc 0 b \ Set.range τ) := by
    rw [hdiff_eq]
    exact measurableSet_Icc.diff hS_fin.countable.measurableSet
  have hae : (Set.Icc 0 b \ Set.range τ : Set ℝ) =ᵐ[volume] Set.Icc 0 b := by
    rw [hdiff_eq]
    exact sdiff_null_ae_eq_self (hS_fin.countable.measure_zero volume)
  have hcont_diff : ContinuousOn (fun σ ↦ F t σ (w σ)) (Set.Icc 0 b \ Set.range τ) :=
    hF.comp
      (continuousOn_const.prodMk (continuousOn_id.prodMk w.isImpulsiveContOn.continuousOn_diff))
      fun σ hσ ↦ ⟨ht, hσ.1, trivial⟩
  have hsm : AEStronglyMeasurable (fun σ ↦ F t σ (w σ)) (volume.restrict (Set.Icc 0 b)) := by
    rw [← Measure.restrict_congr_set hae]
    exact hcont_diff.aestronglyMeasurable hmeas_diff
  exact ⟨hsm, .restrict_of_bounded (C := M) isCompact_Icc.measure_lt_top
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun σ hσ ↦ hM t ht σ hσ))⟩

/-- Continuity on `[0, b]` of the Volterra inner integral `t ↦ ∫ σ in 0..t, F t σ (w σ)` for a
jointly continuous kernel `F` and `w : ImpulsivePC b τ X`. -/
theorem continuousOn_volterra_inner_integral {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ → ℝ → X → X}
    (hF : ContinuousOn (fun p : ℝ × ℝ × X ↦ F p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePC b τ X) :
    ContinuousOn (fun t ↦ ∫ σ in (0 : ℝ)..t, F t σ (w σ)) (Set.Icc 0 b) := by
  intro t₀ ht₀
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_comp_impulsivePC hF w
  let G : ℝ → ℝ → X := fun t σ ↦ (Set.Ioc 0 t).indicator (fun r ↦ F t r (w r)) σ
  have hG_eq : ∀ t ∈ Set.Icc 0 b,
      (∫ σ in (0 : ℝ)..t, F t σ (w σ)) = ∫ σ in Set.Ioc 0 b, G t σ := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.2)]
  have htend : Tendsto (fun t ↦ ∫ σ in Set.Ioc 0 b, G t σ) (𝓝[Set.Icc 0 b] t₀)
      (𝓝 (∫ σ in Set.Ioc 0 b, G t₀ σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        ((integrableOn_comp_impulsivePC hF w ht).aestronglyMeasurable.mono_set
          Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · dsimp only [G]
      by_cases hst : σ ∈ Set.Ioc 0 t
      · rw [indicator_of_mem hst]
        exact hM t ht σ (Set.Ioc_subset_Icc_self hσ)
      · rw [indicator_of_notMem hst, norm_zero]
        exact hM_nn
    · have hne : ∀ᵐ σ ∂(volume.restrict (Set.Ioc 0 b)), σ ≠ t₀ := by
        rw [ae_iff, show {σ : ℝ | ¬ σ ≠ t₀} = {t₀} by ext; simp,
          Measure.restrict_apply (MeasurableSet.singleton t₀)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      filter_upwards [(ae_restrict_mem measurableSet_Ioc).and hne] with σ ⟨hσ, hσne⟩
      rcases lt_or_gt_of_ne hσne with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝[Set.Icc 0 b] t₀, G t σ = F t σ (w σ) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
          exact indicator_of_mem (⟨hσ.1, ht.le⟩ : σ ∈ Set.Ioc 0 t) _
        rw [show G t₀ σ = F t₀ σ (w σ) from
          indicator_of_mem (⟨hσ.1, hlt.le⟩ : σ ∈ Set.Ioc 0 t₀) _]
        have hF_t : ContinuousOn (fun t ↦ F t σ (w σ)) (Set.Icc 0 b) :=
          hF.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
            fun t ht ↦ ⟨ht, Set.Ioc_subset_Icc_self hσ, trivial⟩
        exact (hF_t t₀ ht₀).congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ t in 𝓝[Set.Icc 0 b] t₀, G t σ = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
          exact indicator_of_notMem (fun (h : σ ∈ Set.Ioc 0 t) ↦ not_lt.mpr h.2 ht) _
        rw [show G t₀ σ = 0 from
          indicator_of_notMem (fun (h : σ ∈ Set.Ioc 0 t₀) ↦ not_lt.mpr h.2 hgt) _]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact (htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hG_eq t ht).symm)).trans
    (by rw [← hG_eq t₀ ht₀])

/-- Continuity on `[0, b]` of the Fredholm inner integral `t ↦ ∫ σ in 0..b, F t σ (w σ)` for a
jointly continuous kernel `F` and `w : ImpulsivePC b τ X`. -/
theorem continuousOn_fredholm_inner_integral {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ → ℝ → X → X}
    (hF : ContinuousOn (fun p : ℝ × ℝ × X ↦ F p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePC b τ X) :
    ContinuousOn (fun t ↦ ∫ σ in (0 : ℝ)..b, F t σ (w σ)) (Set.Icc 0 b) := by
  intro t₀ ht₀
  have hb : 0 ≤ b := ht₀.1.trans ht₀.2
  obtain ⟨M, _, hM⟩ := exists_bound_comp_impulsivePC hF w
  have htend : Tendsto (fun t ↦ ∫ σ in Set.Ioc 0 b, F t σ (w σ)) (𝓝[Set.Icc 0 b] t₀)
      (𝓝 (∫ σ in Set.Ioc 0 b, F t₀ σ (w σ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (integrableOn_comp_impulsivePC hF w ht).aestronglyMeasurable.mono_set
          Set.Ioc_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦
          hM t ht σ (Set.Ioc_subset_Icc_self hσ))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ ?_)
    exact (hF.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
      fun t ht ↦ ⟨ht, Set.Ioc_subset_Icc_self hσ, trivial⟩) t₀ ht₀
  simpa only [ContinuousWithinAt, intervalIntegral.integral_of_le hb] using htend

/-- For `a ≤ c < b`, the right-open neighborhood filter `𝓝[Set.Icc a b ∩ Set.Ioi c] c` is
nontrivial (`NeBot`). -/
theorem nhdsWithin_Icc_inter_Ioi_neBot {a b c : ℝ} (hac : a ≤ c) (hcb : c < b) :
    (𝓝[Set.Icc a b ∩ Set.Ioi c] c).NeBot := by
  have hsub : Set.Ioc c b ⊆ Set.Icc a b ∩ Set.Ioi c := fun x hx ↦
    ⟨⟨hac.trans hx.1.le, hx.2⟩, hx.1⟩
  have hmem : c ∈ closure (Set.Ioc c b) := by
    rw [closure_Ioc hcb.ne]
    exact ⟨le_rfl, hcb.le⟩
  exact (mem_closure_iff_nhdsWithin_neBot.mp hmem).mono (nhdsWithin_mono c hsub)

end CompactnessAndIntegrals

/-! ### 2. Semigroup Duhamel continuity and impulsive semigroup sums -/

section SemigroupDuhamelAndImpulses

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma aestronglyMeasurable_realOperator_sub (S : StronglyContinuousSemigroup X)
    {g : ℝ → X} {a b : ℝ} (t : ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b))) :
    AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (g s))
      (volume.restrict (Set.Ioc a b)) :=
  hg.apply_of_forall_of_continuousAt (g := fun s z ↦ S.realOperator (t - s) z)
    (fun z ↦ ((S.continuous_realOperator_apply z).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun s ↦ (S.realOperator (t - s)).continuous.continuousAt)

/-- If `g` is Bochner integrable on `[0, b]`, then for each `t ∈ [0, b]`, `σ ↦ S (t - σ) (g σ)`
is Bochner integrable on `[0, t]`. -/
theorem stronglyContinuousSemigroup_integrableOn_realOperator_sub_Icc
    (S : StronglyContinuousSemigroup X) {g : ℝ → X} {b t : ℝ}
    (hg : IntegrableOn g (Set.Icc 0 b)) (ht : t ∈ Set.Icc 0 b) :
    IntegrableOn (fun σ ↦ S.realOperator (t - σ) (g σ)) (Set.Icc 0 t) := by
  have hb : 0 ≤ b := ht.1.trans ht.2
  obtain ⟨M, _, hM⟩ := stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc S b hb
  have hg_ioc : IntegrableOn g (Set.Ioc 0 t) :=
    hg.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
  have hioc :
      IntegrableOn (fun σ ↦ S.realOperator (t - σ) (g σ)) (Set.Ioc 0 t) :=
    (hg_ioc.norm.const_mul M).mono'
      (aestronglyMeasurable_realOperator_sub S t hg_ioc.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦
        ((S.realOperator _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (hM (t - σ) ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1, ht.2]⟩) (norm_nonneg _)))
  exact hioc.congr_set_ae Ioc_ae_eq_Icc.symm

/-- Continuity on `[0, b]` of the Duhamel integral `t ↦ ∫ σ in 0..t, S (t - σ) (g σ)` for any
`g` Bochner integrable on `[0, b]`. -/
theorem stronglyContinuousSemigroup_continuousOn_duhamelIntegral_Icc
    (S : StronglyContinuousSemigroup X) {g : ℝ → X} {b : ℝ}
    (hg : IntegrableOn g (Set.Icc 0 b)) :
    ContinuousOn (fun t ↦ ∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (g σ)) (Set.Icc 0 b) := by
  intro t₀ ht₀
  have hb : 0 ≤ b := ht₀.1.trans ht₀.2
  obtain ⟨M, hM1, hM⟩ := stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc S b hb
  have hg_ioc : IntegrableOn g (Set.Ioc 0 b) := hg.mono_set Set.Ioc_subset_Icc_self
  let G : ℝ → ℝ → X :=
    fun t σ ↦ (Set.Ioc 0 t).indicator (fun r ↦ S.realOperator (t - r) (g r)) σ
  have hG_eq : ∀ t ∈ Set.Icc 0 b,
      (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (g σ)) = ∫ σ in Set.Ioc 0 b, G t σ :=
    fun t ht ↦ by
      rw [intervalIntegral.integral_of_le ht.1,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.2)]
  have htend : Tendsto (fun t ↦ ∫ σ in Set.Ioc 0 b, G t σ) (𝓝[Set.Icc 0 b] t₀)
      (𝓝 (∫ σ in Set.Ioc 0 b, G t₀ σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun σ ↦ M * ‖g σ‖)
      (Eventually.of_forall fun t ↦
        (aestronglyMeasurable_realOperator_sub S t hg_ioc.aestronglyMeasurable).indicator
          measurableSet_Ioc)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_Ioc fun σ _ ↦ ?_)
      (hg_ioc.norm.const_mul M) ?_
    · dsimp only [G]
      by_cases hst : σ ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hst]
        exact ((S.realOperator _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (hM (t - σ) ⟨sub_nonneg.mpr hst.2, by linarith [hst.1, ht.2]⟩) (norm_nonneg _))
      · rw [Set.indicator_of_notMem hst, norm_zero]
        exact mul_nonneg (zero_le_one.trans hM1) (norm_nonneg _)
    · have hne : ∀ᵐ σ ∂(volume.restrict (Set.Ioc 0 b)), σ ≠ t₀ := by
        rw [ae_iff, show {σ : ℝ | ¬ σ ≠ t₀} = {t₀} by ext; simp,
          Measure.restrict_apply (MeasurableSet.singleton t₀)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      filter_upwards [(ae_restrict_mem measurableSet_Ioc).and hne] with σ ⟨hσ, hσne⟩
      rcases lt_or_gt_of_ne hσne with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝[Set.Icc 0 b] t₀, G t σ = S.realOperator (t - σ) (g σ) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
          exact Set.indicator_of_mem (⟨hσ.1, ht.le⟩ : σ ∈ Set.Ioc 0 t) _
        rw [show G t₀ σ = S.realOperator (t₀ - σ) (g σ) from
          Set.indicator_of_mem (⟨hσ.1, hlt.le⟩ : σ ∈ Set.Ioc 0 t₀) _]
        exact ((((S.continuous_realOperator_apply (g σ)).comp
          (continuous_id.sub continuous_const)).tendsto t₀).mono_left
            nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ t in 𝓝[Set.Icc 0 b] t₀, G t σ = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
          exact Set.indicator_of_notMem (fun (h : σ ∈ Set.Ioc 0 t) ↦ not_lt.mpr h.2 ht) _
        rw [show G t₀ σ = 0 from
          Set.indicator_of_notMem (fun (h : σ ∈ Set.Ioc 0 t₀) ↦ not_lt.mpr h.2 hgt) _]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact (htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hG_eq t ht).symm)).trans
    (by rw [← hG_eq t₀ ht₀])

private lemma isImpulsiveContOn_impulseTerm (S : StronglyContinuousSemigroup X)
    (J : Set ℝ) (c : ℝ) (v : X) :
    IsImpulsiveContOn J {c} (fun t ↦ if c < t then S.realOperator (t - c) v else 0) := by
  let f : ℝ → X := fun t ↦ if c < t then S.realOperator (t - c) v else 0
  have hleft : ContinuousWithinAt f (Set.Iic c) c :=
    (continuousWithinAt_const (x := c) (b := (0 : X))).congr
      (fun t (ht : t ≤ c) ↦ ite_eq_right (not_lt_of_ge ht)) (ite_eq_right (lt_irrefl c))
  have hright : Tendsto f (𝓝[Set.Ioi c] c) (𝓝 v) := by
    have hcont : Tendsto (fun t ↦ S.realOperator (t - c) v) (𝓝[Set.Ioi c] c) (𝓝 v) := by
      have h0 : Tendsto (fun t ↦ S.realOperator (t - c) v) (𝓝 c) (𝓝 v) := by
        simpa [Function.comp_def, sub_self, S.realOperator_zero_apply] using
          ((S.continuous_realOperator_apply v).comp (continuous_sub_right c)).tendsto c
      exact h0.mono_left nhdsWithin_le_nhds
    exact hcont.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : c < t) ↦
      (ite_eq_left ht).symm)
  rw [isImpulsiveContOn_iff]
  refine ⟨fun t _ htc ↦ ?_, fun t _ htc ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at htc
    rcases lt_or_gt_of_ne htc with hlt | hgt
    · have hev : f =ᶠ[𝓝 t] 0 :=
        eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < c) ↦ ite_eq_right hs.not_gt
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hev : f =ᶠ[𝓝 t] fun s ↦ S.realOperator (s - c) v :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun s (hs : c < s) ↦ ite_eq_left hs
      have hcont : ContinuousAt (fun s ↦ S.realOperator (s - c) v) t :=
        ((S.continuous_realOperator_apply v).comp (continuous_sub_right c)).continuousAt
      exact (hcont.congr hev.symm).continuousWithinAt
  · rw [Set.mem_singleton_iff] at htc
    subst htc
    exact ⟨hleft.mono Set.inter_subset_right, v,
      hright.mono_left (nhdsWithin_mono _ Set.inter_subset_right)⟩

/-- A finite impulsive semigroup sum `t ↦ ∑ k with τ k < t, S (t - τ k) (y k)` is impulsive
piecewise continuous on `[0, b]` with impulse set `Set.range τ`. -/
theorem stronglyContinuousSemigroup_isImpulsiveContOn_impulsiveSum
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (y : Fin n → X) :
    IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ)
      (fun t ↦ ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (y k)) := by
  have heq : (fun t ↦ ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (y k)) =
      fun t ↦ ∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (y k) else 0 := by
    ext t; exact Finset.sum_filter _ _
  rw [heq]
  have hsum : ∀ s : Finset (Fin n), IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ)
      (fun t ↦ ∑ k ∈ s, if τ k < t then S.realOperator (t - τ k) (y k) else 0) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      simpa using (IsImpulsiveContOn.of_continuousOn
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : X)) (Set.Icc 0 b))
        (S := Set.range τ))
    | @insert k s hk ih =>
      have heq_ins :
          (fun t ↦ ∑ i ∈ insert k s, if τ i < t then S.realOperator (t - τ i) (y i) else 0) =
            (fun t ↦ if τ k < t then S.realOperator (t - τ k) (y k) else 0) +
              fun t ↦ ∑ i ∈ s, if τ i < t then S.realOperator (t - τ i) (y i) else 0 := by
        ext t; simp [Finset.sum_insert hk]
      rw [heq_ins]
      exact ((isImpulsiveContOn_impulseTerm S (Set.Icc 0 b) (τ k) (y k)).mono_jumps
        (Set.singleton_subset_iff.mpr (Set.mem_range_self k))).add ih
  exact hsum Finset.univ

/-- Right limit at `τ j` (along `𝓝[Set.Ioi (τ j)] (τ j)`) of the impulsive semigroup sum for
injective jump times `τ`. -/
theorem stronglyContinuousSemigroup_tendsto_impulsiveSum_right
    (S : StronglyContinuousSemigroup X) {n : ℕ} {τ : Fin n → ℝ}
    (hτ : Function.Injective τ) (y : Fin n → X) (j : Fin n) :
    Tendsto
      (fun t ↦ ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (y k))
      (𝓝[Set.Ioi (τ j)] (τ j))
      (𝓝 ((∑ k : Fin n with τ k < τ j, S.realOperator (τ j - τ k) (y k)) + y j)) := by
  have heq : (fun t ↦ ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (y k)) =
      fun t ↦ ∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (y k) else 0 := by
    ext t; exact Finset.sum_filter _ _
  have hrhs : (∑ k : Fin n with τ k < τ j, S.realOperator (τ j - τ k) (y k)) + y j =
      ∑ k : Fin n,
        if k = j then y j else if τ k < τ j then S.realOperator (τ j - τ k) (y k) else 0 := by
    have hsplit : (∑ k : Fin n,
          if k = j then y j else if τ k < τ j then S.realOperator (τ j - τ k) (y k) else 0) =
        y j + ∑ k ∈ Finset.univ.erase j,
          if τ k < τ j then S.realOperator (τ j - τ k) (y k) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hk).1]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ τ k < τ j) =
        (Finset.univ.erase j).filter fun k : Fin n ↦ τ k < τ j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        ne_eq, and_true]
      exact ⟨fun h ↦ ⟨fun hkj ↦ by subst hkj; exact lt_irrefl _ h, h⟩, fun h ↦ h.2⟩
    rw [hsplit, hfilt, Finset.sum_filter, add_comm]
  rw [heq, hrhs]
  refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left rfl]
    have hev : ∀ᶠ t in 𝓝[Set.Ioi (τ k)] (τ k),
        (if τ k < t then S.realOperator (t - τ k) (y k) else 0) =
          S.realOperator (t - τ k) (y k) :=
      eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : τ k < t) ↦ ite_eq_left ht
    have hcont : Tendsto (fun t ↦ S.realOperator (t - τ k) (y k))
        (𝓝[Set.Ioi (τ k)] (τ k)) (𝓝 (y k)) := by
      have h0 : Tendsto (fun t ↦ S.realOperator (t - τ k) (y k)) (𝓝 (τ k)) (𝓝 (y k)) := by
        simpa [Function.comp_def, sub_self, S.realOperator_zero_apply] using
          ((S.continuous_realOperator_apply (y k)).comp (continuous_sub_right (τ k))).tendsto (τ k)
      exact h0.mono_left nhdsWithin_le_nhds
    exact hcont.congr' (hev.mono fun _ h ↦ h.symm)
  · rw [ite_eq_right hkj]
    have hne : τ k ≠ τ j := fun h ↦ hkj (hτ h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left hlt]
      have hev : ∀ᶠ t in 𝓝[Set.Ioi (τ j)] (τ j),
          (if τ k < t then S.realOperator (t - τ k) (y k) else 0) =
            S.realOperator (t - τ k) (y k) :=
        eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : τ j < t) ↦
          ite_eq_left (hlt.trans ht)
      have hcont : Tendsto (fun t ↦ S.realOperator (t - τ k) (y k))
          (𝓝[Set.Ioi (τ j)] (τ j)) (𝓝 (S.realOperator (τ j - τ k) (y k))) :=
        (((S.continuous_realOperator_apply (y k)).comp
          (continuous_sub_right (τ k))).tendsto (τ j)).mono_left nhdsWithin_le_nhds
      exact hcont.congr' (hev.mono fun _ h ↦ h.symm)
    · rw [ite_eq_right (not_lt_of_gt hgt)]
      have hev : ∀ᶠ t in 𝓝[Set.Ioi (τ j)] (τ j),
          (if τ k < t then S.realOperator (t - τ k) (y k) else 0) = 0 :=
        eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hgt)) fun t (ht : t < τ k) ↦
          ite_eq_right ht.not_gt
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Right limit at `τ j` within `Set.Icc 0 b ∩ Set.Ioi (τ j)` of the impulsive semigroup sum for
injective jump times `τ`. -/
theorem stronglyContinuousSemigroup_tendsto_impulsiveSum_right_Icc
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} {τ : Fin n → ℝ}
    (hτ : Function.Injective τ) (y : Fin n → X) (j : Fin n) :
    Tendsto
      (fun t ↦ ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (y k))
      (𝓝[Set.Icc 0 b ∩ Set.Ioi (τ j)] (τ j))
      (𝓝 ((∑ k : Fin n with τ k < τ j, S.realOperator (τ j - τ k) (y k)) + y j)) :=
  (stronglyContinuousSemigroup_tendsto_impulsiveSum_right S hτ y j).mono_left
    (nhdsWithin_mono _ Set.inter_subset_right)

end SemigroupDuhamelAndImpulses

end

end Papers.arxiv_1908_09545

end
