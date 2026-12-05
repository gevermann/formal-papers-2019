module

public import Papers.arxiv_1906_03309.DualSpaceTriangles

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Yan Xu, "An optimal
   transport problem with backward martingale constraints motivated by insider trading",
   arXiv:1906.03309, https://arxiv.org/abs/1906.03309, DOI: https://doi.org/10.1214/21-aap1678.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Compactness and Bi-Lipschitz Bounds for Order Intervals (`arXiv:1906.03309`, Lemma 27 Part 1)

Formalizes the first half of `\label{lem:27}` (`Kyle-one-period.tex:2500-2618`) of Kramkov–Xu
(arXiv:1906.03309):
- Reflection symmetry, coordinate box bounds, and `G`-disjointness for `DInterval G y0 y1`.
- Closedness and compactness of `DInterval G y0 y1` via the compact triangle slice `K₀`.
- Uniform negative bi-Lipschitz slope bounds on `DInterval G y0 y1` and graph representation on
  `Prod.fst '' DInterval G y0 y1`.
- Degenerate line-segment case (`y0 ∈ segment ℝ y1 x1`).

## Main declarations

- `DInterval_neg_preimage_iff`, `DInterval_bounds_of_isAbove`
- `isClosed_DInterval`, `isCompact_DInterval`
- `DInterval_biLipschitz_of_isAbove`, `DInterval_biLipschitz`
- `DInterval_strict_decr_graph_iff`, `DInterval_eq_segment_of_mem_segment`
-/

public section

noncomputable section

namespace Papers.arxiv_1906_03309

open Filter Set Topology

/-! ### 0. Internal Reflection and Triangle Bounds Helpers -/

private theorem mono_cost'' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {r s : ℝ × ℝ}
    (hr : r ∈ G) (hs : s ∈ G) : 0 ≤ cost r s :=
  (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1 r hr s hs

private theorem isMaximalMonotoneSet_neg_preimage' {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : IsMaximalMonotoneSet ((fun x ↦ -x) ⁻¹' G) :=
  (isMaximalMonotoneSet_iff_pointwise _).2
    ⟨(isMonotoneSet_def _).2 fun _ hr _ hs ↦
      (mono_cost'' hG hr hs).trans_eq (by simp [cost_apply]; ring),
     fun z hz ↦ ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (-z) fun r hr ↦
      (hz (-r) (by simpa using hr)).trans_eq (by simp [cost_apply]; ring)⟩

private theorem isAbove_neg_preimage_iff' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y : ℝ × ℝ) : IsAbove ((fun x ↦ -x) ⁻¹' G) (-y) ↔ IsBelow G y := by
  rw [isAbove_iff_exists (isMaximalMonotoneSet_neg_preimage' hG), isBelow_iff_exists hG]
  exact ⟨fun ⟨z, hz, h1, h2⟩ ↦ ⟨-z, hz, by
      simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩⟩,
    fun ⟨z, hz, h1, h2⟩ ↦ ⟨-z, by simpa using hz, by simp [h1], by simp [h2]⟩⟩

private theorem isAbove_coord_lt' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∉ G) (ha : IsAbove G y) (hx : x ∈ ArgG G y) :
    y.1 < x.1 ∧ x.2 < y.2 := by
  have hlt := (phiG_lt_zero_iff hG).2 hy
  rw [(mem_ArgG_iff.1 hx).2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
  exact ha.lt_of_cost_neg hG (mem_ArgG_iff.1 hx).1 hlt

private theorem isAbove_of_mem_curvedTriangle_ne' {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y r s z : ℝ × ℝ} (hy : y ∈ domArg G \ G) (ha : IsAbove G y)
    (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y) (hz : z ∈ curvedTriangle G y r s) (hne : z ≠ y) :
    y.1 < z.1 ∧ z.2 < y.2 := by
  rw [mem_curvedTriangle_iff_of_isAbove ha] at hz
  obtain ⟨hr1, _⟩ := isAbove_coord_lt' hG hy.2 ha hr
  obtain ⟨_, hs2⟩ := isAbove_coord_lt' hG hy.2 ha hs
  rcases eq_or_lt_of_le hz.2.1 with h1 | h1
  · exfalso; apply hne
    have hge : 0 ≤ z.2 - y.2 := nonneg_of_mul_nonneg_left
      (by simpa [← h1] using hz.2.2.2.1 : (0 : ℝ) ≤ (z.2 - y.2) * (r.1 - y.1)) (sub_pos.2 hr1)
    exact Prod.ext h1.symm (le_antisymm hz.2.2.1 (by linarith))
  · rcases eq_or_lt_of_le hz.2.2.1 with h2 | h2
    · exfalso; apply hne
      have hle : (0 : ℝ) ≤ (s.2 - y.2) * (z.1 - y.1) := by simpa [h2] using hz.2.2.2.2
      nlinarith [sub_neg.2 hs2]
    · exact ⟨h1, h2⟩

private theorem mem_curvedTriangle_of_mem_DInterval_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y0 y1 r1 s1 y : ℝ × ℝ}
    (hy1 : y1 ∈ domArg G \ G) (ha1 : IsAbove G y1)
    (hr1 : r1 ∈ ArgG G y1) (hs1 : s1 ∈ ArgG G y1) (hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2)
    (hy0_tri : y0 ∈ curvedTriangle G y1 r1 s1) (hy : y ∈ DInterval G y0 y1) :
    y ∈ curvedTriangle G y1 r1 s1 := by
  rcases eq_or_ne y y1 with rfl | hne
  · exact mem_curvedTriangle_self hG hy1.2 r1 s1
  have hy' := mem_DInterval_iff.1 hy
  obtain ⟨hy0, hy_dom, r, hr, s, hs, hrs1', hrs2', hy0_in⟩ := (precOrder_def _ _ _).1 hy'.2.1
  obtain ⟨_, _, r1', hr1', s1', hs1', _, _, hy_in⟩ := (precOrder_def _ _ _).1 hy'.2.2
  have hay : IsAbove G y := (hy'.2.2.sameSide hG).elim And.left fun ⟨_, hb1⟩ ↦
    absurd hb1 ha1.not_isBelow
  obtain ⟨_, _⟩ := isAbove_of_mem_curvedTriangle_ne' hG hy1 ha1 hr1' hs1' hy_in hne
  have hy1_not : y1 ∉ curvedTriangle G y r s := fun hmem ↦ by
    have hm := (mem_curvedTriangle_iff_of_isAbove hay).1 hmem
    linarith [hm.2.1]
  by_contra hy_not
  have hsub := (lemma_26_b hG hy_dom hy1 hne hr hs ⟨hrs1', hrs2'⟩ hr1 hs1 hrs1
    (Or.inl ⟨hay, ha1⟩) hy_not hy1_not).2 y0 ⟨hy0_in, hy0_tri⟩
  rcases hsub with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hy0.2 (mem_ArgG_iff.1 hr1).1
  · exact hy0.2 (mem_ArgG_iff.1 hs1).1

/-! ### 1. Reflection Symmetry, Coordinate Bounds, and Compactness -/

theorem DInterval_neg_preimage_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y0 y1 y : ℝ × ℝ) :
    -y ∈ DInterval ((fun x ↦ -x) ⁻¹' G) (-y0) (-y1) ↔ y ∈ DInterval G y0 y1 := by
  simp only [mem_DInterval_iff, precOrder_neg_preimage_iff hG]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨((precOrder_def _ _ _).1 h.1).2.1, h⟩, fun ⟨_, h⟩ ↦
    ⟨((precOrder_def _ _ _).1 ((precOrder_neg_preimage_iff hG y0 y).2 h.1)).2.1, h⟩⟩

theorem DInterval_eq_neg_preimage {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y0 y1 : ℝ × ℝ) :
    DInterval G y0 y1 = (fun x ↦ -x) ⁻¹' DInterval ((fun x ↦ -x) ⁻¹' G) (-y0) (-y1) :=
  Set.ext fun y ↦ (DInterval_neg_preimage_iff hG y0 y1 y).symm

theorem isAbove_Icc_of_precOrder {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 z : ℝ × ℝ} (h01 : precOrder G y0 y1) (ha1 : IsAbove G y1)
    (hz : z ∈ Icc y1.1 y0.1 ×ˢ Icc y0.2 y1.2) : IsAbove G z := by
  have ha0 : IsAbove G y0 := (h01.sameSide hG).elim And.left fun ⟨_, hb1⟩ ↦
    absurd hb1 ha1.not_isBelow
  obtain ⟨g, hgG, h01g, h02g⟩ := (isAbove_iff_exists hG).1 ha0
  exact (isAbove_iff_exists hG).2 ⟨g, hgG, lt_of_le_of_lt hz.1.2 h01g, lt_of_lt_of_le h02g hz.2.1⟩

theorem disjoint_Icc_G_of_precOrder_isAbove {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) (ha1 : IsAbove G y1) :
    Disjoint (Icc y1.1 y0.1 ×ˢ Icc y0.2 y1.2) G :=
  Set.disjoint_left.2 fun _ hz hzG ↦
    (isAbove_Icc_of_precOrder hG h01 ha1 hz).not_mem hG hzG

theorem DInterval_bounds_of_isAbove {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 y : ℝ × ℝ} (_h01 : precOrder G y0 y1) (ha1 : IsAbove G y1)
    (hy : y ∈ DInterval G y0 y1) :
    y1.1 ≤ y.1 ∧ y.1 ≤ y0.1 ∧ y0.2 ≤ y.2 ∧ y.2 ≤ y1.2 ∧ IsAbove G y ∧ y ∉ G := by
  have hy' := mem_DInterval_iff.1 hy
  have hay : IsAbove G y := (hy'.2.2.sameSide hG).elim And.left fun ⟨_, hb1⟩ ↦
    absurd hb1 ha1.not_isBelow
  obtain ⟨_, _, r, _, s, _, _, _, hy0_in⟩ := (precOrder_def _ _ _).1 hy'.2.1
  obtain ⟨_, _, r1, _, s1, _, _, _, hy_in⟩ := (precOrder_def _ _ _).1 hy'.2.2
  have hm0 := (mem_curvedTriangle_iff_of_isAbove hay).1 hy0_in
  have hmy := (mem_curvedTriangle_iff_of_isAbove ha1).1 hy_in
  exact ⟨hmy.2.1, hm0.2.1, hm0.2.2.1, hmy.2.2.1, hay, hay.not_mem hG⟩

private theorem isClosed_and_isCompact_DInterval_of_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1)
    (ha1 : IsAbove G y1) :
    IsClosed (DInterval G y0 y1) ∧ IsCompact (DInterval G y0 y1) := by
  obtain ⟨hy0, hy1, r1, hr1, s1, hs1, hrs1_1, hrs1_2, hy0_tri⟩ := (precOrder_def _ _ _).1 h01
  have hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2 := ⟨hrs1_1, hrs1_2⟩
  have ha0 : IsAbove G y0 := (h01.sameSide hG).elim And.left fun ⟨_, hb1⟩ ↦
    absurd hb1 ha1.not_isBelow
  let K₀ : Set (ℝ × ℝ) := curvedTriangle G y1 r1 s1 ∩ {z | z.1 ≤ y0.1 ∧ y0.2 ≤ z.2}
  have hbox_closed : IsClosed {z : ℝ × ℝ | z.1 ≤ y0.1 ∧ y0.2 ≤ z.2} :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd)
  have hK₀_closed : IsClosed K₀ := (isClosed_curvedTriangle hG y1 r1 s1).inter hbox_closed
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_curvedTriangle hG hy1 hr1 hs1 hrs1).inter_right hbox_closed
  have hsub_K₀ : DInterval G y0 y1 ⊆ K₀ := fun y hy ↦
    ⟨mem_curvedTriangle_of_mem_DInterval_isAbove hG hy1 ha1 hr1 hs1 hrs1 hy0_tri hy,
      (DInterval_bounds_of_isAbove hG h01 ha1 hy).2.1,
      (DInterval_bounds_of_isAbove hG h01 ha1 hy).2.2.1⟩
  have hK₀_above : ∀ z ∈ K₀, IsAbove G z := fun z hz ↦
    let hz1 := (mem_curvedTriangle_iff_of_isAbove ha1).1 hz.1
    isAbove_Icc_of_precOrder hG h01 ha1 ⟨⟨hz1.2.1, hz.2.1⟩, ⟨hz.2.2, hz1.2.2.1⟩⟩
  have hD_closed : IsClosed (DInterval G y0 y1) := by
    rw [← isSeqClosed_iff_isClosed]
    intro yn y hyn hlim
    have hyK : y ∈ K₀ := hK₀_closed.isSeqClosed (fun n ↦ hsub_K₀ (hyn n)) hlim
    have hay : IsAbove G y := hK₀_above y hyK
    have hy_dom : y ∈ domArg G \ G :=
      ⟨curvedTriangle_subset_domArg hG hy1 hr1 hs1 hrs1 hyK.1, hay.not_mem hG⟩
    let B : Set (ℝ × ℝ) := G ∩ (Icc r1.1 s1.1 ×ˢ Icc r1.2 s1.2)
    have hB_compact : IsCompact B := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hG.isClosed.inter (isClosed_Icc.prod isClosed_Icc)) inter_subset_right
    have hex : ∀ n : ℕ, ∃ p ∈ B ×ˢ B, p.1 ∈ ArgG G (yn n) ∧ p.2 ∈ ArgG G (yn n) ∧
        p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 ∧ y0 ∈ curvedTriangle G (yn n) p.1 p.2 := by
      intro n
      by_cases hne : yn n = y1
      · refine ⟨(r1, s1), ⟨⟨(mem_ArgG_iff.1 hr1).1, ⟨le_rfl, hrs1_1⟩, ⟨le_rfl, hrs1_2⟩⟩,
            ⟨(mem_ArgG_iff.1 hs1).1, ⟨hrs1_1, le_rfl⟩, ⟨hrs1_2, le_rfl⟩⟩⟩,
          hne ▸ hr1, hne ▸ hs1, hrs1_1, hrs1_2, hne ▸ hy0_tri⟩
      · have hyn' := mem_DInterval_iff.1 (hyn n)
        obtain ⟨_, hyn_dom, rn, hrn, sn, hsn, hrns1, hrns2, hy0_tri_n⟩ :=
          (precOrder_def _ _ _).1 hyn'.2.1
        have hlem := lemma_26_a hG hyn_dom hy1 hne hrn hsn ⟨hrns1, hrns2⟩ hr1 hs1 hrs1
          (hsub_K₀ (hyn n)).1
        refine ⟨(rn, sn), ⟨⟨(mem_ArgG_iff.1 hrn).1, ⟨hlem.1.1, hrns1.trans hlem.2.1.1⟩,
              ⟨hlem.1.2, hrns2.trans hlem.2.1.2⟩⟩,
            ⟨(mem_ArgG_iff.1 hsn).1, ⟨hlem.1.1.trans hrns1, hlem.2.1.1⟩,
              ⟨hlem.1.2.trans hrns2, hlem.2.1.2⟩⟩⟩,
          hrn, hsn, hrns1, hrns2, hy0_tri_n⟩
    choose p hp_box hp1 hp2 hp_le1 hp_le2 hy0_tri_n using hex
    obtain ⟨rs, hrs_mem, φ, hφ_mono, hφ_lim⟩ := (hB_compact.prod hB_compact).isSeqCompact hp_box
    have hy_sub : Tendsto (fun k ↦ yn (φ k)) atTop (𝓝 y) := hlim.comp hφ_mono.tendsto_atTop
    have hr_lim : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 rs.1) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hs_lim : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 rs.2) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hy_phi : y ∈ domPhi G := mem_domPhi_of_mem_domArg hy_dom.1
    have hyn_phi : ∀ k, yn (φ k) ∈ domPhi G := fun k ↦
      mem_domPhi_of_mem_domArg (DInterval_subset_domArg_sdiff G y0 y1 (hyn (φ k))).1
    have hphi_lim := (continuousOn_toReal_phiG_domPhi hG y hy_phi).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub
        (Eventually.of_forall hyn_phi))
    have mk_arg (u : ℕ → ℝ × ℝ) (u₀ : ℝ × ℝ) (huG : u₀ ∈ G)
        (huA : ∀ k, u k ∈ ArgG G (yn (φ k))) (hulim : Tendsto u atTop (𝓝 u₀)) :
        u₀ ∈ ArgG G y := by
      have heq : (phiG G y).toReal = cost u₀ y := tendsto_nhds_unique
        (hphi_lim.congr fun k ↦ by dsimp; rw [(mem_ArgG_iff.1 (huA k)).2, EReal.toReal_coe])
        (continuous_cost.continuousAt.tendsto.comp (hulim.prodMk_nhds hy_sub))
      exact mem_ArgG_iff.2 ⟨huG, by
        rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty y) (ne_of_gt (mem_domPhi_iff.1 hy_phi)),
          heq]⟩
    have hr_arg := mk_arg _ rs.1 hrs_mem.1.1 (fun k ↦ hp1 (φ k)) hr_lim
    have hs_arg := mk_arg _ rs.2 hrs_mem.2.1 (fun k ↦ hp2 (φ k)) hs_lim
    have hrs_1 : rs.1.1 ≤ rs.2.1 := le_of_tendsto_of_tendsto
      (continuous_fst.continuousAt.tendsto.comp hr_lim)
      (continuous_fst.continuousAt.tendsto.comp hs_lim)
      (Eventually.of_forall fun k ↦ hp_le1 (φ k))
    have hrs_2 : rs.1.2 ≤ rs.2.2 := le_of_tendsto_of_tendsto
      (continuous_snd.continuousAt.tendsto.comp hr_lim)
      (continuous_snd.continuousAt.tendsto.comp hs_lim)
      (Eventually.of_forall fun k ↦ hp_le2 (φ k))
    let q : ℕ → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) := fun k ↦ (p (φ k), yn (φ k))
    have hq_lim : Tendsto q atTop (𝓝 (rs, y)) := hφ_lim.prodMk_nhds hy_sub
    have hm_n : ∀ k, (yn (φ k)).1 ≤ y0.1 ∧ y0.2 ≤ (yn (φ k)).2 ∧
        ((p (φ k)).1.2 - (yn (φ k)).2) * (y0.1 - (yn (φ k)).1) ≤
          (y0.2 - (yn (φ k)).2) * ((p (φ k)).1.1 - (yn (φ k)).1) ∧
        (y0.2 - (yn (φ k)).2) * ((p (φ k)).2.1 - (yn (φ k)).1) ≤
          ((p (φ k)).2.2 - (yn (φ k)).2) * (y0.1 - (yn (φ k)).1) := fun k ↦ by
      have ha_k := (DInterval_bounds_of_isAbove hG h01 ha1 (hyn (φ k))).2.2.2.2.1
      exact ((mem_curvedTriangle_iff_of_isAbove ha_k).1 (hy0_tri_n (φ k))).2
    have hy0_in : y0 ∈ curvedTriangle G y rs.1 rs.2 := (mem_curvedTriangle_iff_of_isAbove hay).2
      ⟨Or.inl ha0,
        le_of_tendsto (continuous_fst.continuousAt.tendsto.comp hy_sub)
          (Eventually.of_forall fun k ↦ (hm_n k).1),
        ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp hy_sub)
          (Eventually.of_forall fun k ↦ (hm_n k).2.1),
        le_of_tendsto_of_tendsto
          ((by fun_prop : Continuous fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦
            (w.1.1.2 - w.2.2) * (y0.1 - w.2.1)).continuousAt.tendsto.comp hq_lim)
          ((by fun_prop : Continuous fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦
            (y0.2 - w.2.2) * (w.1.1.1 - w.2.1)).continuousAt.tendsto.comp hq_lim)
          (Eventually.of_forall fun k ↦ (hm_n k).2.2.1),
        le_of_tendsto_of_tendsto
          ((by fun_prop : Continuous fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦
            (y0.2 - w.2.2) * (w.1.2.1 - w.2.1)).continuousAt.tendsto.comp hq_lim)
          ((by fun_prop : Continuous fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦
            (w.1.2.2 - w.2.2) * (y0.1 - w.2.1)).continuousAt.tendsto.comp hq_lim)
          (Eventually.of_forall fun k ↦ (hm_n k).2.2.2)⟩
    exact mem_DInterval_iff.2 ⟨hy_dom,
      (precOrder_def _ _ _).2 ⟨hy0, hy_dom, rs.1, hr_arg, rs.2, hs_arg, hrs_1, hrs_2, hy0_in⟩,
      (precOrder_def _ _ _).2 ⟨hy_dom, hy1, r1, hr1, s1, hs1, hrs1_1, hrs1_2, hyK.1⟩⟩
  exact ⟨hD_closed, hK₀_compact.of_isClosed_subset hD_closed hsub_K₀⟩

private theorem isClosed_and_isCompact_DInterval {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) :
    IsClosed (DInterval G y0 y1) ∧ IsCompact (DInterval G y0 y1) := by
  have hy1 := ((precOrder_def _ _ _).1 h01).2.1
  rcases isAbove_or_isBelow_of_not_mem hG hy1.2 with ha1 | hb1
  · exact isClosed_and_isCompact_DInterval_of_isAbove hG h01 ha1
  · have hres := isClosed_and_isCompact_DInterval_of_isAbove
      (isMaximalMonotoneSet_neg_preimage' hG) ((precOrder_neg_preimage_iff hG y0 y1).2 h01)
      ((isAbove_neg_preimage_iff' hG y1).2 hb1)
    rw [DInterval_eq_neg_preimage hG y0 y1]
    exact ⟨hres.1.preimage (Homeomorph.neg (ℝ × ℝ)).continuous,
      (Homeomorph.neg (ℝ × ℝ)).isCompact_preimage.2 hres.2⟩

/-- The order interval `DInterval G y0 y1` is closed in `ℝ × ℝ`. -/
theorem isClosed_DInterval {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y0 y1 : ℝ × ℝ}
    (h01 : precOrder G y0 y1) : IsClosed (DInterval G y0 y1) :=
  (isClosed_and_isCompact_DInterval hG h01).1

/-- The order interval `DInterval G y0 y1` is compact in `ℝ × ℝ`. -/
theorem isCompact_DInterval {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y0 y1 : ℝ × ℝ}
    (h01 : precOrder G y0 y1) : IsCompact (DInterval G y0 y1) :=
  (isClosed_and_isCompact_DInterval hG h01).2

/-- The first-coordinate projection `Prod.fst '' DInterval G y0 y1` is compact. -/
theorem isCompact_fst_image_DInterval {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) : IsCompact (Prod.fst '' DInterval G y0 y1) :=
  (isCompact_DInterval hG h01).image continuous_fst

/-! ### 2. Uniform Negative Bi-Lipschitz Slope Bounds and Graph Summary -/

/-- Uniform negative bi-Lipschitz slope bounds on `DInterval G y0 y1` when `IsAbove G y1`. -/
theorem DInterval_biLipschitz_of_isAbove {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) (ha1 : IsAbove G y1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ y ∈ DInterval G y0 y1, ∀ z ∈ DInterval G y0 y1, y.1 ≤ z.1 →
        (z.1 - y.1) / K ≤ y.2 - z.2 ∧ y.2 - z.2 ≤ K * (z.1 - y.1) := by
  obtain ⟨_, hy1, r1, hr1, s1, hs1, hrs1_1, hrs1_2, hy0_tri⟩ := (precOrder_def _ _ _).1 h01
  have hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2 := ⟨hrs1_1, hrs1_2⟩
  let K₀ : Set (ℝ × ℝ) := curvedTriangle G y1 r1 s1 ∩ {w | w.1 ≤ y0.1 ∧ y0.2 ≤ w.2}
  have hbox_closed : IsClosed {w : ℝ × ℝ | w.1 ≤ y0.1 ∧ y0.2 ≤ w.2} :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd)
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_curvedTriangle hG hy1 hr1 hs1 hrs1).inter_right hbox_closed
  have hK₀_dom : K₀ ⊆ domPhi G :=
    inter_subset_left.trans (curvedTriangle_subset_domPhi hG hy1 hr1 hs1 hrs1)
  have hK₀_above : ∀ w ∈ K₀, IsAbove G w := fun w hw ↦
    let hw1 := (mem_curvedTriangle_iff_of_isAbove ha1).1 hw.1
    isAbove_Icc_of_precOrder hG h01 ha1 ⟨⟨hw1.2.1, hw.2.1⟩, ⟨hw.2.2, hw1.2.2.1⟩⟩
  obtain ⟨w₀, hw₀, hw₀_max⟩ := hK₀_compact.exists_isMaxOn ⟨y0, hy0_tri, le_rfl, le_rfl⟩
    ((continuousOn_toReal_phiG_domPhi hG).mono hK₀_dom)
  let δ : ℝ := -(phiG G w₀).toReal
  have hδ_pos : 0 < δ := by
    have hlt : (phiG G w₀).toReal < 0 := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (phiG_ne_top hG.nonempty w₀)
        (ne_of_gt (mem_domPhi_iff.1 (hK₀_dom hw₀))), EReal.coe_zero]
      exact (phiG_lt_zero_iff hG).2 ((hK₀_above w₀ hw₀).not_mem hG)
    dsimp [δ]; linarith
  let M : ℝ := max (s1.1 - y1.1) (y1.2 - r1.2) + 1
  have hM_pos : 0 < M := by
    obtain ⟨hy1r1, _⟩ := isAbove_coord_lt' hG hy1.2 ha1 hr1
    dsimp [M]; linarith [le_max_left (s1.1 - y1.1) (y1.2 - r1.2), hrs1_1]
  refine ⟨M ^ 2 / δ, div_pos (sq_pos_of_pos hM_pos) hδ_pos, fun y hy z hz hyz1 ↦ ?_⟩
  rcases eq_or_ne y z with rfl | hne
  · simp
  have hby := DInterval_bounds_of_isAbove hG h01 ha1 hy
  have hy_K₀ : y ∈ K₀ :=
    ⟨mem_curvedTriangle_of_mem_DInterval_isAbove hG hy1 ha1 hr1 hs1 hrs1 hy0_tri hy,
      hby.2.1, hby.2.2.1⟩
  have hzy : precOrder G z y := by
    rcases precOrder_total_on_DInterval hG hy hz with hyz | hzy
    · obtain ⟨_, _, rz, hrz, sz, hsz, _, _, hy_in⟩ := (precOrder_def _ _ _).1 hyz
      have hbz := DInterval_bounds_of_isAbove hG h01 ha1 hz
      have hlt := (isAbove_of_mem_curvedTriangle_ne' hG (DInterval_subset_domArg_sdiff G y0 y1 hz)
        hbz.2.2.2.2.1 hrz hsz hy_in hne).1
      linarith
    · exact hzy
  obtain ⟨r, hr, s, hs, hr1_r, hrs_1, hs_s1, hr1_r2, hrs_2, hs_s12, hz_tri⟩ :
      ∃ r ∈ ArgG G y, ∃ s ∈ ArgG G y,
        r1.1 ≤ r.1 ∧ r.1 ≤ s.1 ∧ s.1 ≤ s1.1 ∧ r1.2 ≤ r.2 ∧ r.2 ≤ s.2 ∧ s.2 ≤ s1.2 ∧
          z ∈ curvedTriangle G y r s := by
    by_cases hy_eq : y = y1
    · subst hy_eq
      exact ⟨r1, hr1, s1, hs1, le_rfl, hrs1_1, le_rfl, le_rfl, hrs1_2, le_rfl,
        mem_curvedTriangle_of_mem_DInterval_isAbove hG hy1 ha1 hr1 hs1 hrs1 hy0_tri hz⟩
    · obtain ⟨_, hy_dom, r, hr, s, hs, hrs_1, hrs_2, hz_in⟩ := (precOrder_def _ _ _).1 hzy
      have hlem := lemma_26_a hG hy_dom hy1 hy_eq hr hs ⟨hrs_1, hrs_2⟩ hr1 hs1 hrs1 hy_K₀.1
      exact ⟨r, hr, s, hs, hlem.1.1, hrs_1, hlem.2.1.1, hlem.1.2, hrs_2, hlem.2.1.2, hz_in⟩
  have hphi_y : δ ≤ -(phiG G y).toReal := by
    have hm := hw₀_max hy_K₀; dsimp at hm; dsimp [δ]; linarith
  have hcost_bd : ∀ x ∈ ArgG G y, r1.2 ≤ x.2 → x.1 ≤ s1.1 →
      δ / M ≤ x.1 - y.1 ∧ δ / M ≤ y.2 - x.2 ∧ x.1 - y.1 ≤ M ∧ y.2 - x.2 ≤ M := by
    intro x hx hrx2 hxs1
    obtain ⟨hyx1, hxy2⟩ := isAbove_coord_lt' hG hby.2.2.2.2.2 hby.2.2.2.2.1 hx
    have hcost_x : (x.1 - y.1) * (y.2 - x.2) = -(phiG G y).toReal := by
      rw [(mem_ArgG_iff.1 hx).2, EReal.toReal_coe, cost_apply]; ring
    have h1M : x.1 - y.1 ≤ M := by
      dsimp [M]; linarith [le_max_left (s1.1 - y1.1) (y1.2 - r1.2), hby.1]
    have h2M : y.2 - x.2 ≤ M := by
      dsimp [M]; linarith [le_max_right (s1.1 - y1.1) (y1.2 - r1.2), hby.2.2.2.1]
    have hδ1 : δ ≤ (x.1 - y.1) * M := hphi_y.trans (hcost_x ▸
      mul_le_mul_of_nonneg_left h2M (sub_pos.2 hyx1).le)
    have hδ2 : δ ≤ M * (y.2 - x.2) := hphi_y.trans (hcost_x ▸
      mul_le_mul_of_nonneg_right h1M (sub_pos.2 hxy2).le)
    exact ⟨(div_le_iff₀ hM_pos).2 (by linarith), (div_le_iff₀ hM_pos).2 (by linarith), h1M, h2M⟩
  have hrb := hcost_bd r hr hr1_r2 (hrs_1.trans hs_s1)
  have hsb := hcost_bd s hs (hr1_r2.trans hrs_2) hs_s1
  have hz' := (mem_curvedTriangle_iff_of_isAbove hby.2.2.2.2.1).1 hz_tri
  have hz1_nn : 0 ≤ z.1 - y.1 := sub_nonneg.2 hz'.2.1
  have hz2_nn : 0 ≤ y.2 - z.2 := sub_nonneg.2 hz'.2.2.1
  have hlo : (δ / M) * (z.1 - y.1) ≤ M * (y.2 - z.2) := by
    have h1 := mul_le_mul_of_nonneg_right hsb.2.1 hz1_nn
    have h2 := mul_le_mul_of_nonneg_left hsb.2.2.1 hz2_nn
    linarith [hz'.2.2.2.2]
  have hhi : (δ / M) * (y.2 - z.2) ≤ M * (z.1 - y.1) := by
    have h1 := mul_le_mul_of_nonneg_right hrb.1 hz2_nn
    have h2 := mul_le_mul_of_nonneg_left hrb.2.2.2 hz1_nn
    linarith [hz'.2.2.2.1]
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (div_pos (sq_pos_of_pos hM_pos) hδ_pos)]
    have : δ * (z.1 - y.1) ≤ M ^ 2 * (y.2 - z.2) := by
      have hm := mul_le_mul_of_nonneg_left hlo hM_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hM_pos.ne'] at hm; linarith
    nlinarith [div_mul_cancel₀ (M ^ 2) hδ_pos.ne']
  · have : (y.2 - z.2) * δ ≤ M ^ 2 * (z.1 - y.1) := by
      have hm := mul_le_mul_of_nonneg_left hhi hM_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hM_pos.ne'] at hm; linarith
    rw [← le_div_iff₀ hδ_pos] at this
    convert this using 1; ring

/-- Uniform negative bi-Lipschitz slope bounds on `DInterval G y0 y1`. -/
theorem DInterval_biLipschitz {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ y ∈ DInterval G y0 y1, ∀ z ∈ DInterval G y0 y1, y.1 ≤ z.1 →
        (z.1 - y.1) / K ≤ y.2 - z.2 ∧ y.2 - z.2 ≤ K * (z.1 - y.1) := by
  have hy1 := ((precOrder_def _ _ _).1 h01).2.1
  rcases isAbove_or_isBelow_of_not_mem hG hy1.2 with ha1 | hb1
  · exact DInterval_biLipschitz_of_isAbove hG h01 ha1
  · obtain ⟨K, hK, hlip⟩ := DInterval_biLipschitz_of_isAbove
      (isMaximalMonotoneSet_neg_preimage' hG) ((precOrder_neg_preimage_iff hG y0 y1).2 h01)
      ((isAbove_neg_preimage_iff' hG y1).2 hb1)
    refine ⟨K, hK, fun y hy z hz hyz1 ↦ ?_⟩
    have h := hlip (-z) ((DInterval_neg_preimage_iff hG y0 y1 z).2 hz)
      (-y) ((DInterval_neg_preimage_iff hG y0 y1 y).2 hy) (by simp [hyz1])
    simpa [sub_eq_add_neg, add_comm] using h

/-- First-coordinate injectivity on `DInterval G y0 y1`. -/
theorem DInterval_fst_injOn {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) : (DInterval G y0 y1).InjOn Prod.fst := by
  obtain ⟨K, hK, hlip⟩ := DInterval_biLipschitz hG h01
  intro y hy z hz hfst
  have h1 := hlip y hy z hz hfst.le
  have h2 := hlip z hz y hy hfst.ge
  rw [hfst, sub_self, zero_div, mul_zero] at h1
  exact Prod.ext hfst (by linarith)

/-- Compactness and bi-Lipschitz decreasing graph representation of `DInterval G y0 y1` on
`Prod.fst '' DInterval G y0 y1`. -/
theorem DInterval_strict_decr_graph_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) :
    IsCompact (Prod.fst '' DInterval G y0 y1) ∧
      ∃ (K : ℝ) (h : ℝ → ℝ), 0 < K ∧
        (∀ s ∈ Prod.fst '' DInterval G y0 y1, ∀ t ∈ Prod.fst '' DInterval G y0 y1,
          s ≤ t → (t - s) / K ≤ h s - h t ∧ h s - h t ≤ K * (t - s)) ∧
        (∀ y : ℝ × ℝ, y ∈ DInterval G y0 y1 ↔
          y.1 ∈ Prod.fst '' DInterval G y0 y1 ∧ y.2 = h y.1) := by
  classical
  obtain ⟨K, hK, hlip⟩ := DInterval_biLipschitz hG h01
  have hinj := DInterval_fst_injOn hG h01
  let S : Set ℝ := Prod.fst '' DInterval G y0 y1
  let h : ℝ → ℝ := fun t ↦ if ht : t ∈ S then (Classical.choose ht).2 else 0
  have hmem (t : ℝ) (ht : t ∈ S) : (t, h t) ∈ DInterval G y0 y1 := by
    have hsp := Classical.choose_spec ht
    have heq : (t, h t) = Classical.choose ht := by
      ext <;> [exact hsp.2.symm; simp [h, ht]]
    exact heq ▸ hsp.1
  refine ⟨isCompact_fst_image_DInterval hG h01, K, h, hK,
    fun s hs t ht hst ↦ hlip (s, h s) (hmem s hs) (t, h t) (hmem t ht) hst, fun y ↦ ?_⟩
  refine ⟨fun hy ↦ ⟨⟨y, hy, rfl⟩, ?_⟩, fun ⟨hy1, hy2⟩ ↦ ?_⟩
  · exact congrArg Prod.snd (hinj hy (hmem y.1 ⟨y, hy, rfl⟩) rfl)
  · exact (Prod.ext rfl hy2 : y = (y.1, h y.1)) ▸ hmem y.1 hy1

/-! ### 3. Degenerate Line-Segment Case -/

private theorem DInterval_eq_segment_of_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y0 y1 x1 : ℝ × ℝ} (h01 : precOrder G y0 y1)
    (ha1 : IsAbove G y1) (hx1 : x1 ∈ ArgG G y1) (hseg : y0 ∈ segment ℝ y1 x1) :
    DInterval G y0 y1 = segment ℝ y0 y1 := by
  rcases eq_or_ne y0 y1 with rfl | hne
  · obtain ⟨hy0, _⟩ := (precOrder_def _ _ _).1 h01
    rw [segment_same]
    refine Set.ext fun y ↦ ⟨fun hy ↦ precOrder_antisymm hG (mem_DInterval_iff.1 hy).2.2
        (mem_DInterval_iff.1 hy).2.1, fun hy ↦ ?_⟩
    rw [mem_singleton_iff] at hy; subst hy
    exact mem_DInterval_iff.2 ⟨hy0, precOrder_refl hG hy0, precOrder_refl hG hy0⟩
  obtain ⟨hy0, hy1, _⟩ := (precOrder_def _ _ _).1 h01
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, hy0_eq⟩ := segment_symm ℝ y1 x1 ▸ hseg
  have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀ fun h ↦ hne <| by
    rw [← h, zero_smul, zero_add, show b₀ = 1 by linarith, one_smul] at hy0_eq; exact hy0_eq.symm
  have hb₀_pos : 0 < b₀ := lt_of_le_of_ne hb₀ fun h ↦ hy0.2 <| by
    rw [← h, zero_smul, add_zero, show a₀ = 1 by linarith, one_smul] at hy0_eq
    exact hy0_eq ▸ (mem_ArgG_iff.1 hx1).1
  refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · have hy_tri := mem_curvedTriangle_of_mem_DInterval_isAbove hG hy1 ha1 hx1 hx1 ⟨le_rfl, le_rfl⟩
      ((curvedTriangle_eq_segment hG hy1 hx1).symm ▸ segment_symm ℝ y1 x1 ▸ hseg) hy
    rw [curvedTriangle_eq_segment hG hy1 hx1] at hy_tri
    obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hy_tri
    have hby := DInterval_bounds_of_isAbove hG h01 ha1 hy
    obtain ⟨hy1x1, _⟩ := isAbove_coord_lt' hG hy1.2 ha1 hx1
    have ha_eq : a = 1 - b := by linarith
    have hb₀_eq : b₀ = 1 - a₀ := by linarith
    have hy1_expr : y.1 = (1 - b) * x1.1 + b * y1.1 := by rw [← hy_eq, ha_eq]; simp
    have hy01_expr : y0.1 = a₀ * x1.1 + (1 - a₀) * y1.1 := by rw [← hy0_eq, hb₀_eq]; simp
    have hb₀_le : b₀ ≤ b := by nlinarith
    let u : ℝ := (b - b₀) / a₀
    refine ⟨1 - u, u, sub_nonneg.2 ((div_le_one ha₀_pos).2 (by linarith)),
      div_nonneg (sub_nonneg.2 hb₀_le) ha₀_pos.le, by ring, ?_⟩
    rw [← hy0_eq, ← hy_eq]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, u, ha_eq, hb₀_eq] <;> field_simp [ha₀_pos.ne'] <;> ring
  · rcases eq_or_ne y y0 with rfl | hy0_ne
    · exact mem_DInterval_iff.2 ⟨hy0, precOrder_refl hG hy0, h01⟩
    rcases eq_or_ne y y1 with rfl | hy1_ne
    · exact mem_DInterval_iff.2 ⟨hy1, h01, precOrder_refl hG hy1⟩
    obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hy
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ hy1_ne <| by
      rw [← h, zero_smul, zero_add, show b = 1 by linarith, one_smul] at hy_eq; exact hy_eq.symm
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦ hy0_ne <| by
      rw [← h, zero_smul, add_zero, show a = 1 by linarith, one_smul] at hy_eq; exact hy_eq.symm
    let c : ℝ := a * b₀ + b
    have hc_pos : 0 < c := by positivity
    have hy_open1 : y ∈ openSegment ℝ x1 y1 := ⟨a * a₀, c, mul_pos ha_pos ha₀_pos, hc_pos,
      by dsimp [c]; linear_combination a * hab₀ + hab,
      by rw [← hy_eq, ← hy0_eq]; simp [c, smul_add, smul_smul, add_assoc, add_smul]⟩
    have hy0_openy : y0 ∈ openSegment ℝ x1 y := by
      have hc_gt : b₀ < c := by dsimp [c]; nlinarith [mul_pos hb_pos ha₀_pos]
      have ha₀_eq : a₀ = 1 - b₀ := by linarith
      have ha_eq : a = 1 - b := by linarith
      refine ⟨1 - b₀ / c, b₀ / c, sub_pos.2 ((div_lt_one hc_pos).2 hc_gt),
        div_pos hb₀_pos hc_pos, by ring, ?_⟩
      rw [← hy_eq, ← hy0_eq]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [hc_pos.ne'] <;> dsimp [c] <;>
        rw [ha₀_eq, ha_eq] <;> ring
    have hy_grad : y ∈ domGradPhi G := (lemma_22 hG hy1 hx1).1 hy_open1
    have hdc : DcPhi G y = x1 := ((lemma_22 hG hy1 hx1).2 y hy_open1).1
    have hyG : y ∉ G := fun hm ↦ by
      obtain ⟨_, _, h2, _, hlt⟩ := (lemma_22 hG hy1 hx1).2 y hy_open1
      rw [(phiG_eq_zero_iff hG).2 hm, EReal.toReal_zero, div_zero] at h2; linarith
    have hx1_y : x1 ∈ ArgG G y := by
      rw [lemma_24 hG ⟨hy_grad, hyG⟩, hdc]; rfl
    have hy_dom : y ∈ domArg G \ G := ⟨mem_domArg_iff.2 ⟨x1, hx1_y⟩, hyG⟩
    exact mem_DInterval_iff.2 ⟨hy_dom,
      (precOrder_def _ _ _).2 ⟨hy0, hy_dom, x1, hx1_y, x1, hx1_y, le_rfl, le_rfl,
        (curvedTriangle_eq_segment hG hy_dom hx1_y).symm ▸
          openSegment_subset_segment ℝ x1 y hy0_openy⟩,
      (precOrder_def _ _ _).2 ⟨hy_dom, hy1, x1, hx1, x1, hx1, le_rfl, le_rfl,
        (curvedTriangle_eq_segment hG hy1 hx1).symm ▸
          openSegment_subset_segment ℝ x1 y1 hy_open1⟩⟩

/-- In the degenerate case where $y^0 \in L(y^1, x^1)$ for some $x^1 \in \mathrm{Arg}_G(y^1)$,
the order interval `DInterval G y0 y1` coincides with the line segment $L(y^0, y^1)$. -/
theorem DInterval_eq_segment_of_mem_segment {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 x1 : ℝ × ℝ} (h01 : precOrder G y0 y1) (hx1 : x1 ∈ ArgG G y1)
    (hseg : y0 ∈ segment ℝ y1 x1) : DInterval G y0 y1 = segment ℝ y0 y1 := by
  have hy1 := ((precOrder_def _ _ _).1 h01).2.1
  rcases isAbove_or_isBelow_of_not_mem hG hy1.2 with ha1 | hb1
  · exact DInterval_eq_segment_of_isAbove hG h01 ha1 hx1 hseg
  · let G' := (fun x : ℝ × ℝ ↦ -x) ⁻¹' G
    have hx1' : -x1 ∈ ArgG G' (-y1) := by
      have hphi : phiG G' (-y1) = phiG G y1 := le_antisymm
        (le_phiG_iff.2 fun x hx ↦ (phiG_le_cost (x := -x) (by simpa [G'] using hx)).trans_eq
          (congrArg _ (by simp [cost_apply]; ring)))
        (le_phiG_iff.2 fun x hx ↦ (phiG_le_cost (x := -x) (by simpa [G'] using hx)).trans_eq
          (congrArg _ (by simp [cost_apply]; ring)))
      refine mem_ArgG_iff.2 ⟨by simpa [G'] using (mem_ArgG_iff.1 hx1).1, ?_⟩
      rw [hphi, (mem_ArgG_iff.1 hx1).2]; exact congrArg _ (by simp [cost_apply]; ring)
    have hseg' : -y0 ∈ segment ℝ (-y1) (-x1) := by
      obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
      exact ⟨a, b, ha, hb, hab, by rw [smul_neg, smul_neg, ← neg_add, h]⟩
    have heq := DInterval_eq_segment_of_isAbove (isMaximalMonotoneSet_neg_preimage' hG)
      ((precOrder_neg_preimage_iff hG y0 y1).2 h01) ((isAbove_neg_preimage_iff' hG y1).2 hb1)
      hx1' hseg'
    ext y; rw [← DInterval_neg_preimage_iff hG y0 y1 y, heq]
    exact ⟨fun ⟨a, b, ha, hb, hab, h⟩ ↦ ⟨a, b, ha, hb, hab, by
        rw [smul_neg, smul_neg, ← neg_add] at h; exact neg_inj.1 h⟩,
      fun ⟨a, b, ha, hb, hab, h⟩ ↦ ⟨a, b, ha, hb, hab, by
        rw [smul_neg, smul_neg, ← neg_add, h]⟩⟩

private theorem segment_mem_DClass_of_lt {p q : ℝ × ℝ} (h1 : p.1 < q.1) (h2 : q.2 < p.2) :
    segment ℝ p q ∈ DClass := by
  let m : ℝ := (p.2 - q.2) / (q.1 - p.1)
  have hm : 0 < m := div_pos (sub_pos.2 h2) (sub_pos.2 h1)
  let K : ℝ := max m m⁻¹
  have hK : 0 < K := lt_of_lt_of_le hm (le_max_left _ _)
  let h : ℝ → ℝ := fun t ↦ p.2 - m * (t - p.1)
  rw [mem_DClass_iff, isBiLipschitzDecGraph_def]
  refine ⟨p.1, q.1, K, h, h1.le, hK, fun s t _ hst _ ↦ ?_, Set.ext fun z ↦ ?_⟩
  · have hdiff : h s - h t = m * (t - s) := by dsimp [h]; ring
    rw [hdiff]
    refine ⟨?_, mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hst)⟩
    rw [div_le_iff₀ hK]
    calc t - s = m⁻¹ * (m * (t - s)) := by field_simp [hm.ne']
      _ ≤ K * (m * (t - s)) := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg hm.le (sub_nonneg.2 hst))
      _ = m * (t - s) * K := mul_comm _ _
  · constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      refine ⟨p.1 + b * (q.1 - p.1),
        ⟨by nlinarith [sub_pos.2 h1], by nlinarith [sub_pos.2 h1]⟩, Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha_eq]; ring
      · simp only [h, Prod.snd_add, Prod.smul_snd, smul_eq_mul, m, ha_eq]
        field_simp [(sub_pos.2 h1).ne']; ring
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      let u : ℝ := (t - p.1) / (q.1 - p.1)
      refine ⟨1 - u, u, sub_nonneg.2 ((div_le_one (sub_pos.2 h1)).2 (by linarith)),
        div_nonneg (sub_nonneg.2 ht1) (sub_pos.2 h1).le, by ring, ?_⟩
      ext <;> simp only [h, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, u, m] <;> field_simp [(sub_pos.2 h1).ne'] <;> ring

/-- In the degenerate segment case `y0 ∈ segment ℝ y1 x1` for `x1 ∈ ArgG G y1`,
`DInterval G y0 y1` belongs to `DClass`. -/
theorem DInterval_mem_DClass_of_mem_segment {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 x1 : ℝ × ℝ} (h01 : precOrder G y0 y1) (hx1 : x1 ∈ ArgG G y1)
    (hseg : y0 ∈ segment ℝ y1 x1) : DInterval G y0 y1 ∈ DClass := by
  rw [DInterval_eq_segment_of_mem_segment hG h01 hx1 hseg]
  rcases eq_or_ne y0 y1 with rfl | hne
  · simpa [segment_same] using singleton_mem_DClass y0
  obtain ⟨K, hK, hlip⟩ := DInterval_biLipschitz hG h01
  have hy0_mem : y0 ∈ DInterval G y0 y1 := mem_DInterval_iff.2
    ⟨((precOrder_def _ _ _).1 h01).1, precOrder_refl hG ((precOrder_def _ _ _).1 h01).1, h01⟩
  have hy1_mem : y1 ∈ DInterval G y0 y1 := mem_DInterval_iff.2
    ⟨((precOrder_def _ _ _).1 h01).2.1, h01, precOrder_refl hG ((precOrder_def _ _ _).1 h01).2.1⟩
  have hfne : y0.1 ≠ y1.1 := fun h ↦ hne (DInterval_fst_injOn hG h01 hy0_mem hy1_mem h)
  rcases lt_or_gt_of_ne hfne with hlt | hgt
  · have hs := (hlip y0 hy0_mem y1 hy1_mem hlt.le).1
    exact segment_mem_DClass_of_lt hlt (by linarith [div_pos (sub_pos.2 hlt) hK])
  · have hs := (hlip y1 hy1_mem y0 hy0_mem hgt.le).1
    rw [segment_symm]
    exact segment_mem_DClass_of_lt hgt (by linarith [div_pos (sub_pos.2 hgt) hK])

end Papers.arxiv_1906_03309
