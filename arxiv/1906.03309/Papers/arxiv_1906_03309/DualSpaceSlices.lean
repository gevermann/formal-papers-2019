module

public import Papers.arxiv_1906_03309.DualSpaceInterval

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Monotone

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
# Slice Decomposition, Countable $\mathcal{D}$-Cover, and Two-Point Map (`arXiv:1906.03309`)

Formalizes the second half of Appendix B Part 3 (`\label{th:10}`, `\label{lem:28}`,
`\label{lem:29}`, `Kyle-one-period.tex:2449-2466, 2646-2727`) of Kramkov–Xu (arXiv:1906.03309):
- Multi-argument set `DMulti G` (`\eqref{eq:37}`) and triple-argument set `Arg3Set G`.
- Countable `DInterval` and `DClass` coverings of `DMulti G` (`lemma_28`, `lemma_28_DClass`)
  via rational Minty chains, avoiding the paper's gap in `\widehat{D}(\varepsilon)` when minimal
  elements fail to exist.
- Structural exception-set decomposition `theorem_10` (`\eqref{eq:36}`).
- Counterexample `lemma_29_literal_false` for vertical-line `G` where `S \cap G` is uncountable,
  and sharp repair `lemma_29` on `domArg G \ G` with Borel selections `g₁, g₂`.
- Measurability lemmas `measurableSet_DInterval`, `measurableSet_DMulti`, `measurableSet_domArg`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_1906_03309

/-! ### 0. Internal Monotonicity and Reflection Helpers -/

private theorem mono_cost'''' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {r s : ℝ × ℝ}
    (hr : r ∈ G) (hs : s ∈ G) : 0 ≤ cost r s :=
  (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1 r hr s hs

private theorem monotone_pair_order''' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {a b : ℝ × ℝ} (ha : a ∈ G) (hb : b ∈ G) :
    (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2) := by
  have hc := mono_cost'''' hG ha hb; rw [cost_apply] at hc
  rcases le_or_gt a.1 b.1 with h1 | h1 <;> rcases le_or_gt a.2 b.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with h1e | _ <;> [exact Or.inr ⟨h1e.ge, h2.le⟩; nlinarith]
  · rcases eq_or_lt_of_le h2 with h2e | _ <;> [exact Or.inr ⟨h1.le, h2e.ge⟩; nlinarith]
  · exact Or.inr ⟨h1.le, h2.le⟩

private theorem isMaximalMonotoneSet_neg_preimage_sl {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : IsMaximalMonotoneSet ((fun x ↦ -x) ⁻¹' G) :=
  (isMaximalMonotoneSet_iff_pointwise _).2
    ⟨(isMonotoneSet_def _).2 fun _ hr _ hs ↦
      (mono_cost'''' hG hr hs).trans_eq (by simp [cost_apply]; ring),
     fun z hz ↦ ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (-z) fun r hr ↦
      (hz (-r) (by simpa using hr)).trans_eq (by simp [cost_apply]; ring)⟩

private theorem isAbove_neg_preimage_iff_sl {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y : ℝ × ℝ) : IsAbove ((fun x ↦ -x) ⁻¹' G) (-y) ↔ IsBelow G y := by
  rw [isAbove_iff_exists (isMaximalMonotoneSet_neg_preimage_sl hG), isBelow_iff_exists hG]
  exact ⟨fun ⟨z, hz, h1, h2⟩ ↦ ⟨-z, hz, by
      simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩⟩,
    fun ⟨z, hz, h1, h2⟩ ↦ ⟨-z, by simpa using hz, by simp [h1], by simp [h2]⟩⟩

/-! ### 1. Multi-Argument and Triple-Argument Sets -/

/-- Set $D$ of points $y \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$ where $\mathrm{Arg}_G(y)$
contains at least two points (`\eqref{eq:37}`). -/
def DMulti (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y ∈ domArg G \ G | (ArgG G y).Nontrivial}

theorem DMulti_def (G : Set (ℝ × ℝ)) :
    DMulti G = {y ∈ domArg G \ G | (ArgG G y).Nontrivial} := (rfl)

@[simp] theorem mem_DMulti_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ DMulti G ↔ y ∈ domArg G \ G ∧ (ArgG G y).Nontrivial := Iff.rfl

theorem DMulti_subset_domArg_sdiff (G : Set (ℝ × ℝ)) :
    DMulti G ⊆ domArg G \ G := fun _ hy ↦ hy.1

/-- Set $S \cap (\mathrm{dom}\,\mathrm{Arg}_G \setminus G)$ where $\mathrm{Arg}_G(y)$ contains at
least three distinct points (sharp domain for `\label{lem:29}`). -/
def Arg3Set (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y ∈ domArg G \ G |
    ∃ x1 ∈ ArgG G y, ∃ x2 ∈ ArgG G y, ∃ x3 ∈ ArgG G y, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3}

theorem Arg3Set_def (G : Set (ℝ × ℝ)) :
    Arg3Set G = {y ∈ domArg G \ G |
      ∃ x1 ∈ ArgG G y, ∃ x2 ∈ ArgG G y, ∃ x3 ∈ ArgG G y, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3} :=
  (rfl)

@[simp] theorem mem_Arg3Set_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ Arg3Set G ↔ y ∈ domArg G \ G ∧
      ∃ x1 ∈ ArgG G y, ∃ x2 ∈ ArgG G y, ∃ x3 ∈ ArgG G y, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 :=
  Iff.rfl

theorem Arg3Set_subset_DMulti (G : Set (ℝ × ℝ)) : Arg3Set G ⊆ DMulti G :=
  fun _ ⟨hy, x1, hx1, x2, hx2, _, _, h12, _⟩ ↦ ⟨hy, x1, hx1, x2, hx2, h12⟩

theorem DMulti_of_precOrder {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {u y : ℝ × ℝ}
    (hu : u ∈ DMulti G) (huy : precOrder G u y) : y ∈ DMulti G := by
  rcases eq_or_ne u y with rfl | hne; · exact hu
  obtain ⟨a, ha, b, hb, hab⟩ := hu.2
  obtain ⟨r_u, hr_u, s_u, hs_u, hrs_u, hne_u⟩ :
      ∃ r ∈ ArgG G u, ∃ s ∈ ArgG G u, (r.1 ≤ s.1 ∧ r.2 ≤ s.2) ∧ r ≠ s :=
    (monotone_pair_order''' hG (mem_ArgG_iff.1 ha).1 (mem_ArgG_iff.1 hb).1).elim
      (fun h ↦ ⟨a, ha, b, hb, h, hab⟩) fun h ↦ ⟨b, hb, a, ha, h, hab.symm⟩
  obtain ⟨_, hy, r_y, hr_y, s_y, hs_y, h1, h2, hmem⟩ := (precOrder_def _ _ _).1 huy
  have hlem := lemma_26_a hG hu.1 hy hne hr_u hs_u hrs_u hr_y hs_y ⟨h1, h2⟩ hmem
  refine ⟨hy, r_y, hr_y, s_y, hs_y, fun heq ↦ hne_u (Prod.ext ?_ ?_)⟩ <;>
    linarith [hlem.1.1, hlem.1.2, hlem.2.1.1, hlem.2.1.2, hrs_u.1, hrs_u.2,
      congrArg Prod.fst heq, congrArg Prod.snd heq]

theorem DInterval_subset_DMulti {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {u v : ℝ × ℝ} (hu : u ∈ DMulti G) : DInterval G u v ⊆ DMulti G :=
  fun _ hy ↦ DMulti_of_precOrder hG hu (mem_DInterval_iff.1 hy).2.1

/-! ### 2. Countable $\mathcal{D}$-Cover of `DMulti G` (`\label{lem:28}`) -/

private def CAbove (G : Set (ℝ × ℝ)) (q : ℚ) : Set (ℝ × ℝ) :=
  {y ∈ DMulti G | IsAbove G y ∧ ∃ r ∈ ArgG G y, ∃ s ∈ ArgG G y,
    r.1 ≤ s.1 ∧ r.2 ≤ s.2 ∧ r.1 + r.2 < (q : ℝ) ∧ (q : ℝ) < s.1 + s.2}

private def CBelow (G : Set (ℝ × ℝ)) (q : ℚ) : Set (ℝ × ℝ) :=
  {y ∈ DMulti G | IsBelow G y ∧ ∃ r ∈ ArgG G y, ∃ s ∈ ArgG G y,
    r.1 ≤ s.1 ∧ r.2 ≤ s.2 ∧ r.1 + r.2 < (q : ℝ) ∧ (q : ℝ) < s.1 + s.2}

private theorem minty_mem_curvedTriangle_of_rat_btwn {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y r s : ℝ × ℝ} {q : ℚ} (hy : y ∈ domArg G \ G)
    (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y) (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2)
    (hq1 : r.1 + r.2 < (q : ℝ)) (hq2 : (q : ℝ) < s.1 + s.2) :
    (mintyLeft G (q : ℝ), mintyRight G (q : ℝ)) ∈ curvedTriangle G y r s := by
  let g := (mintyLeft G (q : ℝ), mintyRight G (q : ℝ))
  have hgG : g ∈ G := hG.minty_mem (q : ℝ)
  have hg_sum : g.1 + g.2 = (q : ℝ) := mintyLeft_add_mintyRight G (q : ℝ)
  have hrg : r.1 ≤ g.1 ∧ r.2 ≤ g.2 :=
    (monotone_pair_order''' hG (mem_ArgG_iff.1 hr).1 hgG).elim id fun ⟨h1, h2⟩ ↦ by linarith
  have hgs : g.1 ≤ s.1 ∧ g.2 ≤ s.2 :=
    (monotone_pair_order''' hG hgG (mem_ArgG_iff.1 hs).1).elim id fun ⟨h1, h2⟩ ↦ by linarith
  exact ((Set.ext_iff.1 (curvedTriangle_inter_G hG hy hr hs hrs) g).2
    ⟨hgG, hrg.1, hgs.1, hrg.2, hgs.2⟩).1

private theorem precOrder_total_of_sameSide_rat_btwn {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y0 y1 : ℝ × ℝ} {q : ℚ}
    (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G)
    (hside : (IsAbove G y0 ∧ IsAbove G y1) ∨ (IsBelow G y0 ∧ IsBelow G y1))
    (h0 : ∃ r ∈ ArgG G y0, ∃ s ∈ ArgG G y0,
      r.1 ≤ s.1 ∧ r.2 ≤ s.2 ∧ r.1 + r.2 < (q : ℝ) ∧ (q : ℝ) < s.1 + s.2)
    (h1 : ∃ r ∈ ArgG G y1, ∃ s ∈ ArgG G y1,
      r.1 ≤ s.1 ∧ r.2 ≤ s.2 ∧ r.1 + r.2 < (q : ℝ) ∧ (q : ℝ) < s.1 + s.2) :
    precOrder G y0 y1 ∨ precOrder G y1 y0 := by
  rcases eq_or_ne y0 y1 with rfl | hne; · exact Or.inl (precOrder_refl hG hy0)
  obtain ⟨r0, hr0, s0, hs0, hrs0_1, hrs0_2, h0a, h0b⟩ := h0
  obtain ⟨r1, hr1, s1, hs1, hrs1_1, hrs1_2, h1a, h1b⟩ := h1
  by_cases hy0_in : y0 ∈ curvedTriangle G y1 r1 s1
  · exact Or.inl ((precOrder_def _ _ _).2 ⟨hy0, hy1, r1, hr1, s1, hs1, hrs1_1, hrs1_2, hy0_in⟩)
  by_cases hy1_in : y1 ∈ curvedTriangle G y0 r0 s0
  · exact Or.inr ((precOrder_def _ _ _).2 ⟨hy1, hy0, r0, hr0, s0, hs0, hrs0_1, hrs0_2, hy1_in⟩)
  exfalso
  let g := (mintyLeft G (q : ℝ), mintyRight G (q : ℝ))
  have hg0 := minty_mem_curvedTriangle_of_rat_btwn hG hy0 hr0 hs0 ⟨hrs0_1, hrs0_2⟩ h0a h0b
  have hg1 := minty_mem_curvedTriangle_of_rat_btwn hG hy1 hr1 hs1 ⟨hrs1_1, hrs1_2⟩ h1a h1b
  have hsub := (lemma_26_b hG hy0 hy1 hne hr0 hs0 ⟨hrs0_1, hrs0_2⟩ hr1 hs1 ⟨hrs1_1, hrs1_2⟩
    hside hy0_in hy1_in).2 g ⟨hg0, hg1⟩
  have hg_sum : g.1 + g.2 = (q : ℝ) := mintyLeft_add_mintyRight G (q : ℝ)
  rcases hsub with ⟨hrg, _⟩ | ⟨_, hrg⟩ <;> [rw [hrg] at hg_sum; rw [hrg] at hg_sum] <;> linarith

private theorem exists_countable_DInterval_cover_of_chain_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {C : Set (ℝ × ℝ)} (hC_dom : C ⊆ domArg G \ G)
    (hC_abv : ∀ y ∈ C, IsAbove G y)
    (hC_chain : ∀ a ∈ C, ∀ b ∈ C, precOrder G a b ∨ precOrder G b a) :
    ∃ S : Set ((ℝ × ℝ) × (ℝ × ℝ)), S.Countable ∧
      (∀ p ∈ S, p.1 ∈ C ∧ p.2 ∈ C ∧ precOrder G p.1 p.2) ∧
      C ⊆ ⋃ p ∈ S, DInterval G p.1 p.2 := by
  classical
  have hord : ∀ u ∈ C, ∀ v ∈ C, v.1 ≤ u.1 → precOrder G u v := fun u hu v hv hvu1 ↦ by
    refine (hC_chain u hu v hv).elim id fun hvu ↦ ?_
    have hv_mem : v ∈ DInterval G v u :=
      mem_DInterval_iff.2 ⟨hC_dom hv, precOrder_refl hG (hC_dom hv), hvu⟩
    have hu_mem : u ∈ DInterval G v u :=
      mem_DInterval_iff.2 ⟨hC_dom hu, hvu, precOrder_refl hG (hC_dom hu)⟩
    have huv1 := (DInterval_bounds_of_isAbove hG hvu (hC_abv u hu) hv_mem).1
    have heq : v = u := DInterval_fst_injOn hG hvu hv_mem hu_mem (le_antisymm hvu1 huv1)
    subst heq; exact precOrder_refl hG (hC_dom hv)
  let V : Set (ℝ × ℝ) :=
    (⋃ h : ∃ m ∈ C, ∀ z ∈ C, m.1 ≤ z.1, {h.choose}) ∪
      ⋃ (q : ℚ) (h : ∃ z ∈ C, z.1 ≤ (q : ℝ)), {h.choose}
  let U : Set (ℝ × ℝ) :=
    (⋃ h : ∃ m ∈ C, ∀ z ∈ C, z.1 ≤ m.1, {h.choose}) ∪
      ⋃ (q : ℚ) (h : ∃ z ∈ C, (q : ℝ) ≤ z.1), {h.choose}
  have hV_cnt : V.Countable := (countable_iUnion fun _ ↦ countable_singleton _).union
    (countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ countable_singleton _)
  have hU_cnt : U.Countable := (countable_iUnion fun _ ↦ countable_singleton _).union
    (countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ countable_singleton _)
  have hV_sub : V ⊆ C := fun v hv ↦ by
    rcases mem_union _ _ _ |>.1 hv with hv | hv
    · obtain ⟨h, rfl⟩ := mem_iUnion.1 hv; exact h.choose_spec.1
    · obtain ⟨q, h, rfl⟩ := mem_iUnion₂.1 hv; exact h.choose_spec.1
  have hU_sub : U ⊆ C := fun u hu ↦ by
    rcases mem_union _ _ _ |>.1 hu with hu | hu
    · obtain ⟨h, rfl⟩ := mem_iUnion.1 hu; exact h.choose_spec.1
    · obtain ⟨q, h, rfl⟩ := mem_iUnion₂.1 hu; exact h.choose_spec.1
  have hV_ex : ∀ y ∈ C, ∃ v ∈ V, v.1 ≤ y.1 := fun y hy ↦ by
    by_cases h : ∃ m ∈ C, ∀ z ∈ C, m.1 ≤ z.1
    · exact ⟨h.choose, Or.inl (mem_iUnion.2 ⟨h, rfl⟩), h.choose_spec.2 y hy⟩
    · push Not at h; obtain ⟨z, hz, hzy⟩ := h y hy
      obtain ⟨q, hzq, hqy⟩ := exists_rat_btwn hzy
      have hqz : ∃ w ∈ C, w.1 ≤ (q : ℝ) := ⟨z, hz, hzq.le⟩
      exact ⟨hqz.choose, Or.inr (mem_iUnion₂.2 ⟨q, hqz, rfl⟩), hqz.choose_spec.2.trans hqy.le⟩
  have hU_ex : ∀ y ∈ C, ∃ u ∈ U, y.1 ≤ u.1 := fun y hy ↦ by
    by_cases h : ∃ m ∈ C, ∀ z ∈ C, z.1 ≤ m.1
    · exact ⟨h.choose, Or.inl (mem_iUnion.2 ⟨h, rfl⟩), h.choose_spec.2 y hy⟩
    · push Not at h; obtain ⟨z, hz, hyz⟩ := h y hy
      obtain ⟨q, hyq, hqz⟩ := exists_rat_btwn hyz
      have hqz' : ∃ w ∈ C, (q : ℝ) ≤ w.1 := ⟨z, hz, hqz.le⟩
      exact ⟨hqz'.choose, Or.inr (mem_iUnion₂.2 ⟨q, hqz', rfl⟩), hyq.le.trans hqz'.choose_spec.2⟩
  refine ⟨{p ∈ U ×ˢ V | precOrder G p.1 p.2}, (hU_cnt.prod hV_cnt).mono fun _ hp ↦ hp.1,
    fun p hp ↦ ⟨hU_sub hp.1.1, hV_sub hp.1.2, hp.2⟩, fun y hy ↦ ?_⟩
  obtain ⟨u, huU, hyu⟩ := hU_ex y hy
  obtain ⟨v, hvV, hvy⟩ := hV_ex y hy
  have huy := hord u (hU_sub huU) y hy hyu
  have hyv := hord y hy v (hV_sub hvV) hvy
  exact mem_iUnion₂.2 ⟨(u, v), ⟨⟨huU, hvV⟩, precOrder_trans hG huy hyv⟩,
    mem_DInterval_iff.2 ⟨hC_dom hy, huy, hyv⟩⟩

private theorem exists_countable_DInterval_cover_of_chain_isBelow {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {C : Set (ℝ × ℝ)} (hC_dom : C ⊆ domArg G \ G)
    (hC_blw : ∀ y ∈ C, IsBelow G y)
    (hC_chain : ∀ a ∈ C, ∀ b ∈ C, precOrder G a b ∨ precOrder G b a) :
    ∃ S : Set ((ℝ × ℝ) × (ℝ × ℝ)), S.Countable ∧
      (∀ p ∈ S, p.1 ∈ C ∧ p.2 ∈ C ∧ precOrder G p.1 p.2) ∧
      C ⊆ ⋃ p ∈ S, DInterval G p.1 p.2 := by
  let G' := (fun x : ℝ × ℝ ↦ -x) ⁻¹' G
  let C' := (fun x : ℝ × ℝ ↦ -x) ⁻¹' C
  have hG' := isMaximalMonotoneSet_neg_preimage_sl hG
  have hC'_dom : C' ⊆ domArg G' \ G' := fun y hy ↦ by
    have h0 := (precOrder_neg_preimage_iff hG (-y) (-y)).2 (precOrder_refl hG (hC_dom hy))
    rw [neg_neg] at h0
    exact ((precOrder_def _ _ _).1 h0).1
  have hC'_abv : ∀ y ∈ C', IsAbove G' y := fun y hy ↦ by
    have h0 := (isAbove_neg_preimage_iff_sl hG (-y)).2 (hC_blw (-y) hy)
    rwa [neg_neg] at h0
  have hC'_chain : ∀ a ∈ C', ∀ b ∈ C', precOrder G' a b ∨ precOrder G' b a := fun a ha b hb ↦ by
    have h1 := precOrder_neg_preimage_iff hG (-a) (-b)
    have h2 := precOrder_neg_preimage_iff hG (-b) (-a)
    rw [neg_neg, neg_neg] at h1 h2; rw [h1, h2]; exact hC_chain (-a) ha (-b) hb
  obtain ⟨S', hS'_cnt, hS'_prop, hS'_cov⟩ :=
    exists_countable_DInterval_cover_of_chain_isAbove hG' hC'_dom hC'_abv hC'_chain
  refine ⟨(fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (-p.1, -p.2)) '' S', hS'_cnt.image _, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2, hp12⟩ := hS'_prop p hp
    exact ⟨hp1, hp2, (precOrder_neg_preimage_iff hG (-p.1) (-p.2)).1
      (by simpa [neg_neg] using hp12)⟩
  · intro y hy
    obtain ⟨p, hp, hpy⟩ := mem_iUnion₂.1 (hS'_cov (show -y ∈ C' from by simpa [C'] using hy))
    exact mem_iUnion₂.2 ⟨(-p.1, -p.2), ⟨p, hp, rfl⟩,
      (DInterval_neg_preimage_iff hG (-p.1) (-p.2) y).1 (by simpa [neg_neg] using hpy)⟩

private theorem exists_countable_DInterval_cover_DMulti {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) :
    ∃ P : Set ((ℝ × ℝ) × (ℝ × ℝ)), P.Countable ∧
      (∀ p ∈ P, p.1 ∈ DMulti G ∧ p.2 ∈ DMulti G ∧ precOrder G p.1 p.2) ∧
      DMulti G = ⋃ p ∈ P, DInterval G p.1 p.2 := by
  have hA : ∀ q : ℚ, ∃ S : Set ((ℝ × ℝ) × (ℝ × ℝ)), S.Countable ∧
      (∀ p ∈ S, p.1 ∈ CAbove G q ∧ p.2 ∈ CAbove G q ∧ precOrder G p.1 p.2) ∧
      CAbove G q ⊆ ⋃ p ∈ S, DInterval G p.1 p.2 := fun q ↦
    exists_countable_DInterval_cover_of_chain_isAbove hG (fun _ h ↦ h.1.1) (fun _ h ↦ h.2.1)
      fun a ha b hb ↦ precOrder_total_of_sameSide_rat_btwn hG ha.1.1 hb.1.1
        (Or.inl ⟨ha.2.1, hb.2.1⟩) ha.2.2 hb.2.2
  have hB : ∀ q : ℚ, ∃ S : Set ((ℝ × ℝ) × (ℝ × ℝ)), S.Countable ∧
      (∀ p ∈ S, p.1 ∈ CBelow G q ∧ p.2 ∈ CBelow G q ∧ precOrder G p.1 p.2) ∧
      CBelow G q ⊆ ⋃ p ∈ S, DInterval G p.1 p.2 := fun q ↦
    exists_countable_DInterval_cover_of_chain_isBelow hG (fun _ h ↦ h.1.1) (fun _ h ↦ h.2.1)
      fun a ha b hb ↦ precOrder_total_of_sameSide_rat_btwn hG ha.1.1 hb.1.1
        (Or.inr ⟨ha.2.1, hb.2.1⟩) ha.2.2 hb.2.2
  choose SA hSA_cnt hSA_prop hSA_cov using hA
  choose SB hSB_cnt hSB_prop hSB_cov using hB
  refine ⟨(⋃ q : ℚ, SA q) ∪ (⋃ q : ℚ, SB q),
    (countable_iUnion hSA_cnt).union (countable_iUnion hSB_cnt), ?_, ?_⟩
  · rintro p (hp | hp)
    · obtain ⟨q, hqp⟩ := mem_iUnion.1 hp; obtain ⟨h1, h2, h3⟩ := hSA_prop q p hqp
      exact ⟨h1.1, h2.1, h3⟩
    · obtain ⟨q, hqp⟩ := mem_iUnion.1 hp; obtain ⟨h1, h2, h3⟩ := hSB_prop q p hqp
      exact ⟨h1.1, h2.1, h3⟩
  · refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun p hp ↦ ?_)
    · obtain ⟨a, ha, b, hb, hab⟩ := hy.2
      obtain ⟨r, hr, s, hs, hrs, hne⟩ :
          ∃ r ∈ ArgG G y, ∃ s ∈ ArgG G y, (r.1 ≤ s.1 ∧ r.2 ≤ s.2) ∧ r ≠ s :=
        (monotone_pair_order''' hG (mem_ArgG_iff.1 ha).1 (mem_ArgG_iff.1 hb).1).elim
          (fun h ↦ ⟨a, ha, b, hb, h, hab⟩) fun h ↦ ⟨b, hb, a, ha, h, hab.symm⟩
      have hsum : r.1 + r.2 < s.1 + s.2 := lt_of_le_of_ne (add_le_add hrs.1 hrs.2) fun h ↦ hne
        (Prod.ext (by linarith [hrs.1, hrs.2]) (by linarith [hrs.1, hrs.2]))
      obtain ⟨q, hqr, hqs⟩ := exists_rat_btwn hsum
      rcases isAbove_or_isBelow_of_not_mem hG hy.1.2 with ha' | hb'
      · obtain ⟨p, hp, hpy⟩ := mem_iUnion₂.1 (hSA_cov q ⟨hy, ha', r, hr, s, hs, hrs.1, hrs.2,
          hqr, hqs⟩)
        exact mem_iUnion₂.2 ⟨p, Or.inl (mem_iUnion.2 ⟨q, hp⟩), hpy⟩
      · obtain ⟨p, hp, hpy⟩ := mem_iUnion₂.1 (hSB_cov q ⟨hy, hb', r, hr, s, hs, hrs.1, hrs.2,
          hqr, hqs⟩)
        exact mem_iUnion₂.2 ⟨p, Or.inr (mem_iUnion.2 ⟨q, hp⟩), hpy⟩
    · rcases hp with hp | hp
      · obtain ⟨q, hqp⟩ := mem_iUnion.1 hp
        exact DInterval_subset_DMulti hG (hSA_prop q p hqp).1.1
      · obtain ⟨q, hqp⟩ := mem_iUnion.1 hp
        exact DInterval_subset_DMulti hG (hSB_prop q p hqp).1.1

/-- **Lemma 28 (`\label{lem:28}`)**: when nonempty, `DMulti G` is a countable union of closed
order intervals `DInterval G (u n) (v n)` with `u n, v n ∈ DMulti G` and `u n ≺ v n`. -/
theorem lemma_28 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (hne : (DMulti G).Nonempty) :
    ∃ u v : ℕ → ℝ × ℝ,
      (∀ n, u n ∈ DMulti G ∧ v n ∈ DMulti G ∧ precOrder G (u n) (v n)) ∧
      DMulti G = ⋃ n, DInterval G (u n) (v n) := by
  obtain ⟨P, hP_cnt, hP_prop, hP_eq⟩ := exists_countable_DInterval_cover_DMulti hG
  have hP_ne : P.Nonempty := by
    obtain ⟨y, hy⟩ := hne; rw [hP_eq] at hy
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.1 hy; exact ⟨p, hp⟩
  obtain ⟨f, hf_surj⟩ := hP_cnt.exists_surjective hP_ne
  refine ⟨fun n ↦ (f n).1.1, fun n ↦ (f n).1.2, fun n ↦ hP_prop _ (f n).2, ?_⟩
  rw [hP_eq]; ext y; simp only [mem_iUnion]
  exact ⟨fun ⟨p, hp, hpy⟩ ↦ let ⟨n, hn⟩ := hf_surj ⟨p, hp⟩; ⟨n, by simpa [hn] using hpy⟩,
    fun ⟨n, hny⟩ ↦ ⟨(f n).1, (f n).2, hny⟩⟩

/-- Unconditional `DClass`-cover form of **Lemma 28 (`\label{lem:28}`)** (valid including
`DMulti G = ∅`). -/
theorem lemma_28_DClass {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ∃ S : Set (Set (ℝ × ℝ)), S.Countable ∧ S ⊆ DClass ∧ DMulti G = ⋃₀ S := by
  obtain ⟨P, hP_cnt, hP_prop, hP_eq⟩ := exists_countable_DInterval_cover_DMulti hG
  refine ⟨(fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ DInterval G p.1 p.2) '' P, hP_cnt.image _, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact lemma_27 hG (hP_prop p hp).2.2
  · rw [sUnion_image]; exact hP_eq

/-! ### 3. Structural Decomposition (`\label{th:10}`) -/

private theorem mem_ArgG_self_sl {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ}
    (hy : y ∈ G) : y ∈ ArgG G y :=
  mem_ArgG_iff.2 ⟨hy, by simp [(phiG_eq_zero_iff hG).2 hy]⟩

private theorem udomArg_subset_domArg {G : Set (ℝ × ℝ)} : udomArg G ⊆ domArg G := fun _ hy ↦
  let ⟨x, hx, _⟩ := mem_udomArg_iff.1 hy; mem_domArg_iff.2 ⟨x, hx⟩

theorem domArg_sdiff_domGradPhi_inter_udomArg_eq {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) :
    domArg G \ (domGradPhi G ∩ udomArg G) = (DMulti G ∪ (udomArg G \ domGradPhi G)) ∪ ESeg G := by
  refine Subset.antisymm (fun y ⟨hy_dom, hnot⟩ ↦ ?_) (fun y hy ↦ ?_)
  · by_cases hyU : y ∈ udomArg G
    · exact Or.inl (Or.inr ⟨hyU, fun hyD ↦ hnot ⟨hyD, hyU⟩⟩)
    · by_cases hyG : y ∈ G
      · exact Or.inr ((ESeg_eq_G_sdiff_udomArg hG).symm ▸ ⟨hyG, hyU⟩)
      · refine Or.inl (Or.inl ⟨⟨hy_dom, hyG⟩, ?_⟩)
        obtain ⟨x, hx⟩ := mem_domArg_iff.1 hy_dom
        by_contra hnt; rw [Set.not_nontrivial_iff] at hnt
        exact hyU (mem_udomArg_iff.2 ⟨x, hx, fun z hz ↦ hnt hz hx⟩)
  · rcases hy with (hy | hy) | hy
    · refine ⟨hy.1.1, fun h ↦ ?_⟩
      obtain ⟨_, _, hu⟩ := mem_udomArg_iff.1 h.2
      obtain ⟨a, ha, b, hb, hab⟩ := hy.2
      exact hab ((hu a ha).trans (hu b hb).symm)
    · exact ⟨udomArg_subset_domArg hy.1, fun h ↦ hy.2 h.1⟩
    · rw [ESeg_eq_G_sdiff_udomArg hG] at hy
      exact ⟨mem_domArg_iff.2 ⟨y, mem_ArgG_self_sl hG hy.1⟩, fun h ↦ hy.2 h.2⟩

/-- **Theorem 10 (`\label{th:10}`, `\eqref{eq:36}`)**:
`domArg G \ (domGradPhi G ∩ udomArg G) = (⋃₀ S) ∪ ESeg G` for a countable subfamily
`S ⊆ DClass`. -/
theorem theorem_10 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ∃ S : Set (Set (ℝ × ℝ)), S.Countable ∧ S ⊆ DClass ∧
      domArg G \ (domGradPhi G ∩ udomArg G) = (⋃₀ S) ∪ ESeg G := by
  obtain ⟨S₀, hS₀_cnt, hS₀_sub, hS₀_eq⟩ := lemma_28_DClass hG
  let S₁ : Set (Set (ℝ × ℝ)) :=
    (fun x : ℝ × ℝ ↦ ({x} : Set (ℝ × ℝ))) '' (udomArg G \ domGradPhi G)
  have hS₁_cnt : S₁.Countable := (theorem_9 hG).2.1.1.countable.image _
  have hS₁_sub : S₁ ⊆ DClass := by rintro _ ⟨x, _, rfl⟩; exact singleton_mem_DClass x
  refine ⟨S₀ ∪ S₁, hS₀_cnt.union hS₁_cnt, union_subset hS₀_sub hS₁_sub, ?_⟩
  rw [domArg_sdiff_domGradPhi_inter_udomArg_eq hG, sUnion_union, ← hS₀_eq, sUnion_image]
  congr 1; ext y; simp

/-! ### 4. Measurability of `DInterval`, `DMulti`, and `domArg` -/

theorem measurableSet_DInterval {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (u v : ℝ × ℝ) : MeasurableSet (DInterval G u v) := by
  by_cases huv : precOrder G u v
  · exact (isClosed_DInterval hG huv).measurableSet
  · have hemp : DInterval G u v = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy ↦
      huv (precOrder_trans hG (mem_DInterval_iff.1 hy).2.1 (mem_DInterval_iff.1 hy).2.2)
    rw [hemp]; exact MeasurableSet.empty

theorem measurableSet_DMulti {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    MeasurableSet (DMulti G) := by
  by_cases hne : (DMulti G).Nonempty
  · obtain ⟨u, v, _, heq⟩ := lemma_28 hG hne
    rw [heq]; exact MeasurableSet.iUnion fun n ↦ measurableSet_DInterval hG (u n) (v n)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact MeasurableSet.empty

theorem domArg_eq_DMulti_union_udomArg_union_ESeg {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) :
    domArg G = DMulti G ∪ udomArg G ∪ ESeg G := by
  refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · by_cases hyU : y ∈ udomArg G
    · exact Or.inl (Or.inr hyU)
    · by_cases hyG : y ∈ G
      · exact Or.inr ((ESeg_eq_G_sdiff_udomArg hG).symm ▸ ⟨hyG, hyU⟩)
      · refine Or.inl (Or.inl ⟨⟨hy, hyG⟩, ?_⟩)
        obtain ⟨x, hx⟩ := mem_domArg_iff.1 hy
        by_contra hnt; rw [Set.not_nontrivial_iff] at hnt
        exact hyU (mem_udomArg_iff.2 ⟨x, hx, fun z hz ↦ hnt hz hx⟩)
  · rcases hy with (hy | hy) | hy
    · exact hy.1.1
    · exact udomArg_subset_domArg hy
    · rw [ESeg_eq_G_sdiff_udomArg hG] at hy
      exact mem_domArg_iff.2 ⟨y, mem_ArgG_self_sl hG hy.1⟩

theorem measurableSet_domArg {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    MeasurableSet (domArg G) := by
  rw [domArg_eq_DMulti_union_udomArg_union_ESeg hG]
  exact ((measurableSet_DMulti hG).union (measurableSet_udomArg hG)).union (measurableSet_ESeg hG)

/-! ### 5. Triple-Argument Countability and Borel Selections (`\label{lem:29}`) -/

/-- Counterexample showing that the literal statement of `\label{lem:29}`
(`Kyle-one-period.tex:2702`, taking $S = \{y \in \mathrm{dom}\,\mathrm{Arg}_G \mid
|\mathrm{Arg}_G(y)| \ge 3\}$ without excluding $G$) fails for the vertical line
$G = \{x \mid x_1 = 0\}$, where $\mathrm{Arg}_G(0, t) = G$ for every $t \in \mathbb{R}$. -/
theorem lemma_29_literal_false :
    let G : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 = 0}
    IsMaximalMonotoneSet G ∧
      ¬ ({y ∈ domArg G | ∃ x₁ ∈ ArgG G y, ∃ x₂ ∈ ArgG G y, ∃ x₃ ∈ ArgG G y,
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃}).Countable := by
  let G : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 = 0}
  have hG : IsMaximalMonotoneSet G := (isMaximalMonotoneSet_iff_pointwise G).2
    ⟨(isMonotoneSet_def G).2 fun r hr s hs ↦ by
        simp only [G, mem_ofPred_eq] at hr hs; simp [cost_apply, hr, hs],
     fun z hz ↦ by
      have h1 := hz (0, z.2 + 1) rfl
      have h2 := hz (0, z.2 - 1) rfl
      simp only [cost_apply] at h1 h2
      change z.1 = 0; linarith⟩
  refine ⟨hG, fun hcnt ↦ ?_⟩
  have harg : ∀ t s : ℝ, (0, s) ∈ ArgG G (0, t) := fun t s ↦
    mem_ArgG_iff.2 ⟨rfl, by simp [(phiG_eq_zero_iff hG).2 (show (0, t) ∈ G from rfl), cost_apply]⟩
  have hmem : ∀ t : ℝ, (0, t) ∈ {y ∈ domArg G | ∃ x₁ ∈ ArgG G y, ∃ x₂ ∈ ArgG G y,
      ∃ x₃ ∈ ArgG G y, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃} := fun t ↦
    ⟨mem_domArg_iff.2 ⟨(0, 0), harg t 0⟩, (0, 0), harg t 0, (0, 1), harg t 1, (0, 2), harg t 2,
      by norm_num, by norm_num, by norm_num⟩
  have : Countable {y ∈ domArg G | ∃ x₁ ∈ ArgG G y, ∃ x₂ ∈ ArgG G y, ∃ x₃ ∈ ArgG G y,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃} := hcnt.to_subtype
  have : Countable ℝ := Function.Injective.countable
    (f := fun t : ℝ ↦ (⟨(0, t), hmem t⟩ : {y ∈ domArg G | ∃ x₁ ∈ ArgG G y,
      ∃ x₂ ∈ ArgG G y, ∃ x₃ ∈ ArgG G y, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃}))
    fun _ _ h ↦ congrArg (Prod.snd ∘ Subtype.val) h
  exact Cardinal.not_countable_real (Set.to_countable _)

private theorem curvedTriangle_split (G : Set (ℝ × ℝ)) (y r w s : ℝ × ℝ) :
    curvedTriangle G y r s ⊆ curvedTriangle G y r w ∪ curvedTriangle G y w s := by
  intro z hz
  by_cases ha : IsAbove G y
  · rw [mem_curvedTriangle_iff_of_isAbove ha] at hz
    rcases le_total ((w.2 - y.2) * (z.1 - y.1)) ((z.2 - y.2) * (w.1 - y.1)) with h | h
    · exact Or.inr
        ((mem_curvedTriangle_iff_of_isAbove ha).2 ⟨hz.1, hz.2.1, hz.2.2.1, h, hz.2.2.2.2⟩)
    · exact Or.inl
        ((mem_curvedTriangle_iff_of_isAbove ha).2 ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, h⟩)
  · by_cases hb : IsBelow G y
    · rw [mem_curvedTriangle_iff_of_isBelow hb] at hz
      rcases le_total ((w.2 - y.2) * (z.1 - y.1)) ((z.2 - y.2) * (w.1 - y.1)) with h | h
      · exact Or.inl
          ((mem_curvedTriangle_iff_of_isBelow hb).2 ⟨hz.1, hz.2.1, hz.2.2.1, h, hz.2.2.2.2⟩)
      · exact Or.inr
          ((mem_curvedTriangle_iff_of_isBelow hb).2 ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, h⟩)
    · classical rw [curvedTriangle_def] at hz; simp only [ha, hb, ↓reduceIte] at hz
      exact False.elim hz

private theorem mem_ArgG_neg_preimage_iff_sl (G : Set (ℝ × ℝ)) (x y : ℝ × ℝ) :
    x ∈ ArgG ((fun z ↦ -z) ⁻¹' G) y ↔ -x ∈ ArgG G (-y) := by
  have hphi : phiG ((fun z ↦ -z) ⁻¹' G) y = phiG G (-y) := le_antisymm
    (le_phiG_iff.2 fun z hz ↦ (phiG_le_cost (x := -z) (by simpa using hz)).trans_eq
      (congrArg _ (by simp [cost_apply]; ring)))
    (le_phiG_iff.2 fun z hz ↦ (phiG_le_cost (x := -z) (by simpa using hz)).trans_eq
      (congrArg _ (by simp [cost_apply]; ring)))
  simp only [mem_ArgG_iff, mem_preimage, hphi, cost_apply, Prod.fst_neg, Prod.snd_neg,
    show (-x.1 - -y.1) * (-x.2 - -y.2) = (x.1 - y.1) * (x.2 - y.2) from by ring]

private theorem exists_max_ArgG_le {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y r : ℝ × ℝ}
    (hne : ∃ x ∈ ArgG G y, x.1 ≤ r.1 ∧ x.2 ≤ r.2) :
    ∃ g ∈ ArgG G y, (g.1 ≤ r.1 ∧ g.2 ≤ r.2) ∧
      ∀ x ∈ ArgG G y, x.1 ≤ r.1 ∧ x.2 ≤ r.2 → x.1 ≤ g.1 ∧ x.2 ≤ g.2 := by
  let A : Set (ℝ × ℝ) := {x ∈ ArgG G y | x.1 ≤ r.1 ∧ x.2 ≤ r.2}
  obtain ⟨x₀, hx₀⟩ := hne
  have hA_ne : A.Nonempty := ⟨x₀, hx₀⟩
  have h1_bdd : BddAbove (Prod.fst '' A) := ⟨r.1, by rintro _ ⟨x, hx, rfl⟩; exact hx.2.1⟩
  have h2_bdd : BddAbove (Prod.snd '' A) := ⟨r.2, by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2⟩
  let s₁ := sSup (Prod.fst '' A); let s₂ := sSup (Prod.snd '' A)
  have hap : ∀ n : ℕ, ∃ x ∈ A,
      s₁ - 1 / ((n : ℝ) + 1) < x.1 ∧ s₂ - 1 / ((n : ℝ) + 1) < x.2 := fun n ↦ by
    obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ := exists_lt_of_lt_csSup (hA_ne.image Prod.fst)
      (b := s₁ - 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    obtain ⟨_, ⟨b, hb, rfl⟩, hb_lt⟩ := exists_lt_of_lt_csSup (hA_ne.image Prod.snd)
      (b := s₂ - 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    rcases monotone_pair_order''' hG (mem_ArgG_iff.1 ha.1).1 (mem_ArgG_iff.1 hb.1).1 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨b, hb, ha_lt.trans_le h1, hb_lt⟩
    · exact ⟨a, ha, ha_lt, hb_lt.trans_le h2⟩
  choose xn hxn hx1 hx2 using hap
  have h1_lim : Tendsto (fun n ↦ (xn n).1) atTop (𝓝 s₁) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      have hle : (xn n).1 ≤ s₁ := le_csSup h1_bdd ⟨xn n, hxn n, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hx1 n])
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h2_lim : Tendsto (fun n ↦ (xn n).2) atTop (𝓝 s₂) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      have hle : (xn n).2 ≤ s₂ := le_csSup h2_bdd ⟨xn n, hxn n, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hx2 n])
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hA_closed : IsClosed A := (isClosed_ArgG hG y).inter
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const))
  have hs_mem := hA_closed.mem_of_tendsto (h1_lim.prodMk_nhds h2_lim) (Eventually.of_forall hxn)
  exact ⟨(s₁, s₂), hs_mem.1, hs_mem.2, fun x hxA hxr ↦
    ⟨le_csSup h1_bdd ⟨x, ⟨hxA, hxr⟩, rfl⟩, le_csSup h2_bdd ⟨x, ⟨hxA, hxr⟩, rfl⟩⟩⟩

private theorem exists_min_ArgG_ge {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y s : ℝ × ℝ}
    (hne : ∃ x ∈ ArgG G y, s.1 ≤ x.1 ∧ s.2 ≤ x.2) :
    ∃ g ∈ ArgG G y, (s.1 ≤ g.1 ∧ s.2 ≤ g.2) ∧
      ∀ x ∈ ArgG G y, s.1 ≤ x.1 ∧ s.2 ≤ x.2 → g.1 ≤ x.1 ∧ g.2 ≤ x.2 := by
  obtain ⟨x₀, hx₀, hs1, hs2⟩ := hne
  obtain ⟨g', hg', ⟨hg1, hg2⟩, hmax⟩ := exists_max_ArgG_le
    (isMaximalMonotoneSet_neg_preimage_sl hG) (y := -y) (r := -s)
    ⟨-x₀, (mem_ArgG_neg_preimage_iff_sl G (-x₀) (-y)).2 (by simpa using hx₀),
      by simp [hs1], by simp [hs2]⟩
  refine ⟨-g', by simpa using (mem_ArgG_neg_preimage_iff_sl G g' (-y)).1 hg',
    ⟨le_neg.1 (by simpa using hg1), le_neg.1 (by simpa using hg2)⟩,
    fun x hx hle ↦ ?_⟩
  have h := hmax (-x) ((mem_ArgG_neg_preimage_iff_sl G (-x) (-y)).2 (by simpa using hx))
    ⟨by simp [hle.1], by simp [hle.2]⟩
  simp only [Prod.fst_neg, Prod.snd_neg] at h
  exact ⟨neg_le.1 (by simpa using h.1), neg_le.1 (by simpa using h.2)⟩

private theorem interval_ArgG_extremal_nonempty {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {u v r s y : ℝ × ℝ} (hu : u ∈ DMulti G) (hr : r ∈ ArgG G u) (hs : s ∈ ArgG G u)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) (hy : y ∈ DInterval G u v) :
    (∃ x ∈ ArgG G y, x.1 ≤ r.1 ∧ x.2 ≤ r.2) ∧ (∃ x ∈ ArgG G y, s.1 ≤ x.1 ∧ s.2 ≤ x.2) := by
  rcases eq_or_ne u y with rfl | hne
  · exact ⟨⟨r, hr, le_rfl, le_rfl⟩, ⟨s, hs, le_rfl, le_rfl⟩⟩
  · obtain ⟨_, hy', r_y, hr_y, s_y, hs_y, h1, h2, hmem⟩ :=
      (precOrder_def _ _ _).1 (mem_DInterval_iff.1 hy).2.1
    have hlem := lemma_26_a hG hu.1 hy' hne hr hs hrs hr_y hs_y ⟨h1, h2⟩ hmem
    exact ⟨⟨r_y, hr_y, hlem.1.1, hlem.1.2⟩, ⟨s_y, hs_y, hlem.2.1.1, hlem.2.1.2⟩⟩

private theorem interval_ArgG_no_middle {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {u v r s y x : ℝ × ℝ} (hu : u ∈ DMulti G) (hr : r ∈ ArgG G u) (hs : s ∈ ArgG G u)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) (hy : y ∈ DInterval G u v) (hne : u ≠ y)
    (hx : x ∈ ArgG G y) : (x.1 ≤ r.1 ∧ x.2 ≤ r.2) ∨ (s.1 ≤ x.1 ∧ s.2 ≤ x.2) := by
  by_contra hnot; rw [not_or] at hnot
  have hrx : r.1 ≤ x.1 ∧ r.2 ≤ x.2 :=
    (monotone_pair_order''' hG (mem_ArgG_iff.1 hr).1 (mem_ArgG_iff.1 hx).1).resolve_right hnot.1
  have hxs : x.1 ≤ s.1 ∧ x.2 ≤ s.2 :=
    (monotone_pair_order''' hG (mem_ArgG_iff.1 hx).1 (mem_ArgG_iff.1 hs).1).resolve_right hnot.2
  obtain ⟨_, hy', r_y, hr_y, s_y, hs_y, h1, h2, hmem⟩ :=
    (precOrder_def _ _ _).1 (mem_DInterval_iff.1 hy).2.1
  rcases curvedTriangle_split G y r_y x s_y hmem with hmem1 | hmem2
  · have hlem := lemma_26_a hG hu.1 hy' hne hr hs hrs hr_y hx
      ⟨(lemma_26_a hG hu.1 hy' hne hr hs hrs hr_y hs_y ⟨h1, h2⟩ hmem).1.1.trans hrx.1,
       (lemma_26_a hG hu.1 hy' hne hr hs hrs hr_y hs_y ⟨h1, h2⟩ hmem).1.2.trans hrx.2⟩ hmem1
    exact hnot.2 ⟨hlem.2.1.1, hlem.2.1.2⟩
  · have hlem := lemma_26_a hG hu.1 hy' hne hr hs hrs hx hs_y
      ⟨hxs.1.trans (lemma_26_a hG hu.1 hy' hne hr hs hrs hr_y hs_y ⟨h1, h2⟩ hmem).2.1.1,
       hxs.2.trans (lemma_26_a hG hu.1 hy' hne hr hs hrs hr_y hs_y ⟨h1, h2⟩ hmem).2.1.2⟩ hmem2
    exact hnot.1 ⟨hlem.1.1, hlem.1.2⟩

private theorem interval_ArgG_mono {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {r s y₁ y₂ x₁ x₂ w : ℝ × ℝ} (hy12 : precOrder G y₁ y₂) (hne : y₁ ≠ y₂)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) (hne_rs : r ≠ s)
    (hx₁ : x₁ ∈ ArgG G y₁) (hx₁r : x₁.1 ≤ r.1 ∧ x₁.2 ≤ r.2)
    (hx₂ : x₂ ∈ ArgG G y₁) (hx₂s : s.1 ≤ x₂.1 ∧ s.2 ≤ x₂.2)
    (hw : w ∈ ArgG G y₂) :
    (w.1 ≤ r.1 ∧ w.2 ≤ r.2 → w.1 ≤ x₁.1 ∧ w.2 ≤ x₁.2) ∧
      (s.1 ≤ w.1 ∧ s.2 ≤ w.2 → x₂.1 ≤ w.1 ∧ x₂.2 ≤ w.2) := by
  obtain ⟨hy1', hy2', r₂, hr₂, s₂, hs₂, h1, h2, hmem⟩ := (precOrder_def _ _ _).1 hy12
  have hx12 : x₁.1 ≤ x₂.1 ∧ x₁.2 ≤ x₂.2 :=
    ⟨hx₁r.1.trans (hrs.1.trans hx₂s.1), hx₁r.2.trans (hrs.2.trans hx₂s.2)⟩
  have hrs_lt : r.1 + r.2 < s.1 + s.2 := lt_of_le_of_ne (add_le_add hrs.1 hrs.2) fun h ↦ hne_rs
    (Prod.ext (by linarith [hrs.1, hrs.2]) (by linarith [hrs.1, hrs.2]))
  have hlem := lemma_26_a hG hy1' hy2' hne hx₁ hx₂ hx12 hr₂ hs₂ ⟨h1, h2⟩ hmem
  refine ⟨fun hwr ↦ ?_, fun hsw ↦ ?_⟩
  · rcases monotone_pair_order''' hG (mem_ArgG_iff.1 hw).1 (mem_ArgG_iff.1 hr₂).1 with
      hwr₂ | hr₂w
    · exact ⟨hwr₂.1.trans hlem.1.1, hwr₂.2.trans hlem.1.2⟩
    · have hws₂ : w.1 ≤ s₂.1 ∧ w.2 ≤ s₂.2 :=
        ⟨hwr.1.trans (hrs.1.trans (hx₂s.1.trans hlem.2.1.1)),
         hwr.2.trans (hrs.2.trans (hx₂s.2.trans hlem.2.1.2))⟩
      rcases curvedTriangle_split G y₂ r₂ w s₂ hmem with hmem1 | hmem2
      · have h' := lemma_26_a hG hy1' hy2' hne hx₁ hx₂ hx12 hr₂ hw hr₂w hmem1
        exfalso; linarith [h'.2.1.1, h'.2.1.2, hwr.1, hwr.2, hx₂s.1, hx₂s.2]
      · exact (lemma_26_a hG hy1' hy2' hne hx₁ hx₂ hx12 hw hs₂ hws₂ hmem2).1
  · rcases monotone_pair_order''' hG (mem_ArgG_iff.1 hs₂).1 (mem_ArgG_iff.1 hw).1 with
      hs₂w | hws₂
    · exact ⟨hlem.2.1.1.trans hs₂w.1, hlem.2.1.2.trans hs₂w.2⟩
    · have hr₂w : r₂.1 ≤ w.1 ∧ r₂.2 ≤ w.2 :=
        ⟨hlem.1.1.trans (hx₁r.1.trans (hrs.1.trans hsw.1)),
         hlem.1.2.trans (hx₁r.2.trans (hrs.2.trans hsw.2))⟩
      rcases curvedTriangle_split G y₂ r₂ w s₂ hmem with hmem1 | hmem2
      · exact (lemma_26_a hG hy1' hy2' hne hx₁ hx₂ hx12 hr₂ hw hr₂w hmem1).2.1
      · have h' := lemma_26_a hG hy1' hy2' hne hx₁ hx₂ hx12 hw hs₂ hws₂ hmem2
        exfalso; linarith [h'.1.1, h'.1.2, hsw.1, hsw.2, hx₁r.1, hx₁r.2]

private theorem DInterval_precOrder_of_fst_isAbove {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {u v y z : ℝ × ℝ} (ha : IsAbove G v) (hy : y ∈ DInterval G u v)
    (hz : z ∈ DInterval G u v) (hzy : z.1 ≤ y.1) : precOrder G y z := by
  refine (precOrder_total_on_DInterval hG hy hz).elim id fun hzy_ord ↦ ?_
  have hay : IsAbove G y := ((mem_DInterval_iff.1 hy).2.2.sameSide hG).elim And.left
    fun ⟨_, hbv⟩ ↦ absurd hbv ha.not_isBelow
  obtain ⟨_, _, _, _, _, _, _, _, hz_tri⟩ := (precOrder_def _ _ _).1 hzy_ord
  have hyz : y.1 ≤ z.1 := ((mem_curvedTriangle_iff_of_isAbove hay).1 hz_tri).2.1
  have heq : y = z := DInterval_fst_injOn hG (precOrder_trans hG (mem_DInterval_iff.1 hy).2.1
    (mem_DInterval_iff.1 hy).2.2) hy hz (le_antisymm hyz hzy)
  subst heq; exact precOrder_refl hG (mem_DInterval_iff.1 hy).1

private theorem DInterval_precOrder_of_fst_isBelow {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {u v y z : ℝ × ℝ} (hb : IsBelow G v) (hy : y ∈ DInterval G u v)
    (hz : z ∈ DInterval G u v) (hyz : y.1 ≤ z.1) : precOrder G y z := by
  refine (precOrder_total_on_DInterval hG hy hz).elim id fun hzy_ord ↦ ?_
  have hby : IsBelow G y := ((mem_DInterval_iff.1 hy).2.2.sameSide hG).elim
    (fun ⟨_, hav⟩ ↦ absurd hb hav.not_isBelow) And.left
  obtain ⟨_, _, _, _, _, _, _, _, hz_tri⟩ := (precOrder_def _ _ _).1 hzy_ord
  have hzy : z.1 ≤ y.1 := ((mem_curvedTriangle_iff_of_isBelow hby).1 hz_tri).2.1
  have heq : y = z := DInterval_fst_injOn hG (precOrder_trans hG (mem_DInterval_iff.1 hy).2.1
    (mem_DInterval_iff.1 hy).2.2) hy hz (le_antisymm hyz hzy)
  subst heq; exact precOrder_refl hG (mem_DInterval_iff.1 hy).1

private theorem not_continuousAt_of_jump_seq {f : ℝ → ℝ} {y₀ b : ℝ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 y₀)) (hle : (∀ k, f (t k) ≤ b) ∧ b < f y₀ ∨
      f y₀ < b ∧ ∀ k, b ≤ f (t k)) : ¬ ContinuousAt f y₀ := by
  intro hc
  have hlim := hc.tendsto.comp ht
  rcases hle with ⟨hk, hlt⟩ | ⟨hlt, hk⟩
  · linarith [le_of_tendsto hlim (Eventually.of_forall hk)]
  · linarith [ge_of_tendsto hlim (Eventually.of_forall hk)]

private theorem interval_two_selections {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {u v : ℝ × ℝ} (hu : u ∈ DMulti G) (hv : v ∈ DMulti G) (huv : precOrder G u v) :
    (Arg3Set G ∩ DInterval G u v).Countable ∧
      ∃ φ₁ φ₂ : ℝ × ℝ → ℝ × ℝ, Measurable φ₁ ∧ Measurable φ₂ ∧
        ∀ y ∈ DInterval G u v, φ₁ y ∈ ArgG G y ∧ φ₂ y ∈ ArgG G y ∧ φ₁ y ≠ φ₂ y := by
  classical
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hu.2
  obtain ⟨r, hr, s, hs, hrs, hne_rs⟩ :
      ∃ r ∈ ArgG G u, ∃ s ∈ ArgG G u, (r.1 ≤ s.1 ∧ r.2 ≤ s.2) ∧ r ≠ s :=
    (monotone_pair_order''' hG (mem_ArgG_iff.1 ha₀).1 (mem_ArgG_iff.1 hb₀).1).elim
      (fun h ↦ ⟨a₀, ha₀, b₀, hb₀, h, hab₀⟩) fun h ↦ ⟨b₀, hb₀, a₀, ha₀, h, hab₀.symm⟩
  have hrs_lt : r.1 + r.2 < s.1 + s.2 := lt_of_le_of_ne (add_le_add hrs.1 hrs.2) fun h ↦ hne_rs
    (Prod.ext (by linarith [hrs.1, hrs.2]) (by linarith [hrs.1, hrs.2]))
  let g₁_raw : ℝ × ℝ → ℝ × ℝ := fun y ↦ if hy : y ∈ DInterval G u v then
    (exists_max_ArgG_le hG (interval_ArgG_extremal_nonempty hG hu hr hs hrs hy).1).choose else 0
  let g₂_raw : ℝ × ℝ → ℝ × ℝ := fun y ↦ if hy : y ∈ DInterval G u v then
    (exists_min_ArgG_ge hG (interval_ArgG_extremal_nonempty hG hu hr hs hrs hy).2).choose else 0
  have hg₁ : ∀ {y}, y ∈ DInterval G u v → g₁_raw y ∈ ArgG G y ∧
      ((g₁_raw y).1 ≤ r.1 ∧ (g₁_raw y).2 ≤ r.2) ∧
      ∀ x ∈ ArgG G y, x.1 ≤ r.1 ∧ x.2 ≤ r.2 → x.1 ≤ (g₁_raw y).1 ∧ x.2 ≤ (g₁_raw y).2 :=
    fun {y} hy ↦ by
      simpa only [g₁_raw, hy, ↓reduceDIte] using
        (exists_max_ArgG_le hG (interval_ArgG_extremal_nonempty hG hu hr hs hrs hy).1).choose_spec
  have hg₂ : ∀ {y}, y ∈ DInterval G u v → g₂_raw y ∈ ArgG G y ∧
      (s.1 ≤ (g₂_raw y).1 ∧ s.2 ≤ (g₂_raw y).2) ∧
      ∀ x ∈ ArgG G y, s.1 ≤ x.1 ∧ s.2 ≤ x.2 → (g₂_raw y).1 ≤ x.1 ∧ (g₂_raw y).2 ≤ x.2 :=
    fun {y} hy ↦ by
      simpa only [g₂_raw, hy, ↓reduceDIte] using
        (exists_min_ArgG_ge hG (interval_ArgG_extremal_nonempty hG hu hr hs hrs hy).2).choose_spec
  have hg_mono : ∀ {y₁ y₂}, y₁ ∈ DInterval G u v → y₂ ∈ DInterval G u v → precOrder G y₁ y₂ →
      (g₁_raw y₂).1 ≤ (g₁_raw y₁).1 ∧ (g₁_raw y₂).2 ≤ (g₁_raw y₁).2 ∧
      (g₂_raw y₁).1 ≤ (g₂_raw y₂).1 ∧ (g₂_raw y₁).2 ≤ (g₂_raw y₂).2 :=
    fun {y₁ y₂} hy1 hy2 hy12 ↦ by
    rcases eq_or_ne y₁ y₂ with rfl | hne
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · have hm1 := (interval_ArgG_mono hG hy12 hne hrs hne_rs (hg₁ hy1).1 (hg₁ hy1).2.1
        (hg₂ hy1).1 (hg₂ hy1).2.1 (hg₁ hy2).1).1 (hg₁ hy2).2.1
      have hm2 := (interval_ArgG_mono hG hy12 hne hrs hne_rs (hg₁ hy1).1 (hg₁ hy1).2.1
        (hg₂ hy1).1 (hg₂ hy1).2.1 (hg₂ hy2).1).2 (hg₂ hy2).2.1
      exact ⟨hm1.1, hm1.2, hm2.1, hm2.2⟩
  obtain ⟨_, h, _, _, hD_eq⟩ := lemma_27_graph_Icc hG huv
  let a := min u.1 v.1; let b := max u.1 v.1
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hcl_mem : ∀ t : ℝ, clamp t ∈ Icc a b :=
    fun t ↦ ⟨le_max_left a _, max_le min_le_max (min_le_left b t)⟩
  have hcl_eq : ∀ {t : ℝ}, t ∈ Icc a b → clamp t = t :=
    fun ht ↦ by simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hcl_mono : Monotone clamp := fun _ _ hst ↦ max_le_max_left a (min_le_min_left b hst)
  have hgraph_mem : ∀ {t : ℝ}, t ∈ Icc a b → (t, h t) ∈ DInterval G u v := fun ht ↦
    hD_eq ▸ ⟨_, ht, rfl⟩
  have hD_pt : ∀ {y : ℝ × ℝ}, y ∈ DInterval G u v → y.1 ∈ Icc a b ∧ y = (y.1, h y.1) :=
    fun {y} hy ↦ by
      have hy' : y ∈ (fun t ↦ (t, h t)) '' Icc a b := hD_eq ▸ hy
      obtain ⟨t, ht, hteq⟩ := hy'
      have hf : t = y.1 := congrArg Prod.fst hteq
      subst hf; exact ⟨ht, hteq.symm⟩
  let m₁₁ : ℝ → ℝ := fun t ↦ (g₁_raw (clamp t, h (clamp t))).1
  let m₁₂ : ℝ → ℝ := fun t ↦ (g₁_raw (clamp t, h (clamp t))).2
  let m₂₁ : ℝ → ℝ := fun t ↦ (g₂_raw (clamp t, h (clamp t))).1
  let m₂₂ : ℝ → ℝ := fun t ↦ (g₂_raw (clamp t, h (clamp t))).2
  have hside_v := isAbove_or_isBelow_of_not_mem hG hv.1.2
  have hm_mono : (Monotone m₁₁ ∧ Monotone m₁₂ ∧ Antitone m₂₁ ∧ Antitone m₂₂) ∨
      (Antitone m₁₁ ∧ Antitone m₁₂ ∧ Monotone m₂₁ ∧ Monotone m₂₂) := by
    rcases hside_v with hav | hbv
    · refine Or.inl ⟨fun s₁ t₁ hst ↦ ?_, fun s₁ t₁ hst ↦ ?_, fun s₁ t₁ hst ↦ ?_,
        fun s₁ t₁ hst ↦ ?_⟩ <;>
        have hord := DInterval_precOrder_of_fst_isAbove hG hav (hgraph_mem (hcl_mem t₁))
          (hgraph_mem (hcl_mem s₁)) (hcl_mono hst) <;>
        have hm := hg_mono (hgraph_mem (hcl_mem t₁)) (hgraph_mem (hcl_mem s₁)) hord
      · exact hm.1
      · exact hm.2.1
      · exact hm.2.2.1
      · exact hm.2.2.2
    · refine Or.inr ⟨fun s₁ t₁ hst ↦ ?_, fun s₁ t₁ hst ↦ ?_, fun s₁ t₁ hst ↦ ?_,
        fun s₁ t₁ hst ↦ ?_⟩ <;>
        have hord := DInterval_precOrder_of_fst_isBelow hG hbv (hgraph_mem (hcl_mem s₁))
          (hgraph_mem (hcl_mem t₁)) (hcl_mono hst) <;>
        have hm := hg_mono (hgraph_mem (hcl_mem s₁)) (hgraph_mem (hcl_mem t₁)) hord
      · exact hm.1
      · exact hm.2.1
      · exact hm.2.2.1
      · exact hm.2.2.2
  have meas_m : ∀ {f : ℝ → ℝ}, (Monotone f ∨ Antitone f) → Measurable f := fun h ↦
    measurable_of_countable_not_continuousAt
      (h.elim (fun hm ↦ hm.countable_not_continuousAt) fun ha ↦ ha.countable_not_continuousAt)
  let f₁ : ℝ → ℝ := fun t ↦ m₁₁ t + m₁₂ t
  let f₂ : ℝ → ℝ := fun t ↦ m₂₁ t + m₂₂ t
  have hf_cnt : ({t : ℝ | ¬ ContinuousAt f₁ t} ∪ {t : ℝ | ¬ ContinuousAt f₂ t}).Countable :=
    hm_mono.elim
      (fun hm ↦ (hm.1.add hm.2.1).countable_not_continuousAt.union
        (hm.2.2.1.add hm.2.2.2).countable_not_continuousAt)
      (fun hm ↦ (hm.1.add hm.2.1).countable_not_continuousAt.union
        (hm.2.2.1.add hm.2.2.2).countable_not_continuousAt)
  have hT_cnt : ((Arg3Set G ∩ DInterval G u v) \ ({u, v} : Set (ℝ × ℝ))).Countable := by
    have hmap : ∀ y ∈ (Arg3Set G ∩ DInterval G u v) \ ({u, v} : Set (ℝ × ℝ)),
        y.1 ∈ ({t : ℝ | ¬ ContinuousAt f₁ t} ∪ {t : ℝ | ¬ ContinuousAt f₂ t}) := by
      intro y ⟨⟨hy3, hyD⟩, hnuv⟩
      have hne_u : u ≠ y := fun heq ↦ hnuv (Or.inl heq.symm)
      have hne_v : y ≠ v := fun heq ↦ hnuv (Or.inr heq)
      have hy_pt := hD_pt hyD
      have hfy1 : f₁ y.1 = (g₁_raw y).1 + (g₁_raw y).2 := by
        simp only [f₁, m₁₁, m₁₂, hcl_eq hy_pt.1, ← hy_pt.2]
      have hfy2 : f₂ y.1 = (g₂_raw y).1 + (g₂_raw y).2 := by
        simp only [f₂, m₂₁, m₂₂, hcl_eq hy_pt.1, ← hy_pt.2]
      obtain ⟨_, x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := mem_Arg3Set_iff.1 hy3
      obtain ⟨x, hxA, hxg1, hxg2⟩ : ∃ x ∈ ArgG G y, x ≠ g₁_raw y ∧ x ≠ g₂_raw y := by
        by_cases h1a : x1 ≠ g₁_raw y ∧ x1 ≠ g₂_raw y
        · exact ⟨x1, hx1, h1a⟩
        by_cases h2a : x2 ≠ g₁_raw y ∧ x2 ≠ g₂_raw y
        · exact ⟨x2, hx2, h2a⟩
        by_cases h3a : x3 ≠ g₁_raw y ∧ x3 ≠ g₂_raw y
        · exact ⟨x3, hx3, h3a⟩
        exfalso; push Not at h1a h2a h3a
        by_cases h1 : x1 = g₁_raw y <;> by_cases h2 : x2 = g₁_raw y <;>
          by_cases h3 : x3 = g₁_raw y
        all_goals first | exact h12 (h1.trans h2.symm) | exact h13 (h1.trans h3.symm) |
          exact h23 (h2.trans h3.symm) | exact h23 ((h2a h2).trans (h3a h3).symm) |
          exact h13 ((h1a h1).trans (h3a h3).symm) | exact h12 ((h1a h1).trans (h2a h2).symm)
      have hv_mem : v ∈ DInterval G u v :=
        mem_DInterval_iff.2 ⟨hv.1, huv, precOrder_refl hG hv.1⟩
      have hne_fv : y.1 ≠ v.1 := fun hfeq ↦ hne_v (DInterval_fst_injOn hG huv hyD hv_mem hfeq)
      obtain ⟨t, ht_mem, ht_lim, h_yz⟩ : ∃ t : ℕ → ℝ, (∀ k, t k ∈ Icc a b) ∧
          Tendsto t atTop (𝓝 y.1) ∧ ∀ k, precOrder G y (t k, h (t k)) ∧ y ≠ (t k, h (t k)) := by
        rcases hside_v with hav | hbv
        · have hvy : v.1 < y.1 := lt_of_le_of_ne
            ((DInterval_bounds_of_isAbove hG huv hav hyD).1) hne_fv.symm
          let t : ℕ → ℝ := fun k ↦ y.1 - (y.1 - v.1) / ((k : ℝ) + 2)
          have ht_mem : ∀ k, t k ∈ Icc a b := fun k ↦ by
            have hd1 : (0 : ℝ) < (y.1 - v.1) / ((k : ℝ) + 2) := by positivity
            have hd2 : (y.1 - v.1) / ((k : ℝ) + 2) ≤ y.1 - v.1 :=
              div_le_self (sub_nonneg.2 hvy.le) (by linarith)
            exact ⟨(hD_pt hv_mem).1.1.trans (by dsimp [t]; linarith),
              le_trans (by dsimp [t]; linarith) hy_pt.1.2⟩
          have ht_lim : Tendsto t atTop (𝓝 y.1) := by
            simpa only [t, sub_zero] using (tendsto_const_nhds (x := y.1)).sub
              ((tendsto_const_nhds (x := y.1 - v.1)).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          refine ⟨t, ht_mem, ht_lim, fun k ↦ ?_⟩
          have htk_lt : t k < y.1 := by
            dsimp [t]; linarith [show (0 : ℝ) < (y.1 - v.1) / ((k : ℝ) + 2) by positivity]
          exact ⟨DInterval_precOrder_of_fst_isAbove hG hav hyD (hgraph_mem (ht_mem k)) htk_lt.le,
            fun heq ↦ htk_lt.ne (congrArg Prod.fst heq).symm⟩
        · have hyv : y.1 < v.1 := lt_of_le_of_ne (by
              have hv_ord := (DInterval_neg_preimage_iff hG u v y).2 hyD
              have hbv' := (isAbove_neg_preimage_iff_sl hG v).2 hbv
              have huv' := (precOrder_neg_preimage_iff hG u v).2 huv
              have hb' := (DInterval_bounds_of_isAbove (isMaximalMonotoneSet_neg_preimage_sl hG)
                huv' hbv' hv_ord).1
              simp only [Prod.fst_neg] at hb'; linarith) hne_fv
          let t : ℕ → ℝ := fun k ↦ y.1 + (v.1 - y.1) / ((k : ℝ) + 2)
          have ht_mem : ∀ k, t k ∈ Icc a b := fun k ↦ by
            have hd1 : (0 : ℝ) < (v.1 - y.1) / ((k : ℝ) + 2) := by positivity
            have hd2 : (v.1 - y.1) / ((k : ℝ) + 2) ≤ v.1 - y.1 :=
              div_le_self (sub_nonneg.2 hyv.le) (by linarith)
            exact ⟨hy_pt.1.1.trans (by dsimp [t]; linarith),
              le_trans (by dsimp [t]; linarith) (hD_pt hv_mem).1.2⟩
          have ht_lim : Tendsto t atTop (𝓝 y.1) := by
            simpa only [t, add_zero] using (tendsto_const_nhds (x := y.1)).add
              ((tendsto_const_nhds (x := v.1 - y.1)).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          refine ⟨t, ht_mem, ht_lim, fun k ↦ ?_⟩
          have htk_gt : y.1 < t k := by
            dsimp [t]; linarith [show (0 : ℝ) < (v.1 - y.1) / ((k : ℝ) + 2) by positivity]
          exact ⟨DInterval_precOrder_of_fst_isBelow hG hbv hyD (hgraph_mem (ht_mem k)) htk_gt.le,
            fun heq ↦ htk_gt.ne (congrArg Prod.fst heq)⟩
      rcases interval_ArgG_no_middle hG hu hr hs hrs hyD hne_u hxA with hxr | hsx
      · refine Or.inl
          (not_continuousAt_of_jump_seq (b := x.1 + x.2) ht_lim (Or.inl ⟨fun k ↦ ?_, ?_⟩))
        · have hz := hgraph_mem (ht_mem k)
          have hm := (interval_ArgG_mono hG (h_yz k).1 (h_yz k).2 hrs hne_rs hxA hxr
            (hg₂ hyD).1 (hg₂ hyD).2.1 (hg₁ hz).1).1 (hg₁ hz).2.1
          simp only [f₁, m₁₁, m₁₂, hcl_eq (ht_mem k)]; linarith [hm.1, hm.2]
        · have hle := (hg₁ hyD).2.2 x hxA hxr
          have hlt : x.1 + x.2 < (g₁_raw y).1 + (g₁_raw y).2 := lt_of_le_of_ne
            (add_le_add hle.1 hle.2) fun heq ↦ hxg1 (Prod.ext (by linarith [hle.1, hle.2])
              (by linarith [hle.1, hle.2]))
          linarith [hfy1]
      · refine Or.inr
          (not_continuousAt_of_jump_seq (b := x.1 + x.2) ht_lim (Or.inr ⟨?_, fun k ↦ ?_⟩))
        · have hle := (hg₂ hyD).2.2 x hxA hsx
          have hlt : (g₂_raw y).1 + (g₂_raw y).2 < x.1 + x.2 := lt_of_le_of_ne
            (add_le_add hle.1 hle.2) fun heq ↦ hxg2 (Prod.ext (by linarith [hle.1, hle.2])
              (by linarith [hle.1, hle.2]))
          linarith [hfy2]
        · have hz := hgraph_mem (ht_mem k)
          have hm := (interval_ArgG_mono hG (h_yz k).1 (h_yz k).2 hrs hne_rs (hg₁ hyD).1
            (hg₁ hyD).2.1 hxA hsx (hg₂ hz).1).2 (hg₂ hz).2.1
          simp only [f₂, m₂₁, m₂₂, hcl_eq (ht_mem k)]; linarith [hm.1, hm.2]
    let S_disc := {t : ℝ | ¬ ContinuousAt f₁ t} ∪ {t : ℝ | ¬ ContinuousAt f₂ t}
    have : Countable S_disc := hf_cnt.to_subtype
    exact Function.Injective.countable
      (f := fun z : ↥((Arg3Set G ∩ DInterval G u v) \ ({u, v} : Set (ℝ × ℝ))) ↦
        (⟨z.1.1, hmap z.1 z.2⟩ : S_disc))
      fun z₁ z₂ h ↦ Subtype.ext (DInterval_fst_injOn hG huv z₁.2.1.2 z₂.2.1.2
        (congrArg Subtype.val h))
  refine ⟨(hT_cnt.union (by simp : ({u, v} : Set (ℝ × ℝ)).Countable)).mono
      (fun y hy ↦ (em (y ∈ ({u, v} : Set (ℝ × ℝ)))).elim Or.inr fun hn ↦ Or.inl ⟨hy, hn⟩),
    fun y ↦ (m₁₁ y.1, m₁₂ y.1), fun y ↦ (m₂₁ y.1, m₂₂ y.1),
    ((meas_m (hm_mono.elim (fun hm ↦ Or.inl hm.1) fun hm ↦ Or.inr hm.1)).comp
      measurable_fst).prodMk ((meas_m (hm_mono.elim (fun hm ↦ Or.inl hm.2.1)
      fun hm ↦ Or.inr hm.2.1)).comp measurable_fst),
    ((meas_m (hm_mono.elim (fun hm ↦ Or.inr hm.2.2.1) fun hm ↦ Or.inl hm.2.2.1)).comp
      measurable_fst).prodMk ((meas_m (hm_mono.elim (fun hm ↦ Or.inr hm.2.2.2)
      fun hm ↦ Or.inl hm.2.2.2)).comp measurable_fst),
    fun y hy ↦ ?_⟩
  have hy_pt := hD_pt hy
  have hp1 : (m₁₁ y.1, m₁₂ y.1) = g₁_raw y := by
    simp only [m₁₁, m₁₂, hcl_eq hy_pt.1, ← hy_pt.2, Prod.mk.eta]
  have hp2 : (m₂₁ y.1, m₂₂ y.1) = g₂_raw y := by
    simp only [m₂₁, m₂₂, hcl_eq hy_pt.1, ← hy_pt.2, Prod.mk.eta]
  dsimp only; rw [hp1, hp2]
  exact ⟨(hg₁ hy).1, (hg₂ hy).1, fun heq ↦ by
    have h1 := (hg₁ hy).2.1; have h2 := (hg₂ hy).2.1
    linarith [hrs_lt, congrArg Prod.fst heq, congrArg Prod.snd heq]⟩

/-- **Lemma 29 (`\label{lem:29}`, sharp repair on $\mathrm{dom}\,\mathrm{Arg}_G \setminus G$)**:
the set `Arg3Set G` of non-$G$ points where $\mathrm{Arg}_G(y)$ has at least three distinct
elements is countable, and there exist Borel measurable functions `g₁ g₂ : ℝ × ℝ → ℝ × ℝ`
taking values in `G` on `DMulti G` such that `ArgG G y = {g₁ y, g₂ y}` and `g₁ y ≠ g₂ y`
for all `y ∈ DMulti G \ Arg3Set G`. -/
theorem lemma_29 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (Arg3Set G).Countable ∧
      ∃ g₁ g₂ : ℝ × ℝ → ℝ × ℝ, Measurable g₁ ∧ Measurable g₂ ∧
        (∀ y ∈ DMulti G, g₁ y ∈ G ∧ g₂ y ∈ G) ∧
        ∀ y ∈ DMulti G \ Arg3Set G, ArgG G y = {g₁ y, g₂ y} ∧ g₁ y ≠ g₂ y := by
  classical
  let x₀ : ℝ × ℝ := (mintyLeft G 0, mintyRight G 0)
  by_cases hne : (DMulti G).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hA : Arg3Set G = ∅ := Set.eq_empty_of_subset (Arg3Set_subset_DMulti G) hne
    refine ⟨by rw [hA]; exact countable_empty, fun _ ↦ x₀, fun _ ↦ x₀,
      measurable_const, measurable_const, ?_, ?_⟩ <;> simp [hne]
  obtain ⟨u, v, huv_prop, hD_eq⟩ := lemma_28 hG hne
  choose hcnt_n hφ using fun n ↦
    interval_two_selections hG (huv_prop n).1 (huv_prop n).2.1 (huv_prop n).2.2
  choose φ₁ φ₂ hφ₁_m hφ₂_m hφ_prop using hφ
  have hA_cnt : (Arg3Set G).Countable := by
    have heq : Arg3Set G = ⋃ n, (Arg3Set G ∩ DInterval G (u n) (v n)) := by
      rw [← inter_iUnion, ← hD_eq, inter_eq_self_of_subset_left (Arg3Set_subset_DMulti G)]
    rw [heq]; exact countable_iUnion hcnt_n
  let D : ℕ → Set (ℝ × ℝ) := fun n ↦ DInterval G (u n) (v n)
  let F : ℕ → Set (ℝ × ℝ) := fun n ↦ D n \ ⋃ k < n, D k
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n ↦
    (measurableSet_DInterval hG (u n) (v n)).diff
      (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_DInterval hG (u k) (v k))
  have hF_disj : ∀ ⦃i j⦄, i ≠ j → Disjoint (F i) (F j) := fun i j hij ↦
    Set.disjoint_left.2 fun y hyi hyj ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hyj.2 (mem_iUnion₂.2 ⟨i, h, hyi.1⟩)
      · exact hyi.2 (mem_iUnion₂.2 ⟨j, h, hyj.1⟩)
  have hF_union : (⋃ n, F n) = DMulti G := by
    rw [hD_eq]
    refine Subset.antisymm (iUnion_subset fun n ↦ sdiff_subset.trans (subset_iUnion D n))
      fun y hy ↦ ?_
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    have hex : ∃ k, y ∈ D k := ⟨m, hm⟩
    exact mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, fun hlt ↦
      let ⟨k, hk, hDk⟩ := mem_iUnion₂.1 hlt; Nat.find_min hex hk hDk⟩
  let g₁ : ℝ × ℝ → ℝ × ℝ := fun y ↦ if h : ∃ n, y ∈ F n then φ₁ h.choose y else x₀
  let g₂ : ℝ × ℝ → ℝ × ℝ := fun y ↦ if h : ∃ n, y ∈ F n then φ₂ h.choose y else x₀
  have meas_pw : ∀ (ψ : ℕ → ℝ × ℝ → ℝ × ℝ), (∀ n, Measurable (ψ n)) →
      Measurable (fun y ↦ if h : ∃ n, y ∈ F n then ψ h.choose y else x₀) := fun ψ hψ s hs ↦ by
    by_cases hx : x₀ ∈ s
    · have heq : (fun y ↦ if h : ∃ n, y ∈ F n then ψ h.choose y else x₀) ⁻¹' s =
          (⋃ n, F n ∩ ψ n ⁻¹' s) ∪ (⋃ n, F n)ᶜ := by
        ext y; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
        by_cases h : ∃ n, y ∈ F n
        · simp only [h, ↓reduceDIte]
          refine ⟨fun hψs ↦ Or.inl ⟨h.choose, h.choose_spec, hψs⟩, fun h' ↦ h'.elim
            (fun ⟨n, hn, hψs⟩ ↦ ?_) fun hn ↦ absurd trivial hn⟩
          have hne_ch : n = h.choose := by
            by_contra hne_n
            exact Set.disjoint_left.1 (hF_disj hne_n) hn h.choose_spec
          rwa [← hne_ch]
        · simp [h, hx]
      rw [heq]
      exact (MeasurableSet.iUnion fun n ↦ (hF_meas n).inter (hs.preimage (hψ n))).union
        (MeasurableSet.iUnion hF_meas).compl
    · have heq : (fun y ↦ if h : ∃ n, y ∈ F n then ψ h.choose y else x₀) ⁻¹' s =
          ⋃ n, F n ∩ ψ n ⁻¹' s := by
        ext y; simp only [mem_preimage, mem_iUnion, mem_inter_iff]
        by_cases h : ∃ n, y ∈ F n
        · simp only [h, ↓reduceDIte]
          refine ⟨fun hψs ↦ ⟨h.choose, h.choose_spec, hψs⟩, fun ⟨n, hn, hψs⟩ ↦ ?_⟩
          have hne_ch : n = h.choose := by
            by_contra hne_n
            exact Set.disjoint_left.1 (hF_disj hne_n) hn h.choose_spec
          rwa [← hne_ch]
        · simp only [h, ↓reduceDIte, hx, false_iff, not_exists, not_and]
          exact fun n hn _ ↦ h ⟨n, hn⟩
      rw [heq]
      exact MeasurableSet.iUnion fun n ↦ (hF_meas n).inter (hs.preimage (hψ n))
  have hg_mem : ∀ y ∈ DMulti G, g₁ y ∈ ArgG G y ∧ g₂ y ∈ ArgG G y ∧ g₁ y ≠ g₂ y := fun y hy ↦ by
    have hyF : ∃ n, y ∈ F n := mem_iUnion.1 (hF_union.symm ▸ hy)
    have hp1 : g₁ y = φ₁ hyF.choose y := by simp only [g₁, hyF, ↓reduceDIte]
    have hp2 : g₂ y = φ₂ hyF.choose y := by simp only [g₂, hyF, ↓reduceDIte]
    rw [hp1, hp2]
    exact hφ_prop hyF.choose y hyF.choose_spec.1
  refine ⟨hA_cnt, g₁, g₂, meas_pw φ₁ hφ₁_m, meas_pw φ₂ hφ₂_m,
    fun y hy ↦ ⟨(mem_ArgG_iff.1 (hg_mem y hy).1).1, (mem_ArgG_iff.1 (hg_mem y hy).2.1).1⟩,
    fun y hy ↦ ?_⟩
  obtain ⟨hg1A, hg2A, hne12⟩ := hg_mem y hy.1
  refine ⟨Subset.antisymm (fun x hx ↦ ?_) ?_, hne12⟩
  · by_contra hnot; rw [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact hy.2 (mem_Arg3Set_iff.2 ⟨hy.1.1, g₁ y, hg1A, g₂ y, hg2A, x, hx,
      hne12, Ne.symm hnot.1, Ne.symm hnot.2⟩)
  · rintro z (rfl | rfl) <;> assumption

end Papers.arxiv_1906_03309
