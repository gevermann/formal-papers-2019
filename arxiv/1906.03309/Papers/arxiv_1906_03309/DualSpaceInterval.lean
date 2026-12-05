module

public import Papers.arxiv_1906_03309.DualSpaceIntervalBounds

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
# Order Intervals Belong to $\mathcal{D}$ (`arXiv:1906.03309`, Lemma 27 Part 2)

Formalizes the second half of `\label{lem:27}` (`Kyle-one-period.tex:2500-2644`) of Kramkov–Xu
(arXiv:1906.03309):
- Density of the partial order `precOrder` on $\mathrm{dom}\,\mathrm{Arg}_G \setminus G$
  (`exists_strict_between_precOrder`).
- Connectedness of the first-coordinate projection of `DInterval G y0 y1`
  (`fst_image_DInterval_eq_Icc`).
- Explicit graph representation `lemma_27_graph_Icc` and `lemma_27`
  (`DInterval G y0 y1 ∈ DClass`).

## Main declarations

- `exists_strict_between_precOrder`
- `fst_image_DInterval_eq_Icc`
- `lemma_27_graph_Icc`, `lemma_27`

## Source correspondence

Anchored to `Kyle-one-period.tex` (arXiv:1906.03309):
- Lines 2500–2511 (`\label{lem:27}`): `lemma_27`, `lemma_27_graph_Icc`
- Lines 2620–2643: `exists_strict_between_precOrder`, `fst_image_DInterval_eq_Icc`
-/

public section

noncomputable section

namespace Papers.arxiv_1906_03309

open Filter Set Topology

/-! ### 0. Internal Determinant, Reflection, and Compact-Box Helpers -/

private def det2' (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private theorem det2'_apply (a b : ℝ × ℝ) : det2' a b = a.1 * b.2 - a.2 * b.1 := rfl

private theorem mono_cost''' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {r s : ℝ × ℝ}
    (hr : r ∈ G) (hs : s ∈ G) : 0 ≤ cost r s :=
  (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1 r hr s hs

private theorem monotone_pair_order'' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {a b : ℝ × ℝ} (ha : a ∈ G) (hb : b ∈ G) :
    (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2) := by
  have hc := mono_cost''' hG ha hb; rw [cost_apply] at hc
  rcases le_or_gt a.1 b.1 with h1 | h1 <;> rcases le_or_gt a.2 b.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with h1e | _ <;> [exact Or.inr ⟨h1e.ge, h2.le⟩; nlinarith]
  · rcases eq_or_lt_of_le h2 with h2e | _ <;> [exact Or.inr ⟨h1.le, h2e.ge⟩; nlinarith]
  · exact Or.inr ⟨h1.le, h2.le⟩

private theorem isMaximalMonotoneSet_neg_preimage'' {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : IsMaximalMonotoneSet ((fun x ↦ -x) ⁻¹' G) :=
  (isMaximalMonotoneSet_iff_pointwise _).2
    ⟨(isMonotoneSet_def _).2 fun _ hr _ hs ↦
      (mono_cost''' hG hr hs).trans_eq (by simp [cost_apply]; ring),
     fun z hz ↦ ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (-z) fun r hr ↦
      (hz (-r) (by simpa using hr)).trans_eq (by simp [cost_apply]; ring)⟩

private theorem isAbove_neg_preimage_iff'' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y : ℝ × ℝ) : IsAbove ((fun x ↦ -x) ⁻¹' G) (-y) ↔ IsBelow G y := by
  rw [isAbove_iff_exists (isMaximalMonotoneSet_neg_preimage'' hG), isBelow_iff_exists hG]
  exact ⟨fun ⟨z, hz, h1, h2⟩ ↦ ⟨-z, hz, by
      simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩⟩,
    fun ⟨z, hz, h1, h2⟩ ↦ ⟨-z, by simpa using hz, by simp [h1], by simp [h2]⟩⟩

private theorem isAbove_coord_lt'' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∉ G) (ha : IsAbove G y) (hx : x ∈ ArgG G y) :
    y.1 < x.1 ∧ x.2 < y.2 := by
  have hlt := (phiG_lt_zero_iff hG).2 hy
  rw [(mem_ArgG_iff.1 hx).2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
  exact ha.lt_of_cost_neg hG (mem_ArgG_iff.1 hx).1 hlt

private theorem isAbove_of_mem_curvedTriangle_ne'' {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y r s z : ℝ × ℝ} (hy : y ∈ domArg G \ G) (ha : IsAbove G y)
    (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y) (hz : z ∈ curvedTriangle G y r s) (hne : z ≠ y) :
    y.1 < z.1 ∧ z.2 < y.2 := by
  rw [mem_curvedTriangle_iff_of_isAbove ha] at hz
  obtain ⟨hr1, _⟩ := isAbove_coord_lt'' hG hy.2 ha hr
  obtain ⟨_, hs2⟩ := isAbove_coord_lt'' hG hy.2 ha hs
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

private def antiSwap' (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, -x.1)
private theorem antiSwap'_antiSwap' (x : ℝ × ℝ) : antiSwap' (antiSwap' x) = x := by
  simp [antiSwap']
private theorem cost_antiSwap' (x y : ℝ × ℝ) : cost (antiSwap' x) (antiSwap' y) = cost x y := by
  simp only [cost_apply, antiSwap']; ring

private theorem antiSwap'_smul_add (a b : ℝ) (p q : ℝ × ℝ) :
    a • antiSwap' p + b • antiSwap' q = antiSwap' (a • p + b • q) := by
  ext <;> simp [antiSwap', smul_eq_mul] <;> ring

private theorem det2'_cramer (a b c : ℝ × ℝ) (hD : det2' a b ≠ 0) :
    c = (det2' c b / det2' a b) • a + (det2' a c / det2' a b) • b := by
  ext <;> (dsimp; field_simp [hD]; simp only [det2'_apply]; ring)

private theorem eq_affine_of_sub_eq {w r s c : ℝ × ℝ} {a b : ℝ}
    (h : c - w = a • (r - w) + b • (s - w)) : c = (1 - a - b) • w + a • r + b • s := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h1 h2
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> linarith

private theorem det2'_pos_of_isAbove_lt_ne {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {w r s : ℝ × ℝ} (hw : w ∉ G) (ha : IsAbove G w) (hr : r ∈ ArgG G w)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) (hne : r ≠ s) : 0 < det2' (r - w) (s - w) := by
  obtain ⟨hr1, hr2⟩ := isAbove_coord_lt'' hG hw ha hr
  rw [show det2' (r - w) (s - w) = (r.1 - w.1) * (s.2 - r.2) +
      (w.2 - r.2) * (s.1 - r.1) from by simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring]
  rcases lt_or_eq_of_le hrs.1 with h1 | h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 hr1).le (sub_nonneg.2 hrs.2))
      (mul_pos (sub_pos.2 hr2) (sub_pos.2 h1))
  · have h2 := lt_of_le_of_ne hrs.2 fun h ↦ hne (Prod.ext h1 h)
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hr1) (sub_pos.2 h2))
      (mul_nonneg (sub_pos.2 hr2).le (sub_nonneg.2 hrs.1))

private theorem isMaximalMonotoneSet_antiSwap'_preimage {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : IsMaximalMonotoneSet (antiSwap' ⁻¹' G) :=
  (isMaximalMonotoneSet_iff_pointwise _).2
    ⟨(isMonotoneSet_def _).2 fun _ hr _ hs ↦
        (mono_cost''' hG hr hs).trans_eq (cost_antiSwap' _ _),
     fun z hz ↦ ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (antiSwap' z) fun r hr ↦ by
      have h := hz (antiSwap' r) (by simpa [mem_preimage, antiSwap'_antiSwap'] using hr)
      rwa [← cost_antiSwap', antiSwap'_antiSwap'] at h⟩

private theorem phiG_antiSwap'_preimage (G : Set (ℝ × ℝ)) (w : ℝ × ℝ) :
    phiG (antiSwap' ⁻¹' G) w = phiG G (antiSwap' w) :=
  le_antisymm
    (le_phiG_iff.2 fun x hx ↦ (phiG_le_cost (G := antiSwap' ⁻¹' G) (y := w) (x := antiSwap' x)
      (by simpa [mem_preimage, antiSwap'_antiSwap'] using hx)).trans_eq
      (congrArg _ (by rw [← cost_antiSwap', antiSwap'_antiSwap'])))
    (le_phiG_iff.2 fun x hx ↦ (phiG_le_cost (G := G) (y := antiSwap' w) (x := antiSwap' x)
      hx).trans_eq (congrArg _ (cost_antiSwap' x w)))

private theorem mem_ArgG_antiSwap'_iff (G : Set (ℝ × ℝ)) (x y : ℝ × ℝ) :
    x ∈ ArgG (antiSwap' ⁻¹' G) y ↔ antiSwap' x ∈ ArgG G (antiSwap' y) := by
  simp only [mem_ArgG_iff, mem_preimage, phiG_antiSwap'_preimage, cost_antiSwap']

private theorem antiSwap'_domArg_sdiff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} (hy : y ∈ domArg G \ G) :
    antiSwap' y ∈ domArg (antiSwap' ⁻¹' G) \ (antiSwap' ⁻¹' G) :=
  ⟨mem_domArg_iff.2 (let ⟨x, hx⟩ := mem_domArg_iff.1 hy.1; ⟨antiSwap' x,
    (mem_ArgG_antiSwap'_iff G _ _).2 (by simpa [antiSwap'_antiSwap'] using hx)⟩),
   fun hm ↦ hy.2 (by simpa [mem_preimage, antiSwap'_antiSwap'] using hm)⟩

private theorem isAbove_antiSwap'_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y : ℝ × ℝ) : IsAbove (antiSwap' ⁻¹' G) (antiSwap' y) ↔ IsAbove G y := by
  rw [isAbove_iff_exists (isMaximalMonotoneSet_antiSwap'_preimage hG), isAbove_iff_exists hG]
  exact ⟨fun ⟨z, hz, _⟩ ↦ ⟨antiSwap' z, hz, by dsimp [antiSwap'] at *; exact ⟨by linarith,
    by linarith⟩⟩, fun ⟨z, hz, h1, h2⟩ ↦ ⟨antiSwap' z,
      by simpa [mem_preimage, antiSwap'_antiSwap'] using hz, by simp [antiSwap', h2],
      by simp [antiSwap', h1]⟩⟩

private theorem mem_curvedTriangle_antiSwap'_iff_of_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ} (ha : IsAbove G y) (r s z : ℝ × ℝ) :
    z ∈ curvedTriangle G y r s ↔
      antiSwap' z ∈
        curvedTriangle (antiSwap' ⁻¹' G) (antiSwap' y) (antiSwap' s) (antiSwap' r) := by
  have ha' := (isAbove_antiSwap'_iff hG y).2 ha
  rw [mem_curvedTriangle_iff_of_isAbove ha, mem_curvedTriangle_iff_of_isAbove ha']
  refine and_congr ?_ ?_
  · rw [← isAbove_antiSwap'_iff hG z]; exact or_congr_right (by simp [antiSwap'])
  · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [antiSwap'] at * <;> linarith

private theorem antiSwap'_mem_interior_domPhi {G : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hz : z ∈ interior (domPhi G)) :
    antiSwap' z ∈ interior (domPhi (antiSwap' ⁻¹' G)) := by
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    ⟨⟨fun p ↦ (-p.2, -p.1), fun p ↦ (-p.2, -p.1),
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩, by fun_prop, by fun_prop⟩
  have hdom : domPhi (antiSwap' ⁻¹' G) = e ⁻¹' domPhi G := by
    ext u; simp only [mem_domPhi_iff, mem_preimage, phiG_antiSwap'_preimage]; rfl
  rw [hdom, ← e.preimage_interior]; simpa [e, antiSwap'] using hz

private theorem precOrder_antiSwap'_iff_of_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y0 y1 : ℝ × ℝ} (ha1 : IsAbove G y1) :
    precOrder (antiSwap' ⁻¹' G) (antiSwap' y0) (antiSwap' y1) ↔ precOrder G y0 y1 := by
  have fwd : ∀ (H : Set (ℝ × ℝ)), IsMaximalMonotoneSet H → ∀ a b : ℝ × ℝ,
      IsAbove H b → precOrder H a b →
      precOrder (antiSwap' ⁻¹' H) (antiSwap' a) (antiSwap' b) := fun H hH a b hab h ↦ by
    obtain ⟨ha, hb, r, hr, s, hs, hrs1, hrs2, hmem⟩ := (precOrder_def _ _ _).1 h
    refine (precOrder_def _ _ _).2 ⟨antiSwap'_domArg_sdiff ha, antiSwap'_domArg_sdiff hb,
      antiSwap' s, (mem_ArgG_antiSwap'_iff H _ _).2 (by simpa [antiSwap'_antiSwap'] using hs),
      antiSwap' r, (mem_ArgG_antiSwap'_iff H _ _).2 (by simpa [antiSwap'_antiSwap'] using hr),
      by simp [antiSwap', hrs2], by simp [antiSwap', hrs1],
      (mem_curvedTriangle_antiSwap'_iff_of_isAbove hH hab r s a).1 hmem⟩
  refine ⟨fun h ↦ ?_, fwd G hG y0 y1 ha1⟩
  have h' := fwd (antiSwap' ⁻¹' G) (isMaximalMonotoneSet_antiSwap'_preimage hG)
    (antiSwap' y0) (antiSwap' y1) ((isAbove_antiSwap'_iff hG y1).2 ha1) h
  have heq : antiSwap' ⁻¹' (antiSwap' ⁻¹' G) = G := by ext x; simp [antiSwap'_antiSwap']
  rw [heq, antiSwap'_antiSwap', antiSwap'_antiSwap'] at h'
  exact h'

private theorem exists_compact_ArgG_box_of_segment {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {z0 z1 : ℝ × ℝ}
    (hz0 : z0 ∈ interior (domPhi G)) (hz1 : z1 ∈ interior (domPhi G)) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ G ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • z0 + t • z1 ∈ interior (domPhi G) ∧
        ArgG G ((1 - t) • z0 + t • z1) ⊆ K := by
  obtain ⟨hz0_1, hz0_2⟩ := show z0 ∈ interior (proj1 G) ×ˢ interior (proj2 G) from
    interior_domPhi_eq_prod hG ▸ hz0
  obtain ⟨hz1_1, hz1_2⟩ := show z1 ∈ interior (proj1 G) ×ˢ interior (proj2 G) from
    interior_domPhi_eq_prod hG ▸ hz1
  obtain ⟨x0, hx0G, hx01, _, hx02, _⟩ := exists_box_of_mem_interior_proj_prod hG
    (y := (min z0.1 z1.1, min z0.2 z1.2))
    (by rcases min_choice z0.1 z1.1 with h | h <;> dsimp only <;> rw [h] <;> assumption)
    (by rcases min_choice z0.2 z1.2 with h | h <;> dsimp only <;> rw [h] <;> assumption)
  obtain ⟨_, _, x1, hx1G, _, hx11, _, hx12⟩ := exists_box_of_mem_interior_proj_prod hG
    (y := (max z0.1 z1.1, max z0.2 z1.2))
    (by rcases max_choice z0.1 z1.1 with h | h <;> dsimp only <;> rw [h] <;> assumption)
    (by rcases max_choice z0.2 z1.2 with h | h <;> dsimp only <;> rw [h] <;> assumption)
  refine ⟨G ∩ (Icc x0.1 x1.1 ×ˢ Icc x0.2 x1.2),
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hG.isClosed.inter (isClosed_Icc.prod isClosed_Icc)) inter_subset_right,
    inter_subset_left, fun t ht ↦ ?_⟩
  have hconv : (1 - t) • z0 + t • z1 ∈ interior (domPhi G) :=
    (convex_domPhi hG).interior.segment_subset hz0 hz1
      ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, by ring, rfl⟩
  refine ⟨hconv, fun x hx ↦ ⟨(mem_ArgG_iff.1 hx).1, ?_⟩⟩
  have hcost : cost x ((1 - t) • z0 + t • z1) ≤ 0 := by
    have hle := phiG_nonpos hG ((1 - t) • z0 + t • z1)
    rwa [(mem_ArgG_iff.1 hx).2, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  exact mem_Icc_of_box_of_cost_nonpos hG hx0G hx1G
    (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        nlinarith [min_le_left z0.1 z1.1, min_le_right z0.1 z1.1, ht.1, ht.2])
    (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        nlinarith [le_max_left z0.1 z1.1, le_max_right z0.1 z1.1, ht.1, ht.2])
    (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith [min_le_left z0.2 z1.2, min_le_right z0.2 z1.2, ht.1, ht.2])
    (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith [le_max_left z0.2 z1.2, le_max_right z0.2 z1.2, ht.1, ht.2])
    (mem_ArgG_iff.1 hx).1 hcost

private theorem mem_ArgG_of_tendsto_segment {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {z0 z1 x : ℝ × ℝ} (hz0 : z0 ∈ interior (domPhi G)) (hz1 : z1 ∈ interior (domPhi G))
    {s : ℕ → ℝ} {t : ℝ} (hs : ∀ k, s k ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hs_lim : Tendsto s atTop (𝓝 t)) {u : ℕ → ℝ × ℝ}
    (huA : ∀ k, u k ∈ ArgG G ((1 - s k) • z0 + s k • z1))
    (hu_lim : Tendsto u atTop (𝓝 x)) (hxG : x ∈ G) :
    x ∈ ArgG G ((1 - t) • z0 + t • z1) := by
  have hz_cont : Continuous (fun r : ℝ ↦ (1 - r) • z0 + r • z1) := by fun_prop
  have hzt_lim : Tendsto (fun k ↦ (1 - s k) • z0 + s k • z1) atTop
      (𝓝 ((1 - t) • z0 + t • z1)) := (hz_cont.tendsto t).comp hs_lim
  have hconv : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • z0 + r • z1 ∈ domPhi G := fun r hr ↦
    interior_subset ((convex_domPhi hG).interior.segment_subset hz0 hz1
      ⟨1 - r, r, sub_nonneg.2 hr.2, hr.1, by ring, rfl⟩)
  have hphi_lim := (continuousOn_toReal_phiG_domPhi hG _ (hconv t ht)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzt_lim
      (Eventually.of_forall fun k ↦ hconv _ (hs k)))
  have heq : (phiG G ((1 - t) • z0 + t • z1)).toReal = cost x ((1 - t) • z0 + t • z1) :=
    tendsto_nhds_unique
      (hphi_lim.congr fun k ↦ by dsimp; rw [(mem_ArgG_iff.1 (huA k)).2, EReal.toReal_coe])
      (continuous_cost.continuousAt.tendsto.comp (hu_lim.prodMk_nhds hzt_lim))
  refine mem_ArgG_iff.2 ⟨hxG, ?_⟩
  rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty _)
    (ne_of_gt (mem_domPhi_iff.1 (hconv t ht))), heq]

private theorem isClosed_Icc_inter_exists_ArgG {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {z0 z1 : ℝ × ℝ}
    (hz0 : z0 ∈ interior (domPhi G)) (hz1 : z1 ∈ interior (domPhi G))
    {F : Set (ℝ × ℝ)} (hF : IsClosed F) :
    IsClosed {t ∈ Icc (0 : ℝ) 1 | ∃ x ∈ ArgG G ((1 - t) • z0 + t • z1), x ∈ F} := by
  obtain ⟨K, hK_compact, hK_G, hK_sub⟩ := exists_compact_ArgG_box_of_segment hG hz0 hz1
  rw [← isSeqClosed_iff_isClosed]
  intro tn t htn hlim
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.isSeqClosed (fun n ↦ (htn n).1) hlim
  choose xn hxnA hxnF using fun n ↦ (htn n).2
  have hxnK : ∀ n, xn n ∈ K ∩ F := fun n ↦ ⟨(hK_sub (tn n) (htn n).1).2 (hxnA n), hxnF n⟩
  obtain ⟨x, hxKF, φ, hφ_mono, hφ_lim⟩ := (hK_compact.inter_right hF).isSeqCompact hxnK
  exact ⟨ht_Icc, x, mem_ArgG_of_tendsto_segment hG hz0 hz1 (fun k ↦ (htn (φ k)).1) ht_Icc
    (hlim.comp hφ_mono.tendsto_atTop) (fun k ↦ hxnA (φ k)) hφ_lim (hK_G hxKF.1), hxKF.2⟩

private theorem exists_strict_between_of_mem_segment {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {w0 w1 x1 : ℝ × ℝ}
    (hw0 : w0 ∈ domArg G \ G) (hw1 : w1 ∈ domArg G \ G) (hne : w0 ≠ w1)
    (hx1 : x1 ∈ ArgG G w1) (hseg : w0 ∈ segment ℝ x1 w1) :
    ∃ w ∈ domArg G \ G, precOrder G w0 w ∧ precOrder G w w1 ∧ w ≠ w0 ∧ w ≠ w1 := by
  obtain ⟨a, b, ha, hb, hab, hw0_eq⟩ := hseg
  have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ hne <| by
    rw [← h, zero_smul, zero_add, show b = 1 by linarith, one_smul] at hw0_eq; exact hw0_eq.symm
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦ hw0.2 <| by
    rw [← h, zero_smul, add_zero, show a = 1 by linarith, one_smul] at hw0_eq
    exact hw0_eq ▸ (mem_ArgG_iff.1 hx1).1
  let w : ℝ × ℝ := (1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1
  have hw_open1 : w ∈ openSegment ℝ x1 w1 :=
    ⟨a / 2, (b + 1) / 2, half_pos ha_pos, by positivity, by linarith, by
      dsimp only [w]; rw [← hw0_eq]; ext <;> simp [smul_eq_mul] <;> ring⟩
  have hw0_open : w0 ∈ openSegment ℝ x1 w := by
    have hden : 0 < (b + 1) / 2 := by positivity
    have hlt : b < (b + 1) / 2 := by linarith
    have ha_eq : a = 1 - b := by linarith
    refine ⟨1 - b / ((b + 1) / 2), b / ((b + 1) / 2), sub_pos.2 ((div_lt_one hden).2 hlt),
      div_pos hb_pos hden, by ring, ?_⟩
    dsimp only [w]; rw [← hw0_eq, ha_eq]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hden.ne'] <;> ring
  have hw_grad : w ∈ domGradPhi G := (lemma_22 hG hw1 hx1).1 hw_open1
  have hdc : DcPhi G w = x1 := ((lemma_22 hG hw1 hx1).2 w hw_open1).1
  have hwG : w ∉ G := fun hm ↦ by
    obtain ⟨_, _, h2, _, hlt⟩ := (lemma_22 hG hw1 hx1).2 w hw_open1
    rw [(phiG_eq_zero_iff hG).2 hm, EReal.toReal_zero, div_zero] at h2; linarith
  have hx1_w : x1 ∈ ArgG G w := by rw [lemma_24 hG ⟨hw_grad, hwG⟩, hdc]; rfl
  have hw_dom : w ∈ domArg G \ G := ⟨mem_domArg_iff.2 ⟨x1, hx1_w⟩, hwG⟩
  refine ⟨w, hw_dom,
    (precOrder_def _ _ _).2 ⟨hw0, hw_dom, x1, hx1_w, x1, hx1_w, le_rfl, le_rfl,
      (curvedTriangle_eq_segment hG hw_dom hx1_w).symm ▸
        openSegment_subset_segment ℝ x1 w hw0_open⟩,
    (precOrder_def _ _ _).2 ⟨hw_dom, hw1, x1, hx1, x1, hx1, le_rfl, le_rfl,
      (curvedTriangle_eq_segment hG hw1 hx1).symm ▸ openSegment_subset_segment ℝ x1 w1 hw_open1⟩,
    fun h ↦ hne (by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at h1 h2
      ext <;> linarith),
    fun h ↦ hne (by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at h1 h2
      ext <;> linarith)⟩

private theorem open_triangle_decomp {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {w0 w1 r1 s1 : ℝ × ℝ} (hw0 : w0 ∈ domArg G \ G) (hw1 : w1 ∈ domArg G \ G) (hne : w0 ≠ w1)
    (ha1 : IsAbove G w1) (hr1 : r1 ∈ ArgG G w1) (hs1 : s1 ∈ ArgG G w1)
    (hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2) (hrs_ne : r1 ≠ s1)
    (hw0_tri : w0 ∈ curvedTriangle G w1 r1 s1)
    (hnot_r : w0 ∉ segment ℝ r1 w1) (hnot_s : w0 ∉ segment ℝ s1 w1) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β < 1 ∧
      w0 = (1 - α - β) • w1 + α • r1 + β • s1 := by
  obtain ⟨hr1_1, hr1_2⟩ := isAbove_coord_lt'' hG hw1.2 ha1 hr1
  obtain ⟨hs1_1, hs1_2⟩ := isAbove_coord_lt'' hG hw1.2 ha1 hs1
  obtain ⟨hw10_1, hw10_2⟩ := isAbove_of_mem_curvedTriangle_ne'' hG hw1 ha1 hr1 hs1 hw0_tri hne
  have hm := (mem_curvedTriangle_iff_of_isAbove ha1).1 hw0_tri
  have ha0 : IsAbove G w0 := hm.1.resolve_right hw0.2
  have hD_pos : 0 < det2' (r1 - w1) (s1 - w1) :=
    det2'_pos_of_isAbove_lt_ne hG hw1.2 ha1 hr1 hrs1 hrs_ne
  let D : ℝ := det2' (r1 - w1) (s1 - w1)
  let α : ℝ := det2' (w0 - w1) (s1 - w1) / D
  let β : ℝ := det2' (r1 - w1) (w0 - w1) / D
  have hα_nn : 0 ≤ α := div_nonneg
    (by simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; linarith [hm.2.2.2.2]) hD_pos.le
  have hβ_nn : 0 ≤ β := div_nonneg
    (by simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; linarith [hm.2.2.2.1]) hD_pos.le
  have hlin : w0 - w1 = α • (r1 - w1) + β • (s1 - w1) := det2'_cramer _ _ _ hD_pos.ne'
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn fun h0 ↦ hnot_s <| by
    have hdet0 : (w0.1 - w1.1) * (s1.2 - w1.2) = (w0.2 - w1.2) * (s1.1 - w1.1) := by
      have hnum : det2' (w0 - w1) (s1 - w1) = 0 := by
        dsimp only [α] at h0; exact (div_eq_zero_iff.1 h0.symm).resolve_right hD_pos.ne'
      simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub] at hnum; linarith
    have hw0s1 : w0.1 ≤ s1.1 :=
      Set.mem_Iic.1 (Set.mem_prod.1 (convexHull_min (fun p hp ↦ by
          refine Set.mem_prod.2 ⟨Set.mem_Iic.2 ?_, trivial⟩
          rcases (by simpa using hp : p = w1 ∨ p = r1 ∨ p = s1) with rfl | rfl | rfl <;>
            [linarith; linarith; exact le_rfl])
        ((convex_Iic s1.1).prod convex_univ)
        (curvedTriangle_subset_convexHull hG hw1 hr1 hs1 hrs1 hw0_tri))).1
    refine (segment_symm ℝ s1 w1).symm ▸ ⟨_, _,
      sub_nonneg.2 ((div_le_one (sub_pos.2 hs1_1)).2 (sub_le_sub_right hw0s1 _)),
      div_nonneg (sub_pos.2 hw10_1).le (sub_pos.2 hs1_1).le, by ring, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [(sub_pos.2 hs1_1).ne'] <;> linarith
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn fun h0 ↦ hnot_r <| by
    have hdet0 : (w0.1 - w1.1) * (r1.2 - w1.2) = (w0.2 - w1.2) * (r1.1 - w1.1) := by
      have hnum : det2' (r1 - w1) (w0 - w1) = 0 := by
        dsimp only [β] at h0; exact (div_eq_zero_iff.1 h0.symm).resolve_right hD_pos.ne'
      simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub] at hnum; linarith
    rcases le_or_gt w0.1 r1.1 with hw0r1 | hr1w0
    · refine (segment_symm ℝ r1 w1).symm ▸ ⟨_, _,
        sub_nonneg.2 ((div_le_one (sub_pos.2 hr1_1)).2 (sub_le_sub_right hw0r1 _)),
        div_nonneg (sub_pos.2 hw10_1).le (sub_pos.2 hr1_1).le, by ring, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [(sub_pos.2 hr1_1).ne'] <;> linarith
    · exfalso
      have hw02 : w0.2 < r1.2 := by nlinarith [sub_pos.2 hr1_1, sub_neg.2 hr1_2]
      obtain ⟨g, hgG, hwg1, hwg2⟩ := (isAbove_iff_exists hG).1 ha0
      have hc := mono_cost''' hG (mem_ArgG_iff.1 hr1).1 hgG; rw [cost_apply] at hc
      nlinarith [mul_neg_of_pos_of_neg
        (by linarith : 0 < g.1 - r1.1) (by linarith : g.2 - r1.2 < 0)]
  have hsum_lt : α + β < 1 := by
    by_contra hge; rw [not_lt] at hge
    let t : ℝ := β / (α + β)
    let p : ℝ × ℝ := (1 - t) • r1 + t • s1
    have hp_cost : cost p w1 ≤ cost r1 w1 := by
      have hid : cost p w1 = (1 - t) * cost r1 w1 + t * cost s1 w1 -
          t * (1 - t) * ((s1.1 - r1.1) * (s1.2 - r1.2)) := by
        simp only [p, cost_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring
      have hcr : cost r1 w1 = cost s1 w1 := by
        rw [← EReal.coe_eq_coe_iff, ← (mem_ArgG_iff.1 hr1).2, (mem_ArgG_iff.1 hs1).2]
      have hprod : 0 ≤ t * (1 - t) * ((s1.1 - r1.1) * (s1.2 - r1.2)) :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (div_le_one_of_le₀ (by linarith)
          (by linarith)))) (mul_nonneg (sub_nonneg.2 hrs1.1) (sub_nonneg.2 hrs1.2))
      rw [← hcr] at hid
      have hsumc : (1 - t) * cost r1 w1 + t * cost r1 w1 = cost r1 w1 := by ring
      linarith
    have h1 : w1.1 < p.1 := by
      simp only [p, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [div_nonneg hβ_pos.le (by linarith : 0 ≤ α + β),
        sub_nonneg.2 (div_le_one_of_le₀ (by linarith : β ≤ α + β) (by linarith : 0 ≤ α + β))]
    have h2 : p.2 < w1.2 := by
      simp only [p, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [div_nonneg hβ_pos.le (by linarith : 0 ≤ α + β),
        sub_nonneg.2 (div_le_one_of_le₀ (by linarith : β ≤ α + β) (by linarith : 0 ≤ α + β))]
    have hw01 : w0.1 - w1.1 = (α + β) * (p.1 - w1.1) := by
      have h := congrArg Prod.fst hlin
      simp only [p, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, t] at h ⊢
      field_simp [(by linarith : α + β ≠ 0)] at h ⊢; linarith
    have hw02 : w0.2 - w1.2 = (α + β) * (p.2 - w1.2) := by
      have h := congrArg Prod.snd hlin
      simp only [p, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, t] at h ⊢
      field_simp [(by linarith : α + β ≠ 0)] at h ⊢; linarith
    obtain ⟨g, hgG, hwg1, hwg2⟩ := (isAbove_iff_exists hG).1 ha0
    have hpg := phiG_le_cost (y := w1) hgG
    rw [(mem_ArgG_iff.1 hr1).2, EReal.coe_le_coe_iff] at hpg
    simp only [cost_apply] at hpg hp_cost
    have : (p.1 - w1.1) * (w1.2 - p.2) < (g.1 - w1.1) * (w1.2 - g.2) :=
      mul_lt_mul'' (by nlinarith) (by nlinarith) (sub_pos.2 h1).le (sub_pos.2 h2).le
    linarith
  exact ⟨α, β, hα_pos, hβ_pos, hsum_lt, eq_affine_of_sub_eq hlin⟩

private theorem ArgG_eq_singleton_of_openSegment {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y x z : ℝ × ℝ} (hy : y ∈ domArg G \ G)
    (hx : x ∈ ArgG G y) (hz : z ∈ openSegment ℝ x y) :
    z ∈ interior (domPhi G) ∧ z ∉ G ∧ ArgG G z = {x} := by
  have h22 := lemma_22 hG hy hx
  have hz_grad : z ∈ domGradPhi G := h22.1 hz
  have hdc : DcPhi G z = x := (h22.2 z hz).1
  have hzG : z ∉ G := fun hm ↦ by
    obtain ⟨_, _, h2, _, hlt⟩ := h22.2 z hz
    rw [(phiG_eq_zero_iff hG).2 hm, EReal.toReal_zero, div_zero] at h2; linarith
  have hzy : z ≠ y := fun h ↦ by
    obtain ⟨a, b, ha, hb, hab, hze⟩ := hz
    have hxy : x = y := by
      have : a • (x - y) = 0 := by
        calc a • (x - y) = a • x + b • y - (a + b) • y := by rw [smul_sub, add_smul]; abel
          _ = z - y := by rw [hze, hab, one_smul]
          _ = 0 := sub_eq_zero.2 h
      rcases smul_eq_zero.1 this with rfl | hxy
      · exact absurd ha (lt_irrefl 0)
      · exact sub_eq_zero.1 hxy
    exact hy.2 (hxy ▸ (mem_ArgG_iff.1 hx).1)
  have hz_int := mem_interior_domPhi_of_mem_curvedTriangle hG hy hx hx ⟨le_rfl, le_rfl⟩
    ((curvedTriangle_eq_segment hG hy hx).symm ▸ openSegment_subset_segment ℝ x y hz) hzy hzG
  exact ⟨hz_int, hzG, by rw [lemma_24 hG ⟨hz_grad, hzG⟩, hdc]⟩

private theorem segment_z0_z1_not_lower_right {w0 w1 r1 s1 : ℝ × ℝ} {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hab : α + β < 1)
    (hw0_eq : w0 = (1 - α - β) • w1 + α • r1 + β • s1)
    (hD : 0 < det2' (r1 - w1) (s1 - w1)) (hs11 : w0.1 < s1.1) (hr12 : r1.2 < w0.2)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let z0 := ((1 - α - β) / (1 - β)) • w1 + (α / (1 - β)) • r1
    let z1 := ((1 - α - β) / (1 - α)) • w1 + (β / (1 - α)) • s1
    let p := (1 - t) • z0 + t • z1
    ¬ (w0.1 ≤ p.1 ∧ p.2 ≤ w0.2) := by
  intro z0 z1 p ⟨hp1, hp2⟩
  have h1b : 0 < 1 - β := by linarith
  have h1a : 0 < 1 - α := by linarith
  let cs : ℝ := (1 - t) * β / (1 - β)
  let cr : ℝ := t * α / (1 - α)
  have hcs_nn : 0 ≤ cs := div_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hβ.le) h1b.le
  have hcr_nn : 0 ≤ cr := div_nonneg (mul_nonneg ht.1 hα.le) h1a.le
  have hsum_pos : 0 < cs + cr := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · dsimp only [cs, cr]; positivity
    · exact add_pos_of_nonneg_of_pos hcs_nn (div_pos (mul_pos ht0 hα) h1a)
  have hp_sub1 : p.1 - w0.1 = -(cs * (s1.1 - w0.1) + cr * (r1.1 - w0.1)) := by
    simp only [p, z0, z1, cs, cr, hw0_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [h1b.ne', h1a.ne']; ring
  have hp_sub2 : p.2 - w0.2 = -(cs * (s1.2 - w0.2) + cr * (r1.2 - w0.2)) := by
    simp only [p, z0, z1, cs, cr, hw0_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [h1b.ne', h1a.ne']; ring
  have hA : cs * (s1.1 - w0.1) + cr * (r1.1 - w0.1) ≤ 0 := by linarith
  have hB : 0 ≤ cs * (s1.2 - w0.2) + cr * (r1.2 - w0.2) := by linarith
  have hcr_pos : 0 < cr := by
    by_contra h0; have hcr0 : cr = 0 := le_antisymm (not_lt.1 h0) hcr_nn
    rw [hcr0, zero_mul, add_zero] at hA
    linarith [mul_pos (by linarith : 0 < cs) (sub_pos.2 hs11)]
  have hcs_pos : 0 < cs := by
    by_contra h0; have hcs0 : cs = 0 := le_antisymm (not_lt.1 h0) hcs_nn
    rw [hcs0, zero_mul, zero_add] at hB
    linarith [mul_neg_of_pos_of_neg hcr_pos (sub_neg.2 hr12)]
  have hr11_lt : r1.1 < w0.1 := by
    by_contra h; rw [not_lt] at h
    linarith [mul_pos hcs_pos (sub_pos.2 hs11), mul_nonneg hcr_nn (sub_nonneg.2 h)]
  have hs12_gt : w0.2 < s1.2 := by
    by_contra h; rw [not_lt] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos hcs_nn (sub_nonpos.2 h),
      mul_neg_of_pos_of_neg hcr_pos (sub_neg.2 hr12)]
  have hdet_le : det2' (r1 - w0) (s1 - w0) ≤ 0 := by
    have hmul : (cs * (s1.1 - w0.1)) * (cr * (w0.2 - r1.2)) ≤
        (cr * (w0.1 - r1.1)) * (cs * (s1.2 - w0.2)) :=
      mul_le_mul (by linarith) (by linarith) (mul_nonneg hcr_nn (sub_pos.2 hr12).le)
        (mul_nonneg hcr_nn (sub_pos.2 hr11_lt).le)
    have hprod : 0 < cs * cr := mul_pos hcs_pos hcr_pos
    have hid : (cs * (s1.1 - w0.1)) * (cr * (w0.2 - r1.2)) -
        (cr * (w0.1 - r1.1)) * (cs * (s1.2 - w0.2)) =
        (cs * cr) * det2' (r1 - w0) (s1 - w0) := by
      simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring
    nlinarith
  have hdet_eq : det2' (r1 - w0) (s1 - w0) = (1 - α - β) * det2' (r1 - w1) (s1 - w1) := by
    simp only [hw0_eq, det2'_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  nlinarith [mul_pos (show 0 < 1 - α - β by linarith) hD]

private theorem segment_z0_z1_mem_curvedTriangle {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {w1 r1 s1 : ℝ × ℝ} {α β t : ℝ}
    (hw1 : w1 ∈ domArg G \ G) (ha1 : IsAbove G w1) (hr1 : r1 ∈ ArgG G w1) (hs1 : s1 ∈ ArgG G w1)
    (hα : 0 < α) (hβ : 0 < β) (hab : α + β < 1) (hD : 0 < det2' (r1 - w1) (s1 - w1))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let z0 := ((1 - α - β) / (1 - β)) • w1 + (α / (1 - β)) • r1
    let z1 := ((1 - α - β) / (1 - α)) • w1 + (β / (1 - α)) • s1
    let p := (1 - t) • z0 + t • z1
    p ≠ w1 ∧ (IsAbove G p → p ∈ curvedTriangle G w1 r1 s1) := by
  intro z0 z1 p
  obtain ⟨hr1_1, hr1_2⟩ := isAbove_coord_lt'' hG hw1.2 ha1 hr1
  obtain ⟨hs1_1, hs1_2⟩ := isAbove_coord_lt'' hG hw1.2 ha1 hs1
  have h1b : 0 < 1 - β := by linarith
  have h1a : 0 < 1 - α := by linarith
  let b : ℝ := (1 - t) * α / (1 - β)
  let c : ℝ := t * β / (1 - α)
  have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hα.le) h1b.le
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg ht.1 hβ.le) h1a.le
  have hbc_pos : 0 < b + c := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · dsimp only [b, c]; positivity
    · exact add_pos_of_nonneg_of_pos hb_nn (div_pos (mul_pos ht0 hβ) h1a)
  have hp1 : p.1 - w1.1 = b * (r1.1 - w1.1) + c * (s1.1 - w1.1) := by
    simp only [p, z0, z1, b, c, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [h1b.ne', h1a.ne']; ring
  have hp2 : p.2 - w1.2 = b * (r1.2 - w1.2) + c * (s1.2 - w1.2) := by
    simp only [p, z0, z1, b, c, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [h1b.ne', h1a.ne']; ring
  have hgt1 : w1.1 < p.1 := by
    rcases eq_or_lt_of_le hb_nn with h0 | hpos
    · nlinarith [mul_pos (by linarith : 0 < c) (sub_pos.2 hs1_1)]
    · nlinarith [mul_pos hpos (sub_pos.2 hr1_1), mul_nonneg hc_nn (sub_pos.2 hs1_1).le]
  have hlt2 : p.2 < w1.2 := by
    rcases eq_or_lt_of_le hb_nn with h0 | hpos
    · nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < c) (sub_neg.2 hs1_2)]
    · nlinarith [mul_neg_of_pos_of_neg hpos (sub_neg.2 hr1_2),
        mul_nonpos_of_nonneg_of_nonpos hc_nn (sub_neg.2 hs1_2).le]
  refine ⟨fun h ↦ hgt1.ne' (congrArg Prod.fst h), fun hap ↦ ?_⟩
  rw [mem_curvedTriangle_iff_of_isAbove ha1]
  refine ⟨Or.inl hap, hgt1.le, hlt2.le, ?_, ?_⟩
  · have hid : (p.2 - w1.2) * (r1.1 - w1.1) - (r1.2 - w1.2) * (p.1 - w1.1) =
        c * det2' (r1 - w1) (s1 - w1) := by
      rw [hp1, hp2]; simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring
    linarith [mul_nonneg hc_nn hD.le]
  · have hid : (s1.2 - w1.2) * (p.1 - w1.1) - (p.2 - w1.2) * (s1.1 - w1.1) =
        b * det2' (r1 - w1) (s1 - w1) := by
      rw [hp1, hp2]; simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring
    linarith [mul_nonneg hb_nn hD.le]

private theorem case1_not_strictly_between {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {w0 r0 s0 p x : ℝ × ℝ} (hw0 : w0 ∈ domArg G \ G) (ha0 : IsAbove G w0)
    (hr0 : r0 ∈ ArgG G w0) (hs0 : s0 ∈ ArgG G w0) (hr0s0 : r0.1 < s0.1 ∧ r0.2 < s0.2)
    (hp : p ∈ domArg G \ G) (hap : IsAbove G p) (hp_not : ¬ (w0.1 ≤ p.1 ∧ p.2 ≤ w0.2))
    (hx : x ∈ ArgG G p) (hx_lo : r0.1 ≤ x.1 ∧ r0.2 ≤ x.2) (hx_hi : x.1 ≤ s0.1 ∧ x.2 ≤ s0.2)
    (hxr : x ≠ r0) (hxs : x ≠ s0) : False := by
  obtain ⟨hr0_1, hr0_2⟩ := isAbove_coord_lt'' hG hw0.2 ha0 hr0
  obtain ⟨hs0_1, hs0_2⟩ := isAbove_coord_lt'' hG hw0.2 ha0 hs0
  obtain ⟨hpx1, hxp2⟩ := isAbove_coord_lt'' hG hp.2 hap hx
  let D0 : ℝ := det2' (r0 - w0) (s0 - w0)
  have hD0 : 0 < D0 := det2'_pos_of_isAbove_lt_ne hG hw0.2 ha0 hr0
    ⟨hr0s0.1.le, hr0s0.2.le⟩ fun h ↦ hr0s0.1.ne (congrArg Prod.fst h)
  let b : ℝ := det2' (x - w0) (s0 - w0) / D0
  let c : ℝ := det2' (r0 - w0) (x - w0) / D0
  have hb_pos : 0 < b := div_pos (by
    rw [show det2' (x - w0) (s0 - w0) = (s0.1 - x.1) * (w0.2 - s0.2) +
        (s0.2 - x.2) * (s0.1 - w0.1) from by
      simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring]
    rcases lt_or_eq_of_le hx_hi.1 with hlt1 | heq1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt1) (sub_pos.2 hs0_2))
        (mul_nonneg (sub_nonneg.2 hx_hi.2) (sub_pos.2 hs0_1).le)
    · have hlt2 := lt_of_le_of_ne hx_hi.2 fun h ↦ hxs (Prod.ext heq1 h)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hx_hi.1) (sub_pos.2 hs0_2).le)
        (mul_pos (sub_pos.2 hlt2) (sub_pos.2 hs0_1))) hD0
  have hc_pos : 0 < c := div_pos (by
    rw [show det2' (r0 - w0) (x - w0) = (r0.1 - w0.1) * (x.2 - r0.2) +
        (w0.2 - r0.2) * (x.1 - r0.1) from by
      simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring]
    rcases lt_or_eq_of_le hx_lo.1 with hlt1 | heq1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 hr0_1).le (sub_nonneg.2 hx_lo.2))
        (mul_pos (sub_pos.2 hr0_2) (sub_pos.2 hlt1))
    · have hlt2 := lt_of_le_of_ne hx_lo.2 fun h ↦ hxr (Prod.ext heq1.symm h.symm)
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hr0_1) (sub_pos.2 hlt2))
        (mul_nonneg (sub_pos.2 hr0_2).le (sub_nonneg.2 hx_lo.1))) hD0
  have hbc_lt : b + c < 1 := by
    by_contra hge; rw [not_lt] at hge
    let t : ℝ := c / (b + c)
    have ht0 : 0 < t := div_pos hc_pos (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
    let q : ℝ × ℝ := (1 - t) • r0 + t • s0
    have hq_cost : cost q w0 < cost r0 w0 := by
      have hid : cost q w0 = (1 - t) * cost r0 w0 + t * cost s0 w0 -
          t * (1 - t) * ((s0.1 - r0.1) * (s0.2 - r0.2)) := by
        simp only [q, cost_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring
      have hcr : cost r0 w0 = cost s0 w0 := by
        rw [← EReal.coe_eq_coe_iff, ← (mem_ArgG_iff.1 hr0).2, (mem_ArgG_iff.1 hs0).2]
      have hprod : 0 < t * (1 - t) * ((s0.1 - r0.1) * (s0.2 - r0.2)) :=
        mul_pos (mul_pos ht0 (sub_pos.2 ht1)) (mul_pos (sub_pos.2 hr0s0.1) (sub_pos.2 hr0s0.2))
      rw [← hcr] at hid
      have hsumc : (1 - t) * cost r0 w0 + t * cost r0 w0 = cost r0 w0 := by ring
      linarith
    have hx_lin : x - w0 = b • (r0 - w0) + c • (s0 - w0) := det2'_cramer _ _ _ hD0.ne'
    have hx_sub : x - w0 = (b + c) • (q - w0) := by
      rw [hx_lin]
      ext <;> simp only [q, t, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [(by linarith : b + c ≠ 0)] <;> ring
    have hq1 : w0.1 < q.1 := by
      simp only [q, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith [ht1]
    have hq2 : q.2 < w0.2 := by
      simp only [q, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht1]
    have hxq : cost x w0 ≤ cost q w0 := by
      have hx1 : x.1 - w0.1 = (b + c) * (q.1 - w0.1) := by
        simpa [smul_eq_mul] using congrArg Prod.fst hx_sub
      have hx2 : x.2 - w0.2 = (b + c) * (q.2 - w0.2) := by
        simpa [smul_eq_mul] using congrArg Prod.snd hx_sub
      simp only [cost_apply, hx1, hx2]
      have hq_neg : (q.1 - w0.1) * (q.2 - w0.2) < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hq1)
        (sub_neg.2 hq2)
      nlinarith [show 1 ≤ (b + c) ^ 2 by nlinarith]
    have hphi := phiG_le_cost (y := w0) (mem_ArgG_iff.1 hx).1
    rw [(mem_ArgG_iff.1 hr0).2, EReal.coe_le_coe_iff] at hphi; linarith
  let u : ℝ := det2' (p - w0) (s0 - w0) / D0
  let v : ℝ := det2' (r0 - w0) (p - w0) / D0
  have huv_lt : u + v < 1 := by
    have hid : (1 - (u + v)) * D0 =
        (s0.1 - r0.1) * (p.2 - r0.2) - (s0.2 - r0.2) * (p.1 - r0.1) := by
      dsimp only [u, v]; field_simp [hD0.ne']
      simp only [D0, det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring
    have hrhs_pos : 0 < (s0.1 - r0.1) * (p.2 - r0.2) - (s0.2 - r0.2) * (p.1 - r0.1) := by
      have hp2 : r0.2 < p.2 := hx_lo.2.trans_lt hxp2
      rcases le_or_gt p.1 r0.1 with hpr | hrp
      · linarith [mul_pos (sub_pos.2 hr0s0.1) (sub_pos.2 hp2),
          mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hr0s0.2).le (sub_nonpos.2 hpr)]
      · have hw02 : w0.2 < p.2 := by
          by_contra hle; exact hp_not ⟨(hr0_1.trans hrp).le, not_lt.1 hle⟩
        have h1 : p.1 - r0.1 < s0.1 - r0.1 := sub_lt_sub_right (hpx1.trans_le hx_hi.1) _
        have h2 : s0.2 - r0.2 < p.2 - r0.2 := sub_lt_sub_right (hs0_2.trans hw02) _
        nlinarith [mul_lt_mul'' h2 h1 (sub_pos.2 hr0s0.2).le (sub_pos.2 hrp).le]
    nlinarith [hid]
  have hp_sub : p - w0 = u • (r0 - w0) + v • (s0 - w0) := det2'_cramer _ _ _ hD0.ne'
  have huv_neg : u < 0 ∨ v < 0 := by
    by_contra hnot; push Not at hnot
    exact hp_not ⟨by have h := congrArg Prod.fst hp_sub; simp at h; nlinarith,
      by have h := congrArg Prod.snd hp_sub; simp at h; nlinarith⟩
  let μ1 : ℝ := if u < 0 then b / (b - u) else 1
  let μ2 : ℝ := if v < 0 then c / (c - v) else 1
  let μ : ℝ := min μ1 μ2
  have hμ_pos : 0 < μ := lt_min
    (by dsimp only [μ1]; split_ifs <;> [exact div_pos hb_pos (by linarith); exact zero_lt_one])
    (by dsimp only [μ2]; split_ifs <;> [exact div_pos hc_pos (by linarith); exact zero_lt_one])
  have hμ_lt : μ < 1 := huv_neg.elim
    (fun hu ↦ (min_le_left _ _).trans_lt (by
      simp only [μ1, hu, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith))
    (fun hv ↦ (min_le_right _ _).trans_lt (by
      simp only [μ2, hv, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith))
  let B : ℝ := (1 - μ) * b + μ * u
  let C : ℝ := (1 - μ) * c + μ * v
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; by_cases hu : u < 0
    · have hle : μ ≤ b / (b - u) := (min_le_left _ _).trans_eq (by simp [μ1, hu])
      linarith [(le_div_iff₀ (by linarith)).1 hle]
    · push Not at hu; nlinarith [hμ_lt, hμ_pos]
  have hC_nn : 0 ≤ C := by
    dsimp only [C]; by_cases hv : v < 0
    · have hle : μ ≤ c / (c - v) := (min_le_right _ _).trans_eq (by simp [μ2, hv])
      linarith [(le_div_iff₀ (by linarith)).1 hle]
    · push Not at hv; nlinarith [hμ_lt, hμ_pos]
  have hBC_lt : B + C < 1 := by
    dsimp only [B, C]; nlinarith [hμ_pos, hμ_lt, hbc_lt, huv_lt]
  have hBC_zero : B = 0 ∨ C = 0 := by
    rcases min_choice μ1 μ2 with hmin | hmin
    · have hu : u < 0 := by
        by_contra hn; have h1 : μ1 = 1 := by simp [μ1, hn]
        linarith [hμ_lt, hmin, h1]
      left; have hμ_eq : μ = b / (b - u) := hmin.trans (by simp [μ1, hu])
      dsimp only [B]; rw [hμ_eq]; field_simp [(by linarith : b - u ≠ 0)]; ring
    · have hv : v < 0 := by
        by_contra hn; have h2 : μ2 = 1 := by simp [μ2, hn]
        linarith [hμ_lt, hmin, h2]
      right; have hμ_eq : μ = c / (c - v) := hmin.trans (by simp [μ2, hv])
      dsimp only [C]; rw [hμ_eq]; field_simp [(by linarith : c - v ≠ 0)]; ring
  let q : ℝ × ℝ := (1 - μ) • x + μ • p
  have hqp : q ∈ segment ℝ x p := ⟨1 - μ, μ, sub_nonneg.2 hμ_lt.le, hμ_pos.le, by ring, rfl⟩
  have hq_eq : q = (1 - B - C) • w0 + B • r0 + C • s0 := by
    have hx_eq : x = (1 - b - c) • w0 + b • r0 + c • s0 :=
      eq_affine_of_sub_eq (det2'_cramer _ _ _ hD0.ne')
    have hp_eq : p = (1 - u - v) • w0 + u • r0 + v • s0 := eq_affine_of_sub_eq hp_sub
    rw [show q = (1 - μ) • x + μ • p from rfl, hx_eq, hp_eq]
    ext <;> simp only [B, C, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have hpw0 : p ≠ w0 := fun h ↦ hp_not ⟨h ▸ le_rfl, h ▸ le_rfl⟩
  rcases hBC_zero with hB0 | hC0
  · have hq_seg : q ∈ segment ℝ s0 w0 := (segment_symm ℝ s0 w0).symm ▸
      ⟨1 - C, C, sub_nonneg.2 (by linarith), hC_nn, by ring, by rw [hq_eq, hB0]; simp⟩
    exact hxs ((lemma_23 hG hp hw0 hpw0 hx hs0).resolve_right
      (Set.not_disjoint_iff.2 ⟨q, hqp, hq_seg⟩))
  · have hq_seg : q ∈ segment ℝ r0 w0 := (segment_symm ℝ r0 w0).symm ▸
      ⟨1 - B, B, sub_nonneg.2 (by linarith), hB_nn, by ring, by rw [hq_eq, hC0]; simp⟩
    exact hxr ((lemma_23 hG hp hw0 hpw0 hx hr0).resolve_right
      (Set.not_disjoint_iff.2 ⟨q, hqp, hq_seg⟩))

private theorem exists_strict_between_case1 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {w0 w1 r1 s1 r0 s0 z0 z1 : ℝ × ℝ}
    (hw0 : w0 ∈ domArg G \ G) (hw1 : w1 ∈ domArg G \ G) (ha0 : IsAbove G w0)
    (hr1 : r1 ∈ ArgG G w1) (hs1 : s1 ∈ ArgG G w1) (hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2)
    (hr0 : r0 ∈ ArgG G w0) (hs0 : s0 ∈ ArgG G w0) (hr0s0_le : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2)
    (hr0s0_ne : r0 ≠ s0) (hr10 : r1.1 ≤ r0.1 ∧ r1.2 ≤ r0.2) (hs01 : s0.1 ≤ s1.1 ∧ s0.2 ≤ s1.2)
    (hz0_int : z0 ∈ interior (domPhi G)) (hz1_int : z1 ∈ interior (domPhi G))
    (hz0_arg : ArgG G z0 = {r1}) (hz1_arg : ArgG G z1 = {s1})
    (hnot_quad : ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ (w0.1 ≤ ((1 - t) • z0 + t • z1).1 ∧ ((1 - t) • z0 + t • z1).2 ≤ w0.2))
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • z0 + t • z1) ≠ w1 ∧
      (IsAbove G ((1 - t) • z0 + t • z1) → ((1 - t) • z0 + t • z1) ∈ curvedTriangle G w1 r1 s1)) :
    ∃ w ∈ domArg G \ G, precOrder G w0 w ∧ precOrder G w w1 ∧ w ≠ w0 ∧ w ≠ w1 := by
  obtain ⟨hw0r0_1, hw0r0_2⟩ := isAbove_coord_lt'' hG hw0.2 ha0 hr0
  obtain ⟨hw0s0_1, hw0s0_2⟩ := isAbove_coord_lt'' hG hw0.2 ha0 hs0
  have hcost_eq : (r0.1 - w0.1) * (r0.2 - w0.2) = (s0.1 - w0.1) * (s0.2 - w0.2) := by
    have h := (mem_ArgG_iff.1 hr0).2.symm.trans (mem_ArgG_iff.1 hs0).2
    simpa [cost_apply] using EReal.coe_eq_coe_iff.1 h
  have hr0s0 : r0.1 < s0.1 ∧ r0.2 < s0.2 :=
    ⟨lt_of_le_of_ne hr0s0_le.1 fun h1 ↦ hr0s0_ne (Prod.ext h1 (by
       rw [h1] at hcost_eq; linarith [mul_left_cancel₀ (sub_pos.2 hw0s0_1).ne' hcost_eq])),
     lt_of_le_of_ne hr0s0_le.2 fun h2 ↦ hr0s0_ne (Prod.ext (by
       rw [h2] at hcost_eq; linarith [mul_right_cancel₀ (sub_neg.2 hw0s0_2).ne hcost_eq]) h2)⟩
  let z : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • z0 + t • z1
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ x ∈ ArgG G (z t), x.1 ≤ r0.1 ∧ x.2 ≤ r0.2}
  let B : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ x ∈ ArgG G (z t), s0.1 ≤ x.1 ∧ s0.2 ≤ x.2}
  have hA_closed : IsClosed A := isClosed_Icc_inter_exists_ArgG hG hz0_int hz1_int
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const))
  have hB_closed : IsClosed B := isClosed_Icc_inter_exists_ArgG hG hz0_int hz1_int
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
  have h0A : (0 : ℝ) ∈ A := ⟨left_mem_Icc.2 zero_le_one, r1, by simp [z, hz0_arg], hr10⟩
  have h1B : (1 : ℝ) ∈ B := ⟨right_mem_Icc.2 zero_le_one, s1, by simp [z, hz1_arg], hs01⟩
  have hcov : Icc (0 : ℝ) 1 ⊆ A ∪ B := fun t ht ↦ by
    have hzt_int : z t ∈ interior (domPhi G) :=
      (convex_domPhi hG).interior.segment_subset hz0_int hz1_int
        ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, by ring, rfl⟩
    by_cases hztG : z t ∈ G
    · have hztA : z t ∈ ArgG G (z t) :=
        mem_ArgG_iff.2 ⟨hztG, by simp [(phiG_eq_zero_iff hG).2 hztG]⟩
      rcases monotone_pair_order'' hG hztG (mem_ArgG_iff.1 hr0).1 with hzr | hrz
      · exact Or.inl ⟨ht, z t, hztA, hzr⟩
      · rcases monotone_pair_order'' hG (mem_ArgG_iff.1 hs0).1 hztG with hsz | hzs
        · exact Or.inr ⟨ht, z t, hztA, hsz⟩
        · exact absurd ⟨hw0r0_1.le.trans hrz.1, hzs.2.trans hw0s0_2.le⟩ (hnot_quad t ht)
    · obtain ⟨x, hx⟩ := mem_domArg_iff.1 (mem_domArg_of_mem_interior hG hzt_int)
      rcases monotone_pair_order'' hG (mem_ArgG_iff.1 hx).1 (mem_ArgG_iff.1 hr0).1 with hxr | hrx
      · exact Or.inl ⟨ht, x, hx, hxr⟩
      · rcases monotone_pair_order'' hG (mem_ArgG_iff.1 hs0).1 (mem_ArgG_iff.1 hx).1 with
          hsx | hxs
        · exact Or.inr ⟨ht, x, hx, hsx⟩
        · by_cases hxr_eq : x = r0
          · exact Or.inl ⟨ht, x, hx, hxr_eq ▸ ⟨le_rfl, le_rfl⟩⟩
          · by_cases hxs_eq : x = s0
            · exact Or.inr ⟨ht, x, hx, hxs_eq ▸ ⟨le_rfl, le_rfl⟩⟩
            · exfalso
              rcases isAbove_or_isBelow_of_not_mem hG hztG with haz | hbz
              · exact case1_not_strictly_between hG hw0 ha0 hr0 hs0 hr0s0
                  ⟨mem_domArg_iff.2 ⟨x, hx⟩, hztG⟩ haz (hnot_quad t ht)
                  hx hrx hxs hxr_eq hxs_eq
              · have hlt := (phiG_lt_zero_iff hG).2 hztG
                rw [(mem_ArgG_iff.1 hx).2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
                obtain ⟨h1, h2⟩ := hbz.lt_of_cost_neg hG (mem_ArgG_iff.1 hx).1 hlt
                exact hnot_quad t ht
                  ⟨(hw0r0_1.trans_le (hrx.1.trans h1.le)).le,
                   (h2.le.trans hxs.2).trans hw0s0_2.le⟩
  have hinter : (A ∩ B).Nonempty := by
    by_contra hem
    have hdisj : ∀ t, t ∈ A → t ∉ B := fun t hA hB ↦ hem ⟨t, hA, hB⟩
    obtain ⟨t, ht, htB, htA⟩ := (isConnected_Icc (zero_le_one' ℝ)).isPreconnected
      Bᶜ Aᶜ hB_closed.isOpen_compl hA_closed.isOpen_compl
      (fun t _ ↦ by by_cases h : t ∈ B <;> [exact Or.inr fun hA ↦ hdisj t hA h; exact Or.inl h])
      ⟨0, left_mem_Icc.2 zero_le_one, fun h0B ↦ hdisj 0 h0A h0B⟩
      ⟨1, right_mem_Icc.2 zero_le_one, fun h1A ↦ hdisj 1 h1A h1B⟩
    exact (hcov ht).elim htA htB
  obtain ⟨t_star, ⟨ht_star, r_star, hr_star, hr_le⟩, ⟨_, s_star, hs_star, hs_le⟩⟩ := hinter
  have hrs_lt : r_star.1 < s_star.1 ∧ r_star.2 < s_star.2 :=
    ⟨hr_le.1.trans_lt (hr0s0.1.trans_le hs_le.1), hr_le.2.trans_lt (hr0s0.2.trans_le hs_le.2)⟩
  have hzt_notG : z t_star ∉ G := fun hzG ↦ by
    have cost0 : ∀ {u}, u ∈ ArgG G (z t_star) → cost u (z t_star) = 0 := fun hu ↦ by
      have h := (mem_ArgG_iff.1 hu).2
      rw [(phiG_eq_zero_iff hG).2 hzG, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h; exact h.symm
    rcases monotone_pair_order'' hG hzG (mem_ArgG_iff.1 hr0).1 with hzr | hrz
    · have := cost0 hs_star; rw [cost_apply] at this
      nlinarith [mul_pos (sub_pos.2 (hzr.1.trans_lt (hr0s0.1.trans_le hs_le.1)))
        (sub_pos.2 (hzr.2.trans_lt (hr0s0.2.trans_le hs_le.2)))]
    · rcases monotone_pair_order'' hG (mem_ArgG_iff.1 hs0).1 hzG with hsz | hzs
      · have := cost0 hr_star; rw [cost_apply] at this
        nlinarith [mul_pos (sub_pos.2 ((hr_le.1.trans_lt hr0s0.1).trans_le hsz.1))
          (sub_pos.2 ((hr_le.2.trans_lt hr0s0.2).trans_le hsz.2))]
      · exact hnot_quad t_star ht_star ⟨hw0r0_1.le.trans hrz.1, hzs.2.trans hw0s0_2.le⟩
  have haz : IsAbove G (z t_star) := (isAbove_or_isBelow_of_not_mem hG hzt_notG).resolve_right
    fun hbz ↦ by
      have lt_arg : ∀ {u}, u ∈ ArgG G (z t_star) → u.1 < (z t_star).1 ∧ (z t_star).2 < u.2 :=
        fun hu ↦ by
          have hlt := (phiG_lt_zero_iff hG).2 hzt_notG
          rw [(mem_ArgG_iff.1 hu).2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
          exact hbz.lt_of_cost_neg hG (mem_ArgG_iff.1 hu).1 hlt
      exact hnot_quad t_star ht_star
        ⟨(hw0s0_1.trans_le (hs_le.1.trans (lt_arg hs_star).1.le)).le,
         (lt_arg hr_star).2.le.trans (hr_le.2.trans hw0r0_2.le)⟩
  have hw_dom : z t_star ∈ domArg G \ G := ⟨mem_domArg_iff.2 ⟨r_star, hr_star⟩, hzt_notG⟩
  have hw_ne0 : z t_star ≠ w0 := fun h ↦ hnot_quad t_star ht_star ⟨h ▸ le_rfl, h ▸ le_rfl⟩
  have hw0_tri : w0 ∈ curvedTriangle G (z t_star) r_star s_star := by
    by_contra hw0_not
    have hz_not : z t_star ∉ curvedTriangle G w0 r0 s0 := fun hmem ↦
      hnot_quad t_star ht_star
        ⟨((mem_curvedTriangle_iff_of_isAbove ha0).1 hmem).2.1,
         ((mem_curvedTriangle_iff_of_isAbove ha0).1 hmem).2.2.1⟩
    have hsub := (lemma_26_b hG hw0 hw_dom hw_ne0.symm hr0 hs0 hr0s0_le hr_star hs_star
      ⟨hrs_lt.1.le, hrs_lt.2.le⟩ (Or.inl ⟨ha0, haz⟩) hw0_not hz_not).1
    have htri_mem : ∀ {u}, u ∈ G → r_star.1 ≤ u.1 ∧ u.1 ≤ s_star.1 ∧
        r_star.2 ≤ u.2 ∧ u.2 ≤ s_star.2 →
        u ∈ curvedTriangle G (z t_star) r_star s_star := fun huG hbox ↦
      ((Set.ext_iff.1 (curvedTriangle_inter_G hG hw_dom hr_star hs_star
        ⟨hrs_lt.1.le, hrs_lt.2.le⟩) _).2 ⟨huG, hbox⟩).1
    exact hr0s0_ne (hsub
      ⟨left_mem_curvedTriangle hG hw0 hr0 hs0 hr0s0_le,
       htri_mem (mem_ArgG_iff.1 hr0).1
         ⟨hr_le.1, hr0s0_le.1.trans hs_le.1, hr_le.2, hr0s0_le.2.trans hs_le.2⟩⟩
      ⟨right_mem_curvedTriangle hG hw0 hr0 hs0 hr0s0_le,
       htri_mem (mem_ArgG_iff.1 hs0).1
         ⟨hr_le.1.trans hr0s0_le.1, hs_le.1, hr_le.2.trans hr0s0_le.2, hs_le.2⟩⟩)
  exact ⟨z t_star, hw_dom,
    (precOrder_def _ _ _).2
      ⟨hw0, hw_dom, r_star, hr_star, s_star, hs_star, hrs_lt.1.le, hrs_lt.2.le, hw0_tri⟩,
    (precOrder_def _ _ _).2
      ⟨hw_dom, hw1, r1, hr1, s1, hs1, hrs1.1, hrs1.2, (hcurv t_star ht_star).2 haz⟩,
    hw_ne0, (hcurv t_star ht_star).1⟩

private theorem det2'_le_of_mem_ArgG_le {G : Set (ℝ × ℝ)} {w0 r0 p x : ℝ × ℝ}
    (ha : w0.1 < r0.1) (hb : r0.2 < w0.2) (hr0 : r0 ∈ ArgG G w0) (hx : x ∈ ArgG G p)
    (hx1 : x.1 ≤ r0.1) (hx2 : x.2 ≤ r0.2) (hxne : x ≠ r0)
    (hp_not : ¬ (w0.1 ≤ p.1 ∧ p.2 ≤ w0.2)) (hdet_pos : 0 < det2' (r0 - w0) (p - w0)) :
    p.1 < w0.1 ∧ w0.2 < p.2 ∧
      det2' (r0 - w0) (p - w0) ≤ -(p.1 - w0.1) * (r0.2 - x.2) := by
  let a : ℝ := r0.1 - w0.1; let b : ℝ := w0.2 - r0.2
  have ha_pos : 0 < a := sub_pos.2 ha
  let δ₁ : ℝ := r0.1 - x.1; let δ₂ : ℝ := r0.2 - x.2
  have hδ₁_nn : 0 ≤ δ₁ := sub_nonneg.2 hx1
  have hδ₂_nn : 0 ≤ δ₂ := sub_nonneg.2 hx2
  have hcost_w0 : cost r0 w0 ≤ cost x w0 := EReal.coe_le_coe_iff.1
    ((mem_ArgG_iff.1 hr0).2 ▸ phiG_le_cost (mem_ArgG_iff.1 hx).1)
  have hcost_p : cost x p ≤ cost r0 p := EReal.coe_le_coe_iff.1
    ((mem_ArgG_iff.1 hx).2 ▸ phiG_le_cost (mem_ArgG_iff.1 hr0).1)
  have hpoly1 : a * δ₂ ≤ δ₁ * (b + δ₂) := by
    simp only [cost_apply] at hcost_w0
    nlinarith [show x.1 - w0.1 = a - δ₁ by dsimp [a, δ₁]; ring,
      show x.2 - w0.2 = -b - δ₂ by dsimp [b, δ₂]; ring]
  have hδ₁_pos : 0 < δ₁ := lt_of_le_of_ne hδ₁_nn fun h0 ↦ hxne <| by
    have hδ₂0 : δ₂ = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (by rw [← h0, zero_mul] at hpoly1; exact hpoly1) ha_pos) hδ₂_nn
    exact Prod.ext (by dsimp [δ₁] at h0; linarith) (by dsimp [δ₂] at hδ₂0; linarith)
  have hpoly2 : (p.1 - w0.1) * δ₂ + (p.2 - w0.2) * δ₁ ≤ 0 := by
    simp only [cost_apply] at hcost_w0 hcost_p
    nlinarith [show x.1 = r0.1 - δ₁ by dsimp [δ₁]; ring,
      show x.2 = r0.2 - δ₂ by dsimp [δ₂]; ring]
  have hp1_lt : p.1 < w0.1 := by
    by_contra hnn; rw [not_lt] at hnn
    have hp2_gt : 0 < p.2 - w0.2 := by by_contra hle; exact hp_not ⟨hnn, by linarith⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hnn) hδ₂_nn, mul_pos hp2_gt hδ₁_pos]
  have hp2_gt : w0.2 < p.2 := by
    by_contra hle; rw [not_lt] at hle
    simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub] at hdet_pos
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 ha).le (sub_nonpos.2 hle),
      mul_neg_of_pos_of_neg (sub_pos.2 hb) (sub_neg.2 hp1_lt)]
  have hmul_tot : (a * (p.2 - w0.2) + b * (p.1 - w0.1)) * δ₁ ≤ (-(p.1 - w0.1) * δ₂) * δ₁ := by
    have := mul_le_mul_of_nonneg_right hpoly2 ha_pos.le
    have := mul_le_mul_of_nonneg_left hpoly1 (by linarith : 0 ≤ -(p.1 - w0.1))
    linarith
  exact ⟨hp1_lt, hp2_gt, by
    have h := le_of_mul_le_mul_right hmul_tot hδ₁_pos
    dsimp only [a, b, δ₂] at h
    simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub] at h ⊢; linarith⟩

private theorem exists_between_of_x_ray_le {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {w0 w1 r1 s1 r0 z0 z1 : ℝ × ℝ} {t_ray : ℝ}
    (hw0 : w0 ∈ domArg G \ G) (hw1 : w1 ∈ domArg G \ G) (ha0 : IsAbove G w0)
    (hr1 : r1 ∈ ArgG G w1) (hs1 : s1 ∈ ArgG G w1) (hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2)
    (hr0 : r0 ∈ ArgG G w0) (hr0s1 : r0.1 ≤ s1.1 ∧ r0.2 ≤ s1.2)
    (hz0_int : z0 ∈ interior (domPhi G)) (hz1_int : z1 ∈ interior (domPhi G))
    (hz1_arg : ArgG G z1 = {s1}) (ht_ray : t_ray ∈ Icc (0 : ℝ) 1)
    (hg_strict : ∀ t ∈ Icc (0 : ℝ) 1,
      t_ray < t → 0 < det2' (r0 - w0) (((1 - t) • z0 + t • z1) - w0))
    (hnot_quad : ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ (w0.1 ≤ ((1 - t) • z0 + t • z1).1 ∧ ((1 - t) • z0 + t • z1).2 ≤ w0.2))
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • z0 + t • z1) ≠ w1 ∧
      (IsAbove G ((1 - t) • z0 + t • z1) → ((1 - t) • z0 + t • z1) ∈ curvedTriangle G w1 r1 s1))
    (hz_star_abv : IsAbove G ((1 - t_ray) • z0 + t_ray • z1))
    (hw0_open : w0 ∈ openSegment ℝ r0 ((1 - t_ray) • z0 + t_ray • z1))
    (hx_ray : ∃ x ∈ ArgG G ((1 - t_ray) • z0 + t_ray • z1),
      x.1 ≤ r0.1 ∧ x.2 ≤ r0.2 ∧ x ≠ r0) :
    ∃ w ∈ domArg G \ G, precOrder G w0 w ∧ precOrder G w w1 ∧ w ≠ w0 ∧ w ≠ w1 := by
  obtain ⟨hw0r0_1, hw0r0_2⟩ := isAbove_coord_lt'' hG hw0.2 ha0 hr0
  let z : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • z0 + t • z1
  let B' : Set ℝ :=
    {t ∈ Icc (0 : ℝ) 1 | ∃ s ∈ ArgG G (z t), r0.1 ≤ s.1 ∧ r0.2 ≤ s.2} ∩ Ici t_ray
  have hB'_closed : IsClosed B' := (isClosed_Icc_inter_exists_ArgG hG hz0_int hz1_int
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))).inter isClosed_Ici
  have h1B' : (1 : ℝ) ∈ B' :=
    ⟨⟨right_mem_Icc.2 zero_le_one, s1, by simp [z, hz1_arg], hr0s1⟩, ht_ray.2⟩
  let t2 : ℝ := sInf B'
  have ht2_mem : t2 ∈ B' := hB'_closed.csInf_mem ⟨1, h1B'⟩ ⟨t_ray, fun _ h ↦ h.2⟩
  obtain ⟨⟨ht2_Icc, s_star, hs_star, hs_ge⟩, ht2_ge⟩ := ht2_mem
  rcases eq_or_lt_of_le ht2_ge with h_eq | h_lt
  · obtain ⟨r_star, hr_star, hr_le1, hr_le2, _⟩ := hx_ray
    let w : ℝ × ℝ := z t_ray
    have hw_dom : w ∈ domArg G \ G :=
      ⟨mem_domArg_iff.2 ⟨r_star, hr_star⟩, hz_star_abv.not_mem hG⟩
    have hs_star' : s_star ∈ ArgG G w := by dsimp only [w]; rw [h_eq]; exact hs_star
    have hr_le' : r_star.1 ≤ s_star.1 ∧ r_star.2 ≤ s_star.2 :=
      ⟨hr_le1.trans hs_ge.1, hr_le2.trans hs_ge.2⟩
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hw0_open
    have h1 : c * r0.1 + d * w.1 = w0.1 := by
      have h := congrArg Prod.fst heq
      simp only [w, z, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h ⊢; linarith
    have h2 : c * r0.2 + d * w.2 = w0.2 := by
      have h := congrArg Prod.snd heq
      simp only [w, z, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h ⊢; linarith
    have hdx : d * (w0.1 - w.1) = c * (r0.1 - w0.1) := by linear_combination -h1 + w0.1 * hcd
    have hdy : d * (w.2 - w0.2) = c * (w0.2 - r0.2) := by linear_combination h2 - w0.2 * hcd
    have hw0_lt : w.1 < w0.1 ∧ w0.2 < w.2 :=
      ⟨by nlinarith [mul_pos hc (sub_pos.2 hw0r0_1)],
       by nlinarith [mul_pos hc (sub_pos.2 hw0r0_2)]⟩
    have hcx : w0.1 - w.1 = c * (r0.1 - w.1) := by linear_combination -h1 + w.1 * hcd
    have hcy : w0.2 - w.2 = c * (r0.2 - w.2) := by linear_combination -h2 + w.2 * hcd
    have hmul : (w0.1 - w.1) * (r0.2 - w.2) = (w0.2 - w.2) * (r0.1 - w.1) := by
      rw [hcx, hcy]; ring
    have hw0_tri : w0 ∈ curvedTriangle G w r_star s_star := by
      rw [mem_curvedTriangle_iff_of_isAbove hz_star_abv]
      refine ⟨Or.inl ha0, hw0_lt.1.le, hw0_lt.2.le, ?_, ?_⟩
      · have hid : (w0.2 - w.2) * (r_star.1 - w.1) - (r_star.2 - w.2) * (w0.1 - w.1) =
            (w0.1 - w.1) * (r0.2 - r_star.2) + (w0.2 - w.2) * (r_star.1 - r0.1) +
              ((w0.2 - w.2) * (r0.1 - w.1) - (w0.1 - w.1) * (r0.2 - w.2)) := by ring
        linarith [mul_nonneg (sub_nonneg.2 hw0_lt.1.le) (sub_nonneg.2 hr_le2),
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hw0_lt.2.le) (sub_nonpos.2 hr_le1)]
      · have hid : (s_star.2 - w.2) * (w0.1 - w.1) - (w0.2 - w.2) * (s_star.1 - w.1) =
            (w0.1 - w.1) * (s_star.2 - r0.2) + (w0.2 - w.2) * (r0.1 - s_star.1) +
              ((w0.1 - w.1) * (r0.2 - w.2) - (w0.2 - w.2) * (r0.1 - w.1)) := by ring
        linarith [mul_nonneg (sub_nonneg.2 hw0_lt.1.le) (sub_nonneg.2 hs_ge.2),
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hw0_lt.2.le) (sub_nonpos.2 hs_ge.1)]
    exact ⟨w, hw_dom,
      (precOrder_def _ _ _).2
        ⟨hw0, hw_dom, r_star, hr_star, s_star, hs_star', hr_le'.1, hr_le'.2, hw0_tri⟩,
      (precOrder_def _ _ _).2
        ⟨hw_dom, hw1, r1, hr1, s1, hs1, hrs1.1, hrs1.2, (hcurv t_ray ht_ray).2 hz_star_abv⟩,
      fun h ↦ hnot_quad t_ray ht_ray ⟨h ▸ le_rfl, h ▸ le_rfl⟩, (hcurv t_ray ht_ray).1⟩
  · let v : ℝ × ℝ := z t2
    have hdet_pos : 0 < det2' (r0 - w0) (v - w0) := hg_strict t2 ht2_Icc h_lt
    obtain ⟨K, hK_compact, hK_G, hK_sub⟩ := exists_compact_ArgG_box_of_segment hG hz0_int hz1_int
    let q : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)
    let tn : ℕ → ℝ := fun n ↦ t_ray + (t2 - t_ray) * q n
    have hq_01 : ∀ n, 0 < q n ∧ q n < 1 := fun n ↦
      ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    have htn_Icc : ∀ n, tn n ∈ Icc (0 : ℝ) 1 := fun n ↦
      ⟨ht_ray.1.trans (by dsimp [tn]; nlinarith [(hq_01 n).1]),
        (by dsimp [tn]; nlinarith [(hq_01 n).2] : tn n ≤ t2).trans ht2_Icc.2⟩
    have htn_gt : ∀ n, t_ray < tn n := fun n ↦ by dsimp [tn]; nlinarith [(hq_01 n).1]
    have htn_lt : ∀ n, tn n < t2 := fun n ↦ by dsimp [tn]; nlinarith [(hq_01 n).2]
    have htn_lim : Tendsto tn atTop (𝓝 t2) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hfrac : Tendsto q atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        exact h1.congr fun n ↦ by dsimp [q]; field_simp; ring
      have htn_t := (tendsto_const_nhds (x := t_ray)).add
        ((tendsto_const_nhds (x := t2 - t_ray)).mul hfrac)
      exact (by rwa [mul_one, add_sub_cancel] at htn_t :
        Tendsto (fun n ↦ t_ray + (t2 - t_ray) * q n) atTop (𝓝 t2))
    have hex_n : ∀ n, ∃ x ∈ ArgG G (z (tn n)), x.1 ≤ r0.1 ∧ x.2 ≤ r0.2 ∧ x ≠ r0 := fun n ↦ by
      obtain ⟨x, hx⟩ := mem_domArg_iff.1 (mem_domArg_of_mem_interior hG (hK_sub _ (htn_Icc n)).1)
      have hnotB : ¬ (r0.1 ≤ x.1 ∧ r0.2 ≤ x.2) := fun hge ↦
        (not_lt_of_ge (csInf_le (s := B') ⟨t_ray, fun _ h ↦ h.2⟩
          ⟨⟨htn_Icc n, x, hx, hge⟩, (htn_gt n).le⟩)) (htn_lt n)
      rcases monotone_pair_order'' hG (mem_ArgG_iff.1 hx).1 (mem_ArgG_iff.1 hr0).1 with hle | hge
      · exact ⟨x, hx, hle.1, hle.2, fun heq ↦ hnotB ⟨heq ▸ le_rfl, heq ▸ le_rfl⟩⟩
      · exact False.elim (hnotB hge)
    choose xn hxnA hxn1 hxn2 hxn_ne using hex_n
    obtain ⟨r_star, hrK, φ, hφ_mono, hφ_lim⟩ :=
      hK_compact.isSeqCompact fun n ↦ (hK_sub (tn n) (htn_Icc n)).2 (hxnA n)
    have hzn_lim : Tendsto (fun k ↦ z (tn (φ k))) atTop (𝓝 v) :=
      ((by fun_prop : Continuous z).tendsto t2).comp (htn_lim.comp hφ_mono.tendsto_atTop)
    have hr_star : r_star ∈ ArgG G v := mem_ArgG_of_tendsto_segment hG hz0_int hz1_int
      (fun k ↦ htn_Icc (φ k)) ht2_Icc (htn_lim.comp hφ_mono.tendsto_atTop)
      (fun k ↦ hxnA (φ k)) hφ_lim (hK_G hrK)
    have hr_le1 : r_star.1 ≤ r0.1 := le_of_tendsto
      (continuous_fst.continuousAt.tendsto.comp hφ_lim) (Eventually.of_forall fun k ↦ hxn1 (φ k))
    have hr_le2 : r_star.2 ≤ r0.2 := le_of_tendsto
      (continuous_snd.continuousAt.tendsto.comp hφ_lim) (Eventually.of_forall fun k ↦ hxn2 (φ k))
    have hr_ne : r_star ≠ r0 := fun hr_eq ↦ by
      have hdet_cont : Continuous (fun p : ℝ × ℝ ↦ det2' (r0 - w0) (p - w0)) := by
        simp only [det2'_apply]; fun_prop
      have hdet_tend : Tendsto (fun k ↦ det2' (r0 - w0) (z (tn (φ k)) - w0)) atTop
          (𝓝 (det2' (r0 - w0) (v - w0))) :=
        (hdet_cont.tendsto v).comp hzn_lim
      have hdet_ev : ∀ᶠ k in atTop, det2' (r0 - w0) (z (tn (φ k)) - w0) ≤
            -((z (tn (φ k))).1 - w0.1) * (r0.2 - (xn (φ k)).2) :=
        Eventually.of_forall fun k ↦ (det2'_le_of_mem_ArgG_le hw0r0_1 hw0r0_2 hr0 (hxnA (φ k))
          (hxn1 (φ k)) (hxn2 (φ k)) (hxn_ne (φ k)) (hnot_quad _ (htn_Icc (φ k)))
          (hg_strict _ (htn_Icc (φ k)) (htn_gt (φ k)))).2.2
      have hrhs_tend : Tendsto (fun k ↦ -((z (tn (φ k))).1 - w0.1) * (r0.2 - (xn (φ k)).2))
          atTop (𝓝 (-(v.1 - w0.1) * (r0.2 - r_star.2))) :=
        (((continuous_fst.continuousAt.tendsto.comp hzn_lim).sub tendsto_const_nhds).neg).mul
          (tendsto_const_nhds.sub (continuous_snd.continuousAt.tendsto.comp hφ_lim))
      have hlim_le := le_of_tendsto_of_tendsto hdet_tend hrhs_tend hdet_ev
      rw [hr_eq, sub_self, mul_zero] at hlim_le; linarith
    have hv_notG : v ∉ G := fun hvG ↦ by
      have mk_cost0 : ∀ {u}, u ∈ ArgG G v → cost u v = 0 := fun hu ↦ by
        have h := (mem_ArgG_iff.1 hu).2
        rw [(phiG_eq_zero_iff hG).2 hvG, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
        exact h.symm
      rcases monotone_pair_order'' hG hvG (mem_ArgG_iff.1 hr0).1 with hvr | hrv
      · have hv1_lt : v.1 < w0.1 := by
          by_contra hle; exact hnot_quad t2 ht2_Icc ⟨not_lt.1 hle, hvr.2.trans hw0r0_2.le⟩
        have hs1_gt : v.1 < s_star.1 := hv1_lt.trans (hw0r0_1.trans_le hs_ge.1)
        have hv2_eq : v.2 = s_star.2 := by
          have hcs := mk_cost0 hs_star; rw [cost_apply] at hcs
          rcases mul_eq_zero.1 hcs with h | h <;> linarith
        have hr02_eq : v.2 = r0.2 := le_antisymm hvr.2 (hv2_eq ▸ hs_ge.2)
        have hdet_neg : det2' (r0 - w0) (v - w0) < 0 := by
          rw [show det2' (r0 - w0) (v - w0) = -(w0.2 - r0.2) * (r0.1 - v.1) from by
            simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; rw [hr02_eq]; ring]
          exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.2 hw0r0_2))
            (sub_pos.2 (hv1_lt.trans hw0r0_1))
        linarith
      · have hv2_gt : w0.2 < v.2 := by
          by_contra hle; exact hnot_quad t2 ht2_Icc ⟨hw0r0_1.le.trans hrv.1, not_lt.1 hle⟩
        have hr2_lt : r_star.2 < v.2 := (hr_le2.trans_lt hw0r0_2).trans hv2_gt
        have hv1_eq : v.1 = r_star.1 := by
          have hcr := mk_cost0 hr_star; rw [cost_apply] at hcr
          rcases mul_eq_zero.1 hcr with h | h <;> linarith
        have hr_eq1 : r_star.1 = r0.1 := le_antisymm hr_le1 (hv1_eq ▸ hrv.1)
        have hcost : cost r0 w0 ≤ cost r_star w0 := EReal.coe_le_coe_iff.1
          ((mem_ArgG_iff.1 hr0).2 ▸ phiG_le_cost (mem_ArgG_iff.1 hr_star).1)
        rw [cost_apply, cost_apply, hr_eq1] at hcost
        exact hr_ne (Prod.ext hr_eq1 (le_antisymm hr_le2
          (le_of_mul_le_mul_left (by linear_combination hcost) (sub_pos.2 hw0r0_1))))
    have hav : IsAbove G v := (isAbove_or_isBelow_of_not_mem hG hv_notG).resolve_right
      fun hbz ↦ by
        have lt_of_arg : ∀ {u}, u ∈ ArgG G v → u.1 < v.1 ∧ v.2 < u.2 := fun hu ↦ by
          have hlt := (phiG_lt_zero_iff hG).2 hv_notG
          rw [(mem_ArgG_iff.1 hu).2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
          exact hbz.lt_of_cost_neg hG (mem_ArgG_iff.1 hu).1 hlt
        exact hnot_quad t2 ht2_Icc
          ⟨(hw0r0_1.trans_le (hs_ge.1.trans (lt_of_arg hs_star).1.le)).le,
           (lt_of_arg hr_star).2.le.trans (hr_le2.trans hw0r0_2.le)⟩
    obtain ⟨hv_lt1, hv_gt2, hdet_r⟩ := det2'_le_of_mem_ArgG_le hw0r0_1 hw0r0_2 hr0
      hr_star hr_le1 hr_le2 hr_ne (hnot_quad t2 ht2_Icc) hdet_pos
    have htri_r : (r_star.2 - v.2) * (w0.1 - v.1) ≤ (w0.2 - v.2) * (r_star.1 - v.1) := by
      have hid : (w0.2 - v.2) * (r_star.1 - v.1) - (r_star.2 - v.2) * (w0.1 - v.1) =
          (-(v.1 - w0.1) * (r0.2 - r_star.2) - det2' (r0 - w0) (v - w0)) +
            (v.2 - w0.2) * (r0.1 - r_star.1) := by
        simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring
      linarith [mul_nonneg (sub_pos.2 hv_gt2).le (sub_nonneg.2 hr_le1)]
    have htri_s : (w0.2 - v.2) * (s_star.1 - v.1) ≤ (s_star.2 - v.2) * (w0.1 - v.1) := by
      have hid : (s_star.2 - v.2) * (w0.1 - v.1) - (w0.2 - v.2) * (s_star.1 - v.1) =
          det2' (r0 - w0) (v - w0) + (v.2 - w0.2) * (s_star.1 - r0.1) +
            (w0.1 - v.1) * (s_star.2 - r0.2) := by
        simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring
      linarith [mul_nonneg (sub_pos.2 hv_gt2).le (sub_nonneg.2 hs_ge.1),
        mul_nonneg (sub_pos.2 hv_lt1).le (sub_nonneg.2 hs_ge.2)]
    have hw_dom : v ∈ domArg G \ G := ⟨mem_domArg_iff.2 ⟨r_star, hr_star⟩, hv_notG⟩
    exact ⟨v, hw_dom,
      (precOrder_def _ _ _).2 ⟨hw0, hw_dom, r_star, hr_star, s_star, hs_star,
        hr_le1.trans hs_ge.1, hr_le2.trans hs_ge.2,
        (mem_curvedTriangle_iff_of_isAbove hav).2
          ⟨Or.inl ha0, hv_lt1.le, hv_gt2.le, htri_r, htri_s⟩⟩,
      (precOrder_def _ _ _).2
        ⟨hw_dom, hw1, r1, hr1, s1, hs1, hrs1.1, hrs1.2, (hcurv t2 ht2_Icc).2 hav⟩,
      fun h ↦ hv_lt1.ne (congrArg Prod.fst h), (hcurv t2 ht2_Icc).1⟩

private theorem exists_strict_between_case2 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {w0 w1 r1 s1 r0 z0 z1 : ℝ × ℝ} {α β : ℝ}
    (hw0 : w0 ∈ domArg G \ G) (hw1 : w1 ∈ domArg G \ G) (ha0 : IsAbove G w0) (ha1 : IsAbove G w1)
    (hr1 : r1 ∈ ArgG G w1) (hs1 : s1 ∈ ArgG G w1) (hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2)
    (hrs_ne : r1 ≠ s1) (hr0 : r0 ∈ ArgG G w0)
    (hr10 : r1.1 ≤ r0.1 ∧ r1.2 ≤ r0.2) (hr0s1 : r0.1 ≤ s1.1 ∧ r0.2 ≤ s1.2)
    (hα : 0 < α) (hβ : 0 < β) (hab : α + β < 1)
    (hw0_eq : w0 = (1 - α - β) • w1 + α • r1 + β • s1)
    (hz0_eq : z0 = ((1 - α - β) / (1 - β)) • w1 + (α / (1 - β)) • r1)
    (hz1_eq : z1 = ((1 - α - β) / (1 - α)) • w1 + (β / (1 - α)) • s1)
    (hz0_int : z0 ∈ interior (domPhi G)) (hz1_int : z1 ∈ interior (domPhi G))
    (hz0_arg : ArgG G z0 = {r1}) (hz1_arg : ArgG G z1 = {s1})
    (hnot_quad : ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ (w0.1 ≤ ((1 - t) • z0 + t • z1).1 ∧ ((1 - t) • z0 + t • z1).2 ≤ w0.2))
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • z0 + t • z1) ≠ w1 ∧
      (IsAbove G ((1 - t) • z0 + t • z1) → ((1 - t) • z0 + t • z1) ∈ curvedTriangle G w1 r1 s1)) :
    ∃ w ∈ domArg G \ G, precOrder G w0 w ∧ precOrder G w w1 ∧ w ≠ w0 ∧ w ≠ w1 := by
  obtain ⟨hw0r0_1, hw0r0_2⟩ := isAbove_coord_lt'' hG hw0.2 ha0 hr0
  have h1b : 0 < 1 - β := by linarith
  have h1a : 0 < 1 - α := by linarith
  let z : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • z0 + t • z1
  let g : ℝ → ℝ := fun t ↦ det2' (r0 - w0) (z t - w0)
  have hg_aff : ∀ t : ℝ, g t = (1 - t) * g 0 + t * g 1 := fun t ↦ by
    simp only [g, z, det2'_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hg0_eq : g 0 = -(β / (1 - β)) * det2' (r0 - w0) (s1 - w0) := by
    have hz0_sub : z0 - w0 = -(β / (1 - β)) • (s1 - w0) := by
      ext <;> simp only [hz0_eq, hw0_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [h1b.ne'] <;> ring
    simp only [g, z, sub_zero, zero_smul, add_zero, one_smul]
    rw [hz0_sub]; simp only [det2'_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hg1_eq : g 1 = -(α / (1 - α)) * det2' (r0 - w0) (r1 - w0) := by
    have hz1_sub : z1 - w0 = -(α / (1 - α)) • (r1 - w0) := by
      ext <;> simp only [hz1_eq, hw0_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [h1a.ne'] <;> ring
    simp only [g, z, sub_self, zero_smul, zero_add, one_smul]
    rw [hz1_sub]; simp only [det2'_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hdet_s1 : 0 ≤ det2' (r0 - w0) (s1 - w0) := by
    rw [show det2' (r0 - w0) (s1 - w0) = (r0.1 - w0.1) * (s1.2 - r0.2) +
        (w0.2 - r0.2) * (s1.1 - r0.1) from by
      simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring]
    exact add_nonneg (mul_nonneg (sub_pos.2 hw0r0_1).le (sub_nonneg.2 hr0s1.2))
      (mul_nonneg (sub_pos.2 hw0r0_2).le (sub_nonneg.2 hr0s1.1))
  have hdet_r1 : det2' (r0 - w0) (r1 - w0) ≤ 0 := by
    rw [show det2' (r0 - w0) (r1 - w0) = -((r0.1 - w0.1) * (r0.2 - r1.2) +
        (w0.2 - r0.2) * (r0.1 - r1.1)) from by
      simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub]; ring]
    exact neg_nonpos.2 (add_nonneg (mul_nonneg (sub_pos.2 hw0r0_1).le (sub_nonneg.2 hr10.2))
      (mul_nonneg (sub_pos.2 hw0r0_2).le (sub_nonneg.2 hr10.1)))
  have hg0_le : g 0 ≤ 0 := hg0_eq ▸ mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (div_nonneg hβ.le h1b.le)) hdet_s1
  have hg1_ge : 0 ≤ g 1 := hg1_eq ▸ mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.2 (div_nonneg hα.le h1a.le)) hdet_r1
  have hg_lt : g 0 < g 1 := lt_of_le_of_ne (hg0_le.trans hg1_ge) fun heq ↦ hrs_ne <| by
    have zero_pair : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q →
        (r0.1 - w0.1) * q + (w0.2 - r0.2) * p = 0 → p = 0 ∧ q = 0 := fun {p q} hp hq hsum ↦ by
      have hp0 : (w0.2 - r0.2) * p = 0 := by
        nlinarith [mul_nonneg (sub_pos.2 hw0r0_1).le hq, mul_nonneg (sub_pos.2 hw0r0_2).le hp]
      have hq0 : (r0.1 - w0.1) * q = 0 := by
        nlinarith [mul_nonneg (sub_pos.2 hw0r0_1).le hq, mul_nonneg (sub_pos.2 hw0r0_2).le hp]
      exact ⟨(mul_eq_zero.1 hp0).resolve_left (sub_pos.2 hw0r0_2).ne',
        (mul_eq_zero.1 hq0).resolve_left (sub_pos.2 hw0r0_1).ne'⟩
    have hg0_0 : det2' (r0 - w0) (s1 - w0) = 0 := (mul_eq_zero.1 (hg0_eq.symm.trans
      (by linarith))).resolve_left (neg_ne_zero.2 (div_pos hβ h1b).ne')
    have hg1_0 : det2' (r0 - w0) (r1 - w0) = 0 := (mul_eq_zero.1 (hg1_eq.symm.trans
      (by linarith))).resolve_left (neg_ne_zero.2 (div_pos hα h1a).ne')
    simp only [det2'_apply, Prod.fst_sub, Prod.snd_sub] at hg0_0 hg1_0
    obtain ⟨hs11, hs12⟩ := zero_pair (sub_nonneg.2 hr0s1.1) (sub_nonneg.2 hr0s1.2)
      (by linear_combination hg0_0)
    obtain ⟨hr11, hr12⟩ := zero_pair (sub_nonneg.2 hr10.1) (sub_nonneg.2 hr10.2)
      (by linear_combination -hg1_0)
    exact Prod.ext (by linarith) (by linarith)
  let t_ray : ℝ := (-g 0) / (g 1 - g 0)
  have ht_ray : t_ray ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (neg_nonneg.2 hg0_le) (sub_pos.2 hg_lt).le,
     (div_le_one (sub_pos.2 hg_lt)).2 (by linarith)⟩
  have hgt_ray : g t_ray = 0 := by
    rw [hg_aff]; dsimp only [t_ray]; field_simp [(sub_pos.2 hg_lt).ne']; ring
  have hg_lt_gt : ∀ t : ℝ, (t_ray < t → 0 < g t) ∧ (t < t_ray → g t < 0) := fun t ↦ by
    have hmul : g t - g t_ray = (t - t_ray) * (g 1 - g 0) := by rw [hg_aff t, hg_aff t_ray]; ring
    rw [hgt_ray, sub_zero] at hmul
    exact ⟨fun h ↦ hmul ▸ mul_pos (sub_pos.2 h) (sub_pos.2 hg_lt),
      fun h ↦ hmul ▸ mul_neg_of_neg_of_pos (sub_neg.2 h) (sub_pos.2 hg_lt)⟩
  let z_star : ℝ × ℝ := z t_ray
  have hdet0 : (r0.1 - w0.1) * (z_star.2 - w0.2) = (r0.2 - w0.2) * (z_star.1 - w0.1) := by
    have h := hgt_ray; simp only [g, det2'_apply, Prod.fst_sub, Prod.snd_sub] at h; linarith
  have hz_star_lt : z_star.1 < w0.1 ∧ w0.2 < z_star.2 := by
    have h1 : z_star.1 < w0.1 := by
      by_contra hnn; rw [not_lt] at hnn
      exact hnot_quad t_ray ht_ray ⟨hnn, by nlinarith [sub_pos.2 hw0r0_1, sub_neg.2 hw0r0_2]⟩
    exact ⟨h1, by nlinarith [sub_pos.2 hw0r0_1, sub_neg.2 hw0r0_2]⟩
  have hw0_open : w0 ∈ openSegment ℝ r0 z_star := by
    have hden : 0 < r0.1 - z_star.1 := by linarith
    refine ⟨(w0.1 - z_star.1) / (r0.1 - z_star.1), (r0.1 - w0.1) / (r0.1 - z_star.1),
      div_pos (sub_pos.2 hz_star_lt.1) hden, div_pos (sub_pos.2 hw0r0_1) hden,
      by field_simp [hden.ne']; ring, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hden.ne'] <;> linarith
  have hz_star_abv : IsAbove G z_star := (isAbove_iff_exists hG).2
    ⟨r0, (mem_ArgG_iff.1 hr0).1, hz_star_lt.1.trans hw0r0_1, hw0r0_2.trans hz_star_lt.2⟩
  have hz_star_int : z_star ∈ interior (domPhi G) :=
    (convex_domPhi hG).interior.segment_subset hz0_int hz1_int
      ⟨1 - t_ray, t_ray, sub_nonneg.2 ht_ray.2, ht_ray.1, by ring, rfl⟩
  have hz_star_dom : z_star ∈ domArg G \ G :=
    ⟨mem_domArg_of_mem_interior hG hz_star_int, hz_star_abv.not_mem hG⟩
  by_cases hr0_in : r0 ∈ ArgG G z_star
  · exact ⟨z_star, hz_star_dom,
      (precOrder_def _ _ _).2 ⟨hw0, hz_star_dom, r0, hr0_in, r0, hr0_in, le_rfl, le_rfl,
        (curvedTriangle_eq_segment hG hz_star_dom hr0_in).symm ▸
          openSegment_subset_segment ℝ r0 z_star hw0_open⟩,
      (precOrder_def _ _ _).2
        ⟨hz_star_dom, hw1, r1, hr1, s1, hs1, hrs1.1, hrs1.2, (hcurv t_ray ht_ray).2 hz_star_abv⟩,
      fun h ↦ hz_star_lt.1.ne (congrArg Prod.fst h), (hcurv t_ray ht_ray).1⟩
  · obtain ⟨x_ray, hx_ray⟩ := mem_domArg_iff.1 hz_star_dom.1
    have hx_ne : x_ray ≠ r0 := fun h ↦ hr0_in (h ▸ hx_ray)
    rcases monotone_pair_order'' hG (mem_ArgG_iff.1 hx_ray).1 (mem_ArgG_iff.1 hr0).1 with
      hle | hge
    · exact exists_between_of_x_ray_le hG hw0 hw1 ha0 hr1 hs1 hrs1 hr0 hr0s1 hz0_int hz1_int
        hz1_arg ht_ray (fun t _ hlt ↦ (hg_lt_gt t).1 hlt) hnot_quad hcurv hz_star_abv hw0_open
        ⟨x_ray, hx_ray, hle.1, hle.2, hx_ne⟩
    · let G' := antiSwap' ⁻¹' G
      have hG' := isMaximalMonotoneSet_antiSwap'_preimage hG
      have arg' : ∀ {a b}, a ∈ ArgG G b → antiSwap' a ∈ ArgG G' (antiSwap' b) := fun h ↦
        (mem_ArgG_antiSwap'_iff G _ _).2 (by simpa [antiSwap'_antiSwap'] using h)
      have hz1'_arg : ArgG G' (antiSwap' z0) = {antiSwap' r1} := by
        ext u; simp only [G', mem_ArgG_antiSwap'_iff, antiSwap'_antiSwap', hz0_arg,
          mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, antiSwap'_antiSwap'], fun h ↦ by rw [h, antiSwap'_antiSwap']⟩
      have hlin' : ∀ t : ℝ, (1 - t) • antiSwap' z1 + t • antiSwap' z0 = antiSwap' (z (1 - t)) :=
        fun t ↦ (antiSwap'_smul_add _ _ _ _).trans
          (congrArg antiSwap' (by ext <;> simp [z, smul_eq_mul] <;> ring))
      have hg'_strict : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t_ray < t →
          0 < det2' (antiSwap' r0 - antiSwap' w0)
            ((1 - t) • antiSwap' z1 + t • antiSwap' z0 - antiSwap' w0) := fun t _ hlt ↦ by
        rw [hlin']
        have : det2' (antiSwap' r0 - antiSwap' w0) (antiSwap' (z (1 - t)) - antiSwap' w0) =
            -g (1 - t) := by
          simp only [g, det2'_apply, antiSwap', Prod.fst_sub, Prod.snd_sub]; ring
        linarith [(hg_lt_gt (1 - t)).2 (by linarith)]
      have hnot_quad' : ∀ t ∈ Icc (0 : ℝ) 1,
          ¬ ((antiSwap' w0).1 ≤ ((1 - t) • antiSwap' z1 + t • antiSwap' z0).1 ∧
            ((1 - t) • antiSwap' z1 + t • antiSwap' z0).2 ≤ (antiSwap' w0).2) :=
        fun t ht ⟨h1, h2⟩ ↦ by
          rw [hlin'] at h1 h2; simp only [antiSwap'] at h1 h2
          exact hnot_quad (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
            ⟨by linarith, by linarith⟩
      have hcurv' : ∀ t ∈ Icc (0 : ℝ) 1,
          ((1 - t) • antiSwap' z1 + t • antiSwap' z0) ≠ antiSwap' w1 ∧
          (IsAbove G' ((1 - t) • antiSwap' z1 + t • antiSwap' z0) →
            ((1 - t) • antiSwap' z1 + t • antiSwap' z0) ∈
              curvedTriangle G' (antiSwap' w1) (antiSwap' s1) (antiSwap' r1)) := fun t ht ↦ by
        rw [hlin']; have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
        refine ⟨fun he ↦ (hcurv (1 - t) h1t).1 (by
            have h := congrArg antiSwap' he
            rw [antiSwap'_antiSwap', antiSwap'_antiSwap'] at h; exact h),
          fun ha' ↦ (mem_curvedTriangle_antiSwap'_iff_of_isAbove hG ha1 r1 s1 _).1
            ((hcurv (1 - t) h1t).2 ((isAbove_antiSwap'_iff hG _).1 ha'))⟩
      have hw0_open' : antiSwap' w0 ∈ openSegment ℝ (antiSwap' r0)
          ((1 - (1 - t_ray)) • antiSwap' z1 + (1 - t_ray) • antiSwap' z0) := by
        obtain ⟨a', b', ha', hb', hab', heq'⟩ := hw0_open
        rw [hlin', sub_sub_cancel]
        exact ⟨a', b', ha', hb', hab', by rw [antiSwap'_smul_add, heq']⟩
      have hx_ray' : ∃ x ∈ ArgG G'
          ((1 - (1 - t_ray)) • antiSwap' z1 + (1 - t_ray) • antiSwap' z0),
          x.1 ≤ (antiSwap' r0).1 ∧ x.2 ≤ (antiSwap' r0).2 ∧ x ≠ antiSwap' r0 :=
        ⟨antiSwap' x_ray, by rw [hlin', sub_sub_cancel]; exact arg' hx_ray,
          by simp [antiSwap', hge.2], by simp [antiSwap', hge.1],
          fun h ↦ hx_ne (by simpa [antiSwap'_antiSwap'] using congrArg antiSwap' h)⟩
      obtain ⟨w', hw'dom, h0w', hw'1, hne0', hne1'⟩ := exists_between_of_x_ray_le hG'
        (antiSwap'_domArg_sdiff hw0) (antiSwap'_domArg_sdiff hw1)
        ((isAbove_antiSwap'_iff hG w0).2 ha0)
        (arg' hs1) (arg' hr1) ⟨by simp [antiSwap', hrs1.2], by simp [antiSwap', hrs1.1]⟩
        (arg' hr0) ⟨by simp [antiSwap', hr10.2], by simp [antiSwap', hr10.1]⟩
        (antiSwap'_mem_interior_domPhi hz1_int) (antiSwap'_mem_interior_domPhi hz0_int) hz1'_arg
        ⟨sub_nonneg.2 ht_ray.2, by linarith [ht_ray.1]⟩ hg'_strict hnot_quad' hcurv'
        (by rw [hlin', sub_sub_cancel]; exact (isAbove_antiSwap'_iff hG _).2 hz_star_abv)
        hw0_open' hx_ray'
      have hw_dom : antiSwap' w' ∈ domArg G \ G := by
        have h := antiSwap'_domArg_sdiff hw'dom
        rwa [show antiSwap' ⁻¹' G' = G from by ext u; simp [G', antiSwap'_antiSwap']] at h
      have h0w : precOrder G w0 (antiSwap' w') := by
        have hw'_abv : IsAbove G' w' := (h0w'.sameSide hG').elim And.right fun ⟨hb0', _⟩ ↦
          absurd hb0' ((isAbove_antiSwap'_iff hG w0).2 ha0).not_isBelow
        rw [← precOrder_antiSwap'_iff_of_isAbove hG ((isAbove_antiSwap'_iff hG _).1
          (by simpa [antiSwap'_antiSwap'] using hw'_abv))]
        simpa [antiSwap'_antiSwap'] using h0w'
      have hw1' : precOrder G (antiSwap' w') w1 := by
        rw [← precOrder_antiSwap'_iff_of_isAbove hG ha1]; simpa [antiSwap'_antiSwap'] using hw'1
      exact ⟨antiSwap' w', hw_dom, h0w, hw1',
        fun h ↦ hne0' (by simpa [antiSwap'_antiSwap'] using congrArg antiSwap' h),
        fun h ↦ hne1' (by simpa [antiSwap'_antiSwap'] using congrArg antiSwap' h)⟩

/-! ### 1. Density of the Partial Order $\prec$ (`exists_strict_between_precOrder`) -/

/-- For distinct $w^0 \prec w^1$ in $\mathrm{dom}\,\mathrm{Arg}_G \setminus G$, there exists
$w \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$ strictly between them:
$w^0 \prec w \prec w^1$ with $w \neq w^0$ and $w \neq w^1$. -/
theorem exists_strict_between_precOrder {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {w0 w1 : ℝ × ℝ} (h01 : precOrder G w0 w1) (hne : w0 ≠ w1) :
    ∃ w ∈ domArg G \ G, precOrder G w0 w ∧ precOrder G w w1 ∧ w ≠ w0 ∧ w ≠ w1 := by
  wlog ha1 : IsAbove G w1 generalizing G w0 w1
  · have hb1 := (isAbove_or_isBelow_of_not_mem hG
      ((precOrder_def _ _ _).1 h01).2.1.2).resolve_left ha1
    obtain ⟨w', _, h0w', hw'1, hne0', hne1'⟩ := this (isMaximalMonotoneSet_neg_preimage'' hG)
      ((precOrder_neg_preimage_iff hG w0 w1).2 h01) (by simpa [neg_inj] using hne)
      ((isAbove_neg_preimage_iff'' hG w1).2 hb1)
    have hw1' : precOrder G (-w') w1 :=
      (precOrder_neg_preimage_iff hG (-w') w1).1 (by simpa [neg_neg] using hw'1)
    exact ⟨-w', ((precOrder_def _ _ _).1 hw1').1,
      (precOrder_neg_preimage_iff hG w0 (-w')).1 (by simpa [neg_neg] using h0w'), hw1',
      fun h ↦ hne0' (by simpa using congrArg Neg.neg h),
      fun h ↦ hne1' (by simpa using congrArg Neg.neg h)⟩
  obtain ⟨hw0, hw1, r1, hr1, s1, hs1, hrs1_1, hrs1_2, hw0_tri⟩ := (precOrder_def _ _ _).1 h01
  have hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2 := ⟨hrs1_1, hrs1_2⟩
  have ha0 : IsAbove G w0 := (h01.sameSide hG).elim And.left fun ⟨_, hb1⟩ ↦
    absurd hb1 ha1.not_isBelow
  by_cases hseg_r : w0 ∈ segment ℝ r1 w1
  · exact exists_strict_between_of_mem_segment hG hw0 hw1 hne hr1 hseg_r
  by_cases hseg_s : w0 ∈ segment ℝ s1 w1
  · exact exists_strict_between_of_mem_segment hG hw0 hw1 hne hs1 hseg_s
  have hrs_ne : r1 ≠ s1 := fun h ↦ hseg_r <| by
    rw [← curvedTriangle_eq_segment hG hw1 hr1]; exact h ▸ hw0_tri
  obtain ⟨α, β, hα, hβ, hab, hw0_eq⟩ :=
    open_triangle_decomp hG hw0 hw1 hne ha1 hr1 hs1 hrs1 hrs_ne hw0_tri hseg_r hseg_s
  have hD : 0 < det2' (r1 - w1) (s1 - w1) :=
    det2'_pos_of_isAbove_lt_ne hG hw1.2 ha1 hr1 hrs1 hrs_ne
  have h1b : 0 < 1 - β := by linarith
  have h1a : 0 < 1 - α := by linarith
  let z0 : ℝ × ℝ := ((1 - α - β) / (1 - β)) • w1 + (α / (1 - β)) • r1
  let z1 : ℝ × ℝ := ((1 - α - β) / (1 - α)) • w1 + (β / (1 - α)) • s1
  have hz0_open : z0 ∈ openSegment ℝ r1 w1 := (openSegment_symm ℝ r1 w1).symm ▸
    ⟨(1 - α - β) / (1 - β), α / (1 - β), div_pos (by linarith) h1b, div_pos hα h1b,
      by field_simp [h1b.ne']; ring, rfl⟩
  have hz1_open : z1 ∈ openSegment ℝ s1 w1 := (openSegment_symm ℝ s1 w1).symm ▸
    ⟨(1 - α - β) / (1 - α), β / (1 - α), div_pos (by linarith) h1a, div_pos hβ h1a,
      by field_simp [h1a.ne']; ring, rfl⟩
  obtain ⟨hz0_int, _, hz0_arg⟩ := ArgG_eq_singleton_of_openSegment hG hw1 hr1 hz0_open
  obtain ⟨hz1_int, _, hz1_arg⟩ := ArgG_eq_singleton_of_openSegment hG hw1 hs1 hz1_open
  obtain ⟨r0, hr0⟩ := mem_domArg_iff.1 hw0.1
  have hnot_quad : ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ (w0.1 ≤ ((1 - t) • z0 + t • z1).1 ∧ ((1 - t) • z0 + t • z1).2 ≤ w0.2) := fun t ht ↦ by
    have hlem := lemma_26_a hG hw0 hw1 hne hr0 hr0 ⟨le_rfl, le_rfl⟩ hr1 hs1 hrs1 hw0_tri
    obtain ⟨hw0r0_1, hw0r0_2⟩ := isAbove_coord_lt'' hG hw0.2 ha0 hr0
    exact segment_z0_z1_not_lower_right hα hβ hab hw0_eq hD
      (hw0r0_1.trans_le hlem.2.1.1) (hlem.1.2.trans_lt hw0r0_2) ht
  have hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • z0 + t • z1) ≠ w1 ∧
      (IsAbove G ((1 - t) • z0 + t • z1) → ((1 - t) • z0 + t • z1) ∈ curvedTriangle G w1 r1 s1) :=
    fun t ht ↦ segment_z0_z1_mem_curvedTriangle hG hw1 ha1 hr1 hs1 hα hβ hab hD ht
  by_cases hnt : ∃ s0 ∈ ArgG G w0, s0 ≠ r0
  · obtain ⟨s0', hs0', hne_rs⟩ := hnt
    rcases monotone_pair_order'' hG (mem_ArgG_iff.1 hr0).1 (mem_ArgG_iff.1 hs0').1 with
      hle | hge
    · have hlem := lemma_26_a hG hw0 hw1 hne hr0 hs0' hle hr1 hs1 hrs1 hw0_tri
      exact exists_strict_between_case1 hG hw0 hw1 ha0 hr1 hs1 hrs1 hr0 hs0' hle
        hne_rs.symm hlem.1 hlem.2.1 hz0_int hz1_int hz0_arg hz1_arg hnot_quad hcurv
    · have hlem := lemma_26_a hG hw0 hw1 hne hs0' hr0 hge hr1 hs1 hrs1 hw0_tri
      exact exists_strict_between_case1 hG hw0 hw1 ha0 hr1 hs1 hrs1 hs0' hr0 hge
        hne_rs hlem.1 hlem.2.1 hz0_int hz1_int hz0_arg hz1_arg hnot_quad hcurv
  · have hlem := lemma_26_a hG hw0 hw1 hne hr0 hr0 ⟨le_rfl, le_rfl⟩ hr1 hs1 hrs1 hw0_tri
    exact exists_strict_between_case2 hG hw0 hw1 ha0 ha1 hr1 hs1 hrs1 hrs_ne hr0
      hlem.1 hlem.2.1 hα hβ hab hw0_eq rfl rfl hz0_int hz1_int hz0_arg hz1_arg hnot_quad hcurv

/-! ### 2. Connectedness of First-Coordinate Projection (`fst_image_DInterval_eq_Icc`) -/

/-- When $y^0 \prec y^1$ and `IsAbove G y1`, the first-coordinate projection of
`DInterval G y0 y1` is the closed interval `[y1.1, y0.1]`. -/
theorem fst_image_DInterval_eq_Icc {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) (ha1 : IsAbove G y1) :
    Prod.fst '' DInterval G y0 y1 = Set.Icc y1.1 y0.1 := by
  let S : Set ℝ := Prod.fst '' DInterval G y0 y1
  have hy0_mem : y0 ∈ DInterval G y0 y1 := mem_DInterval_iff.2
    ⟨((precOrder_def _ _ _).1 h01).1, precOrder_refl hG ((precOrder_def _ _ _).1 h01).1, h01⟩
  have hy1_mem : y1 ∈ DInterval G y0 y1 := mem_DInterval_iff.2
    ⟨((precOrder_def _ _ _).1 h01).2.1, h01, precOrder_refl hG ((precOrder_def _ _ _).1 h01).2.1⟩
  refine Subset.antisymm (fun t ⟨y, hy, hyt⟩ ↦ ?_) (fun c hc ↦ ?_)
  · have hb := DInterval_bounds_of_isAbove hG h01 ha1 hy; exact hyt ▸ ⟨hb.1, hb.2.1⟩
  · by_contra hcS
    have hS_closed : IsClosed S := (isCompact_fst_image_DInterval hG h01).isClosed
    have hy1S : y1.1 ∈ S := ⟨y1, hy1_mem, rfl⟩
    have hy0S : y0.1 ∈ S := ⟨y0, hy0_mem, rfl⟩
    have hc1 : y1.1 < c := lt_of_le_of_ne hc.1 fun h ↦ hcS (h ▸ hy1S)
    have hc0 : c < y0.1 := lt_of_le_of_ne hc.2 fun h ↦ hcS (h.symm ▸ hy0S)
    let A : Set ℝ := S ∩ Iic c; let B : Set ℝ := S ∩ Ici c
    have hA_bdd : BddAbove A := ⟨c, fun _ h ↦ h.2⟩
    have hB_bdd : BddBelow B := ⟨c, fun _ h ↦ h.2⟩
    have ha_mem : sSup A ∈ A :=
      (hS_closed.inter isClosed_Iic).csSup_mem ⟨y1.1, hy1S, hc1.le⟩ hA_bdd
    have hb_mem : sInf B ∈ B :=
      (hS_closed.inter isClosed_Ici).csInf_mem ⟨y0.1, hy0S, hc0.le⟩ hB_bdd
    let a : ℝ := sSup A; let b : ℝ := sInf B
    have hac : a < c := lt_of_le_of_ne ha_mem.2 fun h ↦ hcS (h ▸ ha_mem.1)
    have hcb : c < b := lt_of_le_of_ne hb_mem.2 fun h ↦ hcS (h.symm ▸ hb_mem.1)
    have hgap : Disjoint (Ioo a b) S := Set.disjoint_left.2 fun t ht htS ↦ by
      rcases le_or_gt t c with htc | hct
      · exact not_lt_of_ge (le_csSup hA_bdd ⟨htS, htc⟩) ht.1
      · exact not_lt_of_ge (csInf_le hB_bdd ⟨htS, hct.le⟩) ht.2
    obtain ⟨w1, hw1_mem, hw1_fst⟩ := ha_mem.1
    obtain ⟨w0, hw0_mem, hw0_fst⟩ := hb_mem.1
    have hw01 : precOrder G w0 w1 := by
      rcases precOrder_total_on_DInterval hG hw0_mem hw1_mem with h | h
      · exact h
      · exfalso
        have hw0_abv := (DInterval_bounds_of_isAbove hG h01 ha1 hw0_mem).2.2.2.2.1
        obtain ⟨_, _, _, _, _, _, _, _, hw1_tri⟩ := (precOrder_def _ _ _).1 h
        have hle := ((mem_curvedTriangle_iff_of_isAbove hw0_abv).1 hw1_tri).2.1
        linarith [hac, hcb, hw1_fst, hw0_fst]
    have hw_ne : w0 ≠ w1 := fun h ↦ by linarith [hac, hcb, hw1_fst, hw0_fst, congrArg Prod.fst h]
    obtain ⟨w, hw_dom, h0w, hww1, hnw0, hnw1⟩ := exists_strict_between_precOrder hG hw01 hw_ne
    have hw_int : w ∈ DInterval G y0 y1 := mem_DInterval_iff.2 ⟨hw_dom,
      precOrder_trans hG (mem_DInterval_iff.1 hw0_mem).2.1 h0w,
      precOrder_trans hG hww1 (mem_DInterval_iff.1 hw1_mem).2.2⟩
    have hwa : a < w.1 := by
      obtain ⟨_, _, r, hr, s, hs, _, _, hw_tri⟩ := (precOrder_def _ _ _).1 hww1
      have hlt := (isAbove_of_mem_curvedTriangle_ne'' hG ((precOrder_def _ _ _).1 hww1).2.1
        (DInterval_bounds_of_isAbove hG h01 ha1 hw1_mem).2.2.2.2.1 hr hs hw_tri hnw1).1
      linarith [hw1_fst]
    have hwb : w.1 < b := by
      obtain ⟨_, _, r, hr, s, hs, _, _, hw0_tri⟩ := (precOrder_def _ _ _).1 h0w
      have hlt := (isAbove_of_mem_curvedTriangle_ne'' hG hw_dom
        (DInterval_bounds_of_isAbove hG h01 ha1 hw_int).2.2.2.2.1 hr hs hw0_tri hnw0.symm).1
      linarith [hw0_fst]
    exact Set.disjoint_left.1 hgap ⟨hwa, hwb⟩ ⟨w, hw_int, rfl⟩

/-! ### 3. Main Interval Regularity Theorem (`\label{lem:27}`) -/

/-- Explicit graph representation of `DInterval G y0 y1` as a strictly decreasing bi-Lipschitz
function on `Set.Icc (min y0.1 y1.1) (max y0.1 y1.1)`. -/
theorem lemma_27_graph_Icc {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 : ℝ × ℝ} (h01 : precOrder G y0 y1) :
    ∃ (K : ℝ) (h : ℝ → ℝ), 0 < K ∧
      (∀ s t, min y0.1 y1.1 ≤ s → s ≤ t → t ≤ max y0.1 y1.1 →
        (t - s) / K ≤ h s - h t ∧ h s - h t ≤ K * (t - s)) ∧
      DInterval G y0 y1 = (fun t ↦ (t, h t)) '' Set.Icc (min y0.1 y1.1) (max y0.1 y1.1) := by
  have hy1 := ((precOrder_def _ _ _).1 h01).2.1
  have hfst : Prod.fst '' DInterval G y0 y1 = Set.Icc (min y0.1 y1.1) (max y0.1 y1.1) := by
    rcases isAbove_or_isBelow_of_not_mem hG hy1.2 with ha1 | hb1
    · have hy0_mem : y0 ∈ DInterval G y0 y1 := mem_DInterval_iff.2
        ⟨((precOrder_def _ _ _).1 h01).1, precOrder_refl hG ((precOrder_def _ _ _).1 h01).1, h01⟩
      have hle : y1.1 ≤ y0.1 := (DInterval_bounds_of_isAbove hG h01 ha1 hy0_mem).1
      rw [fst_image_DInterval_eq_Icc hG h01 ha1, min_eq_right hle, max_eq_left hle]
    · let G' := (fun x : ℝ × ℝ ↦ -x) ⁻¹' G
      have hG' := isMaximalMonotoneSet_neg_preimage'' hG
      have h01' := (precOrder_neg_preimage_iff hG y0 y1).2 h01
      have ha1' := (isAbove_neg_preimage_iff'' hG y1).2 hb1
      have hfst' := fst_image_DInterval_eq_Icc hG' h01' ha1'
      simp only [Prod.fst_neg] at hfst'
      have hy0'_mem : -y0 ∈ DInterval G' (-y0) (-y1) :=
        (DInterval_neg_preimage_iff hG y0 y1 y0).2 (mem_DInterval_iff.2
          ⟨((precOrder_def _ _ _).1 h01).1,
            precOrder_refl hG ((precOrder_def _ _ _).1 h01).1, h01⟩)
      have hle : y0.1 ≤ y1.1 := by
        simpa using (DInterval_bounds_of_isAbove hG' h01' ha1' hy0'_mem).1
      rw [min_eq_left hle, max_eq_right hle]
      ext t; constructor
      · rintro ⟨y, hy, rfl⟩
        have hmem : -y.1 ∈ Set.Icc (-y1.1) (-y0.1) := by
          rw [← hfst']; exact ⟨-y, (DInterval_neg_preimage_iff hG y0 y1 y).2 hy, rfl⟩
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      · rintro ⟨ht0, ht1⟩
        obtain ⟨z, hz, hzf⟩ := show -t ∈ Prod.fst '' DInterval G' (-y0) (-y1) by
          rw [hfst']; exact ⟨by linarith, by linarith⟩
        refine ⟨-z, (DInterval_neg_preimage_iff hG y0 y1 (-z)).1 (by rwa [neg_neg]), by
          simp only [Prod.fst_neg] at hzf ⊢; linarith⟩
  obtain ⟨_, K, h, hK, hlip, hmem⟩ := DInterval_strict_decr_graph_iff hG h01
  rw [hfst] at hlip hmem
  refine ⟨K, h, hK, fun s t hs hst ht ↦ hlip s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩ hst, ?_⟩
  ext y; rw [hmem]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨y.1, h1, Prod.ext rfl h2.symm⟩,
    fun ⟨_, h1, h2⟩ ↦ h2 ▸ ⟨h1, rfl⟩⟩

/-- **Lemma 27 (`\label{lem:27}`)**: for any
$y^0, y^1 \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$
with $y^0 \prec y^1$, the order interval $D(y^0, y^1)$ belongs to `DClass`. -/
theorem lemma_27 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y0 y1 : ℝ × ℝ}
    (h01 : precOrder G y0 y1) : DInterval G y0 y1 ∈ DClass := by
  obtain ⟨K, h, hK, hlip, heq⟩ := lemma_27_graph_Icc hG h01
  rw [mem_DClass_iff, isBiLipschitzDecGraph_def]
  exact ⟨min y0.1 y1.1, max y0.1 y1.1, K, h, min_le_max, hK, hlip, heq⟩

end Papers.arxiv_1906_03309
