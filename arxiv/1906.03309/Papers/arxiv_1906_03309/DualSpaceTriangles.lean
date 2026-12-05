module

public import Papers.arxiv_1906_03309.DualSpaceDiff
public import Mathlib.Analysis.Convex.Hull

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
# Curved Triangles, Partial Order, and Lemma 26 (`arXiv:1906.03309`, Appendix B Part 3)

Formalizes Appendix B Part 3 (`\label{lem:26}`) of Kramkov–Xu (arXiv:1906.03309):
- Closed curved triangles `curvedTriangle` ($\Delta(y, r, s)$), closedness, compactness,
  convex-hull containment, `G`-intersection, and interior/domain inclusion.
- Nesting property (`lemma_26_a`), sharp same-side intersection property (`lemma_26_b`), combined
  `lemma_26`, and explicit counterexample `lemma_26_b_counterexample` to the literal
  unrestricted statement of `\label{lem:26}`(b) across opposite sides of $G$.
- Partial order `precOrder` ($\prec$) on $\mathrm{dom}\,\mathrm{Arg}_G \setminus G$ and order
  interval `DInterval` ($D(y^0, y^1)$).

## Main declarations

- `curvedTriangle`, `isClosed_curvedTriangle`, `isCompact_curvedTriangle`,
  `curvedTriangle_inter_G`, `curvedTriangle_subset_convexHull`, `curvedTriangle_subset_domArg`
- `lemma_26_a`, `lemma_26_b`, `lemma_26`, `lemma_26_b_counterexample`
- `precOrder`, `precOrder_refl`, `precOrder_trans`, `precOrder_antisymm`, `DInterval`

## Source correspondence

Anchored to `Kyle-one-period.tex` (arXiv:1906.03309):
- Lines 2467–2473: `curvedTriangle`, `curvedTriangle_eq_segment`
- Lines 2474–2494 (`\label{lem:26}`): `lemma_26_a`, `lemma_26_b`, `lemma_26`
- Lines 2496–2499: `precOrder`, `DInterval`
-/

public section

noncomputable section

namespace Papers.arxiv_1906_03309

open Filter Set Topology

/-! ### 0. Internal Helpers, Cross Product, and Reflection Symmetries -/

private def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private theorem det2_apply (a b : ℝ × ℝ) : det2 a b = a.1 * b.2 - a.2 * b.1 := rfl

private theorem aff_det2_left (a b : ℝ) (p q u v : ℝ × ℝ) (hab : a + b = 1) :
    det2 (a • p + b • q - u) v = a * det2 (p - u) v + b * det2 (q - u) v := by
  simp only [det2_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (u.1 * v.2 - u.2 * v.1) * hab

private theorem aff_det2_right (a b : ℝ) (v p q u : ℝ × ℝ) (hab : a + b = 1) :
    det2 v (a • p + b • q - u) = a * det2 v (p - u) + b * det2 v (q - u) := by
  simp only [det2_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (v.1 * u.2 - v.2 * u.1) * hab

private theorem mono_cost' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {r s : ℝ × ℝ}
    (hr : r ∈ G) (hs : s ∈ G) : 0 ≤ cost r s :=
  (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1 r hr s hs

private theorem monotone_pair_order' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {a b : ℝ × ℝ} (ha : a ∈ G) (hb : b ∈ G) :
    (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2) := by
  have hc := mono_cost' hG ha hb; rw [cost_apply] at hc
  rcases le_or_gt a.1 b.1 with h1 | h1 <;> rcases le_or_gt a.2 b.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with h1e | _ <;> [exact Or.inr ⟨h1e.ge, h2.le⟩; nlinarith]
  · rcases eq_or_lt_of_le h2 with h2e | _ <;> [exact Or.inr ⟨h1.le, h2e.ge⟩; nlinarith]
  · exact Or.inr ⟨h1.le, h2.le⟩

private theorem cost_neg_of_mem_ArgG' {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∉ G) (hx : x ∈ ArgG G y) : cost x y < 0 := by
  have hlt := (phiG_lt_zero_iff hG).2 hy
  rwa [(mem_ArgG_iff.1 hx).2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt

private theorem isAbove_coord_lt {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∉ G) (ha : IsAbove G y) (hx : x ∈ ArgG G y) :
    y.1 < x.1 ∧ x.2 < y.2 :=
  ha.lt_of_cost_neg hG (mem_ArgG_iff.1 hx).1 (cost_neg_of_mem_ArgG' hG hy hx)

private theorem isBelow_coord_lt {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∉ G) (hb : IsBelow G y) (hx : x ∈ ArgG G y) :
    x.1 < y.1 ∧ y.2 < x.2 :=
  hb.lt_of_cost_neg hG (mem_ArgG_iff.1 hx).1 (cost_neg_of_mem_ArgG' hG hy hx)

private theorem not_isAbove_or_mem_of_strict_lower_right {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {r z : ℝ × ℝ} (hr : r ∈ G) (h1 : r.1 < z.1)
    (h2 : z.2 < r.2) : ¬ (IsAbove G z ∨ z ∈ G) := by
  rintro (hz | hzG)
  · obtain ⟨g, hgG, hzg1, hzg2⟩ := (isAbove_iff_exists hG).1 hz
    have hc := mono_cost' hG hr hgG; rw [cost_apply] at hc
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < g.1 - r.1) (by linarith : g.2 - r.2 < 0)]
  · have hc := mono_cost' hG hr hzG; rw [cost_apply] at hc
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < z.1 - r.1) (by linarith : z.2 - r.2 < 0)]

private theorem isMaximalMonotoneSet_neg_preimage {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : IsMaximalMonotoneSet ((fun x ↦ -x) ⁻¹' G) :=
  (isMaximalMonotoneSet_iff_pointwise _).2
    ⟨(isMonotoneSet_def _).2 fun _ hr _ hs ↦
      (mono_cost' hG hr hs).trans_eq (by simp [cost_apply]; ring),
     fun z hz ↦ ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (-z) fun r hr ↦
      (hz (-r) (by simpa using hr)).trans_eq (by simp [cost_apply]; ring)⟩

private theorem phiG_neg_preimage (G : Set (ℝ × ℝ)) (w : ℝ × ℝ) :
    phiG ((fun x ↦ -x) ⁻¹' G) w = phiG G (-w) :=
  le_antisymm
    (le_phiG_iff.2 fun x hx ↦ (phiG_le_cost (x := -x) (by simpa using hx)).trans_eq
      (congrArg _ (by simp [cost_apply]; ring)))
    (le_phiG_iff.2 fun x hx ↦ (phiG_le_cost (x := -x) (by simpa using hx)).trans_eq
      (congrArg _ (by simp [cost_apply]; ring)))

private theorem mem_ArgG_neg_preimage_iff (G : Set (ℝ × ℝ)) (x y : ℝ × ℝ) :
    x ∈ ArgG ((fun x ↦ -x) ⁻¹' G) y ↔ -x ∈ ArgG G (-y) := by
  simp only [mem_ArgG_iff, mem_preimage, phiG_neg_preimage, cost_apply, Prod.fst_neg,
    Prod.snd_neg, show (-x.1 - -y.1) * (-x.2 - -y.2) = (x.1 - y.1) * (x.2 - y.2) from by ring]

private theorem neg_ArgG {G : Set (ℝ × ℝ)} {x y : ℝ × ℝ} (hx : x ∈ ArgG G y) :
    -x ∈ ArgG ((fun x ↦ -x) ⁻¹' G) (-y) :=
  (mem_ArgG_neg_preimage_iff G (-x) (-y)).2 (by simpa using hx)

private theorem isAbove_neg_preimage_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y : ℝ × ℝ) : IsAbove ((fun x ↦ -x) ⁻¹' G) (-y) ↔ IsBelow G y := by
  rw [isAbove_iff_exists (isMaximalMonotoneSet_neg_preimage hG), isBelow_iff_exists hG]
  exact ⟨fun ⟨z, hz, h1, h2⟩ ↦ ⟨-z, hz, by
      simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩⟩,
    fun ⟨z, hz, h1, h2⟩ ↦ ⟨-z, by simpa using hz, by simp [h1], by simp [h2]⟩⟩

private theorem isBelow_neg_preimage_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y : ℝ × ℝ) : IsBelow ((fun x ↦ -x) ⁻¹' G) (-y) ↔ IsAbove G y := by
  have heq : (fun x : ℝ × ℝ ↦ -x) ⁻¹' ((fun x : ℝ × ℝ ↦ -x) ⁻¹' G) = G := by ext x; simp
  have h := (isAbove_neg_preimage_iff (isMaximalMonotoneSet_neg_preimage hG) (-y)).symm
  rw [heq, neg_neg] at h
  exact h

private theorem mem_domArg_sdiff_neg_preimage {G : Set (ℝ × ℝ)} {y : ℝ × ℝ}
    (hy : y ∈ domArg G \ G) :
    -y ∈ domArg ((fun x ↦ -x) ⁻¹' G) \ ((fun x ↦ -x) ⁻¹' G) :=
  ⟨mem_domArg_iff.2 (let ⟨x, hx⟩ := mem_domArg_iff.1 hy.1; ⟨-x, neg_ArgG hx⟩),
   fun hm ↦ hy.2 (by simpa using hm)⟩

private def antiSwap (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, -x.1)
private theorem antiSwap_antiSwap (x : ℝ × ℝ) : antiSwap (antiSwap x) = x := by simp [antiSwap]
private theorem cost_antiSwap (x y : ℝ × ℝ) : cost (antiSwap x) (antiSwap y) = cost x y := by
  simp only [cost_apply, antiSwap]; ring

private theorem isMaximalMonotoneSet_antiSwap_preimage {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : IsMaximalMonotoneSet (antiSwap ⁻¹' G) :=
  (isMaximalMonotoneSet_iff_pointwise _).2
    ⟨(isMonotoneSet_def _).2 fun _ hr _ hs ↦ (mono_cost' hG hr hs).trans_eq (cost_antiSwap _ _),
     fun z hz ↦ ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (antiSwap z) fun r hr ↦ by
      have h := hz (antiSwap r) (by simpa [mem_preimage, antiSwap_antiSwap] using hr)
      rwa [← cost_antiSwap, antiSwap_antiSwap] at h⟩

private theorem phiG_antiSwap_preimage (G : Set (ℝ × ℝ)) (w : ℝ × ℝ) :
    phiG (antiSwap ⁻¹' G) w = phiG G (antiSwap w) :=
  le_antisymm
    (le_phiG_iff.2 fun x hx ↦ (phiG_le_cost (G := antiSwap ⁻¹' G) (y := w) (x := antiSwap x)
      (by simpa [mem_preimage, antiSwap_antiSwap] using hx)).trans_eq
      (congrArg _ (by rw [← cost_antiSwap, antiSwap_antiSwap])))
    (le_phiG_iff.2 fun x hx ↦ (phiG_le_cost (G := G) (y := antiSwap w) (x := antiSwap x)
      hx).trans_eq (congrArg _ (cost_antiSwap x w)))

private theorem mem_ArgG_antiSwap_iff (G : Set (ℝ × ℝ)) (x y : ℝ × ℝ) :
    x ∈ ArgG (antiSwap ⁻¹' G) y ↔ antiSwap x ∈ ArgG G (antiSwap y) := by
  simp only [mem_ArgG_iff, mem_preimage, phiG_antiSwap_preimage, cost_antiSwap]

private theorem antiSwap_ArgG {G : Set (ℝ × ℝ)} {x y : ℝ × ℝ} (hx : x ∈ ArgG G y) :
    antiSwap x ∈ ArgG (antiSwap ⁻¹' G) (antiSwap y) :=
  (mem_ArgG_antiSwap_iff G (antiSwap x) (antiSwap y)).2 (by simpa [antiSwap_antiSwap] using hx)

private theorem antiSwap_domArg_sdiff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ}
    (hy : y ∈ domArg G \ G) :
    antiSwap y ∈ domArg (antiSwap ⁻¹' G) \ (antiSwap ⁻¹' G) :=
  ⟨mem_domArg_iff.2 (let ⟨x, hx⟩ := mem_domArg_iff.1 hy.1; ⟨_, antiSwap_ArgG hx⟩),
   fun hm ↦ hy.2 (by simpa [mem_preimage, antiSwap_antiSwap] using hm)⟩

private theorem isAbove_antiSwap_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y : ℝ × ℝ) : IsAbove (antiSwap ⁻¹' G) (antiSwap y) ↔ IsAbove G y := by
  rw [isAbove_iff_exists (isMaximalMonotoneSet_antiSwap_preimage hG), isAbove_iff_exists hG]
  exact ⟨fun ⟨z, hz, h1, h2⟩ ↦ ⟨antiSwap z, hz, by dsimp [antiSwap] at *; exact ⟨by linarith,
    by linarith⟩⟩, fun ⟨z, hz, h1, h2⟩ ↦ ⟨antiSwap z,
      by simpa [mem_preimage, antiSwap_antiSwap] using hz, by simp [antiSwap, h2],
      by simp [antiSwap, h1]⟩⟩

/-! ### 1. Curved Triangles $\Delta(y, r, s)$ and Geometric Properties -/

/-- Closed curved triangle $\Delta(y, r, s)$ bounded by $L(r, y)$, $L(y, s)$, and $G(r, s)$,
defined for $y$ strictly above or strictly below $G$ (and empty on $G$). -/
def curvedTriangle (G : Set (ℝ × ℝ)) (y r s : ℝ × ℝ) : Set (ℝ × ℝ) := by
  classical
  exact if IsAbove G y then
    {z | (IsAbove G z ∨ z ∈ G) ∧ y.1 ≤ z.1 ∧ z.2 ≤ y.2 ∧
      (r.2 - y.2) * (z.1 - y.1) ≤ (z.2 - y.2) * (r.1 - y.1) ∧
      (z.2 - y.2) * (s.1 - y.1) ≤ (s.2 - y.2) * (z.1 - y.1)}
  else if IsBelow G y then
    {z | (IsBelow G z ∨ z ∈ G) ∧ z.1 ≤ y.1 ∧ y.2 ≤ z.2 ∧
      (s.2 - y.2) * (z.1 - y.1) ≤ (z.2 - y.2) * (s.1 - y.1) ∧
      (z.2 - y.2) * (r.1 - y.1) ≤ (r.2 - y.2) * (z.1 - y.1)}
  else ∅

/-- Definitional unfolding of `curvedTriangle`. -/
theorem curvedTriangle_def (G : Set (ℝ × ℝ)) (y r s : ℝ × ℝ) :
    curvedTriangle G y r s = by
      classical
      exact if IsAbove G y then
        {z | (IsAbove G z ∨ z ∈ G) ∧ y.1 ≤ z.1 ∧ z.2 ≤ y.2 ∧
          (r.2 - y.2) * (z.1 - y.1) ≤ (z.2 - y.2) * (r.1 - y.1) ∧
          (z.2 - y.2) * (s.1 - y.1) ≤ (s.2 - y.2) * (z.1 - y.1)}
      else if IsBelow G y then
        {z | (IsBelow G z ∨ z ∈ G) ∧ z.1 ≤ y.1 ∧ y.2 ≤ z.2 ∧
          (s.2 - y.2) * (z.1 - y.1) ≤ (z.2 - y.2) * (s.1 - y.1) ∧
          (z.2 - y.2) * (r.1 - y.1) ≤ (r.2 - y.2) * (z.1 - y.1)}
      else ∅ := (rfl)

theorem mem_curvedTriangle_iff_of_isAbove {G : Set (ℝ × ℝ)} {y r s z : ℝ × ℝ}
    (ha : IsAbove G y) :
    z ∈ curvedTriangle G y r s ↔
      (IsAbove G z ∨ z ∈ G) ∧ y.1 ≤ z.1 ∧ z.2 ≤ y.2 ∧
        (r.2 - y.2) * (z.1 - y.1) ≤ (z.2 - y.2) * (r.1 - y.1) ∧
        (z.2 - y.2) * (s.1 - y.1) ≤ (s.2 - y.2) * (z.1 - y.1) := by
  classical rw [curvedTriangle_def]; simp only [ha, ↓reduceIte]; rfl

theorem mem_curvedTriangle_iff_of_isBelow {G : Set (ℝ × ℝ)} {y r s z : ℝ × ℝ}
    (hb : IsBelow G y) :
    z ∈ curvedTriangle G y r s ↔
      (IsBelow G z ∨ z ∈ G) ∧ z.1 ≤ y.1 ∧ y.2 ≤ z.2 ∧
        (s.2 - y.2) * (z.1 - y.1) ≤ (z.2 - y.2) * (s.1 - y.1) ∧
        (z.2 - y.2) * (r.1 - y.1) ≤ (r.2 - y.2) * (z.1 - y.1) := by
  classical
  have hna : ¬ IsAbove G y := fun ha ↦ ha.not_isBelow hb
  rw [curvedTriangle_def]; simp only [hna, hb, ↓reduceIte]; rfl

theorem curvedTriangle_eq_empty_of_mem {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ G) (r s : ℝ × ℝ) : curvedTriangle G y r s = ∅ := by
  classical
  have hna : ¬ IsAbove G y := fun ha ↦ ha.not_mem hG hy
  have hnb : ¬ IsBelow G y := fun hb ↦ hb.not_mem hG hy
  rw [curvedTriangle_def]; simp only [hna, hnb, ↓reduceIte]

theorem mem_curvedTriangle_neg_preimage_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y r s z : ℝ × ℝ) :
    z ∈ curvedTriangle G y r s ↔
      -z ∈ curvedTriangle ((fun x ↦ -x) ⁻¹' G) (-y) (-s) (-r) := by
  let G' := (fun x : ℝ × ℝ ↦ -x) ⁻¹' G
  have hG' := isMaximalMonotoneSet_neg_preimage hG
  rcases isAbove_or_isBelow_or_mem hG y with ha | hb | hm
  · have hb' : IsBelow G' (-y) := (isBelow_neg_preimage_iff hG y).2 ha
    rw [mem_curvedTriangle_iff_of_isAbove ha, mem_curvedTriangle_iff_of_isBelow hb']
    refine and_congr ?_ ?_
    · rw [← isBelow_neg_preimage_iff hG z]; exact or_congr_right (by simp [G'])
    · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_neg, Prod.snd_neg] at * <;> linarith
  · have ha' : IsAbove G' (-y) := (isAbove_neg_preimage_iff hG y).2 hb
    rw [mem_curvedTriangle_iff_of_isBelow hb, mem_curvedTriangle_iff_of_isAbove ha']
    refine and_congr ?_ ?_
    · rw [← isAbove_neg_preimage_iff hG z]; exact or_congr_right (by simp [G'])
    · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_neg, Prod.snd_neg] at * <;> linarith
  · have hm' : -y ∈ G' := by simpa [G'] using hm
    rw [curvedTriangle_eq_empty_of_mem hG hm, curvedTriangle_eq_empty_of_mem hG' hm']; simp

private theorem mem_curvedTriangle_antiSwap_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y r s z : ℝ × ℝ) :
    z ∈ curvedTriangle G y r s ↔
      antiSwap z ∈ curvedTriangle (antiSwap ⁻¹' G) (antiSwap y) (antiSwap s) (antiSwap r) := by
  let G' := antiSwap ⁻¹' G
  have hG' := isMaximalMonotoneSet_antiSwap_preimage hG
  rcases isAbove_or_isBelow_or_mem hG y with ha | hb | hm
  · have ha' : IsAbove G' (antiSwap y) := (isAbove_antiSwap_iff hG y).2 ha
    rw [mem_curvedTriangle_iff_of_isAbove ha, mem_curvedTriangle_iff_of_isAbove ha']
    refine and_congr ?_ ?_
    · rw [← isAbove_antiSwap_iff hG z]; exact or_congr_right (by simp [G', antiSwap_antiSwap])
    · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [antiSwap] at * <;> linarith
  · have ha1 : IsAbove ((fun x ↦ -x) ⁻¹' G) (-y) := (isAbove_neg_preimage_iff hG y).2 hb
    have hb' : IsBelow G' (antiSwap y) := by
      rw [← isAbove_neg_preimage_iff hG' (antiSwap y)]
      have heq : (fun x : ℝ × ℝ ↦ -x) ⁻¹' G' = antiSwap ⁻¹' ((fun x ↦ -x) ⁻¹' G) := by
        ext x; simp [G', antiSwap]
      rw [heq, show -(antiSwap y) = antiSwap (-y) by simp [antiSwap]]
      exact (isAbove_antiSwap_iff (isMaximalMonotoneSet_neg_preimage hG) (-y)).2 ha1
    rw [mem_curvedTriangle_iff_of_isBelow hb, mem_curvedTriangle_iff_of_isBelow hb']
    refine and_congr ?_ ?_
    · have hinv : IsBelow G z ↔ IsBelow G' (antiSwap z) := by
        rw [← isAbove_neg_preimage_iff hG z,
          ← isAbove_antiSwap_iff (isMaximalMonotoneSet_neg_preimage hG) (-z),
          ← show -(antiSwap z) = antiSwap (-z) by simp [antiSwap],
          show antiSwap ⁻¹' ((fun x ↦ -x) ⁻¹' G) = (fun x : ℝ × ℝ ↦ -x) ⁻¹' G' from by
            ext x; simp [G', antiSwap],
          isAbove_neg_preimage_iff hG' (antiSwap z)]
      rw [hinv]; exact or_congr_right (by simp [G', antiSwap_antiSwap])
    · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [antiSwap] at * <;> linarith
  · have hm' : antiSwap y ∈ G' := by simpa [G', antiSwap_antiSwap] using hm
    rw [curvedTriangle_eq_empty_of_mem hG hm, curvedTriangle_eq_empty_of_mem hG' hm']; simp

private theorem isClosed_isAbove_or_mem {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    IsClosed {z : ℝ × ℝ | IsAbove G z ∨ z ∈ G} := by
  have heq : {z : ℝ × ℝ | IsAbove G z ∨ z ∈ G} =
      {z : ℝ × ℝ | mintyLeft G (z.1 + z.2) < z.1}ᶜ := by
    ext z; simp only [mem_compl_iff, mem_ofPred_eq, ← isBelow_def]
    exact ⟨fun h hb ↦ h.elim (fun ha ↦ ha.not_isBelow hb) (fun hm ↦ hb.not_mem hG hm),
      fun hnb ↦ (isAbove_or_isBelow_or_mem hG z).elim Or.inl fun h ↦ Or.inr (h.resolve_left hnb)⟩
  rw [heq, isClosed_compl_iff]
  exact isOpen_lt
    (hG.continuous_mintyLeft.comp (continuous_fst.add continuous_snd)) continuous_fst

private theorem isClosed_curvedTriangle_of_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ} (ha : IsAbove G y) (r s : ℝ × ℝ) :
    IsClosed (curvedTriangle G y r s) := by
  rw [show curvedTriangle G y r s =
      {z | IsAbove G z ∨ z ∈ G} ∩ {z | y.1 ≤ z.1} ∩ {z | z.2 ≤ y.2} ∩
        {z | (r.2 - y.2) * (z.1 - y.1) ≤ (z.2 - y.2) * (r.1 - y.1)} ∩
        {z | (z.2 - y.2) * (s.1 - y.1) ≤ (s.2 - y.2) * (z.1 - y.1)} from by
      ext z; rw [mem_curvedTriangle_iff_of_isAbove ha]
      simp only [mem_inter_iff, mem_ofPred_eq]; tauto]
  exact ((((isClosed_isAbove_or_mem hG).inter (isClosed_le continuous_const continuous_fst)).inter
    (isClosed_le continuous_snd continuous_const)).inter
    (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le (by fun_prop) (by fun_prop))

/-- The curved triangle `curvedTriangle G y r s` is closed whenever `G` is maximal monotone. -/
theorem isClosed_curvedTriangle {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y r s : ℝ × ℝ) : IsClosed (curvedTriangle G y r s) := by
  rcases isAbove_or_isBelow_or_mem hG y with ha | hb | hm
  · exact isClosed_curvedTriangle_of_isAbove hG ha r s
  · have heq : curvedTriangle G y r s =
        (fun z : ℝ × ℝ ↦ -z) ⁻¹' curvedTriangle ((fun x ↦ -x) ⁻¹' G) (-y) (-s) (-r) := by
      ext z; exact mem_curvedTriangle_neg_preimage_iff hG y r s z
    exact heq ▸ (isClosed_curvedTriangle_of_isAbove (isMaximalMonotoneSet_neg_preimage hG)
      ((isAbove_neg_preimage_iff hG y).2 hb) (-s) (-r)).preimage continuous_neg
  · rw [curvedTriangle_eq_empty_of_mem hG hm]; exact isClosed_empty

/-- For `y ∉ G`, the vertex `y` belongs to `curvedTriangle G y r s`. -/
theorem mem_curvedTriangle_self {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∉ G) (r s : ℝ × ℝ) : y ∈ curvedTriangle G y r s := by
  rcases isAbove_or_isBelow_of_not_mem hG hy with ha | hb
  · rw [mem_curvedTriangle_iff_of_isAbove ha]; exact ⟨Or.inl ha, le_rfl, le_rfl, by simp, by simp⟩
  · rw [mem_curvedTriangle_iff_of_isBelow hb]; exact ⟨Or.inl hb, le_rfl, le_rfl, by simp, by simp⟩

private theorem isAbove_of_mem_curvedTriangle_ne {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s z : ℝ × ℝ} (hy : y ∈ domArg G \ G) (ha : IsAbove G y)
    (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y) (hz : z ∈ curvedTriangle G y r s) (hne : z ≠ y) :
    y.1 < z.1 ∧ z.2 < y.2 := by
  rw [mem_curvedTriangle_iff_of_isAbove ha] at hz
  obtain ⟨hr1, _⟩ := isAbove_coord_lt hG hy.2 ha hr
  obtain ⟨_, hs2⟩ := isAbove_coord_lt hG hy.2 ha hs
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

theorem left_mem_curvedTriangle {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (_hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) : r ∈ curvedTriangle G y r s := by
  rcases isAbove_or_isBelow_of_not_mem hG hy.2 with ha | hb
  · obtain ⟨hr1, hr2⟩ := isAbove_coord_lt hG hy.2 ha hr
    rw [mem_curvedTriangle_iff_of_isAbove ha]
    refine ⟨Or.inr (mem_ArgG_iff.1 hr).1, hr1.le, hr2.le, le_rfl, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hrs.1) (sub_pos.2 hr2).le,
      mul_nonneg (sub_nonneg.2 hrs.2) (sub_pos.2 hr1).le]
  · obtain ⟨hr1, hr2⟩ := isBelow_coord_lt hG hy.2 hb hr
    rw [mem_curvedTriangle_iff_of_isBelow hb]
    refine ⟨Or.inr (mem_ArgG_iff.1 hr).1, hr1.le, hr2.le, ?_, le_rfl⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hrs.1) (sub_pos.2 hr2).le,
      mul_nonneg (sub_nonneg.2 hrs.2) (sub_pos.2 hr1).le]

theorem right_mem_curvedTriangle {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) : s ∈ curvedTriangle G y r s := by
  rw [mem_curvedTriangle_antiSwap_iff hG]
  exact left_mem_curvedTriangle (isMaximalMonotoneSet_antiSwap_preimage hG)
    (antiSwap_domArg_sdiff hy) (antiSwap_ArgG hs) (antiSwap_ArgG hr)
    ⟨by simp [antiSwap, hrs.2], by simp [antiSwap, hrs.1]⟩

/-- Every segment from the vertex `y` to a point `z ∈ curvedTriangle G y r s` stays inside
`curvedTriangle G y r s`. -/
theorem segment_subset_curvedTriangle {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s z : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hz : z ∈ curvedTriangle G y r s) :
    segment ℝ y z ⊆ curvedTriangle G y r s := by
  wlog ha : IsAbove G y generalizing G y r s z
  · have hb : IsBelow G y := (isAbove_or_isBelow_of_not_mem hG hy.2).resolve_left ha
    intro w hw; rw [mem_curvedTriangle_neg_preimage_iff hG]
    obtain ⟨a, b, ha0, hb0, hab, hwe⟩ := hw
    exact this (isMaximalMonotoneSet_neg_preimage hG) (mem_domArg_sdiff_neg_preimage hy)
      (neg_ArgG hs) (neg_ArgG hr) ((mem_curvedTriangle_neg_preimage_iff hG y r s z).1 hz)
      ((isAbove_neg_preimage_iff hG y).2 hb)
      ⟨a, b, ha0, hb0, hab, by simp only [smul_neg, ← neg_add, hwe]⟩
  intro w hw
  rcases eq_or_ne z y with rfl | hne
  · rw [segment_same] at hw; rw [mem_singleton_iff.1 hw]; exact hz
  obtain ⟨hz1, hz2⟩ := isAbove_of_mem_curvedTriangle_ne hG hy ha hr hs hz hne
  rw [mem_curvedTriangle_iff_of_isAbove ha] at hz ⊢
  obtain ⟨a, b, ha0, hb0, hab, hwe⟩ := hw
  rcases eq_or_lt_of_le ha0 with rfl | hap
  · rw [show b = 1 by linarith, one_smul, zero_smul, zero_add] at hwe; subst hwe; exact hz
  · have hw1 : w.1 - y.1 = b * (z.1 - y.1) := by
      rw [← hwe, show a = 1 - b by linarith]; simp; ring
    have hw2 : w.2 - y.2 = b * (z.2 - y.2) := by
      rw [← hwe, show a = 1 - b by linarith]; simp; ring
    have hside : IsAbove G w ∨ w ∈ G := by
      rcases eq_or_lt_of_le hb0 with rfl | hbp
      · rw [show a = 1 by linarith, one_smul, zero_smul, add_zero] at hwe
        subst hwe; exact Or.inl ha
      · obtain ⟨g, hgG, hzg1, hzg2⟩ : ∃ g ∈ G, z.1 ≤ g.1 ∧ g.2 ≤ z.2 := hz.1.elim
          (fun hza ↦ let ⟨g, hg, h1, h2⟩ := (isAbove_iff_exists hG).1 hza; ⟨g, hg, h1.le, h2.le⟩)
          fun hzm ↦ ⟨z, hzm, le_rfl, le_rfl⟩
        exact Or.inl ((isAbove_iff_exists hG).2 ⟨g, hgG,
          (show w.1 < z.1 by nlinarith).trans_le hzg1, hzg2.trans_lt (by nlinarith)⟩)
    refine ⟨hside, by nlinarith, by nlinarith, ?_, ?_⟩ <;> rw [hw1, hw2]
    · nlinarith [mul_le_mul_of_nonneg_left hz.2.2.2.1 hb0]
    · nlinarith [mul_le_mul_of_nonneg_left hz.2.2.2.2 hb0]

theorem segment_left_subset_curvedTriangle {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) : segment ℝ r y ⊆ curvedTriangle G y r s :=
  (segment_symm ℝ r y) ▸
    segment_subset_curvedTriangle hG hy hr hs (left_mem_curvedTriangle hG hy hr hs hrs)

theorem segment_right_subset_curvedTriangle {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) : segment ℝ s y ⊆ curvedTriangle G y r s :=
  (segment_symm ℝ s y) ▸
    segment_subset_curvedTriangle hG hy hr hs (right_mem_curvedTriangle hG hy hr hs hrs)

/-- When $r = s$, the curved triangle $\Delta(y, r, r)$ collapses to the segment $L(r, y)$. -/
theorem curvedTriangle_eq_segment {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) :
    curvedTriangle G y r r = segment ℝ r y := by
  refine Subset.antisymm ?_ (segment_left_subset_curvedTriangle hG hy hr hr ⟨le_rfl, le_rfl⟩)
  wlog ha : IsAbove G y generalizing G y r
  · have hb : IsBelow G y := (isAbove_or_isBelow_of_not_mem hG hy.2).resolve_left ha
    intro z hz
    obtain ⟨a, b, ha0, hb0, hab, hze⟩ := this (isMaximalMonotoneSet_neg_preimage hG)
      (mem_domArg_sdiff_neg_preimage hy) (neg_ArgG hr) ((isAbove_neg_preimage_iff hG y).2 hb)
      ((mem_curvedTriangle_neg_preimage_iff hG y r r z).1 hz)
    exact ⟨a, b, ha0, hb0, hab, by simpa [smul_neg, neg_add, add_comm] using congrArg Neg.neg hze⟩
  intro z hz
  have hz' := (mem_curvedTriangle_iff_of_isAbove ha).1 hz
  obtain ⟨hr1, hr2⟩ := isAbove_coord_lt hG hy.2 ha hr
  have hcross : (r.2 - y.2) * (z.1 - y.1) = (z.2 - y.2) * (r.1 - y.1) :=
    le_antisymm hz'.2.2.2.1 hz'.2.2.2.2
  let t : ℝ := (z.1 - y.1) / (r.1 - y.1)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hz'.2.1) (sub_pos.2 hr1).le
  have hmul1 : t * (r.1 - y.1) = z.1 - y.1 := div_mul_cancel₀ _ (sub_pos.2 hr1).ne'
  have hmul2 : t * (r.2 - y.2) = z.2 - y.2 := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, mul_comm, hcross, mul_div_cancel_right₀ _ (sub_pos.2 hr1).ne']
  have ht1 : t ≤ 1 := by
    by_contra hgt; rw [not_le] at hgt
    have hz1 : r.1 < z.1 := by linarith [lt_mul_of_one_lt_left (sub_pos.2 hr1) hgt]
    exact not_isAbove_or_mem_of_strict_lower_right hG (mem_ArgG_iff.1 hr).1 hz1
      (by nlinarith [sub_neg.2 hr2]) hz'.1
  rw [segment_symm]
  exact ⟨1 - t, t, sub_nonneg.2 ht1, ht0, by ring, Prod.ext
    (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith)
    (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith)⟩

/-- The intersection of `curvedTriangle G y r s` with `G` is the monotone segment $G(r, s)$. -/
theorem curvedTriangle_inter_G {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) :
    curvedTriangle G y r s ∩ G = {z ∈ G | r.1 ≤ z.1 ∧ z.1 ≤ s.1 ∧ r.2 ≤ z.2 ∧ z.2 ≤ s.2} := by
  wlog ha : IsAbove G y generalizing G y r s
  · have hb : IsBelow G y := (isAbove_or_isBelow_of_not_mem hG hy.2).resolve_left ha
    have hsub := this (isMaximalMonotoneSet_neg_preimage hG) (mem_domArg_sdiff_neg_preimage hy)
      (neg_ArgG hs) (neg_ArgG hr) ⟨by simp [hrs.1], by simp [hrs.2]⟩
      ((isAbove_neg_preimage_iff hG y).2 hb)
    ext z; have hmem := Set.ext_iff.1 hsub (-z)
    rw [mem_inter_iff, ← mem_curvedTriangle_neg_preimage_iff hG] at hmem
    simp only [mem_inter_iff, mem_preimage, neg_neg, mem_ofPred_eq, Prod.fst_neg,
      Prod.snd_neg] at hmem ⊢
    rw [hmem]; constructor <;> rintro ⟨hg, h1, h2, h3, h4⟩ <;>
      exact ⟨hg, by linarith, by linarith, by linarith, by linarith⟩
  ext z; obtain ⟨hr1, hr2⟩ := isAbove_coord_lt hG hy.2 ha hr
  obtain ⟨hs1, hs2⟩ := isAbove_coord_lt hG hy.2 ha hs
  simp only [mem_inter_iff, mem_curvedTriangle_iff_of_isAbove ha, mem_ofPred_eq]; constructor
  · rintro ⟨hz, hzG⟩
    obtain ⟨hz1, hz2⟩ := isAbove_of_mem_curvedTriangle_ne hG hy ha hr hs
      ((mem_curvedTriangle_iff_of_isAbove ha).2 hz) (fun h ↦ hy.2 (h ▸ hzG))
    have hrz : r.1 ≤ z.1 ∧ r.2 ≤ z.2 :=
      (monotone_pair_order' hG (mem_ArgG_iff.1 hr).1 hzG).elim id fun ⟨h1, h2⟩ ↦ by
        rcases eq_or_lt_of_le h1 with heq | _
        · rcases eq_or_lt_of_le h2 with heq2 | _; · exact ⟨heq.symm.le, heq2.symm.le⟩
          rw [heq] at hz; exfalso; nlinarith [hz.2.2.2.1, sub_pos.2 hr1]
        · exfalso; nlinarith [hz.2.2.2.1, sub_pos.2 hz1, sub_pos.2 hr2]
    have hzs : z.1 ≤ s.1 ∧ z.2 ≤ s.2 :=
      (monotone_pair_order' hG hzG (mem_ArgG_iff.1 hs).1).elim id fun ⟨h1, h2⟩ ↦ by
        rcases eq_or_lt_of_le h1 with heq | _
        · rcases eq_or_lt_of_le h2 with heq2 | _; · exact ⟨heq.symm.le, heq2.symm.le⟩
          rw [heq] at hz; exfalso; nlinarith [hz.2.2.2.2, sub_pos.2 hs1]
        · exfalso; nlinarith [hz.2.2.2.2, sub_pos.2 hs1, sub_pos.2 hz2]
    exact ⟨hzG, hrz.1, hzs.1, hrz.2, hzs.2⟩
  · rintro ⟨hzG, hrz1, hzs1, hrz2, hzs2⟩
    refine ⟨⟨Or.inr hzG, by linarith, by linarith, ?_, ?_⟩, hzG⟩
    · linarith [mul_le_mul (by linarith : y.2 - z.2 ≤ y.2 - r.2)
        (by linarith : r.1 - y.1 ≤ z.1 - y.1) (sub_pos.2 hr1).le (by linarith)]
    · linarith [mul_le_mul (by linarith : y.2 - s.2 ≤ y.2 - z.2)
        (by linarith : z.1 - y.1 ≤ s.1 - y.1) (by linarith) (by linarith)]

/-- The curved triangle $\Delta(y, r, s)$ is contained in the convex hull of its three vertices
`{y, r, s}`. -/
theorem curvedTriangle_subset_convexHull {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) :
    curvedTriangle G y r s ⊆ convexHull ℝ ({y, r, s} : Set (ℝ × ℝ)) := by
  rcases eq_or_ne r s with rfl | hrs_ne
  · rw [curvedTriangle_eq_segment hG hy hr]
    exact segment_subset_convexHull (by simp) (by simp)
  wlog ha : IsAbove G y generalizing G y r s
  · have hb : IsBelow G y := (isAbove_or_isBelow_of_not_mem hG hy.2).resolve_left ha
    intro z hz
    have hsub := this (isMaximalMonotoneSet_neg_preimage hG) (mem_domArg_sdiff_neg_preimage hy)
      (neg_ArgG hs) (neg_ArgG hr) ⟨by simp [hrs.1], by simp [hrs.2]⟩
      (by simpa [neg_inj] using hrs_ne.symm) ((isAbove_neg_preimage_iff hG y).2 hb)
      ((mem_curvedTriangle_neg_preimage_iff hG y r s z).1 hz)
    have hmin : convexHull ℝ ({-y, -s, -r} : Set (ℝ × ℝ)) ⊆
        Neg.neg ⁻¹' convexHull ℝ ({y, r, s} : Set (ℝ × ℝ)) := by
      refine convexHull_min (fun w hw ↦ ?_)
        ((convex_convexHull ℝ _).linear_preimage (-LinearMap.id))
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ (by simp)
    simpa using hmin hsub
  obtain ⟨hr1, hr2⟩ := isAbove_coord_lt hG hy.2 ha hr
  obtain ⟨hs1, hs2⟩ := isAbove_coord_lt hG hy.2 ha hs
  have hD_pos : 0 < det2 (r - y) (s - y) := by
    rw [show det2 (r - y) (s - y) = (r.1 - y.1) * (s.2 - r.2) + (y.2 - r.2) * (s.1 - r.1) from by
      simp only [det2_apply, Prod.fst_sub, Prod.snd_sub]; ring]
    rcases lt_or_eq_of_le hrs.1 with hlt1 | heq1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 hr1).le (sub_nonneg.2 hrs.2))
        (mul_pos (sub_pos.2 hr2) (sub_pos.2 hlt1))
    · have hlt2 : r.2 < s.2 := lt_of_le_of_ne hrs.2 fun h ↦ hrs_ne (Prod.ext heq1 h)
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hr1) (sub_pos.2 hlt2))
        (mul_nonneg (sub_pos.2 hr2).le (sub_nonneg.2 hrs.1))
  intro z hz
  have hz' := (mem_curvedTriangle_iff_of_isAbove ha).1 hz
  let D : ℝ := det2 (r - y) (s - y)
  let α : ℝ := det2 (z - y) (s - y) / D
  let β : ℝ := det2 (r - y) (z - y) / D
  have hα : 0 ≤ α := div_nonneg
    (by simp only [det2_apply, Prod.fst_sub, Prod.snd_sub]; linarith [hz'.2.2.2.2]) hD_pos.le
  have hβ : 0 ≤ β := div_nonneg
    (by simp only [det2_apply, Prod.fst_sub, Prod.snd_sub]; linarith [hz'.2.2.2.1]) hD_pos.le
  have hlin : z - y = α • (r - y) + β • (s - y) := by
    have hD0 : D ≠ 0 := hD_pos.ne'
    have hx : det2 (z - y) (s - y) * (r.1 - y.1) + det2 (r - y) (z - y) * (s.1 - y.1) =
        (z.1 - y.1) * D := by simp only [D, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring
    have hy' : det2 (z - y) (s - y) * (r.2 - y.2) + det2 (r - y) (z - y) * (s.2 - y.2) =
        (z.2 - y.2) * D := by simp only [D, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, α, β]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hx, mul_div_cancel_right₀ _ hD0]
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, α, β]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hy', mul_div_cancel_right₀ _ hD0]
  have hsum : α + β ≤ 1 := by
    by_contra hgt; rw [not_le] at hgt
    have hab_pos : 0 < α + β := by linarith
    let t : ℝ := β / (α + β)
    have ht0 : 0 ≤ t := div_nonneg hβ hab_pos.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hab_pos.le
    let w : ℝ × ℝ := (1 - t) • r + t • s
    have hw_cost : cost w y ≤ cost r y := by
      have hid : cost w y = (1 - t) * cost r y + t * cost s y -
          t * (1 - t) * ((s.1 - r.1) * (s.2 - r.2)) := by
        simp only [w, cost_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring
      have hcr_cs : cost r y = cost s y := by
        rw [← EReal.coe_eq_coe_iff, ← (mem_ArgG_iff.1 hr).2, (mem_ArgG_iff.1 hs).2]
      have hprod : 0 ≤ t * (1 - t) * ((s.1 - r.1) * (s.2 - r.2)) :=
        mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1))
          (mul_nonneg (sub_nonneg.2 hrs.1) (sub_nonneg.2 hrs.2))
      nlinarith
    have hzw1 : z.1 - y.1 = (α + β) * (w.1 - y.1) := by
      have h := congrArg Prod.fst hlin
      simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, w, t] at h ⊢
      field_simp [hab_pos.ne'] at h ⊢; linarith
    have hzw2 : z.2 - y.2 = (α + β) * (w.2 - y.2) := by
      have h := congrArg Prod.snd hlin
      simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, w, t] at h ⊢
      field_simp [hab_pos.ne'] at h ⊢; linarith
    have hw1 : y.1 < w.1 := by simp only [w, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
    have hw2 : w.2 < y.2 := by simp only [w, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
    obtain ⟨g, hgG, hzg1, hzg2⟩ : ∃ g ∈ G, z.1 ≤ g.1 ∧ g.2 ≤ z.2 := by
      rcases hz'.1 with hza | hzm
      · obtain ⟨g, hgG, h1, h2⟩ := (isAbove_iff_exists hG).1 hza; exact ⟨g, hgG, h1.le, h2.le⟩
      · exact ⟨z, hzm, le_rfl, le_rfl⟩
    have hg_cost : cost g y < cost w y := by
      have : (w.1 - y.1) * (y.2 - w.2) < (g.1 - y.1) * (y.2 - g.2) :=
        mul_lt_mul'' (by nlinarith) (by nlinarith) (sub_pos.2 hw1).le (sub_pos.2 hw2).le
      simp only [cost_apply]; linarith
    have hphi_le := phiG_le_cost (y := y) hgG
    rw [(mem_ArgG_iff.1 hr).2, EReal.coe_le_coe_iff] at hphi_le; linarith
  rcases eq_or_lt_of_le (add_nonneg hα hβ) with h0 | hpos
  · rw [show α = 0 by linarith, show β = 0 by linarith, zero_smul, zero_smul, add_zero,
      sub_eq_zero] at hlin
    rw [hlin]; exact subset_convexHull ℝ _ (by simp)
  · let w : ℝ × ℝ := (α / (α + β)) • r + (β / (α + β)) • s
    have hw_mem : w ∈ convexHull ℝ ({y, r, s} : Set (ℝ × ℝ)) :=
      segment_subset_convexHull (by simp) (by simp)
        ⟨α / (α + β), β / (α + β), div_nonneg hα hpos.le, div_nonneg hβ hpos.le,
          by rw [← add_div, div_self hpos.ne'], rfl⟩
    have hz_eq : z = (1 - (α + β)) • y + (α + β) • w := by
      ext <;> [have h := congrArg Prod.fst hlin; have h := congrArg Prod.snd hlin] <;>
        (simp only [w, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub, Prod.snd_add,
          Prod.smul_snd, smul_eq_mul] at h ⊢; field_simp [hpos.ne'] at h ⊢; linarith)
    rw [hz_eq]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hw_mem
      ⟨1 - (α + β), α + β, sub_nonneg.2 hsum, hpos.le, by ring, rfl⟩

/-- Every curved triangle $\Delta(y, r, s)$ with $r \le s$ in $\mathrm{Arg}_G(y)$ is compact. -/
theorem isCompact_curvedTriangle {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) : IsCompact (curvedTriangle G y r s) :=
  ((Set.Finite.isCompact_convexHull ℝ
      (by simp : ({y, r, s} : Set (ℝ × ℝ)).Finite)).of_isClosed_subset
    (isClosed_curvedTriangle hG y r s) (curvedTriangle_subset_convexHull hG hy hr hs hrs))

private theorem mem_interior_ordConnected_of_mem_closure' {P : Set ℝ} (hP : P.OrdConnected)
    {p q t : ℝ} (hp : p ∈ P) (hq : q ∈ closure P) (ht : (p < t ∧ t < q) ∨ (q < t ∧ t < p)) :
    t ∈ interior P := by
  have mem_int : ∀ x : ℝ, x ∈ interior P ↔ (∃ u ∈ P, u < x) ∧ (∃ v ∈ P, x < v) := fun x ↦ by
    constructor
    · intro hx; obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
      exact ⟨⟨x - ε / 2, hb (by simp [abs_of_pos hε]; linarith), by linarith⟩,
        ⟨x + ε / 2, hb (by simp [abs_of_pos hε]; linarith), by linarith⟩⟩
    · rintro ⟨⟨u, hu, hux⟩, ⟨v, hv, hxv⟩⟩
      exact mem_interior.2
        ⟨Ioo u v, Ioo_subset_Icc_self.trans (hP.out hu hv), isOpen_Ioo, hux, hxv⟩
  rw [mem_int]; rcases ht with ⟨hpt, htq⟩ | ⟨hqt, htp⟩
  · obtain ⟨u, huP, hdu⟩ := Metric.mem_closure_iff.1 hq (q - t) (sub_pos.2 htq)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdu; exact ⟨⟨p, hp, hpt⟩, ⟨u, huP, by linarith⟩⟩
  · obtain ⟨u, huP, hdu⟩ := Metric.mem_closure_iff.1 hq (t - q) (sub_pos.2 hqt)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdu; exact ⟨⟨u, huP, by linarith⟩, ⟨p, hp, htp⟩⟩

private theorem curvedTriangle_bounds_of_isAbove {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s z : ℝ × ℝ} (hy : y ∈ domArg G \ G) (ha : IsAbove G y)
    (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y) (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2)
    (hz : z ∈ curvedTriangle G y r s) : z.1 ≤ s.1 ∧ r.2 ≤ z.2 := by
  obtain ⟨hr1, hr2⟩ := isAbove_coord_lt hG hy.2 ha hr
  obtain ⟨hs1, hs2⟩ := isAbove_coord_lt hG hy.2 ha hs
  have hbox : z ∈ Icc y.1 s.1 ×ˢ Icc r.2 y.2 := by
    refine convexHull_min ?_ (convex_Icc y.1 s.1 |>.prod (convex_Icc r.2 y.2))
      (curvedTriangle_subset_convexHull hG hy hr hs hrs hz)
    intro w hw; simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨hbox.1.2, hbox.2.1⟩

private theorem curvedTriangle_lt_right_fst_of_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y r s z : ℝ × ℝ} (hy : y ∈ domArg G \ G)
    (ha : IsAbove G y) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y) (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2)
    (hz : z ∈ curvedTriangle G y r s) (hzG : z ∉ G) : z.1 < s.1 := by
  obtain ⟨hs1, hs2⟩ := isAbove_coord_lt hG hy.2 ha hs
  refine lt_of_le_of_ne (curvedTriangle_bounds_of_isAbove hG hy ha hr hs hrs hz).1
    fun hzs1 ↦ hzG ?_
  have hz' := (mem_curvedTriangle_iff_of_isAbove ha).1 hz
  have hs_le : (z.2 - y.2) * (s.1 - y.1) ≤ (s.2 - y.2) * (s.1 - y.1) := by
    simpa [hzs1] using hz'.2.2.2.2
  rcases eq_or_lt_of_le (by linarith [le_of_mul_le_mul_right hs_le (sub_pos.2 hs1)] : z.2 ≤ s.2)
    with hze | hzlt
  · exact (Prod.ext hzs1 hze) ▸ (mem_ArgG_iff.1 hs).1
  · exfalso
    obtain ⟨g, hgG, hzg1, hzg2⟩ := (isAbove_iff_exists hG).1 (hz'.1.resolve_right hzG)
    have : (s.1 - y.1) * (y.2 - s.2) < (g.1 - y.1) * (y.2 - g.2) :=
      mul_lt_mul'' (by linarith) (by linarith) (sub_pos.2 hs1).le (sub_pos.2 hs2).le
    have hpg := phiG_le_cost (y := y) hgG
    rw [(mem_ArgG_iff.1 hs).2, EReal.coe_le_coe_iff] at hpg; simp only [cost_apply] at hpg
    linarith

/-- Any point of $\Delta(y, r, s)$ distinct from $y$ and not in $G$ lies in
$\mathrm{int}(\mathrm{dom}\,\phi_G)$. -/
theorem mem_interior_domPhi_of_mem_curvedTriangle {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y r s z : ℝ × ℝ} (hy : y ∈ domArg G \ G)
    (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y) (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2)
    (hz : z ∈ curvedTriangle G y r s) (hz_ne : z ≠ y) (hzG : z ∉ G) :
    z ∈ interior (domPhi G) := by
  wlog ha : IsAbove G y generalizing G y r s z
  · have hb : IsBelow G y := (isAbove_or_isBelow_of_not_mem hG hy.2).resolve_left ha
    have hz_int := this (isMaximalMonotoneSet_neg_preimage hG) (mem_domArg_sdiff_neg_preimage hy)
      (neg_ArgG hs) (neg_ArgG hr) ⟨by simp [hrs.1], by simp [hrs.2]⟩
      ((mem_curvedTriangle_neg_preimage_iff hG y r s z).1 hz)
      (by simpa [neg_inj] using hz_ne) (by simpa using hzG)
      ((isAbove_neg_preimage_iff hG y).2 hb)
    have hdom_neg : domPhi ((fun x ↦ -x) ⁻¹' G) = (Homeomorph.neg (ℝ × ℝ)) ⁻¹' domPhi G := by
      ext w; simp only [mem_domPhi_iff, mem_preimage, Homeomorph.coe_neg, phiG_neg_preimage]
    rw [hdom_neg, ← (Homeomorph.neg (ℝ × ℝ)).preimage_interior] at hz_int
    simpa [Homeomorph.coe_neg] using hz_int
  obtain ⟨hz1_gt, hz2_lt⟩ := isAbove_of_mem_curvedTriangle_ne hG hy ha hr hs hz hz_ne
  have hstrict1 : z.1 < s.1 :=
    curvedTriangle_lt_right_fst_of_isAbove hG hy ha hr hs hrs hz hzG
  have hstrict2 : r.2 < z.2 := by
    have hlt := curvedTriangle_lt_right_fst_of_isAbove (isMaximalMonotoneSet_antiSwap_preimage hG)
      (antiSwap_domArg_sdiff hy) ((isAbove_antiSwap_iff hG y).2 ha) (antiSwap_ArgG hs)
      (antiSwap_ArgG hr) ⟨by simp [antiSwap, hrs.2], by simp [antiSwap, hrs.1]⟩
      ((mem_curvedTriangle_antiSwap_iff hG y r s z).1 hz)
      (fun hm ↦ hzG (by simpa [mem_preimage, antiSwap_antiSwap] using hm))
    simpa [antiSwap] using hlt
  have hy_cl := domPhi_subset_closure_proj_prod hG (mem_domPhi_of_mem_domArg hy.1)
  rw [interior_domPhi_eq_prod hG]
  exact ⟨mem_interior_ordConnected_of_mem_closure' (ordConnected_proj1 hG)
      (fst_mem_proj1 (mem_ArgG_iff.1 hs).1) hy_cl.1 (Or.inr ⟨hz1_gt, hstrict1⟩),
    mem_interior_ordConnected_of_mem_closure' (ordConnected_proj2 hG)
      (snd_mem_proj2 (mem_ArgG_iff.1 hr).1) hy_cl.2 (Or.inl ⟨hstrict2, hz2_lt⟩)⟩

theorem curvedTriangle_sdiff_self_sdiff_G_subset_interior_domPhi {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G)
    (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y) (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) :
    (curvedTriangle G y r s \ {y}) \ G ⊆ interior (domPhi G) := fun _ ⟨⟨hz, hne⟩, hzG⟩ ↦
  mem_interior_domPhi_of_mem_curvedTriangle hG hy hr hs hrs hz hne hzG

/-- Every curved triangle $\Delta(y, r, s)$ with $r \le s$ in $\mathrm{Arg}_G(y)$ is contained in
$\mathrm{dom}\,\mathrm{Arg}_G$. -/
theorem curvedTriangle_subset_domArg {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) : curvedTriangle G y r s ⊆ domArg G := by
  intro z hz
  by_cases hzy : z = y
  · exact hzy ▸ hy.1
  · by_cases hzG : z ∈ G
    · exact mem_domArg_iff.2 ⟨z, mem_ArgG_iff.2 ⟨hzG, by simp [(phiG_eq_zero_iff hG).2 hzG]⟩⟩
    · exact mem_domArg_of_mem_interior hG
        (mem_interior_domPhi_of_mem_curvedTriangle hG hy hr hs hrs hz hzy hzG)

/-- Every curved triangle $\Delta(y, r, s)$ with $r \le s$ in $\mathrm{Arg}_G(y)$ is contained in
$\mathrm{dom}\,\phi_G$. -/
theorem curvedTriangle_subset_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y r s : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hr : r ∈ ArgG G y) (hs : s ∈ ArgG G y)
    (hrs : r.1 ≤ s.1 ∧ r.2 ≤ s.2) : curvedTriangle G y r s ⊆ domPhi G :=
  (curvedTriangle_subset_domArg hG hy hr hs hrs).trans fun _ hz ↦ mem_domPhi_of_mem_domArg hz

/-! ### 2. Nesting and Disjointness of Curved Triangles (`\label{lem:26}`) -/

private theorem affine_point_eq_of_det_zero {y p z : ℝ × ℝ} (hd : p.1 - y.1 ≠ 0)
    (hdet : (z.1 - y.1) * (p.2 - y.2) = (z.2 - y.2) * (p.1 - y.1)) :
    (1 - (z.1 - y.1) / (p.1 - y.1)) • y + ((z.1 - y.1) / (p.1 - y.1)) • p = z := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hd] <;> linarith

private theorem mem_segment_of_det_zero {y p z : ℝ × ℝ} (hyp : y.1 < p.1) (hyz : y.1 ≤ z.1)
    (hzp : z.1 ≤ p.1) (hdet : (z.1 - y.1) * (p.2 - y.2) = (z.2 - y.2) * (p.1 - y.1)) :
    z ∈ segment ℝ p y :=
  (segment_symm ℝ p y).symm ▸ ⟨_, _,
    sub_nonneg.2 ((div_le_one (sub_pos.2 hyp)).2 (sub_le_sub_right hzp _)),
    div_nonneg (sub_nonneg.2 hyz) (sub_pos.2 hyp).le, by ring,
    affine_point_eq_of_det_zero (sub_pos.2 hyp).ne' hdet⟩

private theorem mem_openSegment_of_det_zero {y p z : ℝ × ℝ} (hyp : y.1 < p.1) (hyz : y.1 < z.1)
    (hzp : z.1 < p.1) (hdet : (z.1 - y.1) * (p.2 - y.2) = (z.2 - y.2) * (p.1 - y.1)) :
    z ∈ openSegment ℝ p y :=
  (openSegment_symm ℝ p y).symm ▸ ⟨_, _,
    sub_pos.2 ((div_lt_one (sub_pos.2 hyp)).2 (sub_lt_sub_right hzp _)),
    div_pos (sub_pos.2 hyz) (sub_pos.2 hyp), by ring,
    affine_point_eq_of_det_zero (sub_pos.2 hyp).ne' hdet⟩

private theorem convex_aff_pos_or_eq {L : ℝ × ℝ → ℝ}
    (hL : ∀ a b : ℝ, ∀ p q : ℝ × ℝ, a + b = 1 → L (a • p + b • q) = a * L p + b * L q)
    {x : ℝ × ℝ} (hLx : L x = 0) : Convex ℝ {p : ℝ × ℝ | 0 < L p ∨ p = x} := by
  intro p hp q hq a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | hap
  · rw [show b = 1 by linarith, zero_smul, one_smul, zero_add]; exact hq
  · rcases eq_or_lt_of_le hb with rfl | hbp
    · rw [show a = 1 by linarith, one_smul, zero_smul, add_zero]; exact hp
    · rw [mem_ofPred_eq, hL a b p q hab]
      rcases hp with hlp | rfl <;> rcases hq with hlq | rfl <;> first
        | exact Or.inl (by nlinarith [hLx])
        | exact Or.inr (by rw [← add_smul, hab, one_smul])

private theorem convex_aff_pos {L : ℝ × ℝ → ℝ}
    (hL : ∀ a b : ℝ, ∀ p q : ℝ × ℝ, a + b = 1 → L (a • p + b • q) = a * L p + b * L q) :
    Convex ℝ {p : ℝ × ℝ | 0 < L p} := by
  intro p hp q hq a b ha hb hab
  rw [mem_ofPred_eq] at hp hq ⊢; rw [hL a b p q hab]
  rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith

private theorem left_le_of_mem_curvedTriangle_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y0 y1 r0 r1 s1 : ℝ × ℝ}
    (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G) (hne : y0 ≠ y1)
    (ha1 : IsAbove G y1) (hr0 : r0 ∈ ArgG G y0) (hr1 : r1 ∈ ArgG G y1) (hs1 : s1 ∈ ArgG G y1)
    (hmem : y0 ∈ curvedTriangle G y1 r1 s1) : r1.1 ≤ r0.1 ∧ r1.2 ≤ r0.2 := by
  rcases monotone_pair_order' hG (mem_ArgG_iff.1 hr1).1 (mem_ArgG_iff.1 hr0).1 with
    hle | ⟨hr01, hr02⟩
  · exact hle
  have hm := (mem_curvedTriangle_iff_of_isAbove ha1).1 hmem
  have ha0 : IsAbove G y0 := hm.1.resolve_right hy0.2
  obtain ⟨hy10_1, _⟩ := isAbove_of_mem_curvedTriangle_ne hG hy1 ha1 hr1 hs1 hmem hne
  obtain ⟨hy0r0_1, _⟩ := isAbove_coord_lt hG hy0.2 ha0 hr0
  obtain ⟨hy1r1_1, hr1y1_2⟩ := isAbove_coord_lt hG hy1.2 ha1 hr1
  let f : ℝ × ℝ → ℝ := fun p ↦ det2 (p - y1) (r1 - y1)
  have hfy0 : f y0 ≤ 0 := by
    simp only [f, det2_apply, Prod.fst_sub, Prod.snd_sub]; linarith [hm.2.2.2.1]
  have hfr0 : 0 ≤ f r0 := by
    rw [show f r0 = (r1.1 - r0.1) * (y1.2 - r1.2) + (r1.2 - r0.2) * (r1.1 - y1.1) from by
      simp only [f, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hr01) (sub_pos.2 hr1y1_2).le)
      (mul_nonneg (sub_nonneg.2 hr02) (sub_pos.2 hy1r1_1).le)
  obtain ⟨z, hz0, hfz⟩ : ∃ z ∈ segment ℝ r0 y0, f z = 0 := by
    rcases eq_or_lt_of_le (sub_nonneg.2 (hfy0.trans hfr0)) with heq | hpos
    · exact ⟨r0, left_mem_segment ℝ r0 y0, by linarith⟩
    · let t : ℝ := (-f y0) / (f r0 - f y0)
      refine ⟨(1 - t) • y0 + t • r0,
        (segment_symm ℝ r0 y0).symm ▸ ⟨1 - t, t, sub_nonneg.2 (div_le_one_of_le₀ (by linarith)
          hpos.le), div_nonneg (neg_nonneg.2 hfy0) hpos.le, by ring, rfl⟩, ?_⟩
      rw [show f ((1 - t) • y0 + t • r0) = (1 - t) * f y0 + t * f r0 from
        aff_det2_left (1 - t) t y0 r0 y1 (r1 - y1) (by ring)]
      have hmul : t * (f r0 - f y0) = -f y0 := div_mul_cancel₀ _ hpos.ne'; linarith
  have hz_seg1 : z ∈ segment ℝ r1 y1 := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz0
    refine mem_segment_of_det_zero hy1r1_1 ?_ ?_
      (by simp only [f, det2_apply, Prod.fst_sub, Prod.snd_sub] at hfz; linarith)
    · refine hy10_1.le.trans ?_
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have h1 : a * r0.1 + b * y0.1 = y0.1 + a * (r0.1 - y0.1) := by
        linear_combination y0.1 * hab
      nlinarith [mul_nonneg ha (sub_pos.2 hy0r0_1).le]
    · refine le_trans ?_ hr01
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have h2 : a * r0.1 + b * y0.1 = r0.1 - b * (r0.1 - y0.1) := by
        linear_combination r0.1 * hab
      nlinarith [mul_nonneg hb (sub_pos.2 hy0r0_1).le]
  have hreq : r0 = r1 := (lemma_23 hG hy0 hy1 hne hr0 hr1).resolve_right
    (Set.not_disjoint_iff.2 ⟨z, hz0, hz_seg1⟩)
  exact ⟨hreq.symm.le.1, hreq.symm.le.2⟩

private theorem det_left_nonpos_of_mem_curvedTriangle_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y0 y1 r0 s0 r1 s1 z : ℝ × ℝ}
    (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G)
    (ha1 : IsAbove G y1) (hr0 : r0 ∈ ArgG G y0) (hs0 : s0 ∈ ArgG G y0)
    (hrs0 : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2) (hr1 : r1 ∈ ArgG G y1)
    (hr10 : r1.1 ≤ r0.1 ∧ r1.2 ≤ r0.2) (hmem : y0 ∈ curvedTriangle G y1 r1 s1)
    (hz : z ∈ curvedTriangle G y0 r0 s0) :
    (r1.2 - y1.2) * (z.1 - y1.1) ≤ (z.2 - y1.2) * (r1.1 - y1.1) := by
  have hm := (mem_curvedTriangle_iff_of_isAbove ha1).1 hmem
  have ha0 : IsAbove G y0 := hm.1.resolve_right hy0.2
  have hz' := (mem_curvedTriangle_iff_of_isAbove ha0).1 hz
  obtain ⟨hy1r1_1, hr1y1_2⟩ := isAbove_coord_lt hG hy1.2 ha1 hr1
  obtain ⟨hy0r0_1, _⟩ := isAbove_coord_lt hG hy0.2 ha0 hr0
  have hdet_r0 : det2 (r0 - y1) (r1 - y1) ≤ 0 := by
    rw [show det2 (r0 - y1) (r1 - y1) =
        (r0.1 - r1.1) * (r1.2 - y1.2) - (r0.2 - r1.2) * (r1.1 - y1.1) from by
      simp only [det2_apply, Prod.fst_sub, Prod.snd_sub]; ring]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr10.1) (sub_neg.2 hr1y1_2).le,
      mul_nonneg (sub_nonneg.2 hr10.2) (sub_pos.2 hy1r1_1).le]
  have hdet_y0 : det2 (y0 - y1) (r1 - y1) ≤ 0 := by
    simp only [det2_apply, Prod.fst_sub, Prod.snd_sub]; linarith [hm.2.2.2.1]
  have hgoal : det2 (z - y1) (r1 - y1) ≤ 0 := by
    rcases le_or_gt z.1 r0.1 with hzr | hrz
    · let t : ℝ := (z.1 - y0.1) / (r0.1 - y0.1)
      have hden : 0 < r0.1 - y0.1 := sub_pos.2 hy0r0_1
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hz'.2.1) hden.le
      have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
      have hzx : z.1 - y0.1 = t * (r0.1 - y0.1) := (div_mul_cancel₀ _ hden.ne').symm
      have hc : 0 ≤ (z.2 - y0.2) - t * (r0.2 - y0.2) := by
        have hmul := mul_le_mul_of_nonneg_left hz'.2.2.2.1 (inv_nonneg.2 hden.le)
        rw [show (r0.1 - y0.1)⁻¹ * ((r0.2 - y0.2) * (z.1 - y0.1)) = t * (r0.2 - y0.2) from by
          dsimp [t]; ring, show (r0.1 - y0.1)⁻¹ * ((z.2 - y0.2) * (r0.1 - y0.1)) =
          z.2 - y0.2 from by field_simp [hden.ne']] at hmul
        linarith
      have hdecomp : det2 (z - y1) (r1 - y1) = (1 - t) * det2 (y0 - y1) (r1 - y1) +
          t * det2 (r0 - y1) (r1 - y1) - ((z.2 - y0.2) - t * (r0.2 - y0.2)) * (r1.1 - y1.1) := by
        simp only [det2_apply, Prod.fst_sub, Prod.snd_sub]
        nlinarith [show z.1 - y1.1 = (1 - t) * (y0.1 - y1.1) + t * (r0.1 - y1.1) by linarith]
      rw [hdecomp]
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht1) hdet_y0,
        mul_nonpos_of_nonneg_of_nonpos ht0 hdet_r0, mul_nonneg hc (sub_pos.2 hy1r1_1).le]
    · have hrz2 : r0.2 ≤ z.2 := (curvedTriangle_bounds_of_isAbove hG hy0 ha0 hr0 hs0 hrs0 hz).2
      rw [show det2 (z - y1) (r1 - y1) = det2 (r0 - y1) (r1 - y1) +
          ((z.1 - r0.1) * (r1.2 - y1.2) - (z.2 - r0.2) * (r1.1 - y1.1)) from by
        simp only [det2_apply, Prod.fst_sub, Prod.snd_sub]; ring]
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hrz.le) (sub_neg.2 hr1y1_2).le,
        mul_nonneg (sub_nonneg.2 hrz2) (sub_pos.2 hy1r1_1).le]
  simp only [det2_apply, Prod.fst_sub, Prod.snd_sub] at hgoal; linarith

/-- **Lemma 26(a) (`\label{lem:26}`(a))**: if $y^0 \in \Delta(y^1, r^1, s^1)$ for distinct
$y^0, y^1 \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$, then $r^1 \le r^0$, $s^0 \le s^1$, and
$\Delta(y^0, r^0, s^0) \subseteq \Delta(y^1, r^1, s^1)$. -/
theorem lemma_26_a {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 r0 s0 r1 s1 : ℝ × ℝ}
    (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G) (hne : y0 ≠ y1)
    (hr0 : r0 ∈ ArgG G y0) (hs0 : s0 ∈ ArgG G y0) (hrs0 : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2)
    (hr1 : r1 ∈ ArgG G y1) (hs1 : s1 ∈ ArgG G y1) (hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2)
    (hmem : y0 ∈ curvedTriangle G y1 r1 s1) :
    (r1.1 ≤ r0.1 ∧ r1.2 ≤ r0.2) ∧ (s0.1 ≤ s1.1 ∧ s0.2 ≤ s1.2) ∧
      curvedTriangle G y0 r0 s0 ⊆ curvedTriangle G y1 r1 s1 := by
  wlog ha1 : IsAbove G y1 generalizing G y0 y1 r0 s0 r1 s1
  · have hb1 : IsBelow G y1 := (isAbove_or_isBelow_of_not_mem hG hy1.2).resolve_left ha1
    have hres := this (isMaximalMonotoneSet_neg_preimage hG) (mem_domArg_sdiff_neg_preimage hy0)
      (mem_domArg_sdiff_neg_preimage hy1) (by simpa [neg_inj] using hne)
      (neg_ArgG hs0) (neg_ArgG hr0) ⟨by simp [hrs0.1], by simp [hrs0.2]⟩
      (neg_ArgG hs1) (neg_ArgG hr1) ⟨by simp [hrs1.1], by simp [hrs1.2]⟩
      ((mem_curvedTriangle_neg_preimage_iff hG y1 r1 s1 y0).1 hmem)
      ((isAbove_neg_preimage_iff hG y1).2 hb1)
    simp only [Prod.fst_neg, Prod.snd_neg, neg_le_neg_iff] at hres
    exact ⟨hres.2.1, hres.1, fun z hz ↦ (mem_curvedTriangle_neg_preimage_iff hG y1 r1 s1 z).2
      (hres.2.2 ((mem_curvedTriangle_neg_preimage_iff hG y0 r0 s0 z).1 hz))⟩
  let G' := antiSwap ⁻¹' G; have hG' := isMaximalMonotoneSet_antiSwap_preimage hG
  have hne' : antiSwap y0 ≠ antiSwap y1 := fun h ↦
    hne (by simpa [antiSwap_antiSwap] using congrArg antiSwap h)
  have ha1' := (isAbove_antiSwap_iff hG y1).2 ha1
  have hmem' := (mem_curvedTriangle_antiSwap_iff hG y1 r1 s1 y0).1 hmem
  have hr10 : r1.1 ≤ r0.1 ∧ r1.2 ≤ r0.2 :=
    left_le_of_mem_curvedTriangle_isAbove hG hy0 hy1 hne ha1 hr0 hr1 hs1 hmem
  have hs01 : s0.1 ≤ s1.1 ∧ s0.2 ≤ s1.2 := by
    have hle' := left_le_of_mem_curvedTriangle_isAbove hG' (antiSwap_domArg_sdiff hy0)
      (antiSwap_domArg_sdiff hy1) hne' ha1' (antiSwap_ArgG hs0) (antiSwap_ArgG hs1)
      (antiSwap_ArgG hr1) hmem'
    simp only [antiSwap, neg_le_neg_iff] at hle'; exact ⟨hle'.2, hle'.1⟩
  refine ⟨hr10, hs01, fun z hz ↦ ?_⟩
  have hm := (mem_curvedTriangle_iff_of_isAbove ha1).1 hmem
  have hz' := (mem_curvedTriangle_iff_of_isAbove (hm.1.resolve_right hy0.2)).1 hz
  refine (mem_curvedTriangle_iff_of_isAbove ha1).2 ⟨hz'.1, hm.2.1.trans hz'.2.1,
    hz'.2.2.1.trans hm.2.2.1,
    det_left_nonpos_of_mem_curvedTriangle_isAbove hG hy0 hy1 ha1 hr0 hs0 hrs0 hr1 hr10 hmem hz,
    ?_⟩
  have hdet' := det_left_nonpos_of_mem_curvedTriangle_isAbove hG' (antiSwap_domArg_sdiff hy0)
    (antiSwap_domArg_sdiff hy1) ha1' (antiSwap_ArgG hs0) (antiSwap_ArgG hr0)
    ⟨by simp [antiSwap, hrs0.2], by simp [antiSwap, hrs0.1]⟩ (antiSwap_ArgG hs1)
    ⟨by simp [antiSwap, hs01.2], by simp [antiSwap, hs01.1]⟩ hmem'
    ((mem_curvedTriangle_antiSwap_iff hG y0 r0 s0 z).1 hz)
  simp only [antiSwap] at hdet'; linarith

private theorem isAbove_of_openSegment_right {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x w : ℝ × ℝ} (hy : y ∉ G) (ha : IsAbove G y) (hx : x ∈ ArgG G y)
    (hw : w ∈ openSegment ℝ x y) : IsAbove G w := by
  obtain ⟨hx1, hx2⟩ := isAbove_coord_lt hG hy ha hx
  obtain ⟨a, b, _, hb0, hab, hwe⟩ := hw
  refine (isAbove_iff_exists hG).2 ⟨x, (mem_ArgG_iff.1 hx).1, ?_, ?_⟩
  · have : (a • x + b • y).1 < x.1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [show a * x.1 + b * y.1 = x.1 - b * (x.1 - y.1) by linear_combination x.1 * hab,
        mul_pos hb0 (sub_pos.2 hx1)]
    rwa [hwe] at this
  · have : x.2 < (a • x + b • y).2 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [show a * x.2 + b * y.2 = x.2 + b * (y.2 - x.2) by linear_combination x.2 * hab,
        mul_pos hb0 (sub_pos.2 hx2)]
    rwa [hwe] at this

private theorem not_le_right_below_of_isAbove {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {w g : ℝ × ℝ} (hw : IsAbove G w) (hg : g ∈ G) : ¬ (g.1 ≤ w.1 ∧ w.2 ≤ g.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨g', hg'G, hwg1, hwg2⟩ := (isAbove_iff_exists hG).1 hw
  have hc := mono_cost' hG hg hg'G; rw [cost_apply] at hc
  nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < g'.1 - g.1) (by linarith : g'.2 - g.2 < 0)]

private theorem exists_openSegment_aff_zero {L : ℝ × ℝ → ℝ}
    (hL : ∀ a b : ℝ, ∀ p q : ℝ × ℝ, a + b = 1 → L (a • p + b • q) = a * L p + b * L q)
    {x y : ℝ × ℝ} (hLx : L x < 0) (hLy : 0 < L y) :
    ∃ w ∈ openSegment ℝ x y, L w = 0 := by
  have hd : 0 < L y - L x := sub_pos.2 (hLx.trans hLy)
  let t : ℝ := L y / (L y - L x)
  refine ⟨(1 - t) • y + t • x,
    (openSegment_symm ℝ x y).symm ▸ ⟨1 - t, t, sub_pos.2 ((div_lt_one hd).2 (by linarith)),
      div_pos hLy hd, by ring, rfl⟩, ?_⟩
  rw [hL (1 - t) t y x (by ring)]
  have hm : t * (L y - L x) = L y := div_mul_cancel₀ _ hd.ne'; linarith

private theorem eq_vertex_of_convexHull_aff {L : ℝ × ℝ → ℝ}
    (hL : ∀ a b : ℝ, ∀ p q : ℝ × ℝ, a + b = 1 → L (a • p + b • q) = a * L p + b * L q)
    {y0 u' u v z : ℝ × ℝ} (hz_hull : z ∈ convexHull ℝ ({y0, u', u} : Set (ℝ × ℝ)))
    (hLv : L v = 0) (hLy0 : 0 < L y0) (hLz : L z ≤ 0)
    (hu' : 0 < L u' ∨ u' = v) (hu : 0 < L u ∨ u = v) (himp : u' = v → u = v) :
    z = v ∧ z = u := by
  have hzv : z = v := (convexHull_min (fun w hw ↦ by
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | hw | hw <;> [exact Or.inl hLy0; exact hw ▸ hu'; exact hw ▸ hu])
    (convex_aff_pos_or_eq hL hLv) hz_hull).resolve_left (not_lt.2 hLz)
  by_cases huv : u = v
  · exact ⟨hzv, hzv.trans huv.symm⟩
  · exfalso
    have hLu : 0 < L u := hu.resolve_right huv
    have hLu' : 0 < L u' := hu'.resolve_right (fun h ↦ huv (himp h))
    have hz_pos : z ∈ {p : ℝ × ℝ | 0 < L p} := convexHull_min (fun w hw ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | hw | hw <;> [exact hLy0; exact hw ▸ hLu'; exact hw ▸ hLu])
      (convex_aff_pos hL) hz_hull
    rw [mem_ofPred_eq] at hz_pos; linarith

private theorem inter_eq_r1_s0_of_det {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 r0 s0 r1 s1 z : ℝ × ℝ} (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G)
    (ha0 : IsAbove G y0) (ha1 : IsAbove G y1)
    (hr0 : r0 ∈ ArgG G y0) (hs0 : s0 ∈ ArgG G y0) (hrs0 : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2)
    (hr1 : r1 ∈ ArgG G y1) (_hs1 : s1 ∈ ArgG G y1)
    (hy10 : y1.1 ≤ y0.1) (hdet : 0 < det2 (y0 - y1) (r1 - y1))
    (hz0 : z ∈ curvedTriangle G y0 r0 s0) (hz1 : z ∈ curvedTriangle G y1 r1 s1) :
    z = r1 ∧ z = s0 := by
  obtain ⟨hy1r1_1, hr1y1_2⟩ := isAbove_coord_lt hG hy1.2 ha1 hr1
  let f : ℝ × ℝ → ℝ := fun p ↦ det2 (p - y1) (r1 - y1)
  have hf_aff : ∀ a b : ℝ, ∀ p q : ℝ × ℝ, a + b = 1 → f (a • p + b • q) = a * f p + b * f q :=
    fun a b p q hab ↦ aff_det2_left a b p q y1 (r1 - y1) hab
  have hfr1 : f r1 = 0 := by simp only [f, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring
  have hfz_le : f z ≤ 0 := by
    have hz1' := (mem_curvedTriangle_iff_of_isAbove ha1).1 hz1
    simp only [f, det2_apply, Prod.fst_sub, Prod.snd_sub]; linarith [hz1'.2.2.2.1]
  by_cases hs0r1 : s0.1 ≤ r1.1 ∧ s0.2 ≤ r1.2
  · have hpos_le : ∀ p : ℝ × ℝ, p.1 ≤ r1.1 ∧ p.2 ≤ r1.2 → 0 < f p ∨ p = r1 := by
      intro p ⟨hp1, hp2⟩
      rw [show f p = (p.1 - r1.1) * (r1.2 - y1.2) - (p.2 - r1.2) * (r1.1 - y1.1) from by
        simp only [f, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring]
      rcases eq_or_lt_of_le hp1 with h1 | h1
      · rcases eq_or_lt_of_le hp2 with h2 | h2
        · exact Or.inr (Prod.ext h1 h2)
        · rw [h1, sub_self, zero_mul, zero_sub]
          exact Or.inl (by linarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hy1r1_1)])
      · exact Or.inl (by linarith [mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 hr1y1_2),
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hp2) (sub_pos.2 hy1r1_1).le])
    exact eq_vertex_of_convexHull_aff hf_aff
      (curvedTriangle_subset_convexHull hG hy0 hr0 hs0 hrs0 hz0) hfr1 hdet hfz_le
      (hpos_le r0 ⟨hrs0.1.trans hs0r1.1, hrs0.2.trans hs0r1.2⟩) (hpos_le s0 hs0r1)
      fun h ↦ Prod.ext (le_antisymm hs0r1.1 (h ▸ hrs0.1)) (le_antisymm hs0r1.2 (h ▸ hrs0.2))
  · exfalso
    have hr1s0 : r1.1 ≤ s0.1 ∧ r1.2 ≤ s0.2 :=
      (monotone_pair_order' hG (mem_ArgG_iff.1 hs0).1 (mem_ArgG_iff.1 hr1).1).resolve_left hs0r1
    have heq : r1 ≠ s0 := fun h ↦ hs0r1 ⟨h ▸ le_rfl, h ▸ le_rfl⟩
    have hfs0 : f s0 < 0 := by
      rw [show f s0 = (s0.1 - r1.1) * (r1.2 - y1.2) - (s0.2 - r1.2) * (r1.1 - y1.1) from by
        simp only [f, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring]
      rcases lt_or_eq_of_le hr1s0.1 with hlt1 | heq1
      · linarith [mul_neg_of_pos_of_neg (sub_pos.2 hlt1) (sub_neg.2 hr1y1_2),
          mul_nonneg (sub_nonneg.2 hr1s0.2) (sub_pos.2 hy1r1_1).le]
      · have hlt2 := lt_of_le_of_ne hr1s0.2 fun h ↦ heq (Prod.ext heq1 h)
        rw [← heq1, sub_self, zero_mul, zero_sub]
        linarith [mul_pos (sub_pos.2 hlt2) (sub_pos.2 hy1r1_1)]
    obtain ⟨w, hw0, hfw⟩ := exists_openSegment_aff_zero hf_aff hfs0 hdet
    obtain ⟨hy0s0_1, _⟩ := isAbove_coord_lt hG hy0.2 ha0 hs0
    have hwy1 : y1.1 < w.1 := hy10.trans_lt <| by
      obtain ⟨a, b, ha, _, hab, rfl⟩ := hw0
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hlin : a * s0.1 + b * y0.1 = y0.1 + a * (s0.1 - y0.1) := by
        linear_combination y0.1 * hab
      nlinarith [mul_pos ha (sub_pos.2 hy0s0_1)]
    have hfw' : (w.1 - y1.1) * (r1.2 - y1.2) = (w.2 - y1.2) * (r1.1 - y1.1) := by
      simp only [f, det2_apply, Prod.fst_sub, Prod.snd_sub] at hfw; linarith
    have hwr1 : w.1 < r1.1 := by
      by_contra hle; rw [not_lt] at hle
      exact not_le_right_below_of_isAbove hG
        (isAbove_of_openSegment_right hG hy0.2 ha0 hs0 hw0) (mem_ArgG_iff.1 hr1).1
        ⟨hle, by nlinarith [sub_neg.2 hr1y1_2, sub_pos.2 hy1r1_1]⟩
    exact heq ((lemma_23_open hG hy0 hy1 hs0 hr1).resolve_right
      (Set.not_disjoint_iff.2 ⟨w, hw0, mem_openSegment_of_det_zero hy1r1_1 hwy1 hwr1 hfw'⟩)).symm

private theorem inter_eq_s1_r0_of_det {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 r0 s0 r1 s1 z : ℝ × ℝ} (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G)
    (ha0 : IsAbove G y0) (ha1 : IsAbove G y1)
    (hr0 : r0 ∈ ArgG G y0) (hs0 : s0 ∈ ArgG G y0) (hrs0 : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2)
    (_hr1 : r1 ∈ ArgG G y1) (hs1 : s1 ∈ ArgG G y1)
    (hy10 : y1.1 ≤ y0.1) (hdet2 : 0 < det2 (s1 - y1) (y0 - y1))
    (hz0 : z ∈ curvedTriangle G y0 r0 s0) (hz1 : z ∈ curvedTriangle G y1 r1 s1) :
    z = s1 ∧ z = r0 := by
  obtain ⟨hy1s1_1, hs1y1_2⟩ := isAbove_coord_lt hG hy1.2 ha1 hs1
  let g : ℝ × ℝ → ℝ := fun p ↦ det2 (s1 - y1) (p - y1)
  have hg_aff : ∀ a b : ℝ, ∀ p q : ℝ × ℝ, a + b = 1 → g (a • p + b • q) = a * g p + b * g q :=
    fun a b p q hab ↦ aff_det2_right a b (s1 - y1) p q y1 hab
  have hgs1 : g s1 = 0 := by simp only [g, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring
  have hgz_le : g z ≤ 0 := by
    have hz1' := (mem_curvedTriangle_iff_of_isAbove ha1).1 hz1
    simp only [g, det2_apply, Prod.fst_sub, Prod.snd_sub]; linarith [hz1'.2.2.2.2]
  by_cases hs1r0 : s1.1 ≤ r0.1 ∧ s1.2 ≤ r0.2
  · have hpos_le : ∀ p : ℝ × ℝ, s1.1 ≤ p.1 ∧ s1.2 ≤ p.2 → 0 < g p ∨ p = s1 := by
      intro p ⟨hp1, hp2⟩
      rw [show g p = (s1.1 - y1.1) * (p.2 - s1.2) - (s1.2 - y1.2) * (p.1 - s1.1) from by
        simp only [g, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring]
      rcases eq_or_lt_of_le hp1 with h1 | h1
      · rcases eq_or_lt_of_le hp2 with h2 | h2
        · exact Or.inr (Prod.ext h1.symm h2.symm)
        · rw [← h1, sub_self, mul_zero, sub_zero]
          exact Or.inl (by linarith [mul_pos (sub_pos.2 hy1s1_1) (sub_pos.2 h2)])
      · exact Or.inl (by linarith [mul_nonneg (sub_pos.2 hy1s1_1).le (sub_nonneg.2 hp2),
          mul_pos_of_neg_of_neg (sub_neg.2 hs1y1_2) (sub_neg.2 (by linarith : s1.1 - p.1 < 0))])
    have hz_hull : z ∈ convexHull ℝ ({y0, s0, r0} : Set (ℝ × ℝ)) := by
      rw [Set.pair_comm s0 r0]
      exact curvedTriangle_subset_convexHull hG hy0 hr0 hs0 hrs0 hz0
    exact eq_vertex_of_convexHull_aff hg_aff hz_hull hgs1 hdet2 hgz_le
      (hpos_le s0 ⟨hs1r0.1.trans hrs0.1, hs1r0.2.trans hrs0.2⟩) (hpos_le r0 hs1r0)
      fun h ↦ Prod.ext (le_antisymm (h ▸ hrs0.1) hs1r0.1) (le_antisymm (h ▸ hrs0.2) hs1r0.2)
  · exfalso
    have hr0s1 : r0.1 ≤ s1.1 ∧ r0.2 ≤ s1.2 :=
      (monotone_pair_order' hG (mem_ArgG_iff.1 hs1).1 (mem_ArgG_iff.1 hr0).1).resolve_left hs1r0
    have heq : r0 ≠ s1 := fun h ↦ hs1r0 ⟨h ▸ le_rfl, h ▸ le_rfl⟩
    have hgr0 : g r0 < 0 := by
      rw [show g r0 = (s1.1 - y1.1) * (r0.2 - s1.2) - (s1.2 - y1.2) * (r0.1 - s1.1) from by
        simp only [g, det2_apply, Prod.fst_sub, Prod.snd_sub]; ring]
      rcases lt_or_eq_of_le hr0s1.1 with hlt1 | heq1
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hy1s1_1).le (sub_nonpos.2 hr0s1.2),
          mul_pos_of_neg_of_neg (sub_neg.2 hs1y1_2) (sub_neg.2 hlt1)]
      · have hlt2 := lt_of_le_of_ne hr0s1.2 fun h ↦ heq (Prod.ext heq1 h)
        rw [heq1, sub_self, mul_zero, sub_zero]
        linarith [mul_neg_of_pos_of_neg (sub_pos.2 hy1s1_1) (sub_neg.2 hlt2)]
    obtain ⟨w, hw0, hgw⟩ := exists_openSegment_aff_zero hg_aff hgr0 hdet2
    obtain ⟨hy0r0_1, _⟩ := isAbove_coord_lt hG hy0.2 ha0 hr0
    have hwy1 : y1.1 < w.1 := hy10.trans_lt <| by
      obtain ⟨a, b, ha, _, hab, rfl⟩ := hw0
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hlin : a * r0.1 + b * y0.1 = y0.1 + a * (r0.1 - y0.1) := by
        linear_combination y0.1 * hab
      nlinarith [mul_pos ha (sub_pos.2 hy0r0_1)]
    have hgw' : (w.1 - y1.1) * (s1.2 - y1.2) = (w.2 - y1.2) * (s1.1 - y1.1) := by
      simp only [g, det2_apply, Prod.fst_sub, Prod.snd_sub] at hgw; linarith
    have hws1 : w.1 < s1.1 := by
      by_contra hle; rw [not_lt] at hle
      exact not_le_right_below_of_isAbove hG
        (isAbove_of_openSegment_right hG hy0.2 ha0 hr0 hw0) (mem_ArgG_iff.1 hs1).1
        ⟨hle, by nlinarith [sub_neg.2 hs1y1_2, sub_pos.2 hy1s1_1]⟩
    exact heq ((lemma_23_open hG hy0 hy1 hr0 hs1).resolve_right
      (Set.not_disjoint_iff.2 ⟨w, hw0, mem_openSegment_of_det_zero hy1s1_1 hwy1 hws1 hgw'⟩))

private theorem inter_eq_of_isAbove_fst_le {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 r0 s0 r1 s1 z : ℝ × ℝ} (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G)
    (ha0 : IsAbove G y0) (ha1 : IsAbove G y1)
    (hr0 : r0 ∈ ArgG G y0) (hs0 : s0 ∈ ArgG G y0) (hrs0 : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2)
    (hr1 : r1 ∈ ArgG G y1) (hs1 : s1 ∈ ArgG G y1)
    (hy10 : y1.1 ≤ y0.1) (hy0_not : y0 ∉ curvedTriangle G y1 r1 s1)
    (hz0 : z ∈ curvedTriangle G y0 r0 s0) (hz1 : z ∈ curvedTriangle G y1 r1 s1) :
    (z = r1 ∧ z = s0) ∨ (z = s1 ∧ z = r0) := by
  have hdisj : 0 < det2 (y0 - y1) (r1 - y1) ∨ 0 < det2 (s1 - y1) (y0 - y1) := by
    by_contra hnot; push Not at hnot
    obtain ⟨hy1s1_1, hs1y1_2⟩ := isAbove_coord_lt hG hy1.2 ha1 hs1
    rcases le_or_gt y0.2 y1.2 with hy01_2 | hy10_2
    · exact hy0_not ((mem_curvedTriangle_iff_of_isAbove ha1).2 ⟨Or.inl ha0, hy10, hy01_2,
        by simp only [det2_apply, Prod.fst_sub, Prod.snd_sub] at hnot; linarith,
        by simp only [det2_apply, Prod.fst_sub, Prod.snd_sub] at hnot; linarith⟩)
    · have hpos : 0 < det2 (s1 - y1) (y0 - y1) := by
        simp only [det2_apply, Prod.fst_sub, Prod.snd_sub]
        nlinarith [mul_pos (sub_pos.2 hy1s1_1) (sub_pos.2 hy10_2),
          mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 hs1y1_2).le (sub_nonneg.2 hy10)]
      linarith
  exact hdisj.elim
    (fun h ↦ Or.inl (inter_eq_r1_s0_of_det hG hy0 hy1 ha0 ha1 hr0 hs0 hrs0 hr1 hs1
      hy10 h hz0 hz1))
    (fun h ↦ Or.inr (inter_eq_s1_r0_of_det hG hy0 hy1 ha0 ha1 hr0 hs0 hrs0 hr1 hs1
      hy10 h hz0 hz1))

/-- **Lemma 26(b) (`\label{lem:26}`(b), sharp same-side repair)**: for same-side
$y^0, y^1 \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$ with $y^0 \notin \Delta^1$ and
$y^1 \notin \Delta^0$, $\Delta^0 \cap \Delta^1$ has at most one point, which is either
$r^1 = s^0$ or $s^1 = r^0$. See `lemma_26_b_counterexample` for opposite sides. -/
theorem lemma_26_b {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 r0 s0 r1 s1 : ℝ × ℝ}
    (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G) (_hne : y0 ≠ y1)
    (hr0 : r0 ∈ ArgG G y0) (hs0 : s0 ∈ ArgG G y0) (hrs0 : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2)
    (hr1 : r1 ∈ ArgG G y1) (hs1 : s1 ∈ ArgG G y1) (hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2)
    (hside : (IsAbove G y0 ∧ IsAbove G y1) ∨ (IsBelow G y0 ∧ IsBelow G y1))
    (hy0_not : y0 ∉ curvedTriangle G y1 r1 s1)
    (hy1_not : y1 ∉ curvedTriangle G y0 r0 s0) :
    (curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1).Subsingleton ∧
      ∀ z ∈ curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1,
        (z = r1 ∧ z = s0) ∨ (z = s1 ∧ z = r0) := by
  have hchar : ∀ z ∈ curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1,
      (z = r1 ∧ z = s0) ∨ (z = s1 ∧ z = r0) := by
    wlog ha : IsAbove G y0 ∧ IsAbove G y1 generalizing G y0 y1 r0 s0 r1 s1
    · have hb := hside.resolve_left ha
      intro z ⟨hz0, hz1⟩
      have hres := this (isMaximalMonotoneSet_neg_preimage hG) (mem_domArg_sdiff_neg_preimage hy0)
        (mem_domArg_sdiff_neg_preimage hy1) (by simpa [neg_inj] using _hne)
        (neg_ArgG hs0) (neg_ArgG hr0) ⟨by simp [hrs0.1], by simp [hrs0.2]⟩
        (neg_ArgG hs1) (neg_ArgG hr1) ⟨by simp [hrs1.1], by simp [hrs1.2]⟩
        (Or.inl ⟨(isAbove_neg_preimage_iff hG y0).2 hb.1,
          (isAbove_neg_preimage_iff hG y1).2 hb.2⟩)
        (fun h ↦ hy0_not ((mem_curvedTriangle_neg_preimage_iff hG y1 r1 s1 y0).2 h))
        (fun h ↦ hy1_not ((mem_curvedTriangle_neg_preimage_iff hG y0 r0 s0 y1).2 h))
        ⟨(isAbove_neg_preimage_iff hG y0).2 hb.1, (isAbove_neg_preimage_iff hG y1).2 hb.2⟩
        (-z) ⟨(mem_curvedTriangle_neg_preimage_iff hG y0 r0 s0 z).1 hz0,
          (mem_curvedTriangle_neg_preimage_iff hG y1 r1 s1 z).1 hz1⟩
      simp only [neg_inj] at hres
      exact hres.elim (fun h ↦ Or.inr ⟨h.1, h.2⟩) (fun h ↦ Or.inl ⟨h.1, h.2⟩)
    intro z ⟨hz0, hz1⟩
    rcases le_total y1.1 y0.1 with hy10 | hy01
    · exact inter_eq_of_isAbove_fst_le hG hy0 hy1 ha.1 ha.2 hr0 hs0 hrs0 hr1 hs1
        hy10 hy0_not hz0 hz1
    · exact (inter_eq_of_isAbove_fst_le hG hy1 hy0 ha.2 ha.1 hr1 hs1 hrs1 hr0 hs0
        hy01 hy1_not hz1 hz0).elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)
  refine ⟨fun z1 hz1 z2 hz2 ↦ ?_, hchar⟩
  rcases hchar z1 hz1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases hchar z2 hz2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> first
    | rfl
    | (rw [← h1, ← h2] at hrs0
       exact Prod.ext (le_antisymm hrs1.1 hrs0.1) (le_antisymm hrs1.2 hrs0.2))
    | (rw [← h1, ← h2] at hrs0
       exact Prod.ext (le_antisymm hrs0.1 hrs1.1) (le_antisymm hrs0.2 hrs1.2))

/-- When $y^0$ and $y^1$ lie on opposite sides of $G$, $\Delta(y^0, r^0, s^0) \cap
\Delta(y^1, r^1, s^1) \subseteq G$. -/
theorem curvedTriangle_inter_subset_G_of_opposite_side {G : Set (ℝ × ℝ)}
    {y0 y1 r0 s0 r1 s1 : ℝ × ℝ}
    (hopp : (IsAbove G y0 ∧ IsBelow G y1) ∨ (IsBelow G y0 ∧ IsAbove G y1)) :
    curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1 ⊆ G := by
  intro z ⟨hz0, hz1⟩
  rcases hopp with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ((mem_curvedTriangle_iff_of_isAbove ha).1 hz0).1.elim (fun hza ↦
      ((mem_curvedTriangle_iff_of_isBelow hb).1 hz1).1.elim
        (fun hzb ↦ absurd hzb hza.not_isBelow) id) id
  · exact ((mem_curvedTriangle_iff_of_isBelow hb).1 hz0).1.elim (fun hzb ↦
      ((mem_curvedTriangle_iff_of_isAbove ha).1 hz1).1.elim
        (fun hza ↦ absurd hzb hza.not_isBelow) id) id

/-- Combined statement of **Lemma 26 (`\label{lem:26}`)**: part (a) unconditionally, and
part (b) under the sharp same-side hypothesis. -/
theorem lemma_26 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 r0 s0 r1 s1 : ℝ × ℝ}
    (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G) (hne : y0 ≠ y1)
    (hr0 : r0 ∈ ArgG G y0) (hs0 : s0 ∈ ArgG G y0) (hrs0 : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2)
    (hr1 : r1 ∈ ArgG G y1) (hs1 : s1 ∈ ArgG G y1) (hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2) :
    (y0 ∈ curvedTriangle G y1 r1 s1 →
      (r1.1 ≤ r0.1 ∧ r1.2 ≤ r0.2) ∧ (s0.1 ≤ s1.1 ∧ s0.2 ≤ s1.2) ∧
        curvedTriangle G y0 r0 s0 ⊆ curvedTriangle G y1 r1 s1) ∧
    (((IsAbove G y0 ∧ IsAbove G y1) ∨ (IsBelow G y0 ∧ IsBelow G y1)) →
      y0 ∉ curvedTriangle G y1 r1 s1 → y1 ∉ curvedTriangle G y0 r0 s0 →
        (curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1).Subsingleton ∧
          ∀ z ∈ curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1,
            (z = r1 ∧ z = s0) ∨ (z = s1 ∧ z = r0)) :=
  ⟨lemma_26_a hG hy0 hy1 hne hr0 hs0 hrs0 hr1 hs1 hrs1,
   lemma_26_b hG hy0 hy1 hne hr0 hs0 hrs0 hr1 hs1 hrs1⟩

/-! ### 3. Counterexample to Unrestricted `\label{lem:26}`(b) Across Opposite Sides -/

private def gex (x : ℝ) : ℝ :=
  x + 2 * max 0 x - (13 / 6) * max 0 (x - 2 / 5) - (8 / 15) * max 0 (x - 1) +
    (1 / 2) * max 0 (x - 2) + max 0 (x - 23 / 10)

private theorem gex_eq :
    (∀ x ≤ 0, gex x = x) ∧ (∀ x, 0 ≤ x → x ≤ 2 / 5 → gex x = 3 * x) ∧
    (∀ x, 2 / 5 ≤ x → x ≤ 1 → gex x = 5 / 6 * x + 13 / 15) ∧
    (∀ x, 1 ≤ x → x ≤ 2 → gex x = 3 / 10 * x + 7 / 5) ∧
    (∀ x, 2 ≤ x → x ≤ 23 / 10 → gex x = 4 / 5 * x + 2 / 5) ∧
    (∀ x, 23 / 10 ≤ x → gex x = 9 / 5 * x - 19 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    (simp only [gex]
     repeat (first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)])
     ring)

private theorem monotone_gex : Monotone gex := by
  intro x y hxy
  have h01 : max 0 y - max 0 x ≤ y - x := by simp only [max_def]; split_ifs <;> linarith
  have hdec : ∀ {s t : ℝ}, s ≤ t →
      max 0 (y - t) - max 0 (x - t) ≤ max 0 (y - s) - max 0 (x - s) := fun _ ↦ by
    simp only [max_def]; split_ifs <;> linarith
  have h02 : max 0 (y - 2 / 5) - max 0 (x - 2 / 5) ≤ max 0 y - max 0 x := by
    simpa only [sub_zero] using hdec (by norm_num : (0 : ℝ) ≤ 2 / 5)
  have h5 : 0 ≤ max 0 (y - 23 / 10) - max 0 (x - 23 / 10) := by
    simp only [max_def]; split_ifs <;> linarith
  have hid : gex y - gex x = ((y - x) - (max 0 y - max 0 x)) +
      3 * ((max 0 y - max 0 x) - (max 0 (y - 2 / 5) - max 0 (x - 2 / 5))) +
      (5 / 6) * ((max 0 (y - 2 / 5) - max 0 (x - 2 / 5)) - (max 0 (y - 1) - max 0 (x - 1))) +
      (3 / 10) * ((max 0 (y - 1) - max 0 (x - 1)) - (max 0 (y - 2) - max 0 (x - 2))) +
      (4 / 5) * ((max 0 (y - 2) - max 0 (x - 2)) -
        (max 0 (y - 23 / 10) - max 0 (x - 23 / 10))) +
      (9 / 5) * (max 0 (y - 23 / 10) - max 0 (x - 23 / 10)) := by simp only [gex]; ring
  linarith [hid, h01, h02, hdec (by norm_num : (2 / 5 : ℝ) ≤ 1),
    hdec (by norm_num : (1 : ℝ) ≤ 2), hdec (by norm_num : (2 : ℝ) ≤ 23 / 10), h5]

private theorem isMaximalMonotoneSet_graph {g : ℝ → ℝ} (hc : Continuous g) (hm : Monotone g) :
    IsMaximalMonotoneSet {p : ℝ × ℝ | p.2 = g p.1} := by
  refine (isMaximalMonotoneSet_iff_pointwise _).2
    ⟨(isMonotoneSet_def _).2 fun r hr s hs ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_ofPred_eq] at hr hs; rw [cost_apply, hr, hs]
    rcases le_total r.1 s.1 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hm h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hm h))
  · have ht_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hup : z.2 ≤ g z.1 := by
      refine ge_of_tendsto ((hc.tendsto z.1).comp
        (by simpa only [add_zero] using ((tendsto_const_nhds (x := z.1)).add ht_nat)))
        (Eventually.of_forall fun n ↦ ?_)
      have hc0 := hz (z.1 + 1 / ((n : ℝ) + 1), g (z.1 + 1 / ((n : ℝ) + 1))) rfl
      rw [cost_apply] at hc0; dsimp only [Function.comp_apply] at *
      nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hlo : g z.1 ≤ z.2 := by
      refine le_of_tendsto ((hc.tendsto z.1).comp
        (by simpa only [sub_zero] using ((tendsto_const_nhds (x := z.1)).sub ht_nat)))
        (Eventually.of_forall fun n ↦ ?_)
      have hc0 := hz (z.1 - 1 / ((n : ℝ) + 1), g (z.1 - 1 / ((n : ℝ) + 1))) rfl
      rw [cost_apply] at hc0; dsimp only [Function.comp_apply] at *
      nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact le_antisymm hup hlo

private theorem gex_split (P : ℝ → Prop) (x : ℝ)
    (h1 : x ≤ 0 → P x) (h2 : 0 ≤ x → x ≤ 2 / 5 → P x) (h3 : 2 / 5 ≤ x → x ≤ 1 → P x)
    (h4 : 1 ≤ x → x ≤ 2 → P x) (h5 : 2 ≤ x → x ≤ 23 / 10 → P x) (h6 : 23 / 10 ≤ x → P x) :
    P x := by
  rcases le_or_gt x 0 with h | h; · exact h1 h
  rcases le_or_gt x (2 / 5) with h' | h'; · exact h2 h.le h'
  rcases le_or_gt x 1 with h'' | h''; · exact h3 h'.le h''
  rcases le_or_gt x 2 with h''' | h'''; · exact h4 h''.le h'''
  rcases le_or_gt x (23 / 10) with h4' | h4'; · exact h5 h'''.le h4'
  exact h6 h4'.le

/-- Counterexample showing that the literal unrestricted statement of `\label{lem:26}`(b)
(`Kyle-one-period.tex:2482-2486`, without the same-side condition) fails when $y^0$ and $y^1$ lie
on opposite sides of $G$: $\Delta(y^0, r^0, s^0) \cap \Delta(y^1, r^1, s^1)$ contains two
distinct points ($r^1$ and $s^0$), refuting both `.Subsingleton` and the endpoint alternative. -/
theorem lemma_26_b_counterexample :
    ∃ (G : Set (ℝ × ℝ)) (y0 y1 r0 s0 r1 s1 : ℝ × ℝ),
      IsMaximalMonotoneSet G ∧
      y0 ∈ domArg G \ G ∧ y1 ∈ domArg G \ G ∧ y0 ≠ y1 ∧
      r0 ∈ ArgG G y0 ∧ s0 ∈ ArgG G y0 ∧ (r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2) ∧
      r1 ∈ ArgG G y1 ∧ s1 ∈ ArgG G y1 ∧ (r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2) ∧
      y0 ∉ curvedTriangle G y1 r1 s1 ∧ y1 ∉ curvedTriangle G y0 r0 s0 ∧
      ¬ (curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1).Subsingleton ∧
      ¬ (∀ z ∈ curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1,
        (z = r1 ∧ z = s0) ∨ (z = s1 ∧ z = r0)) := by
  let G : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = gex p.1}
  have hG : IsMaximalMonotoneSet G :=
    isMaximalMonotoneSet_graph (by unfold gex; fun_prop) monotone_gex
  let y0 : ℝ × ℝ := (-1, 3); let r0 : ℝ × ℝ := (0, 0); let s0 : ℝ × ℝ := (2, 2)
  let y1 : ℝ × ℝ := (5, -1 / 10); let r1 : ℝ × ℝ := (1, 17 / 10); let s1 : ℝ × ℝ := (3, 7 / 2)
  have hGpts : r0 ∈ G ∧ s0 ∈ G ∧ r1 ∈ G ∧ s1 ∈ G ∧ y0 ∉ G ∧ y1 ∉ G := by
    norm_num [G, r0, s0, r1, s1, y0, y1, gex]
  have hphi0 : phiG G y0 = ((-3 : ℝ) : EReal) := by
    refine le_antisymm ((phiG_le_cost hGpts.1).trans_eq (congrArg _ (by norm_num [r0, y0])))
      (le_phiG_iff.2 fun p hp ↦ ?_)
    rw [mem_ofPred_eq] at hp; rw [EReal.coe_le_coe_iff, cost_apply, hp]; dsimp only [y0]
    refine gex_split (fun x ↦ -3 ≤ (x - -1) * (gex x - 3)) p.1
      (fun h ↦ ?_) (fun h1 h2 ↦ ?_) (fun h1 h2 ↦ ?_)
      (fun h1 h2 ↦ ?_) (fun h1 h2 ↦ ?_) (fun h ↦ ?_)
    · rw [gex_eq.1 _ h]; nlinarith
    · rw [gex_eq.2.1 _ h1 h2]; nlinarith [sq_nonneg p.1]
    · rw [gex_eq.2.2.1 _ h1 h2]; nlinarith [sq_nonneg (p.1 - 39 / 50)]
    · rw [gex_eq.2.2.2.1 _ h1 h2]; nlinarith
    · rw [gex_eq.2.2.2.2.1 _ h1 h2]; nlinarith
    · rw [gex_eq.2.2.2.2.2 _ h]; nlinarith [sq_nonneg (p.1 - 23 / 10)]
  have hphi1 : phiG G y1 = ((-36 / 5 : ℝ) : EReal) := by
    refine le_antisymm ((phiG_le_cost hGpts.2.2.1).trans_eq (congrArg _ (by norm_num [r1, y1])))
      (le_phiG_iff.2 fun p hp ↦ ?_)
    rw [mem_ofPred_eq] at hp; rw [EReal.coe_le_coe_iff, cost_apply, hp]; dsimp only [y1]
    refine gex_split (fun x ↦ -36 / 5 ≤ (x - 5) * (gex x - -1 / 10)) p.1
      (fun h ↦ ?_) (fun h1 h2 ↦ ?_) (fun h1 h2 ↦ ?_)
      (fun h1 h2 ↦ ?_) (fun h1 h2 ↦ ?_) (fun h ↦ ?_)
    · rw [gex_eq.1 _ h]; nlinarith [sq_nonneg p.1]
    · rw [gex_eq.2.1 _ h1 h2]; nlinarith [sq_nonneg (p.1 - 2 / 5)]
    · rw [gex_eq.2.2.1 _ h1 h2]; nlinarith
    · rw [gex_eq.2.2.2.1 _ h1 h2]; nlinarith
    · rw [gex_eq.2.2.2.2.1 _ h1 h2]; nlinarith [sq_nonneg (p.1 - 35 / 16)]
    · rw [gex_eq.2.2.2.2.2 _ h]; nlinarith [sq_nonneg (p.1 - 3)]
  have hr0 : r0 ∈ ArgG G y0 :=
    mem_ArgG_iff.2 ⟨hGpts.1, hphi0 ▸ congrArg _ (by norm_num [r0, y0])⟩
  have hs0 : s0 ∈ ArgG G y0 :=
    mem_ArgG_iff.2 ⟨hGpts.2.1, hphi0 ▸ congrArg _ (by norm_num [s0, y0])⟩
  have hr1 : r1 ∈ ArgG G y1 :=
    mem_ArgG_iff.2 ⟨hGpts.2.2.1, hphi1 ▸ congrArg _ (by norm_num [r1, y1])⟩
  have hs1 : s1 ∈ ArgG G y1 :=
    mem_ArgG_iff.2 ⟨hGpts.2.2.2.1, hphi1 ▸ congrArg _ (by norm_num [s1, y1])⟩
  have hy0 : y0 ∈ domArg G \ G := ⟨mem_domArg_iff.2 ⟨r0, hr0⟩, hGpts.2.2.2.2.1⟩
  have hy1 : y1 ∈ domArg G \ G := ⟨mem_domArg_iff.2 ⟨r1, hr1⟩, hGpts.2.2.2.2.2⟩
  have hrs0 : r0.1 ≤ s0.1 ∧ r0.2 ≤ s0.2 := by norm_num [r0, s0]
  have hrs1 : r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2 := by norm_num [r1, s1]
  have ha0 : IsAbove G y0 := (isAbove_iff_exists hG).2 ⟨r0, hGpts.1, by norm_num, by norm_num⟩
  have hb1 : IsBelow G y1 :=
    (isBelow_iff_exists hG).2 ⟨r1, hGpts.2.2.1, by norm_num, by norm_num⟩
  have hr1_int : r1 ∈ curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1 :=
    ⟨((Set.ext_iff.1 (curvedTriangle_inter_G hG hy0 hr0 hs0 hrs0) r1).2
      ⟨hGpts.2.2.1, by norm_num⟩).1, left_mem_curvedTriangle hG hy1 hr1 hs1 hrs1⟩
  have hs0_int : s0 ∈ curvedTriangle G y0 r0 s0 ∩ curvedTriangle G y1 r1 s1 :=
    ⟨right_mem_curvedTriangle hG hy0 hr0 hs0 hrs0,
     ((Set.ext_iff.1 (curvedTriangle_inter_G hG hy1 hr1 hs1 hrs1) s0).2
      ⟨hGpts.2.1, by norm_num⟩).1⟩
  refine ⟨G, y0, y1, r0, s0, r1, s1, hG, hy0, hy1, by norm_num [y0, y1],
    hr0, hs0, hrs0, hr1, hs1, hrs1,
    fun h ↦ ((mem_curvedTriangle_iff_of_isBelow hb1).1 h).1.elim
      (fun hb0 ↦ ha0.not_isBelow hb0) hGpts.2.2.2.2.1,
    fun h ↦ ((mem_curvedTriangle_iff_of_isAbove ha0).1 h).1.elim
      (fun ha1 ↦ ha1.not_isBelow hb1) hGpts.2.2.2.2.2,
    fun hsub ↦ by have heq := hsub hr1_int hs0_int; norm_num [r1, s0] at heq,
    fun hall ↦ by rcases hall r1 hr1_int with ⟨_, h⟩ | ⟨_, h⟩ <;> norm_num [r1, s0, r0] at h⟩

/-! ### 4. Partial Order $\prec$ and Order Intervals $D(y^0, y^1)$ -/

/-- Partial order $y^0 \prec y^1$ on $\mathrm{dom}\,\mathrm{Arg}_G \setminus G$:
$y^0 \in \Delta(y^1, r^1, s^1)$ for some $r^1 \le s^1$ in $\mathrm{Arg}_G(y^1)$. -/
def precOrder (G : Set (ℝ × ℝ)) (y0 y1 : ℝ × ℝ) : Prop :=
  y0 ∈ domArg G \ G ∧ y1 ∈ domArg G \ G ∧
    ∃ r1 ∈ ArgG G y1, ∃ s1 ∈ ArgG G y1,
      r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2 ∧ y0 ∈ curvedTriangle G y1 r1 s1

theorem precOrder_def (G : Set (ℝ × ℝ)) (y0 y1 : ℝ × ℝ) :
    precOrder G y0 y1 ↔ y0 ∈ domArg G \ G ∧ y1 ∈ domArg G \ G ∧
      ∃ r1 ∈ ArgG G y1, ∃ s1 ∈ ArgG G y1,
        r1.1 ≤ s1.1 ∧ r1.2 ≤ s1.2 ∧ y0 ∈ curvedTriangle G y1 r1 s1 := Iff.rfl

theorem precOrder.sameSide {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y0 y1 : ℝ × ℝ}
    (h : precOrder G y0 y1) :
    (IsAbove G y0 ∧ IsAbove G y1) ∨ (IsBelow G y0 ∧ IsBelow G y1) := by
  rcases h with ⟨hy0, hy1, r1, _, s1, _, _, _, hmem⟩
  rcases isAbove_or_isBelow_of_not_mem hG hy1.2 with ha1 | hb1
  · exact Or.inl ⟨((mem_curvedTriangle_iff_of_isAbove ha1).1 hmem).1.resolve_right hy0.2, ha1⟩
  · exact Or.inr ⟨((mem_curvedTriangle_iff_of_isBelow hb1).1 hmem).1.resolve_right hy0.2, hb1⟩

theorem precOrder_neg_preimage_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (y0 y1 : ℝ × ℝ) : precOrder ((fun x ↦ -x) ⁻¹' G) (-y0) (-y1) ↔ precOrder G y0 y1 := by
  have fwd : ∀ (H : Set (ℝ × ℝ)), IsMaximalMonotoneSet H → ∀ a b : ℝ × ℝ,
      precOrder H a b → precOrder ((fun x ↦ -x) ⁻¹' H) (-a) (-b) :=
    fun H hH a b ⟨ha, hb, r, hr, s, hs, h1, h2, hm⟩ ↦
      ⟨mem_domArg_sdiff_neg_preimage ha, mem_domArg_sdiff_neg_preimage hb, -s, neg_ArgG hs, -r,
        neg_ArgG hr, by simp [h1], by simp [h2],
        (mem_curvedTriangle_neg_preimage_iff hH b r s a).1 hm⟩
  refine ⟨fun h ↦ ?_, fwd G hG y0 y1⟩
  have heq : (fun x : ℝ × ℝ ↦ -x) ⁻¹' ((fun x : ℝ × ℝ ↦ -x) ⁻¹' G) = G := by ext x; simp
  have hres := fwd _ (isMaximalMonotoneSet_neg_preimage hG) _ _ h
  rw [heq, neg_neg, neg_neg] at hres
  exact hres

theorem precOrder_refl {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ}
    (hy : y ∈ domArg G \ G) : precOrder G y y :=
  let ⟨r, hr⟩ := mem_domArg_iff.1 hy.1
  ⟨hy, hy, r, hr, r, hr, le_rfl, le_rfl, mem_curvedTriangle_self hG hy.2 r r⟩

theorem precOrder_trans {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y0 y1 y2 : ℝ × ℝ}
    (h01 : precOrder G y0 y1) (h12 : precOrder G y1 y2) : precOrder G y0 y2 := by
  rcases eq_or_ne y1 y2 with rfl | hne; · exact h01
  rcases h01 with ⟨hy0, hy1, r1, hr1, s1, hs1, h1, h2, hm0⟩
  rcases h12 with ⟨_, hy2, r2, hr2, s2, hs2, h3, h4, hm1⟩
  exact ⟨hy0, hy2, r2, hr2, s2, hs2, h3, h4,
    (lemma_26_a hG hy1 hy2 hne hr1 hs1 ⟨h1, h2⟩ hr2 hs2 ⟨h3, h4⟩ hm1).2.2 hm0⟩

theorem precOrder_antisymm {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y0 y1 : ℝ × ℝ}
    (h01 : precOrder G y0 y1) (h10 : precOrder G y1 y0) : y0 = y1 := by
  wlog ha : IsAbove G y0 ∧ IsAbove G y1 generalizing G y0 y1
  · have hb := h01.sameSide hG |>.resolve_left ha
    exact neg_inj.1 (this (isMaximalMonotoneSet_neg_preimage hG)
      ((precOrder_neg_preimage_iff hG y0 y1).2 h01) ((precOrder_neg_preimage_iff hG y1 y0).2 h10)
      ⟨(isAbove_neg_preimage_iff hG y0).2 hb.1, (isAbove_neg_preimage_iff hG y1).2 hb.2⟩)
  by_contra hne
  rcases h01 with ⟨_, hy1, r1, hr1, s1, hs1, _, _, hm0⟩
  rcases h10 with ⟨_, hy0, r0, hr0, s0, hs0, _, _, hm1⟩
  have hlt1 := (isAbove_of_mem_curvedTriangle_ne hG hy1 ha.2 hr1 hs1 hm0 hne).1
  have hlt2 := (isAbove_of_mem_curvedTriangle_ne hG hy0 ha.1 hr0 hs0 hm1 (Ne.symm hne)).1
  linarith

/-- Order interval $D(y^0, y^1) = \{y \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G \mid
y^0 \prec y \prec y^1\}$. -/
def DInterval (G : Set (ℝ × ℝ)) (y0 y1 : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {y ∈ domArg G \ G | precOrder G y0 y ∧ precOrder G y y1}

theorem DInterval_def (G : Set (ℝ × ℝ)) (y0 y1 : ℝ × ℝ) :
    DInterval G y0 y1 = {y ∈ domArg G \ G | precOrder G y0 y ∧ precOrder G y y1} := (rfl)

@[simp] theorem mem_DInterval_iff {G : Set (ℝ × ℝ)} {y0 y1 y : ℝ × ℝ} :
    y ∈ DInterval G y0 y1 ↔ y ∈ domArg G \ G ∧ precOrder G y0 y ∧ precOrder G y y1 := Iff.rfl

theorem DInterval_subset_domArg_sdiff (G : Set (ℝ × ℝ)) (y0 y1 : ℝ × ℝ) :
    DInterval G y0 y1 ⊆ domArg G \ G := fun _ hy ↦ hy.1

theorem precOrder_total_on_DInterval {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 y z : ℝ × ℝ} (hy : y ∈ DInterval G y0 y1) (hz : z ∈ DInterval G y0 y1) :
    precOrder G y z ∨ precOrder G z y := by
  rcases eq_or_ne y z with rfl | hne; · exact Or.inl (precOrder_refl hG hy.1)
  rcases hy.2.1 with ⟨hy0, hy', ry, hry, sy, hsy, hrsy1, hrsy2, hm_y0y⟩
  rcases hz.2.1 with ⟨_, hz', rz, hrz, sz, hsz, hrsz1, hrsz2, hm_y0z⟩
  by_cases hyz : y ∈ curvedTriangle G z rz sz
  · exact Or.inl ⟨hy', hz', rz, hrz, sz, hsz, hrsz1, hrsz2, hyz⟩
  by_cases hzy : z ∈ curvedTriangle G y ry sy
  · exact Or.inr ⟨hz', hy', ry, hry, sy, hsy, hrsy1, hrsy2, hzy⟩
  have hside : (IsAbove G y ∧ IsAbove G z) ∨ (IsBelow G y ∧ IsBelow G z) := by
    rcases hy.2.1.sameSide hG with ⟨ha0, hay⟩ | ⟨hb0, hby⟩ <;>
      rcases hz.2.1.sameSide hG with ⟨ha0', haz⟩ | ⟨hb0', hbz⟩ <;>
      first | exact Or.inl ⟨hay, haz⟩ | exact Or.inr ⟨hby, hbz⟩ |
        exact absurd hb0' ha0.not_isBelow | exact absurd hb0 ha0'.not_isBelow
  have hbad := (lemma_26_b hG hy' hz' hne hry hsy ⟨hrsy1, hrsy2⟩ hrz hsz ⟨hrsz1, hrsz2⟩
    hside hyz hzy).2 y0 ⟨hm_y0y, hm_y0z⟩
  rcases hbad with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact absurd (mem_ArgG_iff.1 hrz).1 hy0.2
  · exact absurd (mem_ArgG_iff.1 hsz).1 hy0.2

end Papers.arxiv_1906_03309
