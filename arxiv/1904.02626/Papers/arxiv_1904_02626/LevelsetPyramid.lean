module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_1904_02626.LevelsetSweep

/-!
# Grid-Level Barcode Readouts, Shrinking-Box Multiplicities, and Grid Independence

This module translates the `topStaircase` homological dimension readouts into the four grid-level
CSKM barcode multisets, identifies their multiplicities with `bhDelta` and `bhGamma` via shrinking
boxes, and proves that all four barcode multisets are independent of the choice of critical grid
(`arXiv:1904.02626v2`).

## Main declarations

* `bhFDim_eq_gridBarcodes`, `bhFDim_eq_gridClosedBarcodes_of_le`,
  `bhTDim_eq_gridClosedOpenBarcodes_of_le`, `bhTDim_eq_gridOpenClosedBarcodes_of_ge`,
  `finrank_sublevel_eq_gridBarcodes`, `finrank_bhSublevelImage_eq_gridBarcodes`,
  `finrank_superlevel_eq_gridBarcodes`, `finrank_bhSuperlevelImage_eq_gridBarcodes`: grid-level
  formulas for `bhFDim`, `bhTDim`, and sublevel/superlevel homology and image dimensions.
* `bhDelta_eq_count_gridClosedBarcodes_of_le`, `bhDelta_eq_count_gridOpenBarcodes_of_gt`,
  `bhGamma_eq_count_gridClosedOpenBarcodes_of_lt`,
  `bhGamma_eq_count_gridOpenClosedBarcodes_of_gt`: shrinking-box stabilization identities.
* `gridClosedBarcodes_eq_of_isCriticalGrid`, `gridOpenBarcodes_eq_of_isCriticalGrid`,
  `gridClosedOpenBarcodes_eq_of_isCriticalGrid`, `gridOpenClosedBarcodes_eq_of_isCriticalGrid`:
  independence of the four barcode multisets from the choice of critical grid.

## Source correspondence

* `arXiv:1904.02626v2`, Section 2 (`main.tex`, lines 182–348):
  grid-level Equations `(6)`–`(13)` and sublevel/superlevel homological dimension formulas, plus
  critical-grid independence.
* Note on Subsection 2.2 (`main.tex` lines 306–310, 334, 345): Equation `(6)` uses strict bounds
  $b < l(I) < r(I) < a$ instead of $b \le l(I) < r(I) \le a$, while Equations `(11)` and `(13)`
  print $\mathcal{B}^o_{r - 1}$ in place of $\mathcal{B}^{c,o}_r$ and $\mathcal{B}^{o,c}_r$; see
  `Counterexamples.lean` and `README.md`.
-/

public noncomputable section

namespace Papers.arxiv_1904_02626

universe u

/-! ### 2. Translating `topStaircase` readouts to the four grid CSKM barcode multisets -/

section GridDimensions

private def closedMap {m : ℕ} (ij : Fin (m + 1) × Fin (m + 1)) :
    Fin (2 * m + 3) × Fin (2 * m + 3) :=
  (⟨ij.1.val + 1, by omega⟩, ⟨m + 1 + ij.2.val, by omega⟩)

private def openMap {m : ℕ} (ij : Fin (m + 1) × Fin (m + 1)) :
    Fin (2 * m + 3) × Fin (2 * m + 3) :=
  (⟨ij.2.val + 1, by omega⟩, ⟨m + 1 + ij.1.val, by omega⟩)

private def closedOpenMap {m : ℕ} (ij : Fin (m + 1) × Fin (m + 1)) :
    Fin (2 * m + 3) × Fin (2 * m + 3) :=
  (⟨ij.1.val + 1, by omega⟩, ⟨ij.2.val, by omega⟩)

private def openClosedMap {m : ℕ} (ij : Fin (m + 1) × Fin (m + 1)) :
    Fin (2 * m + 3) × Fin (2 * m + 3) :=
  (⟨m + 2 + ij.1.val, by omega⟩, ⟨m + 1 + ij.2.val, by omega⟩)

private lemma topStaircase_card_filter {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (r : ℤ) (Q : Fin (2 * m + 3) × Fin (2 * m + 3) → Prop) [DecidablePred Q] :
    ((zigzagBarcode (topStaircase m).dir
        (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter Q).card =
      ((gridClosedBarcodes k f s hg.strictMono r).filter
          (fun p ↦ ∃ ij : Fin (m + 1) × Fin (m + 1), ij.1 ≤ ij.2 ∧ (s ij.1, s ij.2) = p ∧
            Q (closedMap ij))).card +
      ((gridOpenBarcodes k f s hg.strictMono (r - 1)).filter
          (fun p ↦ ∃ ij : Fin (m + 1) × Fin (m + 1), ij.1 < ij.2 ∧ (s ij.1, s ij.2) = p ∧
            Q (openMap ij))).card +
      ((gridClosedOpenBarcodes k f s hg.strictMono r).filter
          (fun p ↦ ∃ ij : Fin (m + 1) × Fin (m + 1), ij.1 < ij.2 ∧ (s ij.1, s ij.2) = p ∧
            Q (closedOpenMap ij))).card +
      ((gridOpenClosedBarcodes k f s hg.strictMono r).filter
          (fun p ↦ ∃ ij : Fin (m + 1) × Fin (m + 1), ij.1 < ij.2 ∧ (s ij.1, s ij.2) = p ∧
            Q (openClosedMap ij))).card := by
  classical
  let B := zigzagBarcode (topStaircase m).dir
    (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)
  let U : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ ×ˢ Finset.univ
  let S₁ := (U.filter (fun ij ↦ ij.1 ≤ ij.2 ∧ Q (closedMap ij))).image closedMap
  let S₂ := (U.filter (fun ij ↦ ij.1 < ij.2 ∧ Q (openMap ij))).image openMap
  let S₃ := (U.filter (fun ij ↦ ij.1 < ij.2 ∧ Q (closedOpenMap ij))).image closedOpenMap
  let S₄ := (U.filter (fun ij ↦ ij.1 < ij.2 ∧ Q (openClosedMap ij))).image openClosedMap
  have hS12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun pq hp1 hp2 ↦ by
    rcases Finset.mem_image.mp hp1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, hb, h⟩
    have ha' : a.1.val ≤ a.2.val := (Finset.mem_filter.mp ha).2.1
    have hb' : b.1.val < b.2.val := (Finset.mem_filter.mp hb).2.1
    have h1 := congrArg (fun p ↦ p.1.val) h; have h2 := congrArg (fun p ↦ p.2.val) h
    dsimp [closedMap, openMap] at h1 h2; omega
  have hS13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun pq hp1 hp3 ↦ by
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp3 with ⟨b, _, h⟩
    have h2 := congrArg (fun p ↦ p.2.val) h; have hlt := b.2.isLt
    dsimp [closedMap, closedOpenMap] at h2; omega
  have hS14 : Disjoint S₁ S₄ := Finset.disjoint_left.mpr fun pq hp1 hp4 ↦ by
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp4 with ⟨b, _, h⟩
    have h1 := congrArg (fun p ↦ p.1.val) h; have hlt := a.1.isLt
    dsimp [closedMap, openClosedMap] at h1; omega
  have hS23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun pq hp2 hp3 ↦ by
    rcases Finset.mem_image.mp hp2 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp3 with ⟨b, _, h⟩
    have h2 := congrArg (fun p ↦ p.2.val) h; have hlt := b.2.isLt
    dsimp [openMap, closedOpenMap] at h2; omega
  have hS24 : Disjoint S₂ S₄ := Finset.disjoint_left.mpr fun pq hp2 hp4 ↦ by
    rcases Finset.mem_image.mp hp2 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp4 with ⟨b, _, h⟩
    have h1 := congrArg (fun p ↦ p.1.val) h; have hlt := a.2.isLt
    dsimp [openMap, openClosedMap] at h1; omega
  have hS34 : Disjoint S₃ S₄ := Finset.disjoint_left.mpr fun pq hp3 hp4 ↦ by
    rcases Finset.mem_image.mp hp3 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp4 with ⟨b, _, h⟩
    have h1 := congrArg (fun p ↦ p.1.val) h; have hlt := a.1.isLt
    dsimp [closedOpenMap, openClosedMap] at h1; omega
  have hsum_card : (B.filter Q).card = ∑ pq ∈ S₁ ∪ S₂ ∪ S₃ ∪ S₄, B.count pq := by
    have hto : ∑ pq ∈ (B.filter Q).toFinset, (B.filter Q).count pq = (B.filter Q).card := by simp
    rw [← hto]
    have hle : (B.filter Q).toFinset ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := fun pq hpq ↦ by
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at hpq
      rcases mem_topStaircase_cases hg r hpq.1 with
        ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij, hpq.2⟩, rfl⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij, hpq.2⟩, rfl⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij, hpq.2⟩, rfl⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij, hpq.2⟩, rfl⟩)
    rw [Finset.sum_subset hle fun pq _ hnot ↦ by
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at hnot
      by_cases hQ : Q pq
      · rw [Multiset.count_filter_of_pos hQ, Multiset.count_eq_zero]; exact fun hm ↦ hnot ⟨hm, hQ⟩
      · rw [Multiset.count_filter_of_neg hQ]]
    refine Finset.sum_congr rfl fun pq hpq ↦ Multiset.count_filter_of_pos ?_
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at hpq
    rcases hpq with ((hpq | hpq) | hpq) | hpq <;>
      rcases Finset.mem_image.mp hpq with ⟨ij, hij, rfl⟩ <;> exact (Finset.mem_filter.mp hij).2.2
  rw [hsum_card, Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hS14, hS24⟩, hS34⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hS13, hS23⟩), Finset.sum_union hS12]
  have hfg : ∀ (P : Fin (m + 1) × Fin (m + 1) → Prop) [DecidablePred P]
      (g : Fin (m + 1) × Fin (m + 1) → Fin (2 * m + 3) × Fin (2 * m + 3)),
      Function.Injective g →
      ∀ (M : Multiset (ℝ × ℝ)) (W : Fin (m + 1) × Fin (m + 1) → ℕ)
        [DecidablePred (fun ij : Fin (m + 1) × Fin (m + 1) ↦ P ij ∧ Q (g ij))]
        [DecidablePred (fun ij : Fin (m + 1) × Fin (m + 1) ↦
          P ij ∧ ∃ ij', P ij' ∧ (s ij'.1, s ij'.2) = (s ij.1, s ij.2) ∧ Q (g ij'))],
      (M.filter (fun p ↦ ∃ ij, P ij ∧ (s ij.1, s ij.2) = p ∧ Q (g ij))).card =
        ∑ ij ∈ U.filter (fun ij ↦ P ij ∧ ∃ ij', P ij' ∧ (s ij'.1, s ij'.2) = (s ij.1, s ij.2) ∧
          Q (g ij')), W ij →
      (∀ ij, P ij → B.count (g ij) = W ij) →
      ∑ pq ∈ (U.filter (fun ij ↦ P ij ∧ Q (g ij))).image g, B.count pq =
        (M.filter (fun p ↦ ∃ ij, P ij ∧ (s ij.1, s ij.2) = p ∧ Q (g ij))).card := by
    intro P _ g hginj M W _ _ hcard hcount
    rw [Finset.sum_image (fun a _ b _ h ↦ hginj h), hcard]
    refine Finset.sum_congr (by
      ext ij
      simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hij, hQ⟩ ↦ ⟨hij, ij, hij, rfl, hQ⟩, fun ⟨hij, ij', hij', heq, hQ⟩ ↦ ?_⟩
      have heq_ij : ij' = ij := Prod.ext (hg.strictMono.injective (congrArg Prod.fst heq))
        (hg.strictMono.injective (congrArg Prod.snd heq))
      exact ⟨hij, heq_ij ▸ hQ⟩) fun ij hij ↦ hcount ij (Finset.mem_filter.mp hij).2.1
  have hc1 := hfg (fun ij ↦ ij.1 ≤ ij.2) closedMap
    (fun a b h ↦ Prod.ext
      (Fin.ext (by have := congrArg (fun p ↦ p.1.val) h; dsimp [closedMap] at this; omega))
      (Fin.ext (by have := congrArg (fun p ↦ p.2.val) h; dsimp [closedMap] at this; omega)))
    (gridClosedBarcodes k f s hg.strictMono r) _
    (by convert card_filter_gridClosedBarcodes k f s hg.strictMono r _)
    (fun ij hij ↦ by
      dsimp [B, closedMap]
      rw [topStaircase_count_closed hf hg r hij,
        count_gridClosedBarcodes_grid k f s hg.strictMono r ij.1 ij.2, ite_eq_left hij])
  have hc2 := hfg (fun ij ↦ ij.1 < ij.2) openMap
    (fun a b h ↦ Prod.ext
      (Fin.ext (by have := congrArg (fun p ↦ p.2.val) h; dsimp [openMap] at this; omega))
      (Fin.ext (by have := congrArg (fun p ↦ p.1.val) h; dsimp [openMap] at this; omega)))
    (gridOpenBarcodes k f s hg.strictMono (r - 1)) _
    (by convert card_filter_gridOpenBarcodes k f s hg.strictMono (r - 1) _)
    (fun ij hij ↦ by
      dsimp [B, openMap]
      rw [topStaircase_count_open hf hg r hij,
        count_gridOpenBarcodes_grid k f s hg.strictMono (r - 1) ij.1 ij.2, ite_eq_left hij])
  have hc3 := hfg (fun ij ↦ ij.1 < ij.2) closedOpenMap
    (fun a b h ↦ Prod.ext
      (Fin.ext (by have := congrArg (fun p ↦ p.1.val) h; dsimp [closedOpenMap] at this; omega))
      (Fin.ext (by have := congrArg (fun p ↦ p.2.val) h; dsimp [closedOpenMap] at this; omega)))
    (gridClosedOpenBarcodes k f s hg.strictMono r) _
    (by convert card_filter_gridClosedOpenBarcodes k f s hg.strictMono r _)
    (fun ij hij ↦ by
      dsimp [B, closedOpenMap]
      rw [topStaircase_count_closedOpen hf hg r hij,
        count_gridClosedOpenBarcodes_grid k f s hg.strictMono r ij.1 ij.2, ite_eq_left hij])
  have hc4 := hfg (fun ij ↦ ij.1 < ij.2) openClosedMap
    (fun a b h ↦ Prod.ext
      (Fin.ext (by have := congrArg (fun p ↦ p.1.val) h; dsimp [openClosedMap] at this; omega))
      (Fin.ext (by have := congrArg (fun p ↦ p.2.val) h; dsimp [openClosedMap] at this; omega)))
    (gridOpenClosedBarcodes k f s hg.strictMono r) _
    (by convert card_filter_gridOpenClosedBarcodes k f s hg.strictMono r _)
    (fun ij hij ↦ by
      dsimp [B, openClosedMap]
      rw [topStaircase_count_openClosed hf hg r hij,
        count_gridOpenClosedBarcodes_grid k f s hg.strictMono r ij.1 ij.2, ite_eq_left hij])
  dsimp only [S₁, S₂, S₃, S₄]
  rw [hc1, hc2, hc3, hc4]

private lemma topStaircase_card_filter_grid {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ)
    (Q : Fin (2 * m + 3) × Fin (2 * m + 3) → Prop) [DecidablePred Q]
    (Qc Qo Qco Qoc : ℝ × ℝ → Prop)
    [DecidablePred Qc] [DecidablePred Qo] [DecidablePred Qco] [DecidablePred Qoc]
    (hc : ∀ i j : Fin (m + 1), i ≤ j → (Q (closedMap (i, j)) ↔ Qc (s i, s j)))
    (ho : ∀ i j : Fin (m + 1), i < j → (Q (openMap (i, j)) ↔ Qo (s i, s j)))
    (hco : ∀ i j : Fin (m + 1), i < j → (Q (closedOpenMap (i, j)) ↔ Qco (s i, s j)))
    (hoc : ∀ i j : Fin (m + 1), i < j → (Q (openClosedMap (i, j)) ↔ Qoc (s i, s j))) :
    ((zigzagBarcode (topStaircase m).dir
        (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter Q).card =
      ((gridClosedBarcodes k f s hg.strictMono r).filter Qc).card +
      ((gridOpenBarcodes k f s hg.strictMono (r - 1)).filter Qo).card +
      ((gridClosedOpenBarcodes k f s hg.strictMono r).filter Qco).card +
      ((gridOpenClosedBarcodes k f s hg.strictMono r).filter Qoc).card := by
  classical
  have hcongr : ∀ (P : Fin (m + 1) × Fin (m + 1) → Prop) [DecidablePred P]
      (g : Fin (m + 1) × Fin (m + 1) → Fin (2 * m + 3) × Fin (2 * m + 3))
      (Q' : ℝ × ℝ → Prop) [DecidablePred Q']
      (M : Multiset (ℝ × ℝ)) (W : Fin (m + 1) × Fin (m + 1) → ℕ)
      [DecidablePred (fun ij : Fin (m + 1) × Fin (m + 1) ↦
        P ij ∧ ∃ ij', P ij' ∧ (s ij'.1, s ij'.2) = (s ij.1, s ij.2) ∧ Q (g ij'))]
      [DecidablePred (fun ij : Fin (m + 1) × Fin (m + 1) ↦ P ij ∧ Q' (s ij.1, s ij.2))],
      (M.filter (fun p ↦ ∃ ij, P ij ∧ (s ij.1, s ij.2) = p ∧ Q (g ij))).card =
        ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij ↦
          P ij ∧ ∃ ij', P ij' ∧ (s ij'.1, s ij'.2) = (s ij.1, s ij.2) ∧ Q (g ij')), W ij →
      (M.filter Q').card =
        ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij ↦ P ij ∧ Q' (s ij.1, s ij.2)), W ij →
      (∀ i j, P (i, j) → (Q (g (i, j)) ↔ Q' (s i, s j))) →
      (M.filter (fun p ↦ ∃ ij, P ij ∧ (s ij.1, s ij.2) = p ∧ Q (g ij))).card =
        (M.filter Q').card := by
    intro P _ g Q' _ M W _ _ hc1 hc2 hiff
    rw [hc1, hc2]
    refine Finset.sum_congr (Finset.filter_congr fun ij _ ↦ ?_) fun _ _ ↦ rfl
    simp only [and_congr_right_iff]; intro hij
    refine ⟨fun ⟨ij', hij', heq, hQ⟩ ↦ ?_, fun hQ' ↦ ⟨ij, hij, rfl, (hiff ij.1 ij.2 hij).mpr hQ'⟩⟩
    have heq_ij : ij' = ij := Prod.ext (hg.strictMono.injective (congrArg Prod.fst heq))
      (hg.strictMono.injective (congrArg Prod.snd heq))
    exact (hiff ij.1 ij.2 hij).mp (heq_ij ▸ hQ)
  rw [topStaircase_card_filter hf hg r Q]
  have e1 := hcongr (fun ij ↦ ij.1 ≤ ij.2) closedMap Qc
    (gridClosedBarcodes k f s hg.strictMono r) _
    (by convert card_filter_gridClosedBarcodes k f s hg.strictMono r _)
    (by convert card_filter_gridClosedBarcodes k f s hg.strictMono r Qc) hc
  have e2 := hcongr (fun ij ↦ ij.1 < ij.2) openMap Qo
    (gridOpenBarcodes k f s hg.strictMono (r - 1)) _
    (by convert card_filter_gridOpenBarcodes k f s hg.strictMono (r - 1) _)
    (by convert card_filter_gridOpenBarcodes k f s hg.strictMono (r - 1) Qo) ho
  have e3 := hcongr (fun ij ↦ ij.1 < ij.2) closedOpenMap Qco
    (gridClosedOpenBarcodes k f s hg.strictMono r) _
    (by convert card_filter_gridClosedOpenBarcodes k f s hg.strictMono r _)
    (by convert card_filter_gridClosedOpenBarcodes k f s hg.strictMono r Qco) hco
  have e4 := hcongr (fun ij ↦ ij.1 < ij.2) openClosedMap Qoc
    (gridOpenClosedBarcodes k f s hg.strictMono r) _
    (by convert card_filter_gridOpenClosedBarcodes k f s hg.strictMono r _)
    (by convert card_filter_gridOpenClosedBarcodes k f s hg.strictMono r Qoc) hoc
  rw [e1, e2, e3, e4]

private lemma closed_le_sublevel {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (i : Fin (m + 1)) (a : ℝ) : i.val + 1 ≤ (sublevelBandIdx s a).val ↔ s i ≤ a := by
  simpa [Fin.le_def, Fin.val_succ] using succ_le_sublevelBandIdx_iff hs i a

private lemma sublevel_lt_closed {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (j : Fin (m + 1)) (a : ℝ) : (sublevelBandIdx s a).val ≤ j.val ↔ a < s j := by
  simpa [Fin.le_def, Fin.val_castSucc] using sublevelBandIdx_le_castSucc_iff hs j a

private lemma superlevel_le_closed {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (b : ℝ) (j : Fin (m + 1)) : (superlevelBandIdx s b).val ≤ j.val ↔ b ≤ s j := by
  simpa [Fin.le_def, Fin.val_castSucc] using superlevelBandIdx_le_castSucc_iff hs j b

private lemma lt_superlevel_closed {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (b : ℝ) (i : Fin (m + 1)) : i.val + 1 ≤ (superlevelBandIdx s b).val ↔ s i < b := by
  simpa [Fin.le_def, Fin.val_succ] using succ_le_superlevelBandIdx_iff hs i b

/-- Under a critical grid `s` of a continuous function `f`, `bhFDim f k r a b` splits as the sum
of grid closed degree-`r` bars `[c, d]` with `c ≤ a` and `b ≤ d` plus grid open degree-`(r - 1)`
bars `(c, d)` with `b ≤ c < d ≤ a`. -/
theorem bhFDim_eq_gridBarcodes {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (r : ℤ) (a b : ℝ) :
    bhFDim f k r a b =
      ((gridClosedBarcodes k f s hg.strictMono r).filter (fun p ↦ p.1 ≤ a ∧ b ≤ p.2)).card +
        ((gridOpenBarcodes k f s hg.strictMono (r - 1)).filter
          (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a)).card := by
  classical
  rw [bhFDim_eq_topZigzagBarcode hg r a b, topStaircase_card_filter_grid hf hg r _
    (fun p ↦ p.1 ≤ a ∧ b ≤ p.2) (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a) (fun _ ↦ False) (fun _ ↦ False)]
  · simp
  · intro i j _
    change (i.val + 1 ≤ (sublevelBandIdx s a).val ∧
      m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + j.val) ↔ s i ≤ a ∧ b ≤ s j
    simp [closed_le_sublevel hg.strictMono, superlevel_le_closed hg.strictMono]
  · intro i j _
    change (j.val + 1 ≤ (sublevelBandIdx s a).val ∧
      m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + i.val) ↔ b ≤ s i ∧ s j ≤ a
    simp [closed_le_sublevel hg.strictMono, superlevel_le_closed hg.strictMono, and_comm]
  · intro i j _
    change (i.val + 1 ≤ (sublevelBandIdx s a).val ∧
      m + 1 + (superlevelBandIdx s b).val ≤ j.val) ↔ False
    have hj := j.isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (m + 2 + i.val ≤ (sublevelBandIdx s a).val ∧
      m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + j.val) ↔ False
    have hsub := (sublevelBandIdx s a).isLt; exact iff_of_false (fun h ↦ by omega) id

/-- Above and on the diagonal (`a ≤ b`), `bhFDim f k r a b` counts only grid closed degree-`r`
bars `[c, d]` with `c ≤ a` and `b ≤ d`. -/
theorem bhFDim_eq_gridClosedBarcodes_of_le {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhFDim f k r a b =
      ((gridClosedBarcodes k f s hg.strictMono r).filter (fun p ↦ p.1 ≤ a ∧ b ≤ p.2)).card := by
  classical
  rw [bhFDim_eq_gridBarcodes hf hg r a b]
  have hnil : (gridOpenBarcodes k f s hg.strictMono (r - 1)).filter
      (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a) = 0 := by
    rw [Multiset.filter_eq_nil]; intro p hp ⟨hb1, ha2⟩
    rw [gridOpenBarcodes_def] at hp; obtain ⟨ij, hij, hm⟩ := Multiset.mem_sum.mp hp
    have hij_lt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    rw [(Multiset.mem_replicate.mp hm).2] at hb1 ha2
    exact not_lt_of_ge (ha2.trans (hab.trans hb1)) (hg.strictMono hij_lt)
  rw [hnil, Multiset.card_zero, add_zero]

/-- Above and on the diagonal (`a ≤ b`), `bhTDim f k r a b` equals the number of grid closed-open
degree-`r` bars `[c, d)` satisfying `c ≤ a < d ≤ b`. -/
theorem bhTDim_eq_gridClosedOpenBarcodes_of_le {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhTDim f k r a b =
      ((gridClosedOpenBarcodes k f s hg.strictMono r).filter
        (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ b)).card := by
  classical
  rw [bhTDim_eq_topZigzagBarcode_of_le hg r hab, topStaircase_card_filter_grid hf hg r _
    (fun _ ↦ False) (fun _ ↦ False) (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ b) (fun _ ↦ False)]
  · simp
  · intro i j _
    change (i.val + 1 ≤ (sublevelBandIdx s a).val ∧ (sublevelBandIdx s a).val ≤ m + 1 + j.val ∧
      m + 1 + j.val < (sublevelBandIdx s b).val) ↔ False
    have hsub := (sublevelBandIdx s b).isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (j.val + 1 ≤ (sublevelBandIdx s a).val ∧ (sublevelBandIdx s a).val ≤ m + 1 + i.val ∧
      m + 1 + i.val < (sublevelBandIdx s b).val) ↔ False
    have hsub := (sublevelBandIdx s b).isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (i.val + 1 ≤ (sublevelBandIdx s a).val ∧ (sublevelBandIdx s a).val ≤ j.val ∧
      j.val < (sublevelBandIdx s b).val) ↔ s i ≤ a ∧ a < s j ∧ s j ≤ b
    have hlt_iff : j.val < (sublevelBandIdx s b).val ↔ s j ≤ b := by
      rw [← closed_le_sublevel hg.strictMono j b]; omega
    simp [closed_le_sublevel hg.strictMono, sublevel_lt_closed hg.strictMono, hlt_iff]
  · intro i j _
    change (m + 2 + i.val ≤ (sublevelBandIdx s a).val ∧
      (sublevelBandIdx s a).val ≤ m + 1 + j.val ∧
      m + 1 + j.val < (sublevelBandIdx s b).val) ↔ False
    have hsub := (sublevelBandIdx s b).isLt; exact iff_of_false (fun h ↦ by omega) id

/-- Below and on the diagonal (`b ≤ a`), `bhTDim f k r a b` equals the number of grid open-closed
degree-`r` bars `(c, d]` satisfying `b ≤ c < a ≤ d`. -/
theorem bhTDim_eq_gridOpenClosedBarcodes_of_ge {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hba : b ≤ a) :
    bhTDim f k r a b =
      ((gridOpenClosedBarcodes k f s hg.strictMono r).filter
        (fun p ↦ b ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2)).card := by
  classical
  rw [bhTDim_eq_topZigzagBarcode_of_ge hg r hba, topStaircase_card_filter_grid hf hg r _
    (fun _ ↦ False) (fun _ ↦ False) (fun _ ↦ False) (fun p ↦ b ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2)]
  · simp
  · intro i j _
    change (m + 1 + (superlevelBandIdx s b).val < i.val + 1 ∧
      i.val + 1 ≤ m + 1 + (superlevelBandIdx s a).val ∧
      m + 1 + (superlevelBandIdx s a).val ≤ m + 1 + j.val) ↔ False
    have hi := i.isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (m + 1 + (superlevelBandIdx s b).val < j.val + 1 ∧
      j.val + 1 ≤ m + 1 + (superlevelBandIdx s a).val ∧
      m + 1 + (superlevelBandIdx s a).val ≤ m + 1 + i.val) ↔ False
    have hj := j.isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (m + 1 + (superlevelBandIdx s b).val < i.val + 1 ∧
      i.val + 1 ≤ m + 1 + (superlevelBandIdx s a).val ∧
      m + 1 + (superlevelBandIdx s a).val ≤ j.val) ↔ False
    have hi := i.isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (m + 1 + (superlevelBandIdx s b).val < m + 2 + i.val ∧
      m + 2 + i.val ≤ m + 1 + (superlevelBandIdx s a).val ∧
      m + 1 + (superlevelBandIdx s a).val ≤ m + 1 + j.val) ↔ b ≤ s i ∧ s i < a ∧ a ≤ s j
    have h1 := superlevel_le_closed hg.strictMono b i
    have h2 := lt_superlevel_closed hg.strictMono a i
    have h3 := superlevel_le_closed hg.strictMono a j
    exact ⟨fun ⟨a1, a2, a3⟩ ↦ ⟨h1.mp (by omega), h2.mp (by omega), h3.mp (by omega)⟩,
      fun ⟨a1, a2, a3⟩ ↦ have b1 := h1.mpr a1; have b2 := h2.mpr a2; have b3 := h3.mpr a3; by omega⟩

/-- Under a critical grid `s` of a continuous function `f`, `finrank` of `H_r(f⁻¹(-∞, a]; k)`
equals the sum of counts of grid closed bars `[c, d]` (`c ≤ a`), grid closed-open bars `[c, d)`
(`c ≤ a < d`), and grid open bars `(c, d)` (`d ≤ a`, degree `r - 1`). -/
theorem finrank_sublevel_eq_gridBarcodes {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) (a : ℝ) :
    Module.finrank k (zSingularHomology k ↥(sublevelSet f a) r) =
      ((gridClosedBarcodes k f s hg.strictMono r).filter (fun p ↦ p.1 ≤ a)).card +
        ((gridClosedOpenBarcodes k f s hg.strictMono r).filter
          (fun p ↦ p.1 ≤ a ∧ a < p.2)).card +
        ((gridOpenBarcodes k f s hg.strictMono (r - 1)).filter (fun p ↦ p.2 ≤ a)).card := by
  classical
  rw [finrank_sublevel_eq_topZigzagBarcode hg r a, topStaircase_card_filter_grid hf hg r _
    (fun p ↦ p.1 ≤ a) (fun p ↦ p.2 ≤ a) (fun p ↦ p.1 ≤ a ∧ a < p.2) (fun _ ↦ False)]
  · simp; omega
  · intro i j _
    change (i.val + 1 ≤ (sublevelBandIdx s a).val ∧ (sublevelBandIdx s a).val ≤ m + 1 + j.val) ↔
      s i ≤ a
    have hsub := (sublevelBandIdx s a).isLt; simp only [closed_le_sublevel hg.strictMono]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  · intro i j _
    change (j.val + 1 ≤ (sublevelBandIdx s a).val ∧ (sublevelBandIdx s a).val ≤ m + 1 + i.val) ↔
      s j ≤ a
    have hsub := (sublevelBandIdx s a).isLt; simp only [closed_le_sublevel hg.strictMono]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  · intro i j _
    change (i.val + 1 ≤ (sublevelBandIdx s a).val ∧ (sublevelBandIdx s a).val ≤ j.val) ↔
      s i ≤ a ∧ a < s j
    simp [closed_le_sublevel hg.strictMono, sublevel_lt_closed hg.strictMono]
  · intro i j _
    change (m + 2 + i.val ≤ (sublevelBandIdx s a).val ∧
      (sublevelBandIdx s a).val ≤ m + 1 + j.val) ↔ False
    have hsub := (sublevelBandIdx s a).isLt; exact iff_of_false (fun h ↦ by omega) id

/-- Under a critical grid `s` of a continuous function `f`, `finrank` of `bhSublevelImage f k r a`
equals the number of grid closed degree-`r` bars `[c, d]` with `c ≤ a` plus grid open
degree-`(r - 1)` bars `(c, d)` with `d ≤ a`. -/
theorem finrank_bhSublevelImage_eq_gridBarcodes {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) (a : ℝ) :
    Module.finrank k ↥(bhSublevelImage f k r a) =
      ((gridClosedBarcodes k f s hg.strictMono r).filter (fun p ↦ p.1 ≤ a)).card +
        ((gridOpenBarcodes k f s hg.strictMono (r - 1)).filter (fun p ↦ p.2 ≤ a)).card := by
  classical
  rw [finrank_bhSublevelImage_eq_topZigzagBarcode hg r a, topStaircase_card_filter_grid hf hg r _
    (fun p ↦ p.1 ≤ a) (fun p ↦ p.2 ≤ a) (fun _ ↦ False) (fun _ ↦ False)]
  · simp
  · intro i j _
    change (i.val + 1 ≤ (sublevelBandIdx s a).val ∧ m + 1 ≤ m + 1 + j.val) ↔ s i ≤ a
    simp only [closed_le_sublevel hg.strictMono]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  · intro i j _
    change (j.val + 1 ≤ (sublevelBandIdx s a).val ∧ m + 1 ≤ m + 1 + i.val) ↔ s j ≤ a
    simp only [closed_le_sublevel hg.strictMono]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  · intro i j _
    change (i.val + 1 ≤ (sublevelBandIdx s a).val ∧ m + 1 ≤ j.val) ↔ False
    have hj := j.isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (m + 2 + i.val ≤ (sublevelBandIdx s a).val ∧ m + 1 ≤ m + 1 + j.val) ↔ False
    have hsub := (sublevelBandIdx s a).isLt; exact iff_of_false (fun h ↦ by omega) id

/-- Under a critical grid `s` of a continuous function `f`, `finrank` of `H_r(f⁻¹[b, +∞); k)`
equals the sum of counts of grid closed bars `[c, d]` (`b ≤ d`), grid open-closed bars `(c, d]`
(`c < b ≤ d`), and grid open bars `(c, d)` (`b ≤ c`, degree `r - 1`). -/
theorem finrank_superlevel_eq_gridBarcodes {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) (b : ℝ) :
    Module.finrank k (zSingularHomology k ↥(superlevelSet f b) r) =
      ((gridClosedBarcodes k f s hg.strictMono r).filter (fun p ↦ b ≤ p.2)).card +
        ((gridOpenClosedBarcodes k f s hg.strictMono r).filter
          (fun p ↦ p.1 < b ∧ b ≤ p.2)).card +
        ((gridOpenBarcodes k f s hg.strictMono (r - 1)).filter (fun p ↦ b ≤ p.1)).card := by
  classical
  rw [finrank_superlevel_eq_topZigzagBarcode hg r b, topStaircase_card_filter_grid hf hg r _
    (fun p ↦ b ≤ p.2) (fun p ↦ b ≤ p.1) (fun _ ↦ False) (fun p ↦ p.1 < b ∧ b ≤ p.2)]
  · simp; omega
  · intro i j _
    change (i.val + 1 ≤ m + 1 + (superlevelBandIdx s b).val ∧
      m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + j.val) ↔ b ≤ s j
    have hi := i.isLt; simp only [Nat.add_le_add_iff_left, superlevel_le_closed hg.strictMono]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  · intro i j _
    change (j.val + 1 ≤ m + 1 + (superlevelBandIdx s b).val ∧
      m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + i.val) ↔ b ≤ s i
    have hj := j.isLt; simp only [Nat.add_le_add_iff_left, superlevel_le_closed hg.strictMono]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  · intro i j _
    change (i.val + 1 ≤ m + 1 + (superlevelBandIdx s b).val ∧
      m + 1 + (superlevelBandIdx s b).val ≤ j.val) ↔ False
    have hj := j.isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (m + 2 + i.val ≤ m + 1 + (superlevelBandIdx s b).val ∧
      m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + j.val) ↔ s i < b ∧ b ≤ s j
    have h1 : m + 2 + i.val ≤ m + 1 + (superlevelBandIdx s b).val ↔
        i.val + 1 ≤ (superlevelBandIdx s b).val := by omega
    rw [h1, Nat.add_le_add_iff_left, lt_superlevel_closed hg.strictMono,
      superlevel_le_closed hg.strictMono]

/-- Under a critical grid `s` of a continuous function `f`, `finrank` of `bhSuperlevelImage f k r b`
equals the number of grid closed degree-`r` bars `[c, d]` with `b ≤ d` plus grid open
degree-`(r - 1)` bars `(c, d)` with `b ≤ c`. -/
theorem finrank_bhSuperlevelImage_eq_gridBarcodes {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) (b : ℝ) :
    Module.finrank k ↥(bhSuperlevelImage f k r b) =
      ((gridClosedBarcodes k f s hg.strictMono r).filter (fun p ↦ b ≤ p.2)).card +
        ((gridOpenBarcodes k f s hg.strictMono (r - 1)).filter (fun p ↦ b ≤ p.1)).card := by
  classical
  rw [finrank_bhSuperlevelImage_eq_topZigzagBarcode hg r b, topStaircase_card_filter_grid hf hg r _
    (fun p ↦ b ≤ p.2) (fun p ↦ b ≤ p.1) (fun _ ↦ False) (fun _ ↦ False)]
  · simp
  · intro i j _
    change (i.val + 1 ≤ m + 1 ∧ m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + j.val) ↔ b ≤ s j
    have hi := i.isLt; simp only [Nat.add_le_add_iff_left, superlevel_le_closed hg.strictMono]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  · intro i j _
    change (j.val + 1 ≤ m + 1 ∧ m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + i.val) ↔ b ≤ s i
    have hj := j.isLt; simp only [Nat.add_le_add_iff_left, superlevel_le_closed hg.strictMono]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  · intro i j _
    change (i.val + 1 ≤ m + 1 ∧ m + 1 + (superlevelBandIdx s b).val ≤ j.val) ↔ False
    have hj := j.isLt; exact iff_of_false (fun h ↦ by omega) id
  · intro i j _
    change (m + 2 + i.val ≤ m + 1 ∧ m + 1 + (superlevelBandIdx s b).val ≤ m + 1 + j.val) ↔ False
    exact iff_of_false (fun h ↦ by omega) id

end GridDimensions

/-! ### 3. Shrinking-box identification (`bhDelta`, `bhGamma`) and grid independence -/

section GridIndependence

private lemma gridClosedBarcodes_fst_le_snd {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hs : StrictMono s) (r : ℤ)
    {p : ℝ × ℝ} (hp : p ∈ gridClosedBarcodes k f s hs r) : p.1 ≤ p.2 := by
  rw [gridClosedBarcodes_def] at hp; obtain ⟨ij, hij, hm⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hm).2]; exact hs.monotone (Finset.mem_filter.mp hij).2

private lemma gridOpenBarcodes_fst_lt_snd {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hs : StrictMono s) (r : ℤ)
    {p : ℝ × ℝ} (hp : p ∈ gridOpenBarcodes k f s hs r) : p.1 < p.2 := by
  rw [gridOpenBarcodes_def] at hp; obtain ⟨ij, hij, hm⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hm).2]; exact hs (Finset.mem_filter.mp hij).2

private lemma gridClosedOpenBarcodes_fst_lt_snd {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hs : StrictMono s) (r : ℤ)
    {p : ℝ × ℝ} (hp : p ∈ gridClosedOpenBarcodes k f s hs r) : p.1 < p.2 := by
  rw [gridClosedOpenBarcodes_def] at hp; obtain ⟨ij, hij, hm⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hm).2]; exact hs (Finset.mem_filter.mp hij).2

private lemma gridOpenClosedBarcodes_fst_lt_snd {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hs : StrictMono s) (r : ℤ)
    {p : ℝ × ℝ} (hp : p ∈ gridOpenClosedBarcodes k f s hs r) : p.1 < p.2 := by
  rw [gridOpenClosedBarcodes_def] at hp; obtain ⟨ij, hij, hm⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hm).2]; exact hs (Finset.mem_filter.mp hij).2

private lemma multiset_sdiff_card_eq {α : Type*} (M : Multiset α)
    (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hQP : ∀ x ∈ M, Q x → P x) (hR : ∀ x ∈ M, R x ↔ P x ∧ ¬ Q x) :
    ((M.filter P).card : ℤ) - (M.filter Q).card = (M.filter R).card := by
  rw [Multiset.filter_congr fun x hx ↦ hR x hx]
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have hQPa := hQP a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx ↦ hQP x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hR x (Multiset.mem_cons_of_mem hx))
    by_cases hP : P a <;> by_cases hQ : Q a
    · simp [hP, hQ]; omega
    · simp [hP, hQ]; omega
    · exact absurd (hQPa hQ) hP
    · simp [hP, hQ, ih']

private lemma multiset_box_card_eq {α : Type*} (M : Multiset α)
    (U L R B D1 D2 Box : α → Prop)
    [DecidablePred U] [DecidablePred L] [DecidablePred R] [DecidablePred B] [DecidablePred Box]
    (hRU : ∀ x ∈ M, R x → U x) (hD1 : ∀ x ∈ M, D1 x ↔ U x ∧ ¬ R x)
    (hBL : ∀ x ∈ M, B x → L x) (hD2 : ∀ x ∈ M, D2 x ↔ L x ∧ ¬ B x)
    (h21 : ∀ x ∈ M, D2 x → D1 x) (hBox : ∀ x ∈ M, Box x ↔ D1 x ∧ ¬ D2 x) :
    ((M.filter U).card : ℤ) + (M.filter B).card - (M.filter L).card - (M.filter R).card =
      (M.filter Box).card := by
  classical
  have hd1 := multiset_sdiff_card_eq M U R D1 hRU hD1
  have hd2 := multiset_sdiff_card_eq M L B D2 hBL hD2
  have hd3 := multiset_sdiff_card_eq M D1 D2 Box h21 hBox
  omega

private lemma eventually_multiset_forall {α : Type*} (M : Multiset α)
    (P : α → ℝ → Prop) (hP : ∀ p ∈ M, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), P p ε) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p ∈ M, P p ε := by
  induction M using Multiset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h (Multiset.notMem_zero _)
  | @cons a s ih =>
    filter_upwards [hP a (Multiset.mem_cons_self a s),
      ih fun p hp ↦ hP p (Multiset.mem_cons_of_mem hp)] with ε ha hs p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp'
    · exact ha
    · exact hs p hp'

private lemma eventually_lt_sub (M : Multiset (ℝ × ℝ)) (a : ℝ) (useFst : Bool) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ p ∈ M, (if useFst then p.1 else p.2) < a → (if useFst then p.1 else p.2) ≤ a - ε := by
  refine eventually_multiset_forall M _ fun p _ ↦ ?_
  by_cases hp : (if useFst then p.1 else p.2) < a
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hp)] with ε hε _; linarith [hε.2]
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp

private lemma eventually_gt_add (M : Multiset (ℝ × ℝ)) (b : ℝ) (useFst : Bool) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ p ∈ M, b < (if useFst then p.1 else p.2) → b + ε ≤ (if useFst then p.1 else p.2) := by
  refine eventually_multiset_forall M _ fun p _ ↦ ?_
  by_cases hp : b < (if useFst then p.1 else p.2)
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hp)] with ε hε _; linarith [hε.2]
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp

private lemma multiset_count_of_box (M : Multiset (ℝ × ℝ)) (a b : ℝ)
    (P : ℝ × ℝ → Prop) [DecidablePred P] (hP : ∀ p ∈ M, P p ↔ p = (a, b)) :
    (M.filter P).card = M.count (a, b) := by
  rw [Multiset.count_eq_card_filter_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun p hp ↦ (hP p hp).trans eq_comm)

private lemma eventually_bhFBoxQuot_eq_counts {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) (a b : ℝ) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (Module.finrank k (bhFBoxQuot f k r (a - ε) a b (b + ε)) : ℤ) =
        ((gridClosedBarcodes k f s hg.strictMono r).count (a, b) : ℤ) +
          ((gridOpenBarcodes k f s hg.strictMono (r - 1)).count (b, a) : ℤ) := by
  classical
  have htop : Module.Finite k (zSingularHomology k X r) := by
    have := hg.moduleFinite_band 0 (Fin.last (m + 1)) (Fin.zero_le _) r
    exact Module.Finite.equiv (pyramidTopEquiv k f s r)
  let C := gridClosedBarcodes k f s hg.strictMono r
  let O := gridOpenBarcodes k f s hg.strictMono (r - 1)
  filter_upwards [self_mem_nhdsWithin, eventually_lt_sub C a true, eventually_gt_add C b false,
    eventually_gt_add O b true, eventually_lt_sub O a false] with ε hε hc1 hc2 ho1 ho2
  have hε_pos : 0 < ε := hε
  have hae : a - ε ≤ a := sub_le_self a hε_pos.le
  have hbe : b ≤ b + ε := le_add_of_nonneg_right hε_pos.le
  have hcast := cast_finrank_bhFBoxQuot f k r (a := a - ε) (b := a) (c := b) (d := b + ε) hae hbe
  rw [hcast, bhFDim_eq_gridBarcodes hf hg r a b, bhFDim_eq_gridBarcodes hf hg r a (b + ε),
    bhFDim_eq_gridBarcodes hf hg r (a - ε) b, bhFDim_eq_gridBarcodes hf hg r (a - ε) (b + ε)]
  have hC : ((C.filter (fun p ↦ p.1 ≤ a ∧ b ≤ p.2)).card : ℤ) +
      (C.filter (fun p ↦ p.1 ≤ a - ε ∧ b + ε ≤ p.2)).card -
      (C.filter (fun p ↦ p.1 ≤ a - ε ∧ b ≤ p.2)).card -
      (C.filter (fun p ↦ p.1 ≤ a ∧ b + ε ≤ p.2)).card = C.count (a, b) := by
    have hbox := multiset_box_card_eq C
      (fun p ↦ p.1 ≤ a ∧ b ≤ p.2) (fun p ↦ p.1 ≤ a - ε ∧ b ≤ p.2)
      (fun p ↦ p.1 ≤ a ∧ b + ε ≤ p.2) (fun p ↦ p.1 ≤ a - ε ∧ b + ε ≤ p.2)
      (fun p ↦ p.1 ≤ a ∧ b ≤ p.2 ∧ p.2 < b + ε)
      (fun p ↦ p.1 ≤ a - ε ∧ b ≤ p.2 ∧ p.2 < b + ε)
      (fun p ↦ p.1 ≤ a ∧ a - ε < p.1 ∧ b ≤ p.2 ∧ p.2 < b + ε)
      (fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, hbe.trans h2⟩)
      (fun _ _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, hle⟩ ↦ not_lt_of_ge hle h3⟩,
        fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨h1, h2, lt_of_not_ge fun hle ↦ hnot ⟨h1, hle⟩⟩⟩)
      (fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, hbe.trans h2⟩)
      (fun _ _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, hle⟩ ↦ not_lt_of_ge hle h3⟩,
        fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨h1, h2, lt_of_not_ge fun hle ↦ hnot ⟨h1, hle⟩⟩⟩)
      (fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.trans hae, h2, h3⟩)
      (fun _ _ ↦ ⟨fun ⟨h1, h1', h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, fun ⟨hle, _, _⟩ ↦ not_lt_of_ge hle h1'⟩,
        fun ⟨⟨h1, h2, h3⟩, hnot⟩ ↦ ⟨h1, lt_of_not_ge fun hle ↦ hnot ⟨hle, h2, h3⟩, h2, h3⟩⟩)
    rw [hbox, multiset_count_of_box C a b _ fun p hp ↦ ⟨fun ⟨ha1, ha2, hb1, hb2⟩ ↦ Prod.ext
      (le_antisymm ha1 (by by_contra hlt; push Not at hlt; exact not_lt_of_ge (hc1 p hp hlt) ha2))
      (le_antisymm (by by_contra hlt; push Not at hlt; exact not_lt_of_ge (hc2 p hp hlt) hb2) hb1),
      fun h ↦ h ▸ ⟨le_rfl, sub_lt_self a hε_pos, le_rfl, lt_add_of_pos_right b hε_pos⟩⟩]
  have hO : ((O.filter (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a)).card : ℤ) +
      (O.filter (fun p ↦ b + ε ≤ p.1 ∧ p.2 ≤ a - ε)).card -
      (O.filter (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a - ε)).card -
      (O.filter (fun p ↦ b + ε ≤ p.1 ∧ p.2 ≤ a)).card = O.count (b, a) := by
    have hbox := multiset_box_card_eq O
      (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a) (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a - ε)
      (fun p ↦ b + ε ≤ p.1 ∧ p.2 ≤ a) (fun p ↦ b + ε ≤ p.1 ∧ p.2 ≤ a - ε)
      (fun p ↦ b ≤ p.1 ∧ p.1 < b + ε ∧ p.2 ≤ a)
      (fun p ↦ b ≤ p.1 ∧ p.1 < b + ε ∧ p.2 ≤ a - ε)
      (fun p ↦ b ≤ p.1 ∧ p.1 < b + ε ∧ a - ε < p.2 ∧ p.2 ≤ a)
      (fun _ _ ⟨h1, h2⟩ ↦ ⟨hbe.trans h1, h2⟩)
      (fun _ _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, fun ⟨hle, _⟩ ↦ not_lt_of_ge hle h2⟩,
        fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨h1, lt_of_not_ge fun hle ↦ hnot ⟨hle, h2⟩, h2⟩⟩)
      (fun _ _ ⟨h1, h2⟩ ↦ ⟨hbe.trans h1, h2⟩)
      (fun _ _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, fun ⟨hle, _⟩ ↦ not_lt_of_ge hle h2⟩,
        fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨h1, lt_of_not_ge fun hle ↦ hnot ⟨hle, h2⟩, h2⟩⟩)
      (fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hae⟩)
      (fun _ _ ↦ ⟨fun ⟨h1, h2, h3, h3'⟩ ↦ ⟨⟨h1, h2, h3'⟩, fun ⟨_, _, hle⟩ ↦ not_lt_of_ge hle h3⟩,
        fun ⟨⟨h1, h2, h3⟩, hnot⟩ ↦ ⟨h1, h2, lt_of_not_ge fun hle ↦ hnot ⟨h1, h2, hle⟩, h3⟩⟩)
    rw [hbox, multiset_count_of_box O b a _ fun p hp ↦ ⟨fun ⟨hb1, hb2, ha1, ha2⟩ ↦ Prod.ext
      (le_antisymm (by by_contra hlt; push Not at hlt; exact not_lt_of_ge (ho1 p hp hlt) hb2) hb1)
      (le_antisymm ha2 (by by_contra hlt; push Not at hlt; exact not_lt_of_ge (ho2 p hp hlt) ha1)),
      fun h ↦ h ▸ ⟨le_rfl, lt_add_of_pos_right b hε_pos, sub_lt_self a hε_pos, le_rfl⟩⟩]
  change (((C.filter (fun p ↦ p.1 ≤ a ∧ b ≤ p.2)).card +
      (O.filter (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a)).card : ℕ) : ℤ) +
      (((C.filter (fun p ↦ p.1 ≤ a - ε ∧ b + ε ≤ p.2)).card +
        (O.filter (fun p ↦ b + ε ≤ p.1 ∧ p.2 ≤ a - ε)).card : ℕ) : ℤ) -
      (((C.filter (fun p ↦ p.1 ≤ a - ε ∧ b ≤ p.2)).card +
        (O.filter (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a - ε)).card : ℕ) : ℤ) -
      (((C.filter (fun p ↦ p.1 ≤ a ∧ b + ε ≤ p.2)).card +
        (O.filter (fun p ↦ b + ε ≤ p.1 ∧ p.2 ≤ a)).card : ℕ) : ℤ) =
    (C.count (a, b) : ℤ) + (O.count (b, a) : ℤ)
  push_cast; linarith [hC, hO]

/-- For `a ≤ b`, `bhDelta f k r (a, b)` equals the multiplicity of `(a, b)` in
`gridClosedBarcodes k f s hg.strictMono r`. -/
theorem bhDelta_eq_count_gridClosedBarcodes_of_le {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhDelta f k r (a, b) = (gridClosedBarcodes k f s hg.strictMono r).count (a, b) := by
  have htop : Module.Finite k (zSingularHomology k X r) := by
    have := hg.moduleFinite_band 0 (Fin.last (m + 1)) (Fin.zero_le _) r
    exact Module.Finite.equiv (pyramidTopEquiv k f s r)
  obtain ⟨ε, h1, h2⟩ := ((eventually_finrank_bhFBoxQuot_eq_bhDelta f k r a b).and
    (eventually_bhFBoxQuot_eq_counts hf hg r a b)).exists
  have h0 : (gridOpenBarcodes k f s hg.strictMono (r - 1)).count (b, a) = 0 :=
    Multiset.count_eq_zero.mpr fun hp ↦
      not_lt_of_ge hab (gridOpenBarcodes_fst_lt_snd hg.strictMono (r - 1) hp)
  omega

/-- For `b < a`, `bhDelta f k r (a, b)` equals the multiplicity of `(b, a)` in
`gridOpenBarcodes k f s hg.strictMono (r - 1)`. -/
theorem bhDelta_eq_count_gridOpenBarcodes_of_gt {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hba : b < a) :
    bhDelta f k r (a, b) = (gridOpenBarcodes k f s hg.strictMono (r - 1)).count (b, a) := by
  have htop : Module.Finite k (zSingularHomology k X r) := by
    have := hg.moduleFinite_band 0 (Fin.last (m + 1)) (Fin.zero_le _) r
    exact Module.Finite.equiv (pyramidTopEquiv k f s r)
  obtain ⟨ε, h1, h2⟩ := ((eventually_finrank_bhFBoxQuot_eq_bhDelta f k r a b).and
    (eventually_bhFBoxQuot_eq_counts hf hg r a b)).exists
  have h0 : (gridClosedBarcodes k f s hg.strictMono r).count (a, b) = 0 :=
    Multiset.count_eq_zero.mpr fun hp ↦
      not_lt_of_ge (gridClosedBarcodes_fst_le_snd hg.strictMono r hp) hba
  omega

/-- For `a < b`, `bhGamma f k r (a, b)` equals the multiplicity of `(a, b)` in
`gridClosedOpenBarcodes k f s hg.strictMono r`. -/
theorem bhGamma_eq_count_gridClosedOpenBarcodes_of_lt {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hab : a < b) :
    bhGamma f k r (a, b) = (gridClosedOpenBarcodes k f s hg.strictMono r).count (a, b) := by
  classical
  have hfin_sub : Module.Finite k (zSingularHomology k ↥(sublevelSet f a) r) := by
    have := hg.moduleFinite_band 0 (sublevelBandIdx s a) (Fin.zero_le _) r
    exact Module.Finite.equiv (sublevelBandLinearEquiv hg a r).symm
  have _ : Module.Finite k ↥(bhSublevelKer f k r a b) := inferInstance
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hbox⟩ := eventually_finrank_bhTUpperBoxQuot_eq_bhGamma f k r hab
  let CO := gridClosedOpenBarcodes k f s hg.strictMono r
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε ∈ Set.Ioo 0 ε₀ ∧ (∀ p ∈ CO, p.1 < a → p.1 ≤ a - ε) ∧
        (∀ p ∈ CO, p.2 < b → p.2 ≤ b - ε) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos, eventually_lt_sub CO a true,
      eventually_lt_sub CO b false] with ε h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε, hlt_a1, hlt_b2⟩ := hev.exists
  have h1 : a - ε ≤ a := sub_le_self a hε.1.le
  have h2 : a ≤ b - ε := by linarith [hε.2, hε₀_le]
  have h3 : b - ε ≤ b := sub_le_self b hε.1.le
  have hfin_sub_ae : Module.Finite k (zSingularHomology k ↥(sublevelSet f (a - ε)) r) := by
    have := hg.moduleFinite_band 0 (sublevelBandIdx s (a - ε)) (Fin.zero_le _) r
    exact Module.Finite.equiv (sublevelBandLinearEquiv hg (a - ε) r).symm
  have hcast := cast_finrank_bhTUpperBoxQuot f k r h1 h2 h3
  rw [hbox hε, bhTDim_eq_gridClosedOpenBarcodes_of_le hf hg r (h2.trans h3),
    bhTDim_eq_gridClosedOpenBarcodes_of_le hf hg r (h1.trans h2),
    bhTDim_eq_gridClosedOpenBarcodes_of_le hf hg r (h1.trans (h2.trans h3)),
    bhTDim_eq_gridClosedOpenBarcodes_of_le hf hg r h2] at hcast
  have hbox_eq := multiset_box_card_eq CO
    (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ b)
    (fun p ↦ p.1 ≤ a - ε ∧ a - ε < p.2 ∧ p.2 ≤ b)
    (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ b - ε)
    (fun p ↦ p.1 ≤ a - ε ∧ a - ε < p.2 ∧ p.2 ≤ b - ε)
    (fun p ↦ p.1 ≤ a ∧ b - ε < p.2 ∧ p.2 ≤ b)
    (fun p ↦ p.1 ≤ a - ε ∧ b - ε < p.2 ∧ p.2 ≤ b)
    (fun p ↦ a - ε < p.1 ∧ p.1 ≤ a ∧ b - ε < p.2 ∧ p.2 ≤ b)
    (fun _ _ ⟨hp1, hpa, hpb⟩ ↦ ⟨hp1, hpa, hpb.trans h3⟩)
    (fun _ _ ↦ ⟨fun ⟨hp1, hb', hpb⟩ ↦ ⟨⟨hp1, lt_of_le_of_lt h2 hb', hpb⟩,
        fun ⟨_, _, hle⟩ ↦ not_lt_of_ge hle hb'⟩,
      fun ⟨⟨hp1, hpa, hpb⟩, hnot⟩ ↦ ⟨hp1, lt_of_not_ge fun hle ↦ hnot ⟨hp1, hpa, hle⟩, hpb⟩⟩)
    (fun _ _ ⟨hp1, hpa, hpb⟩ ↦ ⟨hp1, hpa, hpb.trans h3⟩)
    (fun _ _ ↦ ⟨fun ⟨hp1, hb', hpb⟩ ↦ ⟨⟨hp1, lt_of_le_of_lt (h1.trans h2) hb', hpb⟩,
        fun ⟨_, _, hle⟩ ↦ not_lt_of_ge hle hb'⟩,
      fun ⟨⟨hp1, hpa, hpb⟩, hnot⟩ ↦ ⟨hp1, lt_of_not_ge fun hle ↦ hnot ⟨hp1, hpa, hle⟩, hpb⟩⟩)
    (fun _ _ ⟨hp1, hb', hpb⟩ ↦ ⟨hp1.trans h1, hb', hpb⟩)
    (fun _ _ ↦ ⟨fun ⟨ha', hp1, hb', hpb⟩ ↦
        ⟨⟨hp1, hb', hpb⟩, fun ⟨hle, _, _⟩ ↦ not_lt_of_ge hle ha'⟩,
      fun ⟨⟨hp1, hb', hpb⟩, hnot⟩ ↦
        ⟨lt_of_not_ge fun hle ↦ hnot ⟨hle, hb', hpb⟩, hp1, hb', hpb⟩⟩)
  have hcount := multiset_count_of_box CO a b
    (fun p ↦ a - ε < p.1 ∧ p.1 ≤ a ∧ b - ε < p.2 ∧ p.2 ≤ b) fun p hp ↦
    ⟨fun ⟨ha1, ha2, hb1, hb2⟩ ↦ Prod.ext
        (le_antisymm ha2 (by
          by_contra hlt; push Not at hlt; exact not_lt_of_ge (hlt_a1 p hp hlt) ha1))
        (le_antisymm hb2 (by
          by_contra hlt; push Not at hlt; exact not_lt_of_ge (hlt_b2 p hp hlt) hb1)),
      fun h ↦ h ▸ ⟨sub_lt_self a hε.1, le_rfl, sub_lt_self b hε.1, le_rfl⟩⟩
  change (bhGamma f k r (a, b) : ℤ) =
    ((CO.filter (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ b)).card : ℤ) +
      (CO.filter (fun p ↦ p.1 ≤ a - ε ∧ a - ε < p.2 ∧ p.2 ≤ b - ε)).card -
      (CO.filter (fun p ↦ p.1 ≤ a - ε ∧ a - ε < p.2 ∧ p.2 ≤ b)).card -
      (CO.filter (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ b - ε)).card at hcast
  change _ = CO.count (a, b)
  linarith [hcast, hbox_eq, hcount]

/-- For `b < a`, `bhGamma f k r (a, b)` equals the multiplicity of `(b, a)` in
`gridOpenClosedBarcodes k f s hg.strictMono r`. -/
theorem bhGamma_eq_count_gridOpenClosedBarcodes_of_gt {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hba : b < a) :
    bhGamma f k r (a, b) = (gridOpenClosedBarcodes k f s hg.strictMono r).count (b, a) := by
  classical
  have hfin_sup : Module.Finite k (zSingularHomology k ↥(superlevelSet f a) r) := by
    have := hg.moduleFinite_band (superlevelBandIdx s a) (Fin.last (m + 1)) (Fin.le_last _) r
    exact Module.Finite.equiv (superlevelBandLinearEquiv hg a r).symm
  have _ : Module.Finite k ↥(bhSuperlevelKer f k r a b) := inferInstance
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hbox⟩ := eventually_finrank_bhTLowerBoxQuot_eq_bhGamma f k r hba
  let OC := gridOpenClosedBarcodes k f s hg.strictMono r
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε ∈ Set.Ioo 0 ε₀ ∧ (∀ p ∈ OC, b < p.1 → b + ε ≤ p.1) ∧
        (∀ p ∈ OC, a < p.2 → a + ε ≤ p.2) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos, eventually_gt_add OC b true,
      eventually_gt_add OC a false] with ε h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε, hgt_b1, hgt_a2⟩ := hev.exists
  have h1 : b ≤ b + ε := le_add_of_nonneg_right hε.1.le
  have h2 : b + ε ≤ a := by linarith [hε.2, hε₀_le]
  have h3 : a ≤ a + ε := le_add_of_nonneg_right hε.1.le
  have hfin_sup_ae : Module.Finite k (zSingularHomology k ↥(superlevelSet f (a + ε)) r) := by
    have := hg.moduleFinite_band (superlevelBandIdx s (a + ε)) (Fin.last (m + 1)) (Fin.le_last _) r
    exact Module.Finite.equiv (superlevelBandLinearEquiv hg (a + ε) r).symm
  have hcast := cast_finrank_bhTLowerBoxQuot f k r h1 h2 h3
  rw [hbox hε, bhTDim_eq_gridOpenClosedBarcodes_of_ge hf hg r (h1.trans h2),
    bhTDim_eq_gridOpenClosedBarcodes_of_ge hf hg r (h2.trans h3),
    bhTDim_eq_gridOpenClosedBarcodes_of_ge hf hg r (h1.trans (h2.trans h3)),
    bhTDim_eq_gridOpenClosedBarcodes_of_ge hf hg r h2] at hcast
  have hbox_eq := multiset_box_card_eq OC
    (fun p ↦ b ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2)
    (fun p ↦ b ≤ p.1 ∧ p.1 < a + ε ∧ a + ε ≤ p.2)
    (fun p ↦ b + ε ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2)
    (fun p ↦ b + ε ≤ p.1 ∧ p.1 < a + ε ∧ a + ε ≤ p.2)
    (fun p ↦ b ≤ p.1 ∧ p.1 < b + ε ∧ a ≤ p.2)
    (fun p ↦ b ≤ p.1 ∧ p.1 < b + ε ∧ a + ε ≤ p.2)
    (fun p ↦ b ≤ p.1 ∧ p.1 < b + ε ∧ a ≤ p.2 ∧ p.2 < a + ε)
    (fun _ _ ⟨hb1, ha1, ha2⟩ ↦ ⟨h1.trans hb1, ha1, ha2⟩)
    (fun _ _ ↦ ⟨fun ⟨hb1, hb2, ha2⟩ ↦ ⟨⟨hb1, lt_of_lt_of_le hb2 h2, ha2⟩,
        fun ⟨hle, _, _⟩ ↦ not_lt_of_ge hle hb2⟩,
      fun ⟨⟨hb1, ha1, ha2⟩, hnot⟩ ↦ ⟨hb1, lt_of_not_ge fun hle ↦ hnot ⟨hle, ha1, ha2⟩, ha2⟩⟩)
    (fun _ _ ⟨hb1, ha1, ha2⟩ ↦ ⟨h1.trans hb1, ha1, ha2⟩)
    (fun _ _ ↦ ⟨fun ⟨hb1, hb2, ha2⟩ ↦ ⟨⟨hb1, lt_of_lt_of_le hb2 (h2.trans h3), ha2⟩,
        fun ⟨hle, _, _⟩ ↦ not_lt_of_ge hle hb2⟩,
      fun ⟨⟨hb1, ha1, ha2⟩, hnot⟩ ↦ ⟨hb1, lt_of_not_ge fun hle ↦ hnot ⟨hle, ha1, ha2⟩, ha2⟩⟩)
    (fun _ _ ⟨hb1, hb2, ha2⟩ ↦ ⟨hb1, hb2, h3.trans ha2⟩)
    (fun _ _ ↦ ⟨fun ⟨hb1, hb2, ha2, ha2'⟩ ↦ ⟨⟨hb1, hb2, ha2⟩,
        fun ⟨_, _, hle⟩ ↦ not_lt_of_ge hle ha2'⟩,
      fun ⟨⟨hb1, hb2, ha2⟩, hnot⟩ ↦
        ⟨hb1, hb2, ha2, lt_of_not_ge fun hle ↦ hnot ⟨hb1, hb2, hle⟩⟩⟩)
  have hcount := multiset_count_of_box OC b a
    (fun p ↦ b ≤ p.1 ∧ p.1 < b + ε ∧ a ≤ p.2 ∧ p.2 < a + ε) fun p hp ↦
    ⟨fun ⟨hb1, hb2, ha1, ha2⟩ ↦ Prod.ext
        (le_antisymm (by
          by_contra hlt; push Not at hlt; exact not_lt_of_ge (hgt_b1 p hp hlt) hb2) hb1)
        (le_antisymm (by
          by_contra hlt; push Not at hlt; exact not_lt_of_ge (hgt_a2 p hp hlt) ha2) ha1),
      fun h ↦ h ▸ ⟨le_rfl, lt_add_of_pos_right b hε.1, le_rfl, lt_add_of_pos_right a hε.1⟩⟩
  change (bhGamma f k r (a, b) : ℤ) =
    ((OC.filter (fun p ↦ b ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2)).card : ℤ) +
      (OC.filter (fun p ↦ b + ε ≤ p.1 ∧ p.1 < a + ε ∧ a + ε ≤ p.2)).card -
      (OC.filter (fun p ↦ b + ε ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2)).card -
      (OC.filter (fun p ↦ b ≤ p.1 ∧ p.1 < a + ε ∧ a + ε ≤ p.2)).card at hcast
  change _ = OC.count (b, a)
  linarith [hcast, hbox_eq, hcount]

/-- Grid independence of `gridClosedBarcodes`: any two critical grids `s₁, s₂` of `f` produce the
exact same closed barcode multiset in every degree `r`. -/
theorem gridClosedBarcodes_eq_of_isCriticalGrid {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m₁ m₂ : ℕ} {s₁ : Fin (m₁ + 1) → ℝ} {s₂ : Fin (m₂ + 1) → ℝ}
    (hg₁ : IsCriticalGrid k f s₁) (hg₂ : IsCriticalGrid k f s₂) (r : ℤ) :
    gridClosedBarcodes k f s₁ hg₁.strictMono r =
      gridClosedBarcodes k f s₂ hg₂.strictMono r := by
  ext ⟨a, b⟩
  by_cases hab : a ≤ b
  · rw [← bhDelta_eq_count_gridClosedBarcodes_of_le hf hg₁ r hab,
      ← bhDelta_eq_count_gridClosedBarcodes_of_le hf hg₂ r hab]
  · have hlt : b < a := lt_of_not_ge hab
    rw [Multiset.count_eq_zero.mpr fun hp ↦
        not_lt_of_ge (gridClosedBarcodes_fst_le_snd hg₁.strictMono r hp) hlt,
      Multiset.count_eq_zero.mpr fun hp ↦
        not_lt_of_ge (gridClosedBarcodes_fst_le_snd hg₂.strictMono r hp) hlt]

/-- Grid independence of `gridOpenBarcodes`: any two critical grids `s₁, s₂` of `f` produce the
exact same open barcode multiset in every degree `r`. -/
theorem gridOpenBarcodes_eq_of_isCriticalGrid {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m₁ m₂ : ℕ} {s₁ : Fin (m₁ + 1) → ℝ} {s₂ : Fin (m₂ + 1) → ℝ}
    (hg₁ : IsCriticalGrid k f s₁) (hg₂ : IsCriticalGrid k f s₂) (r : ℤ) :
    gridOpenBarcodes k f s₁ hg₁.strictMono r =
      gridOpenBarcodes k f s₂ hg₂.strictMono r := by
  ext ⟨a, b⟩
  by_cases hab : a < b
  · have hr : r = (r + 1) - 1 := by omega
    rw [hr, ← bhDelta_eq_count_gridOpenBarcodes_of_gt hf hg₁ (r + 1) hab,
      ← bhDelta_eq_count_gridOpenBarcodes_of_gt hf hg₂ (r + 1) hab]
  · rw [Multiset.count_eq_zero.mpr fun hp ↦ hab (gridOpenBarcodes_fst_lt_snd hg₁.strictMono r hp),
      Multiset.count_eq_zero.mpr fun hp ↦ hab (gridOpenBarcodes_fst_lt_snd hg₂.strictMono r hp)]

/-- Grid independence of `gridClosedOpenBarcodes`: any two critical grids `s₁, s₂` of `f` produce
the exact same closed-open barcode multiset in every degree `r`. -/
theorem gridClosedOpenBarcodes_eq_of_isCriticalGrid {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m₁ m₂ : ℕ} {s₁ : Fin (m₁ + 1) → ℝ} {s₂ : Fin (m₂ + 1) → ℝ}
    (hg₁ : IsCriticalGrid k f s₁) (hg₂ : IsCriticalGrid k f s₂) (r : ℤ) :
    gridClosedOpenBarcodes k f s₁ hg₁.strictMono r =
      gridClosedOpenBarcodes k f s₂ hg₂.strictMono r := by
  ext ⟨a, b⟩
  by_cases hab : a < b
  · rw [← bhGamma_eq_count_gridClosedOpenBarcodes_of_lt hf hg₁ r hab,
      ← bhGamma_eq_count_gridClosedOpenBarcodes_of_lt hf hg₂ r hab]
  · rw [Multiset.count_eq_zero.mpr fun hp ↦
        hab (gridClosedOpenBarcodes_fst_lt_snd hg₁.strictMono r hp),
      Multiset.count_eq_zero.mpr fun hp ↦
        hab (gridClosedOpenBarcodes_fst_lt_snd hg₂.strictMono r hp)]

/-- Grid independence of `gridOpenClosedBarcodes`: any two critical grids `s₁, s₂` of `f` produce
the exact same open-closed barcode multiset in every degree `r`. -/
theorem gridOpenClosedBarcodes_eq_of_isCriticalGrid {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m₁ m₂ : ℕ} {s₁ : Fin (m₁ + 1) → ℝ} {s₂ : Fin (m₂ + 1) → ℝ}
    (hg₁ : IsCriticalGrid k f s₁) (hg₂ : IsCriticalGrid k f s₂) (r : ℤ) :
    gridOpenClosedBarcodes k f s₁ hg₁.strictMono r =
      gridOpenClosedBarcodes k f s₂ hg₂.strictMono r := by
  ext ⟨a, b⟩
  by_cases hab : a < b
  · rw [← bhGamma_eq_count_gridOpenClosedBarcodes_of_gt hf hg₁ r hab,
      ← bhGamma_eq_count_gridOpenClosedBarcodes_of_gt hf hg₂ r hab]
  · rw [Multiset.count_eq_zero.mpr fun hp ↦
        hab (gridOpenClosedBarcodes_fst_lt_snd hg₁.strictMono r hp),
      Multiset.count_eq_zero.mpr fun hp ↦
        hab (gridOpenClosedBarcodes_fst_lt_snd hg₂.strictMono r hp)]

end GridIndependence

end Papers.arxiv_1904_02626
