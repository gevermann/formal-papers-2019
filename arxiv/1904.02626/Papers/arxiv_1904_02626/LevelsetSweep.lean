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

public import Papers.arxiv_1904_02626.DiamondBasis
public import Papers.arxiv_1904_02626.PyramidStaircase

/-!
# Staircase Sweeping of Zigzag Barcodes Across the Mayer–Vietoris Pyramid

This module sweeps the local Mayer–Vietoris diamond barcode transformation inductively by staircase
area from `botStaircase m` to `topStaircase m` and establishes the exact multiplicity dictionary
between `topStaircase m` barcodes and the four `botStaircase m` CSKM barcode multisets
(`arXiv:1904.02626v2`).

## Main declarations

* `staircaseBarCount`: step-tag indexed multiplicity in `zigzagBarcode` along any `StaircasePath m`.
* `topStaircase_count_closed`, `topStaircase_count_open`, `topStaircase_count_closedOpen`,
  `topStaircase_count_openClosed`, `mem_topStaircase_cases`: exact dictionary between
  `topStaircase m` barcodes and the four `botStaircase m` CSKM barcode multisets.

## Source correspondence

* `arXiv:1904.02626v2`, Section 2 (`main.tex`, lines 182–348):
  pyramid sweeping equivalence between bottom-staircase levelset zigzag barcodes and top-staircase
  sublevel/superlevel homology intervals.
-/

public noncomputable section

namespace Papers.arxiv_1904_02626

universe u

/-! ### 1. Staircase step-tag sweeping from `botStaircase` to `topStaircase` -/

section StaircaseSweep

private def stepTagEquiv {m : ℕ} (γ : StaircasePath m) :
    Fin (2 * m + 2) ≃ Fin (m + 1) ⊕ Fin (m + 1) :=
  Equiv.ofBijective γ.stepTag γ.stepTag_bijective

private lemma stepTagEquiv_symm_flipValley {m : ℕ} (γ : StaircasePath m)
    (idx : Fin (2 * m + 1)) (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true)
    (t : Fin (m + 1) ⊕ Fin (m + 1)) :
    (stepTagEquiv (γ.flipValley idx hL hR)).symm t =
      swapAdjEdges idx ((stepTagEquiv γ).symm t) := by
  have hswap : Equiv.swap idx.castSucc idx.succ ((stepTagEquiv γ).symm t) =
      swapAdjEdges idx ((stepTagEquiv γ).symm t) := by
    rw [Equiv.swap_apply_def, swapAdjEdges_def]
  rw [← hswap]
  apply (stepTagEquiv (γ.flipValley idx hL hR)).injective
  simp only [stepTagEquiv, Equiv.apply_symm_apply, Equiv.ofBijective_apply,
    StaircasePath.flipValley_stepTag, Function.comp_apply, Equiv.swap_apply_self]
  exact ((stepTagEquiv γ).apply_symm_apply t).symm

/-- Multiplicity in `zigzagBarcode γ.dir (pyramidZigzagRep k f s hs γ r)` of the interval spanning
between the staircase steps tagged `t₁` and `t₂`. -/
@[expose]
def staircaseBarCount (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]
    (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) (hs : StrictMono s)
    (γ : StaircasePath m) (r : ℤ) (t₁ t₂ : Fin (m + 1) ⊕ Fin (m + 1)) : ℕ :=
  let e₁ := (Equiv.ofBijective γ.stepTag γ.stepTag_bijective).symm t₁
  let e₂ := (Equiv.ofBijective γ.stepTag γ.stepTag_bijective).symm t₂
  (zigzagBarcode γ.dir (pyramidZigzagRep k f s hs γ r)).count
    (⟨e₁.val + 1, by omega⟩, ⟨e₂.val, by omega⟩)

/-- Unfolding identity for `staircaseBarCount`. -/
theorem staircaseBarCount_def (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]
    (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) (hs : StrictMono s)
    (γ : StaircasePath m) (r : ℤ) (t₁ t₂ : Fin (m + 1) ⊕ Fin (m + 1)) :
    staircaseBarCount k f s hs γ r t₁ t₂ =
      let e₁ := (Equiv.ofBijective γ.stepTag γ.stepTag_bijective).symm t₁
      let e₂ := (Equiv.ofBijective γ.stepTag γ.stepTag_bijective).symm t₂
      (zigzagBarcode γ.dir (pyramidZigzagRep k f s hs γ r)).count
        (⟨e₁.val + 1, by omega⟩, ⟨e₂.val, by omega⟩) :=
  rfl

private lemma swapAdjEdges_injective {L : ℕ} (idx : Fin (L + 1)) :
    Function.Injective (swapAdjEdges idx) :=
  (Function.Involutive.bijective (swapAdjEdges_involutive idx)).1

private lemma swapAdjEdges_succ_self {L : ℕ} (idx : Fin (L + 1)) :
    swapAdjEdges idx idx.succ = idx.castSucc := by
  rw [swapAdjEdges_def]
  have hne : idx.succ ≠ idx.castSucc := Fin.ne_of_gt Fin.castSucc_lt_succ
  rw [ite_eq_right hne, ite_eq_left rfl]

private lemma swapAdjEdges_castSucc_self {L : ℕ} (idx : Fin (L + 1)) :
    swapAdjEdges idx idx.castSucc = idx.succ := by
  rw [swapAdjEdges_def, ite_eq_left rfl]

private lemma staircaseBarCount_flipValley_formula {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true)
    (r : ℤ) (t₁ t₂ : Fin (m + 1) ⊕ Fin (m + 1)) :
    staircaseBarCount k f s hg.strictMono (γ.flipValley idx hL hR) r t₁ t₂ =
      (if t₁ = Sum.inr (γ.valleyRow idx hL) ∧ t₂ = Sum.inl (γ.valleyCol idx hR) then 0
        else staircaseBarCount k f s hg.strictMono γ r t₁ t₂) +
      (if t₁ = Sum.inl (γ.valleyCol idx hR) ∧ t₂ = Sum.inr (γ.valleyRow idx hL) then
        staircaseBarCount k f s hg.strictMono γ (r - 1)
          (Sum.inr (γ.valleyRow idx hL)) (Sum.inl (γ.valleyCol idx hR))
        else 0) := by
  classical
  let γ' := γ.flipValley idx hL hR
  let D := pyramidValleyDiamond hf hg γ idx hL hR
  let Bv (q : ℤ) := zigzagBarcode γ.dir (pyramidZigzagRep k f s hg.strictMono γ q)
  let e₁ := (stepTagEquiv γ).symm t₁
  let e₂ := (stepTagEquiv γ).symm t₂
  let p₀ : Fin (2 * m + 3) × Fin (2 * m + 3) := (⟨e₁.val + 1, by omega⟩, ⟨e₂.val, by omega⟩)
  let q₀ : Fin (2 * m + 3) × Fin (2 * m + 3) :=
    (⟨(swapAdjEdges idx e₁).val + 1, by omega⟩, ⟨(swapAdjEdges idx e₂).val, by omega⟩)
  have hpeak : zigzagBarcode γ'.dir (pyramidZigzagRep k f s hg.strictMono γ' r) =
      (((Bv r).filter (fun pq ↦ pq ≠ (ZigzagPeakDiamond.apex idx,
          ZigzagPeakDiamond.apex idx))).map (diamondFlipPair idx)) +
        ((Bv (r - 1)).filter (fun pq ↦ pq = (ZigzagPeakDiamond.apex idx,
          ZigzagPeakDiamond.apex idx))) := by
    have h1 := D.zigzagBarcode_peakRep_eq r
    rw [pyramidValleyDiamond_peakRep,
      zigzagBarcode_pyramidValleyDiamond_valleyRep hf hg γ idx hL hR r,
      zigzagBarcode_pyramidValleyDiamond_valleyRep hf hg γ idx hL hR (r - 1)] at h1
    exact h1
  have hlhs : staircaseBarCount k f s hg.strictMono γ' r t₁ t₂ =
      (zigzagBarcode γ'.dir (pyramidZigzagRep k f s hg.strictMono γ' r)).count q₀ := by
    rw [staircaseBarCount_def]
    have h₁ := congrArg Fin.val (stepTagEquiv_symm_flipValley γ idx hL hR t₁)
    have h₂ := congrArg Fin.val (stepTagEquiv_symm_flipValley γ idx hL hR t₂)
    exact congrArg (zigzagBarcode γ'.dir (pyramidZigzagRep k f s hg.strictMono γ' r)).count
      (Prod.ext (Fin.ext (by dsimp [q₀]; rw [← h₁]; rfl))
        (Fin.ext (by dsimp [q₀]; rw [← h₂]; rfl)))
  rw [hlhs, hpeak, Multiset.count_add]
  have hp_apex : p₀ = (ZigzagPeakDiamond.apex idx, ZigzagPeakDiamond.apex idx) ↔
      t₁ = Sum.inr (γ.valleyRow idx hL) ∧ t₂ = Sum.inl (γ.valleyCol idx hR) := by
    have h1 : e₁ = idx.castSucc ↔ t₁ = Sum.inr (γ.valleyRow idx hL) := by
      rw [← γ.stepTag_valley_castSucc idx hL]; exact (stepTagEquiv γ).symm_apply_eq
    have h2 : e₂ = idx.succ ↔ t₂ = Sum.inl (γ.valleyCol idx hR) := by
      rw [← γ.stepTag_valley_succ idx hL hR]; exact (stepTagEquiv γ).symm_apply_eq
    rw [← h1, ← h2, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    change (e₁.val + 1 = idx.val + 1 ∧ e₂.val = idx.val + 1) ↔
      (e₁.val = idx.val ∧ e₂.val = idx.val + 1); omega
  have hq_apex : q₀ = (ZigzagPeakDiamond.apex idx, ZigzagPeakDiamond.apex idx) ↔
      t₁ = Sum.inl (γ.valleyCol idx hR) ∧ t₂ = Sum.inr (γ.valleyRow idx hL) := by
    have h1 : e₁ = idx.succ ↔ t₁ = Sum.inl (γ.valleyCol idx hR) := by
      rw [← γ.stepTag_valley_succ idx hL hR]; exact (stepTagEquiv γ).symm_apply_eq
    have h2 : e₂ = idx.castSucc ↔ t₂ = Sum.inr (γ.valleyRow idx hL) := by
      rw [← γ.stepTag_valley_castSucc idx hL]; exact (stepTagEquiv γ).symm_apply_eq
    have hs1 : swapAdjEdges idx e₁ = idx.castSucc ↔ e₁ = idx.succ :=
      ⟨fun h ↦ swapAdjEdges_injective idx (h.trans (swapAdjEdges_succ_self idx).symm),
        fun h ↦ h ▸ swapAdjEdges_succ_self idx⟩
    have hs2 : swapAdjEdges idx e₂ = idx.succ ↔ e₂ = idx.castSucc :=
      ⟨fun h ↦ swapAdjEdges_injective idx (h.trans (swapAdjEdges_castSucc_self idx).symm),
        fun h ↦ h ▸ swapAdjEdges_castSucc_self idx⟩
    rw [← h1, ← h2, ← hs1, ← hs2, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
      Fin.ext_iff]
    change ((swapAdjEdges idx e₁).val + 1 = idx.val + 1 ∧
        (swapAdjEdges idx e₂).val = idx.val + 1) ↔
      ((swapAdjEdges idx e₁).val = idx.val ∧ (swapAdjEdges idx e₂).val = idx.val + 1); omega
  have hflip_eq : ∀ (a : Fin (2 * m + 3) × Fin (2 * m + 3)),
      a ∈ Bv r → a ≠ (ZigzagPeakDiamond.apex idx, ZigzagPeakDiamond.apex idx) →
      (q₀ = diamondFlipPair idx a ↔ p₀ = a) := fun a ha hne ↦ by
    have hb := mem_zigzagBarcode_pyramidZigzagRep_bounds hg γ r ha
    have hstep := diamondFlipPair_step_indices hb.2.1 hne hb.1 hb.2.2
    refine ⟨fun hq ↦ ?_, fun hp ↦ ?_⟩
    · have heq1 : (diamondFlipPair idx a).1.val = (swapAdjEdges idx e₁).val + 1 :=
        congrArg Fin.val (congrArg Prod.fst hq.symm)
      have heq2 : (diamondFlipPair idx a).2.val = (swapAdjEdges idx e₂).val :=
        congrArg Fin.val (congrArg Prod.snd hq.symm)
      have ha1 := congrArg Fin.val (swapAdjEdges_injective idx
        (Fin.ext (by rw [← hstep.1]; omega) : swapAdjEdges idx ⟨a.1.val - 1, by omega⟩ =
          swapAdjEdges idx e₁))
      have ha2 := congrArg Fin.val (swapAdjEdges_injective idx
        (Fin.ext (hstep.2.symm.trans heq2) : swapAdjEdges idx ⟨a.2.val, hb.2.2⟩ =
          swapAdjEdges idx e₂))
      exact (Prod.ext (Fin.ext (by
        have hb1 := hb.1; rw [Fin.lt_def] at hb1; dsimp [p₀] at hb1 ha1 ⊢; omega))
        (Fin.ext ha2)).symm
    · subst hp
      have h1 : (⟨p₀.1.val - 1, by omega⟩ : Fin (2 * m + 2)) = e₁ := rfl
      have h2 : (⟨p₀.2.val, hb.2.2⟩ : Fin (2 * m + 2)) = e₂ := rfl
      rw [h1, h2] at hstep
      exact (Prod.ext (Fin.ext (by
        have hp1 : (diamondFlipPair idx p₀).1.val - 1 = (swapAdjEdges idx e₁).val := hstep.1
        have hbd := (diamondFlipPair_bounds hb.2.1 hne hb.1 hb.2.2).1
        change 0 < (diamondFlipPair idx p₀).1.val at hbd; dsimp [q₀]; omega))
        (Fin.ext hstep.2)).symm
  congr 1
  · rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
      Multiset.filter_filter]
    simp only [Function.comp_apply]
    have hfilt : ((Bv r).filter fun a ↦ q₀ = diamondFlipPair idx a ∧
        a ≠ (ZigzagPeakDiamond.apex idx, ZigzagPeakDiamond.apex idx)) =
        if t₁ = Sum.inr (γ.valleyRow idx hL) ∧ t₂ = Sum.inl (γ.valleyCol idx hR) then 0
        else (Bv r).filter (fun a ↦ p₀ = a) := by
      split_ifs with hpair
      · rw [Multiset.filter_eq_nil]
        intro a ha ⟨hq, hne⟩
        exact hne (((hflip_eq a ha hne).mp hq).symm.trans (hp_apex.mpr hpair))
      · refine Multiset.filter_congr fun a ha ↦ ⟨fun ⟨hq, hne⟩ ↦ (hflip_eq a ha hne).mp hq,
          fun hp ↦ let hne := fun h ↦ hpair (hp_apex.mp (hp.trans h))
            ⟨(hflip_eq a ha hne).mpr hp, hne⟩⟩
    rw [hfilt]; split_ifs <;> [simp; exact (Multiset.count_eq_card_filter_eq _ _).symm]
  · rw [Multiset.count_eq_card_filter_eq, Multiset.filter_filter]
    split_ifs with hpair
    · have hqeq := hq_apex.mpr hpair
      rw [staircaseBarCount_def]
      have htag1 : (stepTagEquiv γ).symm (Sum.inr (γ.valleyRow idx hL)) = idx.castSucc := by
        rw [← γ.stepTag_valley_castSucc idx hL]; exact (stepTagEquiv γ).symm_apply_apply _
      have htag2 : (stepTagEquiv γ).symm (Sum.inl (γ.valleyCol idx hR)) = idx.succ := by
        rw [← γ.stepTag_valley_succ idx hL hR]; exact (stepTagEquiv γ).symm_apply_apply _
      have hpair_eq : (⟨((stepTagEquiv γ).symm (Sum.inr (γ.valleyRow idx hL))).val + 1,
          by omega⟩, ⟨((stepTagEquiv γ).symm (Sum.inl (γ.valleyCol idx hR))).val, by omega⟩) =
          (ZigzagPeakDiamond.apex idx, ZigzagPeakDiamond.apex idx) :=
        Prod.ext (Fin.ext (by simp [htag1])) (Fin.ext (by simp [htag2]))
      change _ = (Bv (r - 1)).count _
      dsimp [stepTagEquiv] at hpair_eq
      rw [hpair_eq, Multiset.count_eq_card_filter_eq]
      congr 1; refine Multiset.filter_congr fun a _ ↦ ?_
      rw [hqeq]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩
    · rw [Multiset.filter_eq_nil.mpr (fun a _ ⟨h1, h2⟩ ↦ hpair (hq_apex.mp (h1.trans h2))),
        Multiset.card_zero]

/-- Single-valley flip invariance for `(Sum.inl i, Sum.inr j)` with `i ≤ j`. -/
theorem staircaseBarCount_flipValley_closed {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true)
    (r : ℤ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    staircaseBarCount k f s hg.strictMono (γ.flipValley idx hL hR) r (Sum.inl i) (Sum.inr j) =
      staircaseBarCount k f s hg.strictMono γ r (Sum.inl i) (Sum.inr j) := by
  rw [staircaseBarCount_flipValley_formula hf hg γ idx hL hR r (Sum.inl i) (Sum.inr j)]
  have h1 : ¬ ((Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL) ∧
      (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR)) :=
    fun ⟨h, _⟩ ↦ by cases h
  have h2 : ¬ ((Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR) ∧
      (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL)) := by
    rintro ⟨hi, hj⟩; injection hi with hi'; injection hj with hj'
    exact not_lt_of_ge (hi' ▸ hj' ▸ hij) (γ.valleyRow_lt_valleyCol idx hL hR)
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

/-- Single-valley flip invariance for `(Sum.inl i, Sum.inl j)` with `i < j`. -/
theorem staircaseBarCount_flipValley_closedOpen {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true)
    (r : ℤ) (i j : Fin (m + 1)) :
    staircaseBarCount k f s hg.strictMono (γ.flipValley idx hL hR) r (Sum.inl i) (Sum.inl j) =
      staircaseBarCount k f s hg.strictMono γ r (Sum.inl i) (Sum.inl j) := by
  rw [staircaseBarCount_flipValley_formula hf hg γ idx hL hR r (Sum.inl i) (Sum.inl j)]
  have h1 : ¬ ((Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL) ∧
      (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR)) :=
    fun ⟨h, _⟩ ↦ by cases h
  have h2 : ¬ ((Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR) ∧
      (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL)) :=
    fun ⟨_, h⟩ ↦ by cases h
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

/-- Single-valley flip invariance for `(Sum.inr i, Sum.inr j)` with `i < j`. -/
theorem staircaseBarCount_flipValley_openClosed {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true)
    (r : ℤ) (i j : Fin (m + 1)) :
    staircaseBarCount k f s hg.strictMono (γ.flipValley idx hL hR) r (Sum.inr i) (Sum.inr j) =
      staircaseBarCount k f s hg.strictMono γ r (Sum.inr i) (Sum.inr j) := by
  rw [staircaseBarCount_flipValley_formula hf hg γ idx hL hR r (Sum.inr i) (Sum.inr j)]
  have h1 : ¬ ((Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL) ∧
      (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR)) :=
    fun ⟨_, h⟩ ↦ by cases h
  have h2 : ¬ ((Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR) ∧
      (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL)) :=
    fun ⟨h, _⟩ ↦ by cases h
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

/-- Single-valley flip invariance for the coupled open `(r - 1)` and swapped `(r)` counts when
`i < j`. -/
theorem staircaseBarCount_flipValley_open_add {k : Type u} [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true)
    (r : ℤ) (i j : Fin (m + 1)) :
    staircaseBarCount k f s hg.strictMono (γ.flipValley idx hL hR) (r - 1)
        (Sum.inr i) (Sum.inl j) +
      staircaseBarCount k f s hg.strictMono (γ.flipValley idx hL hR) r
        (Sum.inl j) (Sum.inr i) =
    staircaseBarCount k f s hg.strictMono γ (r - 1) (Sum.inr i) (Sum.inl j) +
      staircaseBarCount k f s hg.strictMono γ r (Sum.inl j) (Sum.inr i) := by
  rw [staircaseBarCount_flipValley_formula hf hg γ idx hL hR (r - 1) (Sum.inr i) (Sum.inl j),
    staircaseBarCount_flipValley_formula hf hg γ idx hL hR r (Sum.inl j) (Sum.inr i)]
  have hA : ¬ ((Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR) ∧
      (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL)) :=
    fun ⟨h, _⟩ ↦ by cases h
  have hB : ¬ ((Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL) ∧
      (Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR)) :=
    fun ⟨h, _⟩ ↦ by cases h
  rw [ite_eq_right hA, ite_eq_right hB, add_zero]
  by_cases hC : i = γ.valleyRow idx hL ∧ j = γ.valleyCol idx hR
  · have h1 : (Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL) ∧
        (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR) :=
      ⟨congrArg Sum.inr hC.1, congrArg Sum.inl hC.2⟩
    have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR) ∧
        (Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL) :=
      ⟨congrArg Sum.inl hC.2, congrArg Sum.inr hC.1⟩
    rw [ite_eq_left h1, ite_eq_left h2, hC.1, hC.2]; omega
  · have h1 : ¬ ((Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL) ∧
        (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR)) := by
      rintro ⟨ha, hb⟩; injection ha with ha'; injection hb with hb'; exact hC ⟨ha', hb'⟩
    have h2 : ¬ ((Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl (γ.valleyCol idx hR) ∧
        (Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr (γ.valleyRow idx hL)) := by
      rintro ⟨hb, ha⟩; injection ha with ha'; injection hb with hb'; exact hC ⟨ha', hb'⟩
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]

private lemma staircaseBarCount_eq_topStaircase_of_invariant {m : ℕ}
    (P : StaircasePath m → ℕ)
    (hstep : ∀ (γ : StaircasePath m) (idx : Fin (2 * m + 1))
      (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true),
      P (γ.flipValley idx hL hR) = P γ) :
    ∀ γ : StaircasePath m, P γ = P (topStaircase m) := by
  suffices h : ∀ (n : ℕ) (γ : StaircasePath m),
      (2 * m + 3) * (m + 1) - γ.area = n → P γ = P (topStaircase m) from
    fun γ ↦ h _ γ rfl
  intro n; refine Nat.strong_induction_on n fun n ih γ hn ↦ ?_
  rcases exists_valley_or_eq_topStaircase γ with ⟨idx, hL, hR⟩ | rfl
  · have hlt := γ.area_lt_flipValley idx hL hR
    have hle := (γ.flipValley idx hL hR).area_le
    rw [← hstep γ idx hL hR]
    exact ih _ (by omega) (γ.flipValley idx hL hR) rfl
  · rfl

private lemma stepTagEquiv_symm_bot_inl {m : ℕ} (i : Fin (m + 1)) :
    (stepTagEquiv (botStaircase m)).symm (Sum.inl i) = ⟨2 * i.val, by omega⟩ :=
  (stepTagEquiv (botStaircase m)).injective (by simp [stepTagEquiv])

private lemma stepTagEquiv_symm_bot_inr {m : ℕ} (i : Fin (m + 1)) :
    (stepTagEquiv (botStaircase m)).symm (Sum.inr i) = ⟨2 * i.val + 1, by omega⟩ :=
  (stepTagEquiv (botStaircase m)).injective (by simp [stepTagEquiv])

private lemma stepTagEquiv_symm_top_inl {m : ℕ} (j : Fin (m + 1)) :
    (stepTagEquiv (topStaircase m)).symm (Sum.inl j) = ⟨j.val, by omega⟩ :=
  (stepTagEquiv (topStaircase m)).injective (by simp [stepTagEquiv])

private lemma stepTagEquiv_symm_top_inr {m : ℕ} (i : Fin (m + 1)) :
    (stepTagEquiv (topStaircase m)).symm (Sum.inr i) = ⟨m + 1 + i.val, by omega⟩ :=
  (stepTagEquiv (topStaircase m)).injective (by simp [stepTagEquiv])

private lemma staircaseBarCount_eq_count {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
    (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) (hs : StrictMono s) (γ : StaircasePath m)
    (r : ℤ) (t₁ t₂ : Fin (m + 1) ⊕ Fin (m + 1)) {e₁ e₂ : Fin (2 * m + 2)}
    (h₁ : (stepTagEquiv γ).symm t₁ = e₁) (h₂ : (stepTagEquiv γ).symm t₂ = e₂) :
    staircaseBarCount k f s hs γ r t₁ t₂ =
      (zigzagBarcode γ.dir (pyramidZigzagRep k f s hs γ r)).count
        (⟨e₁.val + 1, by omega⟩, ⟨e₂.val, by omega⟩) := by
  rw [staircaseBarCount_def]; dsimp only
  simp only [stepTagEquiv] at h₁ h₂
  exact congrArg (zigzagBarcode γ.dir (pyramidZigzagRep k f s hs γ r)).count
    (Prod.ext (Fin.ext (by simp [h₁])) (Fin.ext (by simp [h₂])))

/-- Closed barcode multiplicity dictionary between `topStaircase m` and `gridClosedBarcodes` for
`i ≤ j`. -/
theorem topStaircase_count_closed {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (r : ℤ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (zigzagBarcode (topStaircase m).dir
        (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).count
        (⟨i.val + 1, by omega⟩, ⟨m + 1 + j.val, by omega⟩) =
      (gridClosedBarcodes k f s hg.strictMono r).count (s i, s j) := by
  have hinv := staircaseBarCount_eq_topStaircase_of_invariant
    (fun γ ↦ staircaseBarCount k f s hg.strictMono γ r (Sum.inl i) (Sum.inr j))
    (fun γ idx hL hR ↦ staircaseBarCount_flipValley_closed hf hg γ idx hL hR r hij)
    (botStaircase m)
  rw [staircaseBarCount_eq_count f s hg.strictMono (botStaircase m) r _ _
      (stepTagEquiv_symm_bot_inl i) (stepTagEquiv_symm_bot_inr j),
    staircaseBarCount_eq_count f s hg.strictMono (topStaircase m) r _ _
      (stepTagEquiv_symm_top_inl i) (stepTagEquiv_symm_top_inr j)] at hinv
  rw [count_gridClosedBarcodes_grid k f s hg.strictMono r i j, ite_eq_left hij]
  exact hinv.symm

/-- Open barcode multiplicity dictionary between `topStaircase m` (in degree `r`) and
`gridOpenBarcodes` (in degree `r - 1`) for `i < j`. -/
theorem topStaircase_count_open {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (r : ℤ) {i j : Fin (m + 1)} (hij : i < j) :
    (zigzagBarcode (topStaircase m).dir
        (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).count
        (⟨j.val + 1, by omega⟩, ⟨m + 1 + i.val, by omega⟩) =
      (gridOpenBarcodes k f s hg.strictMono (r - 1)).count (s i, s j) := by
  have hinv := staircaseBarCount_eq_topStaircase_of_invariant
    (fun γ ↦ staircaseBarCount k f s hg.strictMono γ (r - 1) (Sum.inr i) (Sum.inl j) +
      staircaseBarCount k f s hg.strictMono γ r (Sum.inl j) (Sum.inr i))
    (fun γ idx hL hR ↦ staircaseBarCount_flipValley_open_add hf hg γ idx hL hR r i j)
    (botStaircase m)
  rw [staircaseBarCount_eq_count f s hg.strictMono (botStaircase m) (r - 1) _ _
      (stepTagEquiv_symm_bot_inr i) (stepTagEquiv_symm_bot_inl j),
    staircaseBarCount_eq_count f s hg.strictMono (botStaircase m) r _ _
      (stepTagEquiv_symm_bot_inl j) (stepTagEquiv_symm_bot_inr i),
    staircaseBarCount_eq_count f s hg.strictMono (topStaircase m) (r - 1) _ _
      (stepTagEquiv_symm_top_inr i) (stepTagEquiv_symm_top_inl j),
    staircaseBarCount_eq_count f s hg.strictMono (topStaircase m) r _ _
      (stepTagEquiv_symm_top_inl j) (stepTagEquiv_symm_top_inr i)] at hinv
  have hbot0 : (zigzagBarcode (botStaircase m).dir
      (pyramidZigzagRep k f s hg.strictMono (botStaircase m) r)).count
      (⟨2 * j.val + 1, by omega⟩, ⟨2 * i.val + 1, by omega⟩) = 0 := by
    rw [Multiset.count_eq_zero]; intro hmem
    have hle := mem_zigzagBarcode_le (isFinDim_pyramidZigzagRep hg (botStaircase m) r) hmem
    rw [Fin.le_def] at hle; dsimp at hle; have hij' : i.val < j.val := hij; omega
  have htop0 : (zigzagBarcode (topStaircase m).dir
      (pyramidZigzagRep k f s hg.strictMono (topStaircase m) (r - 1))).count
      (⟨m + 1 + i.val + 1, by omega⟩, ⟨j.val, by omega⟩) = 0 := by
    rw [Multiset.count_eq_zero]; intro hmem
    have hle := mem_zigzagBarcode_le (isFinDim_pyramidZigzagRep hg (topStaircase m) (r - 1)) hmem
    rw [Fin.le_def] at hle; dsimp at hle; have hjlt := j.isLt; omega
  rw [hbot0, htop0, add_zero, zero_add] at hinv
  rw [count_gridOpenBarcodes_grid k f s hg.strictMono (r - 1) i j, ite_eq_left hij]
  exact hinv.symm

/-- Closed-open barcode multiplicity dictionary between `topStaircase m` and
`gridClosedOpenBarcodes` for `i < j`. -/
theorem topStaircase_count_closedOpen {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (r : ℤ) {i j : Fin (m + 1)} (hij : i < j) :
    (zigzagBarcode (topStaircase m).dir
        (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).count
        (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩) =
      (gridClosedOpenBarcodes k f s hg.strictMono r).count (s i, s j) := by
  have hinv := staircaseBarCount_eq_topStaircase_of_invariant
    (fun γ ↦ staircaseBarCount k f s hg.strictMono γ r (Sum.inl i) (Sum.inl j))
    (fun γ idx hL hR ↦ staircaseBarCount_flipValley_closedOpen hf hg γ idx hL hR r i j)
    (botStaircase m)
  rw [staircaseBarCount_eq_count f s hg.strictMono (botStaircase m) r _ _
      (stepTagEquiv_symm_bot_inl i) (stepTagEquiv_symm_bot_inl j),
    staircaseBarCount_eq_count f s hg.strictMono (topStaircase m) r _ _
      (stepTagEquiv_symm_top_inl i) (stepTagEquiv_symm_top_inl j)] at hinv
  rw [count_gridClosedOpenBarcodes_grid k f s hg.strictMono r i j, ite_eq_left hij]
  exact hinv.symm

/-- Open-closed barcode multiplicity dictionary between `topStaircase m` and
`gridOpenClosedBarcodes` for `i < j`. -/
theorem topStaircase_count_openClosed {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (r : ℤ) {i j : Fin (m + 1)} (hij : i < j) :
    (zigzagBarcode (topStaircase m).dir
        (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).count
        (⟨m + 2 + i.val, by omega⟩, ⟨m + 1 + j.val, by omega⟩) =
      (gridOpenClosedBarcodes k f s hg.strictMono r).count (s i, s j) := by
  have hinv := staircaseBarCount_eq_topStaircase_of_invariant
    (fun γ ↦ staircaseBarCount k f s hg.strictMono γ r (Sum.inr i) (Sum.inr j))
    (fun γ idx hL hR ↦ staircaseBarCount_flipValley_openClosed hf hg γ idx hL hR r i j)
    (botStaircase m)
  rw [staircaseBarCount_eq_count f s hg.strictMono (botStaircase m) r _ _
      (stepTagEquiv_symm_bot_inr i) (stepTagEquiv_symm_bot_inr j),
    staircaseBarCount_eq_count f s hg.strictMono (topStaircase m) r _ _
      (stepTagEquiv_symm_top_inr i) (stepTagEquiv_symm_top_inr j)] at hinv
  have heq_top : (⟨(m + 1 + i.val) + 1, by omega⟩ : Fin (2 * m + 3)) = ⟨m + 2 + i.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq_top] at hinv
  rw [count_gridOpenClosedBarcodes_grid k f s hg.strictMono r i j, ite_eq_left hij]
  exact hinv.symm

/-- Every interval `pq` in `zigzagBarcode` of `topStaircase m` falls into one of the four disjoint
endpoint families corresponding to closed, open, closed-open, and open-closed grid barcodes. -/
theorem mem_topStaircase_cases {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (r : ℤ)
    {pq : Fin (2 * m + 3) × Fin (2 * m + 3)}
    (hpq : pq ∈ zigzagBarcode (topStaircase m).dir
      (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)) :
    (∃ i j : Fin (m + 1), i ≤ j ∧
        pq = (⟨i.val + 1, by omega⟩, ⟨m + 1 + j.val, by omega⟩)) ∨
      (∃ i j : Fin (m + 1), i < j ∧
        pq = (⟨j.val + 1, by omega⟩, ⟨m + 1 + i.val, by omega⟩)) ∨
      (∃ i j : Fin (m + 1), i < j ∧
        pq = (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)) ∨
      (∃ i j : Fin (m + 1), i < j ∧
        pq = (⟨m + 2 + i.val, by omega⟩, ⟨m + 1 + j.val, by omega⟩)) := by
  obtain ⟨hp0, hpq_le, hqlast⟩ :=
    mem_zigzagBarcode_pyramidZigzagRep_bounds hg (topStaircase m) r hpq
  have hp_pos : 0 < pq.1.val := hp0; have hq_lt : pq.2.val < 2 * m + 2 := hqlast
  have hpq' : pq.1.val ≤ pq.2.val := hpq_le
  by_cases hp_top : pq.1.val ≤ m + 1
  · let p : Fin (m + 1) := ⟨pq.1.val - 1, by omega⟩
    by_cases hq_top : pq.2.val ≤ m
    · let q : Fin (m + 1) := ⟨pq.2.val, by omega⟩
      exact Or.inr (Or.inr (Or.inl ⟨p, q, by rw [Fin.lt_def]; dsimp [p, q]; omega,
        Prod.ext (Fin.ext (by dsimp [p]; omega)) (Fin.ext rfl)⟩))
    · let q : Fin (m + 1) := ⟨pq.2.val - (m + 1), by omega⟩
      by_cases hpq_cmp : p ≤ q
      · exact Or.inl ⟨p, q, hpq_cmp,
          Prod.ext (Fin.ext (by dsimp [p]; omega)) (Fin.ext (by dsimp [q]; omega))⟩
      · exact Or.inr (Or.inl ⟨q, p, lt_of_not_ge hpq_cmp,
          Prod.ext (Fin.ext (by dsimp [p]; omega)) (Fin.ext (by dsimp [q]; omega))⟩)
  · let p : Fin (m + 1) := ⟨pq.1.val - (m + 2), by omega⟩
    let q : Fin (m + 1) := ⟨pq.2.val - (m + 1), by omega⟩
    exact Or.inr (Or.inr (Or.inr ⟨p, q, by rw [Fin.lt_def]; dsimp [p, q]; omega,
      Prod.ext (Fin.ext (by dsimp [p]; omega)) (Fin.ext (by dsimp [q]; omega))⟩))

end StaircaseSweep

end Papers.arxiv_1904_02626
