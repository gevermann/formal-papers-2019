module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.OrlinStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amortized Star-BCP Updates, Lazy Reclassification, and Lemma 4.3 (Section 4.2)

Implements post-augmentation updates to the star-partitioned BCP structures (`main.tex:1290-1302`),
lazy light/heavy reclassification with explicit potential function `starPot`, scale-boundary
activation of newly alive demand vertices into `idxIso`, and proves **Lemma 4.3**.

## Main definitions

* `starPot1`, `starPot`: lazy reclassification potential (`4 * (2s - |B_a⋆|)` for heavy `a`,
  `4 * (|B_a⋆| - s)` for light `a`).
* `updateStarOneEdge`: pure edge-flip + lazy reclassification producing BCP ops and updated
  `(isHeavy, heavyShift)`.
* `updateStarDiff`: updates the star-BCPs from `F` to `F'` across `≤ |F \ F'| + |F' \ F|` flipped
  edges.
* `activateAliveOps`: inserts newly alive isolated demand vertices at scale boundaries.
* `starSearchAndAug`: combined Hungarian search, rewind, augmentation, and amortized star-BCP
  update.

## Main results

* `updateStarOneEdge_spec`: every single edge flip preserves `StarBcpAligned` with amortized cost
  `ops.length + starPot n F₁ isHeavy' ≤ starPot n F isHeavy + 6`.
* `updateStarDiff_spec`: updating across a path of length `≤ 2 * r` preserves `StarBcpAligned` with
  amortized cost `ops.length + starPot n F' isHeavy' ≤ starPot n F isHeavy + 12 * r`.
* `lemma_orlin_search_amortized` (**Lemma 4.3**, `main.tex:1300-1302`): when `r ≤ √n`, each
  Hungarian search + augmentation + star-BCP update + rewind runs in
  `O(r √n polylog n)` amortized time (w.r.t. `B * starPot`).
-/

namespace Papers.arxiv_1903_09358

open Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Lazy Reclassification Potential -/

/-- Per-vertex lazy reclassification potential for `a : Fin r`. -/
@[expose] def starPot1 (n : ℕ) (F : Finset (Fin r × Fin n)) (isHeavy : Fin r → Bool)
    (a : Fin r) : ℕ :=
  if isHeavy a then 4 * (2 * starThresh n - (bipStarOf F a).card)
  else 4 * ((bipStarOf F a).card - starThresh n)

/-- Total lazy reclassification potential across all `a : Fin r`. -/
@[expose] def starPot (n : ℕ) (F : Finset (Fin r × Fin n)) (isHeavy : Fin r → Bool) : ℕ :=
  ∑ a : Fin r, starPot1 n F isHeavy a

theorem starPot_empty : starPot (r := r) n ∅ (fun _ => false) = 0 := by
  unfold starPot starPot1
  refine Finset.sum_eq_zero fun a _ => ?_
  have h0 : bipStarOf (∅ : Finset (Fin r × Fin n)) a = ∅ := by
    ext b; simp [mem_bipStarOf]
  simp [h0]

/-! ### Single-Edge Star-BCP Update and Lazy Reclassification -/

/-- Unique BCP index and stored `B`-weight of an alive vertex `b` in `(F, isHeavy, heavyShift)`. -/
noncomputable def starBucket (F : Finset (Fin r × Fin n)) (isHeavy : Fin r → Bool)
    (heavyShift : Fin r → ℝ) (πB : Fin n → ℝ) (b : Fin n) : Fin (r + 3) × ℝ :=
  if h0 : bipDegB F b = 0 then (idxIso r, πB b)
  else if 2 ≤ bipDegB F b then (idxMulti r, πB b)
  else
    let a :=
      have := Classical.dec (∃ a : Fin r, b ∈ bipStarOf F a)
      if h : ∃ a : Fin r, b ∈ bipStarOf F a then Classical.choose h else ⟨0, by
      by_contra hr
      have hr0 : r = 0 := by omega
      have hdeg0 : bipDegB F b = 0 := by
        rw [bipDegB_eq_card]; refine Finset.card_eq_zero.mpr ?_
        ext x; exact absurd x.2 (by omega)
      exact h0 hdeg0⟩
    if isHeavy a then (idxHeavy a, πB b - heavyShift a) else (idxLight r, πB b)

/-- Helper: `bipStarOf` equality when `b` has degree `1` in `F`. -/
private theorem mem_bipStarAll_of_deg_one {F : Finset (Fin r × Fin n)} {b : Fin n}
    (h : bipDegB F b = 1) : b ∈ bipStarAll F :=
  mem_bipStarAll.mpr h

private theorem bipDegB_insert_eq {F : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n}
    (hnot : (a, b) ∉ F) :
    bipDegB (insert (a, b) F) b = bipDegB F b + 1 ∧
    ∀ b' ≠ b, bipDegB (insert (a, b) F) b' = bipDegB F b' := by
  constructor
  · rw [bipDegB_eq_card, bipDegB_eq_card]
    have hEq : (Finset.univ.filter fun x : Fin r => (x, b) ∈ insert (a, b) F) =
        insert a (Finset.univ.filter fun x : Fin r => (x, b) ∈ F) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq, and_true]
    have ha_not : a ∉ Finset.univ.filter fun x : Fin r => (x, b) ∈ F := by simp [hnot]
    rw [hEq, Finset.card_insert_of_notMem ha_not]
  · intro b' hne
    rw [bipDegB_eq_card, bipDegB_eq_card]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq,
      hne, and_false, false_or]

private theorem bipDegB_erase_eq {F : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n}
    (hin : (a, b) ∈ F) :
    bipDegB (F.erase (a, b)) b + 1 = bipDegB F b ∧
    ∀ b' ≠ b, bipDegB (F.erase (a, b)) b' = bipDegB F b' := by
  have hnot : (a, b) ∉ F.erase (a, b) := Finset.notMem_erase _ _
  have h1 := bipDegB_insert_eq hnot
  rw [Finset.insert_erase hin] at h1
  exact ⟨h1.1.symm, fun b' hne => (h1.2 b' hne).symm⟩

private theorem bipStarOf_other_eq {F F₁ : Finset (Fin r × Fin n)} {e : Fin r × Fin n}
    (hdiff : ∀ e' : Fin r × Fin n, e'.2 ≠ e.2 → (e' ∈ F₁ ↔ e' ∈ F)) :
    ∀ a : Fin r, ∀ b ≠ e.2, b ∈ bipStarOf F₁ a ↔ b ∈ bipStarOf F a := by
  intro a b hne
  have hdeg : bipDegB F₁ b = bipDegB F b := by
    rw [bipDegB_eq_card, bipDegB_eq_card]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdiff (x, b) hne
  simp only [mem_bipStarOf, mem_bipStarAll, hdeg, hdiff (a, b) hne]

/-- Move a single alive vertex `b` from its `F`-bucket to its `F₁`-bucket, then lazily reclassify
at most one `a : Fin r` if its star crossed `< s` or `> 2 * s`. Returns `(isHeavy', heavyShift',
ops)`. -/
noncomputable def updateStarOneEdge (F F₁ : Finset (Fin r × Fin n)) (b_e : Fin n)
    (πB : Fin n → ℝ) (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ) :
    (Fin r → Bool) × (Fin r → ℝ) × List (Fin (r + 3) × BcpOp r n) :=
  let oldB := starBucket F isHeavy heavyShift πB b_e
  let newB := starBucket F₁ isHeavy heavyShift πB b_e
  let moveOps : List (Fin (r + 3) × BcpOp r n) :=
    [(oldB.1, .deleteB b_e), (newB.1, .insertB b_e newB.2)]
  -- Check if any `a : Fin r` now violates `heavy_lb` or `light_ub`.
  have := Classical.dec (∃ a : Fin r, isHeavy a = true ∧ (bipStarOf F₁ a).card < starThresh n)
  if hH : ∃ a : Fin r, isHeavy a = true ∧ (bipStarOf F₁ a).card < starThresh n then
    let a := Classical.choose hH
    let bs := finsetToListB (bipStarOf F₁ a)
    let reOps :=
      bs.map (fun b => (idxHeavy a, (BcpOp.deleteB b : BcpOp r n))) ++
      bs.map (fun b => (idxLight r, (BcpOp.insertB b (πB b) : BcpOp r n)))
    (Function.update isHeavy a false, Function.update heavyShift a 0, moveOps ++ reOps)
  else
    have := Classical.dec
      (∃ a : Fin r, isHeavy a = false ∧ 2 * starThresh n < (bipStarOf F₁ a).card)
    if hL : ∃ a : Fin r, isHeavy a = false ∧ 2 * starThresh n < (bipStarOf F₁ a).card then
    let a := Classical.choose hL
    let bs := finsetToListB (bipStarOf F₁ a)
    let reOps :=
      bs.map (fun b => (idxLight r, (BcpOp.deleteB b : BcpOp r n))) ++
      bs.map (fun b => (idxHeavy a, (BcpOp.insertB b (πB b) : BcpOp r n)))
    (Function.update isHeavy a true, Function.update heavyShift a 0, moveOps ++ reOps)
  else
    (isHeavy, heavyShift, moveOps)

/-- Helper: moving a single alive `b_e` between `F` and `F₁` (differing only at `b_e` with
`|deg F₁ b_e - deg F b_e| = 1`) updates all `r + 3` BCP active sets and weights cleanly
(prior to optional lazy reclassification). -/
private theorem moveOneEdge_bcp_spec {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F F₁ : Finset (Fin r × Fin n)} {e : Fin r × Fin n} {Δ : ℝ}
    (hdiff : ∀ e' : Fin r × Fin n, e'.2 ≠ e.2 → (e' ∈ F₁ ↔ e' ∈ F))
    (_hstep : bipDegB F₁ e.2 = bipDegB F e.2 + 1 ∨ bipDegB F₁ e.2 + 1 = bipDegB F e.2)
    (halive : e.2 ∈ orlinAliveB sd Δ)
    {πB : Fin n → ℝ} {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    {st : Fin (r + 3) → BcpState r n}
    (hal : StarBcpAligned sd F πB Δ isHeavy heavyShift st) :
    let oldB := starBucket F isHeavy heavyShift πB e.2
    let newB := starBucket F₁ isHeavy heavyShift πB e.2
    let st₁ := applyMultiOps c [(oldB.1, .deleteB e.2), (newB.1, .insertB e.2 newB.2)] st
    (∀ idx : Fin (r + 3), (st₁ idx).activeA = ∅) ∧
    (st₁ (idxIso r)).activeB = (orlinAliveB sd Δ).filter (fun b => bipDegB F₁ b = 0) ∧
    (∀ b ∈ (st₁ (idxIso r)).activeB, (st₁ (idxIso r)).weightB b = πB b) ∧
    (st₁ (idxMulti r)).activeB = bipMulti F₁ ∧
    (∀ b ∈ (st₁ (idxMulti r)).activeB, (st₁ (idxMulti r)).weightB b = πB b) ∧
    (st₁ (idxLight r)).activeB = (bipStarAll F₁).filter (fun b =>
      ∃ a : Fin r, isHeavy a = false ∧ b ∈ bipStarOf F₁ a) ∧
    (∀ b ∈ (st₁ (idxLight r)).activeB, (st₁ (idxLight r)).weightB b = πB b) ∧
    (∀ a : Fin r, (st₁ (idxHeavy a)).activeB = if isHeavy a then bipStarOf F₁ a else ∅) ∧
    (∀ a : Fin r, ∀ b ∈ (st₁ (idxHeavy a)).activeB,
      (st₁ (idxHeavy a)).weightB b + heavyShift a = πB b) := by
  classical
  dsimp only
  set oldB := starBucket F isHeavy heavyShift πB e.2
  set newB := starBucket F₁ isHeavy heavyShift πB e.2
  set st0 := Function.update st oldB.1 (bcpStep c (st oldB.1) (.deleteB e.2)).1
  set st₁ := Function.update st0 newB.1 (bcpStep c (st0 newB.1) (.insertB e.2 newB.2)).1
  have hst₁_eq :
      applyMultiOps c [(oldB.1, .deleteB e.2), (newB.1, .insertB e.2 newB.2)] st = st₁ := by
    simp [st0, st₁]
  rw [hst₁_eq]
  -- Characterize exact membership of `b` in every BCP index `idx` w.r.t. a graph `G`:
  let wantB (G : Finset (Fin r × Fin n)) (idx : Fin (r + 3)) : Finset (Fin n) :=
    if idx = idxIso r then (orlinAliveB sd Δ).filter fun b => bipDegB G b = 0
    else if idx = idxMulti r then bipMulti G
    else if idx = idxLight r then (bipStarAll G).filter fun b =>
      ∃ a : Fin r, isHeavy a = false ∧ b ∈ bipStarOf G a
    else if h : ∃ a : Fin r, idx = idxHeavy a then
      let a := Classical.choose h
      if isHeavy a then bipStarOf G a else ∅
    else ∅
  -- Every `idx : Fin (r + 3)` is one of `idxIso`, `idxMulti`, `idxLight`, or `idxHeavy a`.
  have hidx_cases : ∀ idx : Fin (r + 3),
      idx = idxIso r ∨ idx = idxMulti r ∨ idx = idxLight r ∨ ∃ a : Fin r, idx = idxHeavy a := by
    intro idx
    by_cases h0 : idx.1 = 0
    · left; exact Fin.ext h0
    · by_cases h1 : idx.1 = 1
      · right; left; exact Fin.ext h1
      · by_cases h2 : idx.1 = 2
        · right; right; left; exact Fin.ext h2
        · right; right; right
          exact ⟨⟨idx.1 - 3, by omega⟩, Fin.ext (by simp [idxHeavy_val]; omega)⟩
  have hst_want : ∀ idx : Fin (r + 3), (st idx).activeB = wantB F idx := by
    intro idx
    rcases hidx_cases idx with rfl | rfl | rfl | ⟨a, rfl⟩
    · simp [wantB, hal.iso_B]
    · simp [wantB, idxIso_ne_idxMulti.symm, hal.multi_B]
    · simp [wantB, idxIso_ne_idxLight.symm, idxMulti_ne_idxLight.symm, hal.light_B]
    · have hex : ∃ a' : Fin r, idxHeavy a = idxHeavy a' := ⟨a, rfl⟩
      have hch : Classical.choose hex = a := idxHeavy_injective (Classical.choose_spec hex).symm
      simp only [wantB, (idxIso_ne_idxHeavy a).symm, (idxMulti_ne_idxHeavy a).symm,
        (idxLight_ne_idxHeavy a).symm, ↓reduceIte, hex, ↓reduceDIte, hch]
      exact hal.heavy_B a
  -- Key characterization of `starBucket G`: for `e.2 ∈ orlinAliveB`,
  -- `e.2 ∈ wantB G idx ↔ idx = bucket.1`.
  have hbucket_iff : ∀ (G : Finset (Fin r × Fin n)) (idx : Fin (r + 3)),
      e.2 ∈ wantB G idx ↔ idx = (starBucket G isHeavy heavyShift πB e.2).1 := by
    intro G idx
    unfold starBucket
    by_cases h0 : bipDegB G e.2 = 0
    · simp only [h0, ↓reduceDIte]
      rcases hidx_cases idx with rfl | rfl | rfl | ⟨a, rfl⟩
      · simp [wantB, halive, h0]
      · simp [wantB, idxIso_ne_idxMulti.symm, mem_bipMulti, h0]
      · simp [wantB, idxIso_ne_idxLight.symm, idxMulti_ne_idxLight.symm, mem_bipStarAll, h0]
      · have hex : ∃ a' : Fin r, idxHeavy a = idxHeavy a' := ⟨a, rfl⟩
        have hch : Classical.choose hex = a := idxHeavy_injective (Classical.choose_spec hex).symm
        simp only [wantB, (idxIso_ne_idxHeavy a).symm, (idxMulti_ne_idxHeavy a).symm,
          (idxLight_ne_idxHeavy a).symm, ↓reduceIte, hex, ↓reduceDIte, hch]
        split_ifs <;> simp [mem_bipStarOf, mem_bipStarAll, h0]
    · by_cases h2 : 2 ≤ bipDegB G e.2
      · simp only [h0, h2, ↓reduceDIte, ↓reduceIte]
        rcases hidx_cases idx with rfl | rfl | rfl | ⟨a, rfl⟩
        · simp [wantB, idxIso_ne_idxMulti, h0]
        · simp [wantB, idxIso_ne_idxMulti.symm, mem_bipMulti, h2]
        · have hne1 : bipDegB G e.2 ≠ 1 := by omega
          simp [wantB, idxIso_ne_idxLight.symm, idxMulti_ne_idxLight.symm, mem_bipStarAll, hne1]
        · have hex : ∃ a' : Fin r, idxHeavy a = idxHeavy a' := ⟨a, rfl⟩
          have hch : Classical.choose hex = a := idxHeavy_injective (Classical.choose_spec hex).symm
          have hne1 : bipDegB G e.2 ≠ 1 := by omega
          simp only [wantB, (idxIso_ne_idxHeavy a).symm, (idxMulti_ne_idxHeavy a).symm,
            (idxLight_ne_idxHeavy a).symm, ↓reduceIte, hex, ↓reduceDIte, hch]
          split_ifs <;> simp [mem_bipStarOf, mem_bipStarAll, hne1]
      · have h1 : bipDegB G e.2 = 1 := by omega
        have hbS : e.2 ∈ bipStarAll G := mem_bipStarAll_of_deg_one h1
        obtain ⟨a₀, ha₀, huniq⟩ := existsUnique_mem_bipStarOf hbS
        have hex_a : ∃ a : Fin r, e.2 ∈ bipStarOf G a := ⟨a₀, ha₀⟩
        have hch_a : Classical.choose hex_a = a₀ := huniq _ (Classical.choose_spec hex_a)
        simp only [h0, h2, ↓reduceDIte, ↓reduceIte, hex_a, hch_a]
        cases hH : isHeavy a₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hidx_cases idx with rfl | rfl | rfl | ⟨a, rfl⟩
          · simp [wantB, idxIso_ne_idxLight, h0]
          · simp [wantB, idxIso_ne_idxMulti.symm, idxMulti_ne_idxLight, mem_bipMulti, h2]
          · simp only [wantB, idxIso_ne_idxLight.symm, idxMulti_ne_idxLight.symm, ↓reduceIte,
              Finset.mem_filter, iff_true]
            exact ⟨hbS, a₀, hH, ha₀⟩
          · have hex : ∃ a' : Fin r, idxHeavy a = idxHeavy a' := ⟨a, rfl⟩
            have hch : Classical.choose hex = a :=
              idxHeavy_injective (Classical.choose_spec hex).symm
            simp only [wantB, (idxIso_ne_idxHeavy a).symm, (idxMulti_ne_idxHeavy a).symm,
              (idxLight_ne_idxHeavy a).symm, ↓reduceIte, hex, ↓reduceDIte, hch, iff_false]
            split_ifs with hHa
            · intro hba
              have hEq : a = a₀ := huniq a hba
              rw [hEq, hH] at hHa; cases hHa
            · simp
        · simp only [↓reduceIte]
          rcases hidx_cases idx with rfl | rfl | rfl | ⟨a, rfl⟩
          · simp [wantB, idxIso_ne_idxHeavy, h0]
          · simp [wantB, idxIso_ne_idxMulti.symm, idxMulti_ne_idxHeavy, mem_bipMulti, h2]
          · simp only [wantB, idxIso_ne_idxLight.symm, idxMulti_ne_idxLight.symm,
              idxLight_ne_idxHeavy, ↓reduceIte, Finset.mem_filter, iff_false]
            rintro ⟨_, a', hna', hba'⟩
            have hEq : a' = a₀ := huniq a' hba'
            rw [hEq, hH] at hna'; cases hna'
          · have hex : ∃ a' : Fin r, idxHeavy a = idxHeavy a' := ⟨a, rfl⟩
            have hch : Classical.choose hex = a :=
              idxHeavy_injective (Classical.choose_spec hex).symm
            simp only [wantB, (idxIso_ne_idxHeavy a).symm, (idxMulti_ne_idxHeavy a).symm,
              (idxLight_ne_idxHeavy a).symm, ↓reduceIte, hex, ↓reduceDIte, hch]
            constructor
            · intro hm
              split_ifs at hm with hHa
              · rw [huniq a hm]
              · simp at hm
            · intro hEq
              have haEq : a = a₀ := idxHeavy_injective hEq
              subst haEq; simp [hH, ha₀]
  -- Also check `newB.2` matches the required weight for `newB.1`!
  have hnew_w :
      (newB.1 = idxIso r → newB.2 = πB e.2) ∧
      (newB.1 = idxMulti r → newB.2 = πB e.2) ∧
      (newB.1 = idxLight r → newB.2 = πB e.2) ∧
      (∀ a : Fin r, newB.1 = idxHeavy a → newB.2 + heavyShift a = πB e.2) := by
    dsimp only [newB]; unfold starBucket
    by_cases h0 : bipDegB F₁ e.2 = 0
    · simp only [h0, ↓reduceDIte]
      exact ⟨fun _ => trivial, fun h => absurd h idxIso_ne_idxMulti,
        fun h => absurd h idxIso_ne_idxLight, fun a h => absurd h (idxIso_ne_idxHeavy a)⟩
    · by_cases h2 : 2 ≤ bipDegB F₁ e.2
      · simp only [h0, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨fun h => absurd h idxIso_ne_idxMulti.symm, fun _ => trivial,
          fun h => absurd h idxMulti_ne_idxLight, fun a h => absurd h (idxMulti_ne_idxHeavy a)⟩
      · have h1 : bipDegB F₁ e.2 = 1 := by omega
        obtain ⟨a₀, ha₀, huniq⟩ := existsUnique_mem_bipStarOf (mem_bipStarAll_of_deg_one h1)
        have hex_a : ∃ a : Fin r, e.2 ∈ bipStarOf F₁ a := ⟨a₀, ha₀⟩
        have hch_a : Classical.choose hex_a = a₀ := huniq _ (Classical.choose_spec hex_a)
        simp only [h0, h2, ↓reduceDIte, ↓reduceIte, hex_a, hch_a]
        cases hH : isHeavy a₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => absurd h idxIso_ne_idxLight.symm,
            fun h => absurd h idxMulti_ne_idxLight.symm, fun _ => trivial,
            fun a h => absurd h (idxLight_ne_idxHeavy a)⟩
        · simp only [↓reduceIte]
          refine ⟨fun h => absurd h (idxIso_ne_idxHeavy a₀).symm,
            fun h => absurd h (idxMulti_ne_idxHeavy a₀).symm,
            fun h => absurd h (idxLight_ne_idxHeavy a₀).symm, fun a h => ?_⟩
          have haEq : a₀ = a := idxHeavy_injective h
          subst haEq; ring
  -- For every `idx`, `(st₁ idx).activeB = wantB F₁ idx`!
  have hst₁_want : ∀ idx : Fin (r + 3), (st₁ idx).activeB = wantB F₁ idx := by
    intro idx
    have hother : ∀ b ≠ e.2, b ∈ wantB F₁ idx ↔ b ∈ wantB F idx := by
      intro b hne
      have hdeg : bipDegB F₁ b = bipDegB F b := by
        rw [bipDegB_eq_card, bipDegB_eq_card]; congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hdiff (x, b) hne
      rcases hidx_cases idx with rfl | rfl | rfl | ⟨a, rfl⟩
      · simp [wantB, hdeg]
      · simp [wantB, idxIso_ne_idxMulti.symm, mem_bipMulti, hdeg]
      · simp [wantB, idxIso_ne_idxLight.symm, idxMulti_ne_idxLight.symm, mem_bipStarAll, hdeg,
          bipStarOf_other_eq hdiff _ b hne]
      · have hex : ∃ a' : Fin r, idxHeavy a = idxHeavy a' := ⟨a, rfl⟩
        have hch : Classical.choose hex = a := idxHeavy_injective (Classical.choose_spec hex).symm
        simp only [wantB, (idxIso_ne_idxHeavy a).symm, (idxMulti_ne_idxHeavy a).symm,
          (idxLight_ne_idxHeavy a).symm, ↓reduceIte, hex, ↓reduceDIte, hch]
        split_ifs
        · exact bipStarOf_other_eq hdiff a b hne
        · simp
    ext b
    by_cases hbe : b = e.2
    · subst hbe
      rw [hbucket_iff F₁ idx]
      by_cases hnew : idx = newB.1
      · subst hnew; simp [st₁, newB]
      · have hne_new : idx ≠ (starBucket F₁ isHeavy heavyShift πB e.2).1 := hnew
        simp only [st₁, Function.update_of_ne hnew, eq_false hne_new, iff_false]
        by_cases hold : idx = oldB.1
        · subst hold; simp [st0]
        · simp only [st0, Function.update_of_ne hold, hst_want idx, hbucket_iff F idx]
          exact hold
    · rw [hother b hbe, ← hst_want idx]
      by_cases hnew : idx = newB.1
      · subst hnew
        simp only [st₁, Function.update_self, bcpStep_insertB, Finset.mem_insert, hbe, false_or]
        by_cases hold : newB.1 = oldB.1
        · rw [hold]; simp [st0, bcpStep_deleteB, hbe]
        · simp [st0, Function.update_of_ne hold]
      · simp only [st₁, Function.update_of_ne hnew]
        by_cases hold : idx = oldB.1
        · subst hold; simp [st0, bcpStep_deleteB, hbe]
        · simp [st0, Function.update_of_ne hold]
  -- Also check weights on `(st₁ idx)` for `b ≠ e.2`: unchanged from `st idx`!
  have hst₁_w_ne : ∀ idx : Fin (r + 3), ∀ b ≠ e.2, (st₁ idx).weightB b = (st idx).weightB b := by
    intro idx b hne
    by_cases hnew : idx = newB.1
    · subst hnew
      simp only [st₁, Function.update_self, bcpStep_insertB, Function.update_of_ne hne]
      by_cases hold : newB.1 = oldB.1
      · rw [hold]; simp [st0, bcpStep_deleteB]
      · simp [st0, Function.update_of_ne hold]
    · simp only [st₁, Function.update_of_ne hnew]
      by_cases hold : idx = oldB.1
      · subst hold; simp [st0, bcpStep_deleteB]
      · simp [st0, Function.update_of_ne hold]
  have hst₁_w_eq : ∀ idx : Fin (r + 3), e.2 ∈ (st₁ idx).activeB →
      (st₁ idx).weightB e.2 = newB.2 ∧ idx = newB.1 := by
    intro idx hm
    rw [hst₁_want idx, hbucket_iff F₁ idx] at hm
    subst hm
    exact ⟨by simp [st₁, newB], rfl⟩
  have hst₁_A : ∀ idx : Fin (r + 3), (st₁ idx).activeA = ∅ := by
    intro idx
    by_cases hnew : idx = newB.1
    · subst hnew
      simp only [st₁, Function.update_self, bcpStep_insertB]
      by_cases hold : newB.1 = oldB.1
      · rw [hold]; simp [st0, bcpStep_deleteB, hal.all_A_empty]
      · simp [st0, Function.update_of_ne hold, hal.all_A_empty]
    · simp only [st₁, Function.update_of_ne hnew]
      by_cases hold : idx = oldB.1
      · subst hold; simp [st0, bcpStep_deleteB, hal.all_A_empty]
      · simp [st0, Function.update_of_ne hold, hal.all_A_empty]
  have hst_want_mem : ∀ idx b, b ≠ e.2 → b ∈ (st₁ idx).activeB → b ∈ (st idx).activeB := by
    intro idx b hne hm
    rw [hst₁_want idx] at hm
    rw [hst_want idx]
    have hdeg : bipDegB F₁ b = bipDegB F b := by
      rw [bipDegB_eq_card, bipDegB_eq_card]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdiff (x, b) hne
    rcases hidx_cases idx with rfl | rfl | rfl | ⟨a, rfl⟩
    · simpa [wantB, hdeg] using hm
    · simpa [wantB, idxIso_ne_idxMulti.symm, mem_bipMulti, hdeg] using hm
    · simpa [wantB, idxIso_ne_idxLight.symm, idxMulti_ne_idxLight.symm, mem_bipStarAll, hdeg,
        bipStarOf_other_eq hdiff _ b hne] using hm
    · have hex : ∃ a' : Fin r, idxHeavy a = idxHeavy a' := ⟨a, rfl⟩
      have hch : Classical.choose hex = a := idxHeavy_injective (Classical.choose_spec hex).symm
      simp only [wantB, (idxIso_ne_idxHeavy a).symm, (idxMulti_ne_idxHeavy a).symm,
        (idxLight_ne_idxHeavy a).symm, ↓reduceIte, hex, ↓reduceDIte, hch] at hm ⊢
      split_ifs at hm ⊢
      · exact (bipStarOf_other_eq hdiff a b hne).mp hm
      · exact hm
  refine ⟨hst₁_A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [wantB] using hst₁_want (idxIso r)
  · intro b hb
    by_cases hbe : b = e.2
    · subst hbe; obtain ⟨hw, hEq⟩ := hst₁_w_eq _ hb; rw [hw, hnew_w.1 hEq.symm]
    · rw [hst₁_w_ne _ b hbe]; exact hal.iso_wB b (hst_want_mem _ b hbe hb)
  · simpa [wantB, idxIso_ne_idxMulti.symm] using hst₁_want (idxMulti r)
  · intro b hb
    by_cases hbe : b = e.2
    · subst hbe; obtain ⟨hw, hEq⟩ := hst₁_w_eq _ hb; rw [hw, hnew_w.2.1 hEq.symm]
    · rw [hst₁_w_ne _ b hbe]; exact hal.multi_wB b (hst_want_mem _ b hbe hb)
  · simpa [wantB, idxIso_ne_idxLight.symm, idxMulti_ne_idxLight.symm] using hst₁_want (idxLight r)
  · intro b hb
    by_cases hbe : b = e.2
    · subst hbe; obtain ⟨hw, hEq⟩ := hst₁_w_eq _ hb; rw [hw, hnew_w.2.2.1 hEq.symm]
    · rw [hst₁_w_ne _ b hbe]; exact hal.light_wB b (hst_want_mem _ b hbe hb)
  · intro a
    have hex : ∃ a' : Fin r, idxHeavy a = idxHeavy a' := ⟨a, rfl⟩
    have hch : Classical.choose hex = a := idxHeavy_injective (Classical.choose_spec hex).symm
    simpa [wantB, (idxIso_ne_idxHeavy a).symm, (idxMulti_ne_idxHeavy a).symm,
      (idxLight_ne_idxHeavy a).symm, hex, hch] using hst₁_want (idxHeavy a)
  · intro a b hb
    by_cases hbe : b = e.2
    · subst hbe; obtain ⟨hw, hEq⟩ := hst₁_w_eq _ hb; rw [hw]; exact hnew_w.2.2.2 a hEq.symm
    · rw [hst₁_w_ne _ b hbe]; exact hal.heavy_wB a b (hst_want_mem _ b hbe hb)

/-- **Single-Edge Amortized Update Theorem**:
Flipping one edge `e` (insert or erase, with `e.2 ∈ orlinAliveB sd Δ`) via `updateStarOneEdge`
restores `StarBcpAligned` and satisfies
`ops.length + starPot n F₁ isHeavy' ≤ starPot n F isHeavy + 6`. -/
theorem updateStarOneEdge_spec {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F F₁ : Finset (Fin r × Fin n)} {e : Fin r × Fin n} {Δ : ℝ}
    (hdiff : ∀ e' : Fin r × Fin n, e'.2 ≠ e.2 → (e' ∈ F₁ ↔ e' ∈ F))
    (hstep : bipDegB F₁ e.2 = bipDegB F e.2 + 1 ∨ bipDegB F₁ e.2 + 1 = bipDegB F e.2)
    (halive : e.2 ∈ orlinAliveB sd Δ)
    {πB : Fin n → ℝ} {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    {st : Fin (r + 3) → BcpState r n}
    (hal : StarBcpAligned sd F πB Δ isHeavy heavyShift st) :
    let (isHeavy', heavyShift', ops) := updateStarOneEdge F F₁ e.2 πB isHeavy heavyShift
    StarBcpAligned sd F₁ πB Δ isHeavy' heavyShift' (applyMultiOps c ops st) ∧
    ops.length + starPot n F₁ isHeavy' ≤ starPot n F isHeavy + 6 := by
  classical
  dsimp only
  -- Step 1: Bound the star cardinality change for EVERY `a : Fin r` — at most ONE `a` changes,
  -- and it changes by at most `1`!
  have hstar_card_diff : ∀ a : Fin r,
      (bipStarOf F₁ a).card ≤ (bipStarOf F a).card + 1 ∧
      (bipStarOf F a).card ≤ (bipStarOf F₁ a).card + 1 := by
    intro a
    have hsub1 : bipStarOf F₁ a ⊆ insert e.2 (bipStarOf F a) := fun b hb => by
      by_cases hbe : b = e.2
      · subst hbe; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((bipStarOf_other_eq hdiff a b hbe).mp hb)
    have hsub2 : bipStarOf F a ⊆ insert e.2 (bipStarOf F₁ a) := fun b hb => by
      by_cases hbe : b = e.2
      · subst hbe; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((bipStarOf_other_eq hdiff a b hbe).mpr hb)
    exact ⟨(Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _),
      (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)⟩
  -- Moreover, AT MOST ONE `a : Fin r` can have `bipStarOf F₁ a ≠ bipStarOf F a`!
  have hstar_at_most_one : ∀ a₁ a₂ : Fin r,
      bipStarOf F₁ a₁ ≠ bipStarOf F a₁ → bipStarOf F₁ a₂ ≠ bipStarOf F a₂ → a₁ = a₂ := by
    intro a₁ a₂ h1 h2
    have hmem : ∀ a : Fin r, bipStarOf F₁ a ≠ bipStarOf F a →
        e.2 ∈ bipStarOf F₁ a ∨ e.2 ∈ bipStarOf F a := fun a hne => by
      by_contra hno; push Not at hno
      apply hne; ext b
      by_cases hbe : b = e.2
      · subst hbe; simp [hno.1, hno.2]
      · exact bipStarOf_other_eq hdiff a b hbe
    have hm1 := hmem a₁ h1
    have hm2 := hmem a₂ h2
    have hnot_both : ¬(bipDegB F₁ e.2 = 1 ∧ bipDegB F e.2 = 1) := by omega
    have hdeg_of_star : ∀ (G : Finset (Fin r × Fin n)) (a : Fin r),
        e.2 ∈ bipStarOf G a → bipDegB G e.2 = 1 := fun G a hm =>
      mem_bipStarAll.mp (mem_bipStarOf.mp hm).1
    rcases hm1 with h1₁ | h1₀ <;> rcases hm2 with h2₁ | h2₀
    · exact (existsUnique_mem_bipStarOf (mem_bipStarOf.mp h1₁).1).unique h1₁ h2₁
    · exact absurd ⟨hdeg_of_star F₁ a₁ h1₁, hdeg_of_star F a₂ h2₀⟩ hnot_both
    · exact absurd ⟨hdeg_of_star F₁ a₂ h2₁, hdeg_of_star F a₁ h1₀⟩ hnot_both
    · exact (existsUnique_mem_bipStarOf (mem_bipStarOf.mp h1₀).1).unique h1₀ h2₀
  -- Obtain the post-move BCP state `st₁`.
  set oldB := starBucket F isHeavy heavyShift πB e.2
  set newB := starBucket F₁ isHeavy heavyShift πB e.2
  set moveOps : List (Fin (r + 3) × BcpOp r n) :=
    [(oldB.1, .deleteB e.2), (newB.1, .insertB e.2 newB.2)]
  set st₁ := applyMultiOps c moveOps st
  obtain ⟨hA₁, hIsoB₁, hIsoW₁, hMulB₁, hMulW₁, hLigB₁, hLigW₁, hHeaB₁, hHeaW₁⟩ :=
    moveOneEdge_bcp_spec (c := c) hdiff hstep halive hal
  -- Case split matching `updateStarOneEdge`:
  unfold updateStarOneEdge
  dsimp only
  split_ifs with hH hL
  · -- Case 1: Heavy → Light reclassification of `a₀`.
    set a₀ := Classical.choose hH
    have ha₀_spec : isHeavy a₀ = true ∧ (bipStarOf F₁ a₀).card < starThresh n :=
      Classical.choose_spec hH
    have ha₀_old_ge : starThresh n ≤ (bipStarOf F a₀).card := hal.heavy_lb a₀ ha₀_spec.1
    have ha₀_diff : bipStarOf F₁ a₀ ≠ bipStarOf F a₀ := fun hEq => by
      have h := congrArg Finset.card hEq; omega
    have ha₀_other_eq : ∀ a ≠ a₀, bipStarOf F₁ a = bipStarOf F a := fun a hne => by
      by_contra hneS; exact hne (hstar_at_most_one a a₀ hneS ha₀_diff)
    have ha₀_card_eq : (bipStarOf F a₀).card = starThresh n ∧
        (bipStarOf F₁ a₀).card + 1 = starThresh n := by
      have := (hstar_card_diff a₀).2; omega
    set bs := finsetToListB (bipStarOf F₁ a₀)
    set delOps := bs.map (fun b => (idxHeavy a₀, (BcpOp.deleteB b : BcpOp r n)))
    set insOps := bs.map (fun b => (idxLight r, (BcpOp.insertB b (πB b) : BcpOp r n)))
    set st₂ := applyMultiOps c delOps st₁
    set st₃ := applyMultiOps c insOps st₂
    have hst₃_eq : applyMultiOps c (moveOps ++ (delOps ++ insOps)) st = st₃ := by
      rw [applyMultiOps_append, applyMultiOps_append]
    rw [hst₃_eq]
    have hst₂_ne : ∀ idx, idx ≠ idxHeavy a₀ → st₂ idx = st₁ idx := fun idx hne =>
      applyMultiOps_of_not_mem c delOps st₁ idx fun p hp => by
        rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
    have hst₃_ne : ∀ idx, idx ≠ idxLight r → st₃ idx = st₂ idx := fun idx hne =>
      applyMultiOps_of_not_mem c insOps st₂ idx fun p hp => by
        rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
    have hdel := applyMultiOps_deleteB_same c (idxHeavy a₀) bs st₁
    have hins := applyMultiOps_insertB_same c (idxLight r) bs πB st₂
    dsimp only
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro idx
      by_cases hidxL : idx = idxLight r
      · subst hidxL; rw [hins.1, hst₂_ne _ (idxLight_ne_idxHeavy a₀), hA₁]
      · rw [hst₃_ne idx hidxL]
        by_cases hidxH : idx = idxHeavy a₀
        · subst hidxH; rw [hdel.1, hA₁]
        · rw [hst₂_ne idx hidxH, hA₁]
    · rw [hst₃_ne _ idxIso_ne_idxLight, hst₂_ne _ (idxIso_ne_idxHeavy a₀), hIsoB₁]
    · intro b hb
      rw [hst₃_ne _ idxIso_ne_idxLight, hst₂_ne _ (idxIso_ne_idxHeavy a₀)] at hb ⊢
      exact hIsoW₁ b hb
    · rw [hst₃_ne _ idxMulti_ne_idxLight, hst₂_ne _ (idxMulti_ne_idxHeavy a₀), hMulB₁]
    · intro b hb
      rw [hst₃_ne _ idxMulti_ne_idxLight, hst₂_ne _ (idxMulti_ne_idxHeavy a₀)] at hb ⊢
      exact hMulW₁ b hb
    · rw [hins.2.2.1, hst₂_ne _ (idxLight_ne_idxHeavy a₀), hLigB₁, toFinset_finsetToListB]
      ext b
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hbS, a, hna, hba⟩ | hba₀)
        · have hne : a ≠ a₀ := fun hEq => by rw [hEq, ha₀_spec.1] at hna; cases hna
          exact ⟨hbS, a, by simp [hne, hna], hba⟩
        · exact ⟨(mem_bipStarOf.mp hba₀).1, a₀, by simp, hba₀⟩
      · rintro ⟨hbS, a, hna, hba⟩
        by_cases hEq : a = a₀
        · subst hEq; exact Or.inr hba
        · simp only [Function.update_of_ne hEq] at hna
          exact Or.inl ⟨hbS, a, hna, hba⟩
    · intro b hb
      by_cases hbm : b ∈ bs
      · exact hins.2.2.2.1 b hbm
      · rw [hins.2.2.2.2 b hbm, hst₂_ne _ (idxLight_ne_idxHeavy a₀)]
        rw [hins.2.2.1, hst₂_ne _ (idxLight_ne_idxHeavy a₀), toFinset_finsetToListB] at hb
        have h1 : b ∈ (st₁ (idxLight r)).activeB :=
          (Finset.mem_union.mp hb).resolve_right (fun h => hbm (mem_finsetToListB.mpr h))
        exact hLigW₁ b h1
    · intro a
      rw [hst₃_ne _ (idxLight_ne_idxHeavy a).symm]
      by_cases hEq : a = a₀
      · subst hEq
        rw [hdel.2.2.1, hHeaB₁ a₀, ha₀_spec.1, toFinset_finsetToListB]
        simp
      · rw [hst₂_ne _ (fun h => hEq (idxHeavy_injective h)), hHeaB₁ a, Function.update_of_ne hEq]
    · intro a b hb
      rw [hst₃_ne _ (idxLight_ne_idxHeavy a).symm] at hb ⊢
      by_cases hEq : a = a₀
      · subst hEq
        rw [hdel.2.2.1, hHeaB₁ a₀, ha₀_spec.1, toFinset_finsetToListB] at hb
        simp at hb
      · rw [hst₂_ne _ (fun h => hEq (idxHeavy_injective h))] at hb ⊢
        rw [Function.update_of_ne hEq]
        exact hHeaW₁ a b hb
    · intro a ha
      by_cases hEq : a = a₀
      · subst hEq; simp at ha
      · rw [Function.update_of_ne hEq] at ha
        rw [ha₀_other_eq a hEq]; exact hal.heavy_lb a ha
    · intro a ha
      by_cases hEq : a = a₀
      · subst hEq; omega
      · rw [Function.update_of_ne hEq] at ha
        rw [ha₀_other_eq a hEq]; exact hal.light_ub a ha
    · -- Amortized cost check: `ops.length = 2 + 2 * (s - 1) = 2 * s ≤ 4 * s` drop in `starPot1 a₀`!
      have hlen : (moveOps ++ (delOps ++ insOps)).length = 2 + 2 * (bipStarOf F₁ a₀).card := by
        simp [moveOps, delOps, insOps, bs, length_finsetToListB]; ring
      have hpot_other : ∀ a ∈ Finset.univ.erase a₀,
          starPot1 n F₁ (Function.update isHeavy a₀ false) a = starPot1 n F isHeavy a := by
        intro a ha
        have hne := (Finset.mem_erase.mp ha).1
        simp only [starPot1, Function.update_of_ne hne, ha₀_other_eq a hne]
      have hpot_a0_old : starPot1 n F isHeavy a₀ = 4 * starThresh n := by
        simp only [starPot1, ha₀_spec.1, ↓reduceIte, ha₀_card_eq.1]; omega
      have hpot_a0_new : starPot1 n F₁ (Function.update isHeavy a₀ false) a₀ = 0 := by
        simp only [starPot1, Function.update_self, Bool.false_eq_true, ↓reduceIte]; omega
      have hsum_eq : ∑ a ∈ Finset.univ.erase a₀,
            starPot1 n F₁ (Function.update isHeavy a₀ false) a =
          ∑ a ∈ Finset.univ.erase a₀, starPot1 n F isHeavy a :=
        Finset.sum_congr rfl hpot_other
      have hpot1_eq : starPot n F₁ (Function.update isHeavy a₀ false) =
          starPot1 n F₁ (Function.update isHeavy a₀ false) a₀ +
          ∑ a ∈ Finset.univ.erase a₀, starPot1 n F₁ (Function.update isHeavy a₀ false) a :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
      have hpot0_eq : starPot n F isHeavy =
          starPot1 n F isHeavy a₀ + ∑ a ∈ Finset.univ.erase a₀, starPot1 n F isHeavy a :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
      rw [hpot1_eq, hpot0_eq, hsum_eq, hpot_a0_new, hpot_a0_old, hlen]
      omega
  · -- Case 2: Light → Heavy reclassification of `a₀`.
    set a₀ := Classical.choose hL
    have ha₀_spec : isHeavy a₀ = false ∧ 2 * starThresh n < (bipStarOf F₁ a₀).card :=
      Classical.choose_spec hL
    have ha₀_old_le : (bipStarOf F a₀).card ≤ 2 * starThresh n := hal.light_ub a₀ ha₀_spec.1
    have ha₀_diff : bipStarOf F₁ a₀ ≠ bipStarOf F a₀ := fun hEq => by
      have h := congrArg Finset.card hEq; omega
    have ha₀_other_eq : ∀ a ≠ a₀, bipStarOf F₁ a = bipStarOf F a := fun a hne => by
      by_contra hneS; exact hne (hstar_at_most_one a a₀ hneS ha₀_diff)
    have ha₀_card_eq : (bipStarOf F a₀).card = 2 * starThresh n ∧
        (bipStarOf F₁ a₀).card = 2 * starThresh n + 1 := by
      have := (hstar_card_diff a₀).1; omega
    set bs := finsetToListB (bipStarOf F₁ a₀)
    set delOps := bs.map (fun b => (idxLight r, (BcpOp.deleteB b : BcpOp r n)))
    set insOps := bs.map (fun b => (idxHeavy a₀, (BcpOp.insertB b (πB b) : BcpOp r n)))
    set st₂ := applyMultiOps c delOps st₁
    set st₃ := applyMultiOps c insOps st₂
    have hst₃_eq : applyMultiOps c (moveOps ++ (delOps ++ insOps)) st = st₃ := by
      rw [applyMultiOps_append, applyMultiOps_append]
    rw [hst₃_eq]
    have hst₂_ne : ∀ idx, idx ≠ idxLight r → st₂ idx = st₁ idx := fun idx hne =>
      applyMultiOps_of_not_mem c delOps st₁ idx fun p hp => by
        rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
    have hst₃_ne : ∀ idx, idx ≠ idxHeavy a₀ → st₃ idx = st₂ idx := fun idx hne =>
      applyMultiOps_of_not_mem c insOps st₂ idx fun p hp => by
        rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
    have hdel := applyMultiOps_deleteB_same c (idxLight r) bs st₁
    have hins := applyMultiOps_insertB_same c (idxHeavy a₀) bs πB st₂
    dsimp only
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro idx
      by_cases hidxH : idx = idxHeavy a₀
      · subst hidxH; rw [hins.1, hst₂_ne _ (idxLight_ne_idxHeavy a₀).symm, hA₁]
      · rw [hst₃_ne idx hidxH]
        by_cases hidxL : idx = idxLight r
        · subst hidxL; rw [hdel.1, hA₁]
        · rw [hst₂_ne idx hidxL, hA₁]
    · rw [hst₃_ne _ (idxIso_ne_idxHeavy a₀), hst₂_ne _ idxIso_ne_idxLight, hIsoB₁]
    · intro b hb
      rw [hst₃_ne _ (idxIso_ne_idxHeavy a₀), hst₂_ne _ idxIso_ne_idxLight] at hb ⊢
      exact hIsoW₁ b hb
    · rw [hst₃_ne _ (idxMulti_ne_idxHeavy a₀), hst₂_ne _ idxMulti_ne_idxLight, hMulB₁]
    · intro b hb
      rw [hst₃_ne _ (idxMulti_ne_idxHeavy a₀), hst₂_ne _ idxMulti_ne_idxLight] at hb ⊢
      exact hMulW₁ b hb
    · rw [hst₃_ne _ (idxLight_ne_idxHeavy a₀), hdel.2.2.1, hLigB₁, toFinset_finsetToListB]
      ext b
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hbS, a, hna, hba⟩, hnb⟩
        have hne : a ≠ a₀ := fun hEq => hnb (hEq ▸ hba)
        exact ⟨hbS, a, by simp [hne, hna], hba⟩
      · rintro ⟨hbS, a, hna, hba⟩
        have hne : a ≠ a₀ := fun hEq => by rw [hEq] at hna; simp at hna
        rw [Function.update_of_ne hne] at hna
        refine ⟨⟨hbS, a, hna, hba⟩, fun hba₀ => ?_⟩
        exact hne ((existsUnique_mem_bipStarOf hbS).unique hba hba₀)
    · intro b hb
      rw [hst₃_ne _ (idxLight_ne_idxHeavy a₀)] at hb ⊢
      rw [hdel.2.2.2]
      rw [hdel.2.2.1] at hb
      exact hLigW₁ b (Finset.mem_sdiff.mp hb).1
    · intro a
      by_cases hEq : a = a₀
      · subst hEq
        rw [hins.2.2.1, hst₂_ne _ (idxLight_ne_idxHeavy a₀).symm, hHeaB₁ a₀, ha₀_spec.1,
          toFinset_finsetToListB]
        simp
      · rw [hst₃_ne _ (fun h => hEq (idxHeavy_injective h)),
          hst₂_ne _ (idxLight_ne_idxHeavy a).symm, hHeaB₁ a, Function.update_of_ne hEq]
    · intro a b hb
      by_cases hEq : a = a₀
      · subst hEq
        have hbm : b ∈ bs := by
          rw [hins.2.2.1, hst₂_ne _ (idxLight_ne_idxHeavy a₀).symm, hHeaB₁ a₀, ha₀_spec.1,
            toFinset_finsetToListB] at hb
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union] at hb
          exact mem_finsetToListB.mpr hb
        rw [hins.2.2.2.1 b hbm, Function.update_self, add_zero]
      · rw [hst₃_ne _ (fun h => hEq (idxHeavy_injective h)),
          hst₂_ne _ (idxLight_ne_idxHeavy a).symm] at hb ⊢
        rw [Function.update_of_ne hEq]
        exact hHeaW₁ a b hb
    · intro a ha
      by_cases hEq : a = a₀
      · subst hEq; omega
      · rw [Function.update_of_ne hEq] at ha
        rw [ha₀_other_eq a hEq]; exact hal.heavy_lb a ha
    · intro a ha
      by_cases hEq : a = a₀
      · subst hEq; simp at ha
      · rw [Function.update_of_ne hEq] at ha
        rw [ha₀_other_eq a hEq]; exact hal.light_ub a ha
    · -- Amortized cost check: `ops.length = 2 + 2*(2s + 1) = 4s + 4`, `starPot1 a₀` drops `4s → 0`!
      have hlen : (moveOps ++ (delOps ++ insOps)).length = 2 + 2 * (bipStarOf F₁ a₀).card := by
        simp [moveOps, delOps, insOps, bs, length_finsetToListB]; ring
      have hpot_other : ∀ a ∈ Finset.univ.erase a₀,
          starPot1 n F₁ (Function.update isHeavy a₀ true) a = starPot1 n F isHeavy a := by
        intro a ha
        have hne := (Finset.mem_erase.mp ha).1
        simp only [starPot1, Function.update_of_ne hne, ha₀_other_eq a hne]
      have hpot_a0_old : starPot1 n F isHeavy a₀ = 4 * starThresh n := by
        simp only [starPot1, ha₀_spec.1, Bool.false_eq_true, ↓reduceIte, ha₀_card_eq.1]; omega
      have hpot_a0_new : starPot1 n F₁ (Function.update isHeavy a₀ true) a₀ = 0 := by
        simp only [starPot1, Function.update_self, ↓reduceIte, ha₀_card_eq.2]; omega
      have hsum_eq : ∑ a ∈ Finset.univ.erase a₀,
            starPot1 n F₁ (Function.update isHeavy a₀ true) a =
          ∑ a ∈ Finset.univ.erase a₀, starPot1 n F isHeavy a :=
        Finset.sum_congr rfl hpot_other
      have hpot1_eq : starPot n F₁ (Function.update isHeavy a₀ true) =
          starPot1 n F₁ (Function.update isHeavy a₀ true) a₀ +
          ∑ a ∈ Finset.univ.erase a₀, starPot1 n F₁ (Function.update isHeavy a₀ true) a :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
      have hpot0_eq : starPot n F isHeavy =
          starPot1 n F isHeavy a₀ + ∑ a ∈ Finset.univ.erase a₀, starPot1 n F isHeavy a :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
      rw [hpot1_eq, hpot0_eq, hsum_eq, hpot_a0_new, hpot_a0_old, hlen]
      omega
  · -- Case 3: No reclassification needed! `ops.length = 2`, at most 1 star changes (`ΔΦ ≤ 4`).
    push Not at hH hL
    refine ⟨⟨hA₁, hIsoB₁, hIsoW₁, hMulB₁, hMulW₁, hLigB₁, hLigW₁, hHeaB₁, hHeaW₁,
      hH, hL⟩, ?_⟩
    dsimp only
    have hlen : moveOps.length = 2 := rfl
    rw [hlen]
    by_cases hch : ∃ a₀ : Fin r, bipStarOf F₁ a₀ ≠ bipStarOf F a₀
    · obtain ⟨a₀, ha₀⟩ := hch
      have hother : ∀ a ∈ Finset.univ.erase a₀,
          starPot1 n F₁ isHeavy a = starPot1 n F isHeavy a := by
        intro a ha
        have hne := (Finset.mem_erase.mp ha).1
        have hEq : bipStarOf F₁ a = bipStarOf F a := by
          by_contra hneS; exact hne (hstar_at_most_one a a₀ hneS ha₀)
        simp only [starPot1, hEq]
      have ha₀_inc : starPot1 n F₁ isHeavy a₀ ≤ starPot1 n F isHeavy a₀ + 4 := by
        obtain ⟨h1, h2⟩ := hstar_card_diff a₀
        unfold starPot1
        cases isHeavy a₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hsum_eq : ∑ a ∈ Finset.univ.erase a₀, starPot1 n F₁ isHeavy a =
          ∑ a ∈ Finset.univ.erase a₀, starPot1 n F isHeavy a :=
        Finset.sum_congr rfl hother
      have hpot1_eq : starPot n F₁ isHeavy =
          starPot1 n F₁ isHeavy a₀ + ∑ a ∈ Finset.univ.erase a₀, starPot1 n F₁ isHeavy a :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
      have hpot0_eq : starPot n F isHeavy =
          starPot1 n F isHeavy a₀ + ∑ a ∈ Finset.univ.erase a₀, starPot1 n F isHeavy a :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
      rw [hpot1_eq, hpot0_eq, hsum_eq]
      omega
    · push Not at hch
      have hsame : starPot n F₁ isHeavy = starPot n F isHeavy := by
        unfold starPot
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [starPot1, hch a]
      omega

/-! ### Batch Path Update and Scale-Boundary Activation -/

/-- Pure sequential edge-list update: processes a list of `(isInsert, e)` flips from `F` to `F'`,
returning `(isHeavy', heavyShift', ops)`. -/
noncomputable def updateStarEdgeList (πB : Fin n → ℝ) :
    Finset (Fin r × Fin n) → List (Bool × (Fin r × Fin n)) →
    (Fin r → Bool) → (Fin r → ℝ) →
    (Fin r → Bool) × (Fin r → ℝ) × List (Fin (r + 3) × BcpOp r n)
  | _, [], isHeavy, heavyShift => (isHeavy, heavyShift, [])
  | F, (isIns, e) :: rest, isHeavy, heavyShift =>
    let F₁ := if isIns then insert e F else F.erase e
    let (isHeavy₁, heavyShift₁, ops₁) := updateStarOneEdge F F₁ e.2 πB isHeavy heavyShift
    let (isHeavy₂, heavyShift₂, ops₂) := updateStarEdgeList πB F₁ rest isHeavy₁ heavyShift₁
    (isHeavy₂, heavyShift₂, ops₁ ++ ops₂)

/-- Build the exact flip list from `F` to `F'` (`F \ F'` erased first, then `F' \ F` inserted). -/
def edgeDiffFlips (F F' : Finset (Fin r × Fin n)) : List (Bool × (Fin r × Fin n)) :=
  let allEdges := (List.finRange r).flatMap fun a => (List.finRange n).map fun b => (a, b)
  (allEdges.filter fun e => decide (e ∈ F \ F')).map (fun e => (false, e)) ++
  (allEdges.filter fun e => decide (e ∈ F' \ F)).map (fun e => (true, e))

/-- Pure batch update from `F` to `F'` via `edgeDiffFlips F F'`. -/
noncomputable def updateStarDiff (F F' : Finset (Fin r × Fin n)) (πB : Fin n → ℝ)
    (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ) :
    (Fin r → Bool) × (Fin r → ℝ) × List (Fin (r + 3) × BcpOp r n) :=
  updateStarEdgeList πB F (edgeDiffFlips F F') isHeavy heavyShift

private theorem updateStarEdgeList_erase_spec {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {πB : Fin n → ℝ} {Δ : ℝ} :
    ∀ (es : List (Fin r × Fin n)) (F : Finset (Fin r × Fin n))
      (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ) (st : Fin (r + 3) → BcpState r n),
      es.Nodup → (∀ e ∈ es, e ∈ F ∧ e.2 ∈ orlinAliveB sd Δ) →
      StarBcpAligned sd F πB Δ isHeavy heavyShift st →
      let (isHeavy', heavyShift', ops) :=
        updateStarEdgeList πB F (es.map fun e => (false, e)) isHeavy heavyShift
      StarBcpAligned sd (F \ es.toFinset) πB Δ isHeavy' heavyShift' (applyMultiOps c ops st) ∧
      ops.length + starPot n (F \ es.toFinset) isHeavy' ≤ starPot n F isHeavy + 6 * es.length := by
  intro es
  induction es with
  | nil =>
    intro F isHeavy heavyShift st _ _ hal
    simpa [updateStarEdgeList] using hal
  | cons e rest ih =>
    intro F isHeavy heavyShift st hnd hall hal
    simp only [List.nodup_cons] at hnd
    have he_in := (hall e List.mem_cons_self).1
    have he_al := (hall e List.mem_cons_self).2
    have hdeg := bipDegB_erase_eq (F := F) (a := e.1) (b := e.2) he_in
    have hdiff : ∀ e' : Fin r × Fin n, e'.2 ≠ e.2 → (e' ∈ F.erase e ↔ e' ∈ F) := fun e' hne => by
      simp [Finset.mem_erase, show e' ≠ e from fun h => hne (congrArg Prod.snd h)]
    have h1 := updateStarOneEdge_spec (c := c) hdiff (Or.inr hdeg.1) he_al hal
    set res1 := updateStarOneEdge F (F.erase e) e.2 πB isHeavy heavyShift
    have hrest_all : ∀ e' ∈ rest, e' ∈ F.erase e ∧ e'.2 ∈ orlinAliveB sd Δ := fun e' he' =>
      ⟨Finset.mem_erase.mpr
          ⟨fun hEq => hnd.1 (hEq ▸ he'), (hall e' (List.mem_cons_of_mem _ he')).1⟩,
       (hall e' (List.mem_cons_of_mem _ he')).2⟩
    have h2 := ih (F.erase e) res1.1 res1.2.1 (applyMultiOps c res1.2.2 st) hnd.2 hrest_all h1.1
    have hset : (F.erase e) \ rest.toFinset = F \ (e :: rest).toFinset := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
      tauto
    simp only [List.map_cons, updateStarEdgeList, Bool.false_eq_true, ↓reduceIte,
      applyMultiOps_append, List.length_append, List.length_cons]
    set res2 := updateStarEdgeList πB (F.erase e) (rest.map fun e => (false, e)) res1.1 res1.2.1
    rw [hset] at h2
    have h1b : res1.2.2.length + starPot n (F.erase e) res1.1 ≤ starPot n F isHeavy + 6 := h1.2
    have h2b : res2.2.2.length + starPot n (F \ (e :: rest).toFinset) res2.1 ≤
        starPot n (F.erase e) res1.1 + 6 * rest.length := h2.2
    exact ⟨h2.1, by
      change (res1.2.2.length + res2.2.2.length) +
          starPot n (F \ (e :: rest).toFinset) res2.1 ≤
        starPot n F isHeavy + 6 * (rest.length + 1)
      omega⟩

private theorem updateStarEdgeList_insert_spec {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {πB : Fin n → ℝ} {Δ : ℝ} :
    ∀ (es : List (Fin r × Fin n)) (F : Finset (Fin r × Fin n))
      (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ) (st : Fin (r + 3) → BcpState r n),
      es.Nodup → (∀ e ∈ es, e ∉ F ∧ e.2 ∈ orlinAliveB sd Δ) →
      StarBcpAligned sd F πB Δ isHeavy heavyShift st →
      let (isHeavy', heavyShift', ops) :=
        updateStarEdgeList πB F (es.map fun e => (true, e)) isHeavy heavyShift
      StarBcpAligned sd (F ∪ es.toFinset) πB Δ isHeavy' heavyShift' (applyMultiOps c ops st) ∧
      ops.length + starPot n (F ∪ es.toFinset) isHeavy' ≤ starPot n F isHeavy + 6 * es.length := by
  intro es
  induction es with
  | nil =>
    intro F isHeavy heavyShift st _ _ hal
    simpa [updateStarEdgeList] using hal
  | cons e rest ih =>
    intro F isHeavy heavyShift st hnd hall hal
    simp only [List.nodup_cons] at hnd
    have he_not := (hall e List.mem_cons_self).1
    have he_al := (hall e List.mem_cons_self).2
    have hdeg := bipDegB_insert_eq (F := F) (a := e.1) (b := e.2) he_not
    have hdiff : ∀ e' : Fin r × Fin n, e'.2 ≠ e.2 → (e' ∈ insert e F ↔ e' ∈ F) := fun e' hne => by
      simp [Finset.mem_insert, show e' ≠ e from fun h => hne (congrArg Prod.snd h)]
    have h1 := updateStarOneEdge_spec (c := c) hdiff (Or.inl hdeg.1) he_al hal
    set res1 := updateStarOneEdge F (insert e F) e.2 πB isHeavy heavyShift
    have hrest_all : ∀ e' ∈ rest, e' ∉ insert e F ∧ e'.2 ∈ orlinAliveB sd Δ := fun e' he' =>
      ⟨by simp only [Finset.mem_insert, not_or]
          exact ⟨fun hEq => hnd.1 (hEq ▸ he'), (hall e' (List.mem_cons_of_mem _ he')).1⟩,
       (hall e' (List.mem_cons_of_mem _ he')).2⟩
    have h2 := ih (insert e F) res1.1 res1.2.1 (applyMultiOps c res1.2.2 st) hnd.2 hrest_all h1.1
    have hset : insert e F ∪ rest.toFinset = F ∪ (e :: rest).toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    simp only [List.map_cons, updateStarEdgeList, ↓reduceIte,
      applyMultiOps_append, List.length_append, List.length_cons]
    set res2 := updateStarEdgeList πB (insert e F) (rest.map fun e => (true, e)) res1.1 res1.2.1
    rw [hset] at h2
    have h1b : res1.2.2.length + starPot n (insert e F) res1.1 ≤ starPot n F isHeavy + 6 := h1.2
    have h2b : res2.2.2.length + starPot n (F ∪ (e :: rest).toFinset) res2.1 ≤
        starPot n (insert e F) res1.1 + 6 * rest.length := h2.2
    exact ⟨h2.1, by
      change (res1.2.2.length + res2.2.2.length) +
          starPot n (F ∪ (e :: rest).toFinset) res2.1 ≤
        starPot n F isHeavy + 6 * (rest.length + 1)
      omega⟩

private theorem updateStarEdgeList_append (πB : Fin n → ℝ) :
    ∀ (l₁ l₂ : List (Bool × (Fin r × Fin n))) (F : Finset (Fin r × Fin n))
      (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ),
      let F_mid := l₁.foldl (fun G p => if p.1 then insert p.2 G else G.erase p.2) F
      let r₁ := updateStarEdgeList πB F l₁ isHeavy heavyShift
      let r₂ := updateStarEdgeList πB F_mid l₂ r₁.1 r₁.2.1
      updateStarEdgeList πB F (l₁ ++ l₂) isHeavy heavyShift = (r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2) := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _ _; simp [updateStarEdgeList]
  | cons p rest ih =>
    intro l₂ F isHeavy heavyShift
    rcases p with ⟨isIns, e⟩
    simp only [List.cons_append, updateStarEdgeList, List.foldl_cons]
    have h := ih l₂ (if isIns then insert e F else F.erase e)
      (updateStarOneEdge F (if isIns then insert e F else F.erase e) e.2 πB isHeavy heavyShift).1
      (updateStarOneEdge F (if isIns then insert e F else F.erase e) e.2 πB isHeavy heavyShift).2.1
    dsimp only at h ⊢
    rw [h, List.append_assoc]

/-- **Batch Star-BCP Diff Update Theorem**:
Updates `StarBcpAligned` from `F` to `F'` (assuming all endpoints of `F \ F'` and `F' \ F` are in
`orlinAliveB sd Δ`) with amortized cost `ops.length + starPot n F' isHeavy' ≤ starPot n F isHeavy +
6 * ((F \ F').card + (F' \ F).card)`. -/
theorem updateStarDiff_spec {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F F' : Finset (Fin r × Fin n)} {πB : Fin n → ℝ} {Δ : ℝ}
    (halive_F : ∀ e ∈ F, e.2 ∈ orlinAliveB sd Δ) (halive_F' : ∀ e ∈ F', e.2 ∈ orlinAliveB sd Δ)
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ} {st : Fin (r + 3) → BcpState r n}
    (hal : StarBcpAligned sd F πB Δ isHeavy heavyShift st) :
    let (isHeavy', heavyShift', ops) := updateStarDiff F F' πB isHeavy heavyShift
    StarBcpAligned sd F' πB Δ isHeavy' heavyShift' (applyMultiOps c ops st) ∧
    ops.length + starPot n F' isHeavy' ≤
      starPot n F isHeavy + 6 * ((F \ F').card + (F' \ F).card) := by
  classical
  dsimp only
  set allEdges := (List.finRange r).flatMap fun a => (List.finRange n).map fun b => (a, b)
  have hall_nd : allEdges.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun a _ => (List.nodup_finRange n).map (fun b₁ b₂ h =>
      (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_finRange r).imp_of_mem fun {a₁ a₂} _ _ hne p h1 h2 => ?_
    rcases List.mem_map.mp h1 with ⟨b₁, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨b₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  have hall_mem : ∀ e : Fin r × Fin n, e ∈ allEdges := fun ⟨a, b⟩ =>
    List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
  set delL := allEdges.filter fun e => decide (e ∈ F \ F')
  set insL := allEdges.filter fun e => decide (e ∈ F' \ F)
  have hdel_nd : delL.Nodup := hall_nd.filter _
  have hins_nd : insL.Nodup := hall_nd.filter _
  have hdel_toF : delL.toFinset = F \ F' := by
    ext e; simp [delL, hall_mem e]
  have hins_toF : insL.toFinset = F' \ F := by
    ext e; simp [insL, hall_mem e]
  have hdel_len : delL.length = (F \ F').card := by
    rw [← List.toFinset_card_of_nodup hdel_nd, hdel_toF]
  have hins_len : insL.length = (F' \ F).card := by
    rw [← List.toFinset_card_of_nodup hins_nd, hins_toF]
  have hfold_del : ∀ (l : List (Fin r × Fin n)) (G : Finset (Fin r × Fin n)),
      (l.map fun e => (false, e)).foldl (fun H p => if p.1 then insert p.2 H else H.erase p.2) G =
        G \ l.toFinset := by
    intro l
    induction l with
    | nil => intro G; simp
    | cons e rest ih =>
      intro G
      simp only [List.map_cons, List.foldl_cons, Bool.false_eq_true, ↓reduceIte, ih]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
      tauto
  unfold updateStarDiff edgeDiffFlips
  rw [updateStarEdgeList_append]
  dsimp only
  change StarBcpAligned sd F' πB Δ
      (updateStarEdgeList πB
          ((delL.map fun e => (false, e)).foldl
            (fun G p => if p.1 then insert p.2 G else G.erase p.2) F)
          (insL.map fun e => (true, e))
          (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).1
          (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).2.1).1
      (updateStarEdgeList πB
          ((delL.map fun e => (false, e)).foldl
            (fun G p => if p.1 then insert p.2 G else G.erase p.2) F)
          (insL.map fun e => (true, e))
          (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).1
          (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).2.1).2.1
      (applyMultiOps c
        ((updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).2.2 ++
         (updateStarEdgeList πB
            ((delL.map fun e => (false, e)).foldl
              (fun G p => if p.1 then insert p.2 G else G.erase p.2) F)
            (insL.map fun e => (true, e))
            (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).1
            (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).2.1).2.2)
        st) ∧
    ((updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).2.2 ++
     (updateStarEdgeList πB
        ((delL.map fun e => (false, e)).foldl
          (fun G p => if p.1 then insert p.2 G else G.erase p.2) F)
        (insL.map fun e => (true, e))
        (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).1
        (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).2.1).2.2).length
      + starPot n F'
        (updateStarEdgeList πB
          ((delL.map fun e => (false, e)).foldl
            (fun G p => if p.1 then insert p.2 G else G.erase p.2) F)
          (insL.map fun e => (true, e))
          (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).1
          (updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift).2.1).1 ≤
      starPot n F isHeavy + 6 * ((F \ F').card + (F' \ F).card)
  rw [hfold_del delL F, hdel_toF]
  have h1 := updateStarEdgeList_erase_spec (c := c) delL F isHeavy heavyShift st hdel_nd
    (fun e he => by
      have hm : e ∈ F \ F' := by simpa [delL, hall_mem e] using he
      exact ⟨(Finset.mem_sdiff.mp hm).1, halive_F e (Finset.mem_sdiff.mp hm).1⟩) hal
  rw [hdel_toF, hdel_len] at h1
  set r1 := updateStarEdgeList πB F (delL.map fun e => (false, e)) isHeavy heavyShift
  have h2 := updateStarEdgeList_insert_spec (c := c) insL (F \ (F \ F')) r1.1 r1.2.1
    (applyMultiOps c r1.2.2 st) hins_nd
    (fun e he => by
      have hm : e ∈ F' \ F := by simpa [insL, hall_mem e] using he
      exact ⟨by simp [(Finset.mem_sdiff.mp hm).2], halive_F' e (Finset.mem_sdiff.mp hm).1⟩) h1.1
  rw [hins_toF, hins_len] at h2
  have hF'_eq : (F \ (F \ F')) ∪ (F' \ F) = F' := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hF'_eq] at h2
  rw [applyMultiOps_append, List.length_append]
  set r2 := updateStarEdgeList πB (F \ (F \ F')) (insL.map fun e => (true, e)) r1.1 r1.2.1
  have h1b : r1.2.2.length + starPot n (F \ (F \ F')) r1.1 ≤
      starPot n F isHeavy + 6 * (F \ F').card := h1.2
  have h2b : r2.2.2.length + starPot n F' r2.1 ≤
      starPot n (F \ (F \ F')) r1.1 + 6 * (F' \ F).card := h2.2
  exact ⟨h2.1, by omega⟩

/-- BCP operations activating newly alive isolated vertices when scale drops `Δ → Δ'`. -/
noncomputable def activateAliveOps (sd : SupplyDemand (Fin r) (Fin n)) (Δ Δ' globalShift : ℝ) :
    List (Fin (r + 3) × BcpOp r n) :=
  (finsetToListB (orlinAliveB sd Δ' \ orlinAliveB sd Δ)).map fun b =>
    (idxIso r, BcpOp.insertB b globalShift)

theorem activateAliveOps_length (sd : SupplyDemand (Fin r) (Fin n)) (Δ Δ' globalShift : ℝ)
    (hle : Δ' ≤ Δ) :
    (activateAliveOps sd Δ Δ' globalShift).length =
      (orlinAliveB sd Δ').card - (orlinAliveB sd Δ).card := by
  unfold activateAliveOps
  rw [List.length_map, length_finsetToListB, Finset.card_sdiff_of_subset (aliveB_mono hle)]

theorem starBcpAligned_activateAlive {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F : Finset (Fin r × Fin n)} {πB : Fin n → ℝ} {Δ Δ' globalShift : ℝ}
    (hle : Δ' ≤ Δ) (halive_F : ∀ e ∈ F, e.2 ∈ orlinAliveB sd Δ)
    (hdead : ∀ b, b ∉ orlinAliveB sd Δ → πB b = globalShift)
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ} {st : Fin (r + 3) → BcpState r n}
    (hal : StarBcpAligned sd F πB Δ isHeavy heavyShift st) :
    StarBcpAligned sd F πB Δ' isHeavy heavyShift
      (applyMultiOps c (activateAliveOps sd Δ Δ' globalShift) st) := by
  set bs := finsetToListB (orlinAliveB sd Δ' \ orlinAliveB sd Δ)
  have hne : ∀ idx, idx ≠ idxIso r →
      applyMultiOps c (activateAliveOps sd Δ Δ' globalShift) st idx = st idx := fun idx hne =>
    applyMultiOps_of_not_mem c _ st idx fun p hp => by
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
  have hins := applyMultiOps_insertB_same c (idxIso r) bs (fun _ => globalShift) st
  have hdeg0_new : ∀ b ∈ orlinAliveB sd Δ' \ orlinAliveB sd Δ, bipDegB F b = 0 := by
    intro b hb
    have hnot : b ∉ orlinAliveB sd Δ := (Finset.mem_sdiff.mp hb).2
    rw [bipDegB_eq_card]
    refine Finset.card_eq_zero.mpr ?_
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hm; exact hnot (halive_F (a, b) hm)
  refine ⟨fun idx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal.heavy_lb, hal.light_ub⟩
  · by_cases h0 : idx = idxIso r
    · subst h0; rw [activateAliveOps, hins.1, hal.all_A_empty]
    · rw [hne idx h0, hal.all_A_empty]
  · rw [activateAliveOps, hins.2.2.1, hal.iso_B, toFinset_finsetToListB]
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨hb1, hdeg⟩ | ⟨hb2, hnb1⟩)
      · exact ⟨aliveB_mono hle hb1, hdeg⟩
      · exact ⟨hb2, hdeg0_new b (Finset.mem_sdiff.mpr ⟨hb2, hnb1⟩)⟩
    · rintro ⟨hb2, hdeg⟩
      by_cases hb1 : b ∈ orlinAliveB sd Δ
      · exact Or.inl ⟨hb1, hdeg⟩
      · exact Or.inr ⟨hb2, hb1⟩
  · intro b hb
    rw [activateAliveOps] at hb ⊢
    by_cases hbm : b ∈ bs
    · rw [hins.2.2.2.1 b hbm]
      exact (hdead b (Finset.mem_sdiff.mp (mem_finsetToListB.mp hbm)).2).symm
    · rw [hins.2.2.2.2 b hbm]
      rw [hins.2.2.1, toFinset_finsetToListB] at hb
      have h1 : b ∈ (st (idxIso r)).activeB :=
        (Finset.mem_union.mp hb).resolve_right (fun h => hbm (mem_finsetToListB.mpr h))
      exact hal.iso_wB b h1
  · rw [hne _ idxIso_ne_idxMulti.symm, hal.multi_B]
  · intro b hb; rw [hne _ idxIso_ne_idxMulti.symm] at hb ⊢; exact hal.multi_wB b hb
  · rw [hne _ idxIso_ne_idxLight.symm, hal.light_B]
  · intro b hb; rw [hne _ idxIso_ne_idxLight.symm] at hb ⊢; exact hal.light_wB b hb
  · intro a; rw [hne _ (idxIso_ne_idxHeavy a).symm, hal.heavy_B a]
  · intro a b hb; rw [hne _ (idxIso_ne_idxHeavy a).symm] at hb ⊢; exact hal.heavy_wB a b hb

/-! ### Combined Search + Augment + Amortized Update (Lemma 4.3) -/

/-- Output of one combined star-BCP Hungarian search + augmentation + star-BCP update. -/
structure StarAugOut (r n : ℕ) where
  /-- Extracted acyclic contracted augmenting path. -/
  P : List (OrlinArc r n)
  /-- Source active-excess supernode of `P`. -/
  zS : Finset (Fin r ⊕ Fin n)
  /-- Target active-deficit supernode of `P`. -/
  zT : Finset (Fin r ⊕ Fin n)
  /-- Updated uncontracted flow after pushing `Δ` along `P`. -/
  f' : Fin r → Fin n → ℝ
  /-- Updated dual potentials on `A`. -/
  πA' : Fin r → ℝ
  /-- Updated dual potentials on `B`. -/
  πB' : Fin n → ℝ
  /-- Updated global dual shift for dead demand vertices. -/
  globalShift' : ℝ
  /-- Updated heavy/light classification of `A`-vertices after lazy reclassification. -/
  isHeavy' : Fin r → Bool
  /-- Updated per-heavy-star potential offsets. -/
  heavyShift' : Fin r → ℝ
  /-- Number of star-BCP update operations performed after augmentation. -/
  updateOps : ℕ

/-- Execute one full star-BCP Hungarian search, rewind, push `Δ` along the extracted acyclic
augmenting path `P`, and update the star-BCP structures with lazy reclassification. -/
noncomputable def starSearchAndAug (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
    (πA₀ : Fin r → ℝ) (πB₀ : Fin n → ℝ) (gShift₀ : ℝ)
    (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ) :
    (multiBcpSpec (Fin (r + 3)) c).Client (StarAugOut r n) := do
  let out ← starSearch c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift
  let (P, zS, zT) : List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n) :=
    have := Classical.dec (∃ P zS zT, IsContractedAugPath c sd F_C f out.πA out.πB Δ P zS zT ∧
      OrlinStateInv c sd F_C (pushPath Δ f P) out.πA out.πB Δ out.globalShift)
    if h : ∃ P zS zT, IsContractedAugPath c sd F_C f out.πA out.πB Δ P zS zT ∧
        OrlinStateInv c sd F_C (pushPath Δ f P) out.πA out.πB Δ out.globalShift then
      let P := Classical.choose h
      let h1 := Classical.choose_spec h
      let zS := Classical.choose h1
      let zT := Classical.choose (Classical.choose_spec h1)
      (P, zS, zT)
    else ([], ∅, ∅)
  let f' := pushPath Δ f P
  let F := F_C ∪ orlinSupp f
  let F' := F_C ∪ orlinSupp f'
  let (isHeavy', heavyShift', ops) :=
    updateStarDiff F F' out.πB isHeavy out.heavyShift
  runMultiOps ops
  pure ⟨P, zS, zT, f', out.πA, out.πB, out.globalShift, isHeavy', heavyShift', ops.length⟩

/-- **Exact Amortized Cost of `starSearchAndAug`**:
Runs `starSearch`, pushes `Δ` along the acyclic augmenting path `P`, updates all star-BCP
structures, and satisfies the exact potential-amortized bound w.r.t. `B * starPot`. -/
theorem costHoare_starSearchAndAug {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {gShift₀ : ℝ}
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    (hst : OrlinStateInv c sd F_C f πA₀ πB₀ Δ gShift₀)
    (hex : (activeExcessSuper sd F_C f Δ).Nonempty)
    (hdef : (activeDeficitSuper sd F_C f Δ).Nonempty)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ s₀ : Fin (r + 3) → BcpState r n,
      StarBcpAligned sd (F_C ∪ orlinSupp f) πB₀ Δ isHeavy heavyShift s₀ →
      let p := starSearchAndAug c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift
      let res := (multiBcpSpec (Fin (r + 3)) c).clientResult s₀ p
      let st' := (multiBcpSpec (Fin (r + 3)) c).clientState s₀ p
      let cost := (multiBcpSpec (Fin (r + 3)) c).totalCost (multiBcpCharge bcpCharge) s₀
        ((multiBcpSpec (Fin (r + 3)) c).clientHistory s₀ p)
      IsContractedAugPath c sd F_C f res.πA' res.πB' Δ res.P res.zS res.zT ∧
      res.f' = pushPath Δ f res.P ∧
      OrlinStateInv c sd F_C res.f' res.πA' res.πB' Δ res.globalShift' ∧
      StarBcpAligned sd (F_C ∪ orlinSupp res.f') res.πB' Δ res.isHeavy' res.heavyShift' st' ∧
      cost + B * starPot n (F_C ∪ orlinSupp res.f') res.isHeavy' ≤
        B * starPot n (F_C ∪ orlinSupp f) isHeavy + B * (starSearchBcpBudget r n + 12 * r) := by
  classical
  intro s₀ hal
  set F := F_C ∪ orlinSupp f
  -- First prove a `CostHoare` with dynamic postcondition capturing `ops.length`!
  have hsearch := costHoare_starSearch (isHeavy := isHeavy) (heavyShift := heavyShift)
    hst hex hdef bcpCharge hB
  have hsearch_s0 : (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
      (starSearch c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift)
      (fun out st₁ =>
        out.steps ≤ r + 1 ∧
        OrlinSearchInv c sd F_C f Δ out.X_res out.E_new out.πA out.πB out.globalShift ∧
        (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
        StarBcpAligned sd F out.πB Δ isHeavy out.heavyShift st₁)
      (fun _ => B * starSearchBcpBudget r n) :=
    hsearch.consequence (fun s hs => hs ▸ hal) (fun _ _ h => h) (fun _ _ => le_rfl)
  -- Extract deterministic `out` and `st₁` from `clientResult`/`clientState` of `starSearch`.
  have h1 := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hsearch_s0
  have h1_post := ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp h1.1 s₀ rfl).2
  have h1_cost := h1.2 s₀ rfl
  set out := (multiBcpSpec (Fin (r + 3)) c).clientResult s₀
    (starSearch c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift)
  set st₁ := (multiBcpSpec (Fin (r + 3)) c).clientState s₀
    (starSearch c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift)
  have hex_P : ∃ P zS zT, IsContractedAugPath c sd F_C f out.πA out.πB Δ P zS zT ∧
      OrlinStateInv c sd F_C (pushPath Δ f P) out.πA out.πB Δ out.globalShift :=
    orlinSearchInv_extract_path h1_post.2.1 h1_post.2.2.1
  set P := Classical.choose hex_P
  set hP1 := Classical.choose_spec hex_P
  set zS := Classical.choose hP1
  set hP2 := Classical.choose_spec hP1
  set zT := Classical.choose hP2
  have ⟨haug, hst'⟩ := Classical.choose_spec hP2
  set f' := pushPath Δ f P
  set F' := F_C ∪ orlinSupp f'
  set upd := updateStarDiff F F' out.πB isHeavy out.heavyShift
  have hupd_spec := updateStarDiff_spec (c := c) hst.alive_supp hst'.alive_supp h1_post.2.2.2
  -- Bound `(F \ F').card + (F' \ F).card ≤ 2 * r` using `length_contractedAugPath_le`!
  have hdiff_sub : (F \ F') ∪ (F' \ F) ⊆ (P.map OrlinArc.edge).toFinset := by
    rintro ⟨a, b⟩ he
    have hneq : f' a b ≠ f a b := by
      intro hEq
      have hiff : (a, b) ∈ F' ↔ (a, b) ∈ F := by
        simp only [F', F, Finset.mem_union, mem_orlinSupp, hEq]
      rcases Finset.mem_union.mp he with h1' | h2'
      · exact (Finset.mem_sdiff.mp h1').2 (hiff.mpr (Finset.mem_sdiff.mp h1').1)
      · exact (Finset.mem_sdiff.mp h2').2 (hiff.mp (Finset.mem_sdiff.mp h2').1)
    by_contra hnot
    rw [List.mem_toFinset] at hnot
    have hstay : ∀ (Q : List (OrlinArc r n)) (g : Fin r → Fin n → ℝ),
        (a, b) ∉ Q.map OrlinArc.edge → pushPath Δ g Q a b = g a b := by
      intro Q
      induction Q with
      | nil => intro g _; simp
      | cons x Q' ihQ =>
        intro g hnot'
        simp only [List.map_cons, List.mem_cons, not_or] at hnot'
        rw [pushPath_cons, ihQ _ hnot'.2, pushArc_of_ne Δ g x a b hnot'.1]
    exact hneq (hstay P f hnot)
  have hdiff_card : (F \ F').card + (F' \ F).card ≤ 2 * r := by
    have hdisj : Disjoint (F \ F') (F' \ F) :=
      Finset.disjoint_left.mpr fun e h1' h2' =>
        (Finset.mem_sdiff.mp h2').2 (Finset.mem_sdiff.mp h1').1
    calc (F \ F').card + (F' \ F).card
      _ = ((F \ F') ∪ (F' \ F)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (P.map OrlinArc.edge).toFinset.card := Finset.card_le_card hdiff_sub
      _ ≤ (P.map OrlinArc.edge).length := List.toFinset_card_le _
      _ = P.length := List.length_map _
      _ ≤ 2 * r := length_contractedAugPath_le haug.zS_mem haug.chain haug.nodup_super
  have hamort : upd.2.2.length + starPot n F' upd.1 ≤ starPot n F isHeavy + 12 * r := by
    have hupd_b : upd.2.2.length + starPot n F' upd.1 ≤
        starPot n F isHeavy + 6 * ((F \ F').card + (F' \ F).card) := hupd_spec.2
    omega
  -- Now compose `starSearch` + `runMultiOps upd.2.2` via `CostHoare.bind` with budget
  -- `B * (starSearchBcpBudget r n + upd.2.2.length)`!
  have hrun := costHoare_runMultiOps (c := c) bcpCharge hB upd.2.2 st₁
  have hbind : (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
      (starSearchAndAug c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift)
      (fun a st₂ =>
        a = ⟨P, zS, zT, f', out.πA, out.πB, out.globalShift, upd.1, upd.2.1, upd.2.2.length⟩ ∧
        st₂ = applyMultiOps c upd.2.2 st₁)
      (fun _ => B * starSearchBcpBudget r n + B * upd.2.2.length) := by
    unfold starSearchAndAug
    have hdet : (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (starSearch c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift)
        (fun a st => a = out ∧ st = st₁)
        (fun _ => B * starSearchBcpBudget r n) := by
      rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
      refine ⟨fun s hs => by
          subst hs
          exact ⟨((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp h1.1 s rfl).1, rfl, rfl⟩,
        fun s hs => by subst hs; exact h1_cost⟩
    refine hdet.bind (next := fun _ _ => B * upd.2.2.length)
      (fun a => ?_) (fun _ _ _ _ _ => le_rfl)
    refine (costHoare_and_left (Q := a = out) fun ha => ?_).consequence
      (fun s ⟨ha, hs⟩ => ⟨ha, hs⟩) (fun _ _ ⟨_, h⟩ => h) (fun _ _ => le_rfl)
    subst ha
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex_P)]
    exact hrun.bind (fun _ => StateTransitionSpec.CostHoare.pure _ fun st₂ hst₂ => ⟨rfl, hst₂⟩)
      (fun _ _ _ _ _ => le_rfl)
  have hb_iff := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hbind
  have hb_post := ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hb_iff.1 s₀ rfl).2
  have hb_cost := hb_iff.2 s₀ rfl
  rcases hb_post with ⟨hres1, hres2⟩
  dsimp only
  rw [hres1, hres2]
  refine ⟨haug, rfl, hst', hupd_spec.1, ?_⟩
  have hmul : B * upd.2.2.length + B * starPot n F' upd.1 ≤
      B * starPot n F isHeavy + B * (12 * r) := by
    calc B * upd.2.2.length + B * starPot n F' upd.1
      _ = B * (upd.2.2.length + starPot n F' upd.1) := (Nat.mul_add _ _ _).symm
      _ ≤ B * (starPot n F isHeavy + 12 * r) := Nat.mul_le_mul_left B hamort
      _ = B * starPot n F isHeavy + B * (12 * r) := Nat.mul_add _ _ _
  calc (multiBcpSpec (Fin (r + 3)) c).totalCost (multiBcpCharge bcpCharge) s₀
        ((multiBcpSpec (Fin (r + 3)) c).clientHistory s₀
          (starSearchAndAug c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift)) +
        B * starPot n F' upd.1
    _ ≤ (B * starSearchBcpBudget r n + B * upd.2.2.length) + B * starPot n F' upd.1 :=
        Nat.add_le_add_right hb_cost _
    _ = B * starSearchBcpBudget r n + (B * upd.2.2.length + B * starPot n F' upd.1) := by ring
    _ ≤ B * starSearchBcpBudget r n + (B * starPot n F isHeavy + B * (12 * r)) :=
        Nat.add_le_add_left hmul _
    _ = B * starPot n F isHeavy + B * (starSearchBcpBudget r n + 12 * r) := by ring

/-- **Lemma 4.3** (`main.tex:1300-1302`):
When `r ≤ √n`, each Hungarian search together with augmentation, star-BCP update (with lazy
reclassification), and rewinding runs in `≤ 29 * B * (r + 1) * (√n + 1) = O(r √n polylog n)`
amortized time with respect to the nonnegative potential `B * starPot`. -/
theorem lemma_orlin_search_amortized {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {gShift₀ : ℝ}
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    (hr : r ≤ Nat.sqrt n)
    (hst : OrlinStateInv c sd F_C f πA₀ πB₀ Δ gShift₀)
    (hex : (activeExcessSuper sd F_C f Δ).Nonempty)
    (hdef : (activeDeficitSuper sd F_C f Δ).Nonempty)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B)
    (s₀ : Fin (r + 3) → BcpState r n)
    (hal : StarBcpAligned sd (F_C ∪ orlinSupp f) πB₀ Δ isHeavy heavyShift s₀) :
    let p := starSearchAndAug c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift
    let res := (multiBcpSpec (Fin (r + 3)) c).clientResult s₀ p
    let st' := (multiBcpSpec (Fin (r + 3)) c).clientState s₀ p
    let cost := (multiBcpSpec (Fin (r + 3)) c).totalCost (multiBcpCharge bcpCharge) s₀
      ((multiBcpSpec (Fin (r + 3)) c).clientHistory s₀ p)
    IsContractedAugPath c sd F_C f res.πA' res.πB' Δ res.P res.zS res.zT ∧
    OrlinStateInv c sd F_C (pushPath Δ f res.P) res.πA' res.πB' Δ res.globalShift' ∧
    StarBcpAligned sd (F_C ∪ orlinSupp res.f') res.πB' Δ res.isHeavy' res.heavyShift' st' ∧
    cost + B * starPot n (F_C ∪ orlinSupp res.f') res.isHeavy' ≤
      B * starPot n (F_C ∪ orlinSupp f) isHeavy + 29 * B * (r + 1) * (Nat.sqrt n + 1) := by
  have h := costHoare_starSearchAndAug hst hex hdef bcpCharge hB s₀ hal
  refine ⟨h.1, h.2.1 ▸ h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans ?_⟩
  have hbud : starSearchBcpBudget r n + 12 * r ≤ 29 * (r + 1) * (Nat.sqrt n + 1) := by
    have h1 := starSearchBcpBudget_le_of_le_sqrt hr
    nlinarith
  have hmul : B * (starSearchBcpBudget r n + 12 * r) ≤ 29 * B * (r + 1) * (Nat.sqrt n + 1) := by
    calc B * (starSearchBcpBudget r n + 12 * r)
      _ ≤ B * (29 * (r + 1) * (Nat.sqrt n + 1)) := Nat.mul_le_mul_left B hbud
      _ = 29 * B * (r + 1) * (Nat.sqrt n + 1) := by ring
  omega

end

end Papers.arxiv_1903_09358
