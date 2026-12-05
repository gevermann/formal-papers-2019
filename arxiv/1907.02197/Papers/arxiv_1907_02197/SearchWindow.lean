module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orikumhi Igbafe, Jeongwan Kang, Henk
   Wymeersch, Sunwoo Kim, "Location-aware Beam Alignment for mmWave Communications",
   arXiv:1907.02197 (v1), https://arxiv.org/abs/1907.02197. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_02197.BeamAlignment
public import Papers.arxiv_1907_02197.LocationGeometry
public import Papers.arxiv_1907_02197.SystemModel

/-!
# Search Window Design, Alternating Beam Alignment, and Effective Rate

This module formalizes Sections III.B.2 and III.B.3 (Eqs. `(26)`–`(34)` and Remark 2) of
Igbafe, Kang, Wymeersch, and Kim, "Location-aware Beam Alignment for mmWave Communications"
(`arXiv:1907.02197v1`).

## Main declarations

- `Papers.arxiv_1907_02197.paperSearchWindow`: literal 4-branch search window over
  `{1, ..., B}` from `(26)`–`(27)`, together with its even-`W` parity boundary counterexamples
  `paperSearchWindow_even_tie_empty` and `paperSearchWindow_even_center_card`.
- `Papers.arxiv_1907_02197.searchWindow`: sharp clamped `min W B`-element window inside
  `Finset.Icc 1 B`, with `searchWindow_subset`, `searchWindow_card`, `mem_searchWindow_self`,
  and `searchWindow_eq_paper_odd`.
- `Papers.arxiv_1907_02197.bestBeamInWindow`,
  `Papers.arxiv_1907_02197.bestUEBeamInWindow`,
  `Papers.arxiv_1907_02197.bestBSBeamInWindow`,
  `Papers.arxiv_1907_02197.exists_alternating_window_max`,
  `Papers.arxiv_1907_02197.downlinkRate_le_alternating_window`: alternating UE/BS window
  maximization steps and monotone rate improvement via uplink–downlink reciprocity `(32)`.
- `Papers.arxiv_1907_02197.effectiveRate`,
  `Papers.arxiv_1907_02197.exhaustiveAlignmentSlots`: alignment-overhead effective rate `(34)`
  and exhaustive beam-sweep slot count `⌈N_t N_r / N_b⌉`.

## Source correspondence

- `mainSingleColumn.tex` (`arXiv:1907.02197v1`), Section III.B:
  - Eqs. `(26)`–`(27)` (`eq:window`, `eq:UEwindow`, `mainSingleColumn.tex:1097-1126`):
    `paperSearchWindow`, `paperSearchWindow_even_tie_empty`, `paperSearchWindow_even_center_card`,
    `searchWindow`, `searchWindow_subset`, `searchWindow_card`, `mem_searchWindow_self`,
    `searchWindow_eq_paper_odd`.
  - Eqs. `(28)`–`(29)` (`eq:v_j`, `eq:u_m`, `1154, 1161`): see `closestBeam` in
    `BeamAlignment.lean`.
  - Eqs. `(30)`–`(33)` (`eq:Rate at MS`, `eq:Rate at BS`, `eq:uplinkrate`, `eq: optimal rate`,
    `mainSingleColumn.tex:1176-1200`), Remark 2 (`1203-1212`), and Algorithm 1 (`1214-1270`):
    `bestBeamInWindow`, `bestUEBeamInWindow`, `bestBSBeamInWindow`,
    `exists_alternating_window_max`, `downlinkRate_le_alternating_window`.
  - Eq. `(34)` (`eq:penalty`, `mainSingleColumn.tex:1275-1278`): `effectiveRate`,
    `exhaustiveAlignmentSlots`.

## Formalization notes

- **Search window `(26)`–`(27)` (`mainSingleColumn.tex:1097-1126`)**:
  For even window sizes `W`:
  1. When `2 ≤ W < B` and `I = W / 2`, none of the four strict inequality branches in
     `(26)`–`(27)` triggers, producing an empty window (`paperSearchWindow_even_tie_empty`).
  2. When `W < B`, `W / 2 < I`, and `I + W / 2 ≤ B`, the centered slice
     `{I - ⌊W / 2⌋, ..., I + ⌊W / 2⌋}` contains `W + 1` elements instead of `W`
     (`paperSearchWindow_even_center_card`).
  The clamped slice `searchWindow` provides a sharp repair: it always lies in `Finset.Icc 1 B`,
  has exact cardinality `min W B`, contains `I` whenever `1 ≤ I ≤ B` and `1 ≤ W`, and agrees
  with `paperSearchWindow` whenever `B ≤ W` or `W` is odd (`searchWindow_eq_paper_odd`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1907_02197

/-! ### Section III.B.2: Search Window Construction and Clamped Repair -/

/-- Literal 4-branch 1-based search window over `{1, ..., B}` matching `(26)`–`(27)`,
defaulting to `∅` when `W < B` and `I = W / 2` with `W` even. -/
def paperSearchWindow (B W I : ℕ) : Finset ℕ :=
  if B ≤ W then Finset.Icc 1 B
  else if 2 * (B - I) < W then Finset.Icc (B - W + 1) B
  else if 2 * I < W then Finset.Icc 1 W
  else if W < 2 * I then Finset.Icc (I - W / 2) (I + W / 2)
  else ∅

/-- Definitional formula for `paperSearchWindow`. -/
lemma paperSearchWindow_def (B W I : ℕ) :
    paperSearchWindow B W I =
      if B ≤ W then Finset.Icc 1 B
      else if 2 * (B - I) < W then Finset.Icc (B - W + 1) B
      else if 2 * I < W then Finset.Icc 1 W
      else if W < 2 * I then Finset.Icc (I - W / 2) (I + W / 2)
      else ∅ := by rfl

/-- Boundary parity discrepancy in `(26)`–`(27)`: for even `W` with `2 ≤ W < B`, the boundary tie
`I = W / 2` lies in `{1, ..., B}` yet matches none of the four strict branches, yielding an empty
window. -/
theorem paperSearchWindow_even_tie_empty {B W : ℕ} (hW_even : Even W) (hW2 : 2 ≤ W)
    (hWB : W < B) :
    W / 2 ∈ Finset.Icc 1 B ∧ paperSearchWindow B W (W / 2) = ∅ := by
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  obtain ⟨k, rfl⟩ := hW_even
  have hnot_le : ¬ B ≤ k + k := by omega
  have hnot_right : ¬ 2 * (B - (k + k) / 2) < k + k := by omega
  have hnot_left : ¬ 2 * ((k + k) / 2) < k + k := by omega
  have hnot_mid : ¬ k + k < 2 * ((k + k) / 2) := by omega
  rw [paperSearchWindow_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_right),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_left),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_mid)]

/-- Interior parity discrepancy in `(26)`–`(27)`: for even `W` in the interior regime `W < B`,
`W / 2 < I`, and `I + W / 2 ≤ B`, `paperSearchWindow` has `W + 1` elements instead of `W`. -/
theorem paperSearchWindow_even_center_card {B W I : ℕ} (hW_even : Even W) (hWB : W < B)
    (hlo : W / 2 < I) (hhi : I + W / 2 ≤ B) :
    (paperSearchWindow B W I).card = W + 1 ∧ (paperSearchWindow B W I).card ≠ W := by
  obtain ⟨k, rfl⟩ := hW_even
  have hnot_le : ¬ B ≤ k + k := by omega
  have hnot_right : ¬ 2 * (B - I) < k + k := by omega
  have hnot_left : ¬ 2 * I < k + k := by omega
  have hmid : k + k < 2 * I := by omega
  rw [paperSearchWindow_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_right),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_left),
    ite_eq_left_iff.mpr (fun h ↦ absurd hmid h), Nat.card_Icc]
  have hcard : I + (k + k) / 2 + 1 - (I - (k + k) / 2) = k + k + 1 := by omega
  exact ⟨hcard, by omega⟩

/-- Repaired clamped 1-based search window of exact size `min W B` inside `Finset.Icc 1 B`. -/
def searchWindow (B W I : ℕ) : Finset ℕ :=
  if B ≤ W then Finset.Icc 1 B
  else if W = 0 then ∅
  else
    let s := min (max 1 (I - (W - 1) / 2)) (B - W + 1)
    Finset.Icc s (s + W - 1)

/-- Definitional formula for `searchWindow`. -/
lemma searchWindow_def (B W I : ℕ) :
    searchWindow B W I =
      if B ≤ W then Finset.Icc 1 B
      else if W = 0 then ∅
      else
        let s := min (max 1 (I - (W - 1) / 2)) (B - W + 1)
        Finset.Icc s (s + W - 1) := by rfl

/-- `searchWindow B W I` is always contained in `Finset.Icc 1 B`. -/
theorem searchWindow_subset (B W I : ℕ) :
    searchWindow B W I ⊆ Finset.Icc 1 B := by
  rw [searchWindow_def]
  split_ifs with hBW hW0
  · exact Finset.Subset.rfl
  · exact Finset.empty_subset _
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega

/-- Every index in `searchWindow B W I` lies in `{1, ..., B}`. -/
theorem mem_searchWindow_le {B W I x : ℕ} (hx : x ∈ searchWindow B W I) :
    1 ≤ x ∧ x ≤ B :=
  Finset.mem_Icc.mp (searchWindow_subset B W I hx)

/-- `searchWindow B W I` has exact cardinality `min W B` for all `B, W, I : ℕ`. -/
theorem searchWindow_card (B W I : ℕ) :
    (searchWindow B W I).card = min W B := by
  rw [searchWindow_def]
  split_ifs with hBW hW0
  · rw [Nat.card_Icc, min_eq_right hBW]
    omega
  · subst hW0
    simp
  · rw [Nat.card_Icc, min_eq_left (Nat.le_of_not_ge hBW)]
    omega

/-- `searchWindow B W I` is nonempty whenever `1 ≤ B` and `1 ≤ W`. -/
theorem searchWindow_nonempty {B W : ℕ} (hB : 1 ≤ B) (hW : 1 ≤ W) (I : ℕ) :
    (searchWindow B W I).Nonempty := by
  rw [← Finset.card_pos, searchWindow_card]
  omega

/-- The center index `I` always belongs to `searchWindow B W I` when `I ∈ Finset.Icc 1 B` and
`1 ≤ W`. -/
theorem mem_searchWindow_self {B W I : ℕ} (hI : I ∈ Finset.Icc 1 B) (hW : 1 ≤ W) :
    I ∈ searchWindow B W I := by
  rw [Finset.mem_Icc] at hI
  rw [searchWindow_def]
  split_ifs with hBW hW0
  · exact Finset.mem_Icc.mpr hI
  · omega
  · rw [Finset.mem_Icc]
    have hhalf : (W - 1) / 2 ≤ W - 1 := Nat.div_le_self (W - 1) 2
    omega

/-- On every well-posed odd window size (`Odd W`) or wide window (`B ≤ W`), the sharp clamped
window `searchWindow B W I` agrees identically with the paper's `paperSearchWindow B W I`. -/
theorem searchWindow_eq_paper_odd {B W : ℕ} (h : B ≤ W ∨ Odd W) (I : ℕ) :
    searchWindow B W I = paperSearchWindow B W I := by
  rw [searchWindow_def, paperSearchWindow_def]
  by_cases hBW : B ≤ W
  · simp [hBW]
  · obtain hBW' | ⟨k, rfl⟩ := h
    · exact absurd hBW' hBW
    have hW0 : 2 * k + 1 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hBW),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hW0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hBW)]
    dsimp only
    by_cases hright : 2 * (B - I) < 2 * k + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hright h)]
      have hs : min (max 1 (I - (2 * k + 1 - 1) / 2)) (B - (2 * k + 1) + 1) =
          B - (2 * k + 1) + 1 := by omega
      have he : B - (2 * k + 1) + 1 + (2 * k + 1) - 1 = B := by omega
      rw [hs, he]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hright)]
      by_cases hleft : 2 * I < 2 * k + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hleft h)]
        have hs : min (max 1 (I - (2 * k + 1 - 1) / 2)) (B - (2 * k + 1) + 1) = 1 := by omega
        have he : 1 + (2 * k + 1) - 1 = 2 * k + 1 := by omega
        rw [hs, he]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hleft)]
        have hmid : 2 * k + 1 < 2 * I := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmid h)]
        have hs : min (max 1 (I - (2 * k + 1 - 1) / 2)) (B - (2 * k + 1) + 1) =
            I - (2 * k + 1) / 2 := by omega
        have he : I - (2 * k + 1) / 2 + (2 * k + 1) - 1 = I + (2 * k + 1) / 2 := by omega
        rw [hs, he]

/-- Helper lifting a 1-based index window `W_idx ⊆ Finset.Icc 1 B` to a finite subset of beams
via a `Fin B`-indexed beam list `b`. -/
def beamWindowOf {α : Type*} [DecidableEq α] (B : ℕ) (b : Fin B → α)
    (W_idx : Finset ℕ) : Finset α :=
  W_idx.biUnion fun k ↦ if hk : 1 ≤ k ∧ k ≤ B then {b ⟨k - 1, by omega⟩} else ∅

/-- Definitional formula for `beamWindowOf`. -/
lemma beamWindowOf_def {α : Type*} [DecidableEq α] (B : ℕ) (b : Fin B → α)
    (W_idx : Finset ℕ) :
    beamWindowOf B b W_idx =
      W_idx.biUnion fun k ↦ if hk : 1 ≤ k ∧ k ≤ B then {b ⟨k - 1, by omega⟩} else ∅ := by
  rfl

/-- Membership characterization for `beamWindowOf`. -/
@[simp]
theorem mem_beamWindowOf {α : Type*} [DecidableEq α] {B : ℕ} {b : Fin B → α}
    {W_idx : Finset ℕ} {x : α} :
    x ∈ beamWindowOf B b W_idx ↔
      ∃ k ∈ W_idx, ∃ hk : 1 ≤ k ∧ k ≤ B, b ⟨k - 1, by omega⟩ = x := by
  rw [beamWindowOf_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hkW, hx⟩
    split_ifs at hx with hk
    · rw [Finset.mem_singleton] at hx
      exact ⟨k, hkW, hk, hx.symm⟩
    · exact absurd hx (Finset.notMem_empty x)
  · rintro ⟨k, hkW, hk, rfl⟩
    refine ⟨k, hkW, ?_⟩
    simp [hk]

/-- Mapping a nonempty `searchWindow B W I` (`1 ≤ B`, `1 ≤ W`) produces a nonempty beam window. -/
theorem beamWindowOf_searchWindow_nonempty {α : Type*} [DecidableEq α] {B W : ℕ}
    (hB : 1 ≤ B) (hW : 1 ≤ W) (b : Fin B → α) (I : ℕ) :
    (beamWindowOf B b (searchWindow B W I)).Nonempty := by
  obtain ⟨k, hk⟩ := searchWindow_nonempty hB hW I
  have hkB := mem_searchWindow_le hk
  exact ⟨b ⟨k - 1, by omega⟩, mem_beamWindowOf.mpr ⟨k, hk, hkB, rfl⟩⟩

/-! ### Section III.B.3: Alternating Window Maximization and Effective Rate -/

noncomputable section

/-- Maximizer of a real-valued `score` function over a nonempty finite set `W`. -/
def bestBeamInWindow {α : Type*} (W : Finset α) (hW : W.Nonempty) (score : α → ℝ) : α :=
  Classical.choose (Finset.exists_mem_eq_sup' hW score)

/-- Definitional formula for `bestBeamInWindow`. -/
lemma bestBeamInWindow_def {α : Type*} (W : Finset α) (hW : W.Nonempty) (score : α → ℝ) :
    bestBeamInWindow W hW score = Classical.choose (Finset.exists_mem_eq_sup' hW score) := by
  rfl

/-- `bestBeamInWindow` belongs to the window `W`. -/
theorem bestBeamInWindow_mem {α : Type*} (W : Finset α) (hW : W.Nonempty) (score : α → ℝ) :
    bestBeamInWindow W hW score ∈ W :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' hW score)).1

/-- `bestBeamInWindow` achieves the `Finset.sup'` maximum of `score` on `W`. -/
theorem score_bestBeamInWindow_eq_sup' {α : Type*} (W : Finset α) (hW : W.Nonempty)
    (score : α → ℝ) :
    score (bestBeamInWindow W hW score) = W.sup' hW score :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' hW score)).2.symm

/-- Every element in `W` has `score` at most that of `bestBeamInWindow W hW score`. -/
theorem le_score_bestBeamInWindow {α : Type*} (W : Finset α) (hW : W.Nonempty) (score : α → ℝ)
    {x : α} (hx : x ∈ W) :
    score x ≤ score (bestBeamInWindow W hW score) := by
  rw [score_bestBeamInWindow_eq_sup' W hW score]
  exact Finset.le_sup' score hx

/-- Local optimal receive beam `u_op ∈ W_UE` maximizing `R_d(u, v)` over `W_UE` (`(30)`). -/
def bestUEBeamInWindow {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_UE : Finset (EuclideanSpace ℂ (Fin N_r))) (hUE : W_UE.Nonempty)
    (v : EuclideanSpace ℂ (Fin N_t)) : EuclideanSpace ℂ (Fin N_r) :=
  bestBeamInWindow W_UE hUE fun u ↦ downlinkRate E_s σ_sq H u v

/-- Definitional formula for `bestUEBeamInWindow`. -/
lemma bestUEBeamInWindow_def {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_UE : Finset (EuclideanSpace ℂ (Fin N_r))) (hUE : W_UE.Nonempty)
    (v : EuclideanSpace ℂ (Fin N_t)) :
    bestUEBeamInWindow E_s σ_sq H W_UE hUE v =
      bestBeamInWindow W_UE hUE fun u ↦ downlinkRate E_s σ_sq H u v := by rfl

/-- `bestUEBeamInWindow` belongs to `W_UE`. -/
theorem bestUEBeamInWindow_mem {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_UE : Finset (EuclideanSpace ℂ (Fin N_r))) (hUE : W_UE.Nonempty)
    (v : EuclideanSpace ℂ (Fin N_t)) :
    bestUEBeamInWindow E_s σ_sq H W_UE hUE v ∈ W_UE := by
  rw [bestUEBeamInWindow_def]
  exact bestBeamInWindow_mem W_UE hUE _

/-- `bestUEBeamInWindow` maximizes `downlinkRate` over `W_UE` with `v` fixed. -/
theorem downlinkRate_le_bestUEBeamInWindow {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_UE : Finset (EuclideanSpace ℂ (Fin N_r))) (hUE : W_UE.Nonempty)
    (v : EuclideanSpace ℂ (Fin N_t)) {u : EuclideanSpace ℂ (Fin N_r)} (hu : u ∈ W_UE) :
    downlinkRate E_s σ_sq H u v ≤
      downlinkRate E_s σ_sq H (bestUEBeamInWindow E_s σ_sq H W_UE hUE v) v := by
  rw [bestUEBeamInWindow_def]
  exact le_score_bestBeamInWindow W_UE hUE (fun u' ↦ downlinkRate E_s σ_sq H u' v) hu

/-- Local optimal transmit beam `v_op ∈ W_BS` maximizing `R_u(v, u)` over `W_BS` (`(31)`). -/
def bestBSBeamInWindow {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_BS : Finset (EuclideanSpace ℂ (Fin N_t))) (hBS : W_BS.Nonempty)
    (u : EuclideanSpace ℂ (Fin N_r)) : EuclideanSpace ℂ (Fin N_t) :=
  bestBeamInWindow W_BS hBS fun v ↦ uplinkRate E_s σ_sq H v u

/-- Definitional formula for `bestBSBeamInWindow`. -/
lemma bestBSBeamInWindow_def {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_BS : Finset (EuclideanSpace ℂ (Fin N_t))) (hBS : W_BS.Nonempty)
    (u : EuclideanSpace ℂ (Fin N_r)) :
    bestBSBeamInWindow E_s σ_sq H W_BS hBS u =
      bestBeamInWindow W_BS hBS fun v ↦ uplinkRate E_s σ_sq H v u := by rfl

/-- `bestBSBeamInWindow` belongs to `W_BS`. -/
theorem bestBSBeamInWindow_mem {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_BS : Finset (EuclideanSpace ℂ (Fin N_t))) (hBS : W_BS.Nonempty)
    (u : EuclideanSpace ℂ (Fin N_r)) :
    bestBSBeamInWindow E_s σ_sq H W_BS hBS u ∈ W_BS := by
  rw [bestBSBeamInWindow_def]
  exact bestBeamInWindow_mem W_BS hBS _

/-- `bestBSBeamInWindow` maximizes `uplinkRate` over `W_BS` with `u` fixed. -/
theorem uplinkRate_le_bestBSBeamInWindow {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_BS : Finset (EuclideanSpace ℂ (Fin N_t))) (hBS : W_BS.Nonempty)
    (u : EuclideanSpace ℂ (Fin N_r)) {v : EuclideanSpace ℂ (Fin N_t)} (hv : v ∈ W_BS) :
    uplinkRate E_s σ_sq H v u ≤
      uplinkRate E_s σ_sq H (bestBSBeamInWindow E_s σ_sq H W_BS hBS u) u := by
  rw [bestBSBeamInWindow_def]
  exact le_score_bestBeamInWindow W_BS hBS (fun v' ↦ uplinkRate E_s σ_sq H v' u) hv

/-- Existence of alternating UE/BS window maximizers `(u_op, v_op)` for any nonempty finite
subsets `W_UE` and `W_BS` and any current transmit beam `v_cur`. -/
theorem exists_alternating_window_max {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_UE : Finset (EuclideanSpace ℂ (Fin N_r))) (hUE : W_UE.Nonempty)
    (W_BS : Finset (EuclideanSpace ℂ (Fin N_t))) (hBS : W_BS.Nonempty)
    (v_cur : EuclideanSpace ℂ (Fin N_t)) :
    ∃ u_op ∈ W_UE, ∃ v_op ∈ W_BS,
      (∀ u ∈ W_UE, downlinkRate E_s σ_sq H u v_cur ≤ downlinkRate E_s σ_sq H u_op v_cur) ∧
      (∀ v ∈ W_BS, uplinkRate E_s σ_sq H v u_op ≤ uplinkRate E_s σ_sq H v_op u_op) := by
  let u_op := bestUEBeamInWindow E_s σ_sq H W_UE hUE v_cur
  let v_op := bestBSBeamInWindow E_s σ_sq H W_BS hBS u_op
  refine ⟨u_op, bestUEBeamInWindow_mem E_s σ_sq H W_UE hUE v_cur, v_op,
    bestBSBeamInWindow_mem E_s σ_sq H W_BS hBS u_op, ?_, ?_⟩
  · intro u hu
    exact downlinkRate_le_bestUEBeamInWindow E_s σ_sq H W_UE hUE v_cur hu
  · intro v hv
    exact uplinkRate_le_bestBSBeamInWindow E_s σ_sq H W_BS hBS u_op hv

/-- Monotonicity of one full UE/BS alternating window maximization step (`(30)`–`(32)`, Remark 2):
for `u_cur ∈ W_UE` and `v_cur ∈ W_BS`, updating `u_op = bestUEBeamInWindow ... v_cur` and
`v_op = bestBSBeamInWindow ... u_op` satisfies
`R_d(u_cur, v_cur) ≤ R_d(u_op, v_cur) ≤ R_d(u_op, v_op)`. -/
theorem downlinkRate_le_alternating_window {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_UE : Finset (EuclideanSpace ℂ (Fin N_r))) (hUE : W_UE.Nonempty)
    (W_BS : Finset (EuclideanSpace ℂ (Fin N_t))) (hBS : W_BS.Nonempty)
    {u_cur : EuclideanSpace ℂ (Fin N_r)} {v_cur : EuclideanSpace ℂ (Fin N_t)}
    (hu : u_cur ∈ W_UE) (hv : v_cur ∈ W_BS) :
    let u_op := bestUEBeamInWindow E_s σ_sq H W_UE hUE v_cur
    let v_op := bestBSBeamInWindow E_s σ_sq H W_BS hBS u_op
    downlinkRate E_s σ_sq H u_cur v_cur ≤ downlinkRate E_s σ_sq H u_op v_cur ∧
      downlinkRate E_s σ_sq H u_op v_cur ≤ downlinkRate E_s σ_sq H u_op v_op := by
  dsimp only
  set u_op := bestUEBeamInWindow E_s σ_sq H W_UE hUE v_cur
  set v_op := bestBSBeamInWindow E_s σ_sq H W_BS hBS u_op
  have h1 : downlinkRate E_s σ_sq H u_cur v_cur ≤ downlinkRate E_s σ_sq H u_op v_cur :=
    downlinkRate_le_bestUEBeamInWindow E_s σ_sq H W_UE hUE v_cur hu
  have h2 : downlinkRate E_s σ_sq H u_op v_cur ≤ downlinkRate E_s σ_sq H u_op v_op := by
    rw [← uplinkRate_eq_downlinkRate E_s σ_sq H v_cur u_op,
      ← uplinkRate_eq_downlinkRate E_s σ_sq H v_op u_op]
    exact uplinkRate_le_bestBSBeamInWindow E_s σ_sq H W_BS hBS u_op hv
  exact ⟨h1, h2⟩

/-- Alignment stopping criterion `(33)` is preserved by an alternating UE/BS window update. -/
theorem targetRate_preserved_alternating_window {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (W_UE : Finset (EuclideanSpace ℂ (Fin N_r))) (hUE : W_UE.Nonempty)
    (W_BS : Finset (EuclideanSpace ℂ (Fin N_t))) (hBS : W_BS.Nonempty)
    {u_cur : EuclideanSpace ℂ (Fin N_r)} {v_cur : EuclideanSpace ℂ (Fin N_t)}
    (hu : u_cur ∈ W_UE) (hv : v_cur ∈ W_BS) {R_0 : ℝ}
    (hR0 : R_0 ≤ downlinkRate E_s σ_sq H u_cur v_cur) :
    let u_op := bestUEBeamInWindow E_s σ_sq H W_UE hUE v_cur
    let v_op := bestBSBeamInWindow E_s σ_sq H W_BS hBS u_op
    R_0 ≤ downlinkRate E_s σ_sq H u_op v_op := by
  dsimp only
  obtain ⟨h1, h2⟩ := downlinkRate_le_alternating_window E_s σ_sq H W_UE hUE W_BS hBS hu hv
  exact hR0.trans (h1.trans h2)

/-- Effective data rate `R_eff = [(1 - N_a / N) * R]^+` accounting for `N_a` alignment slots
out of `N` total slots in a coherence block (`(34)`). -/
def effectiveRate (N N_a : ℕ) (R : ℝ) : ℝ :=
  max ((1 - (N_a : ℝ) / N) * R) 0

/-- Definitional formula for `effectiveRate`. -/
lemma effectiveRate_def (N N_a : ℕ) (R : ℝ) :
    effectiveRate N N_a R = max ((1 - (N_a : ℝ) / N) * R) 0 := by rfl

/-- `effectiveRate` is always nonnegative. -/
theorem effectiveRate_nonneg (N N_a : ℕ) (R : ℝ) :
    0 ≤ effectiveRate N N_a R :=
  le_max_right _ _

/-- `effectiveRate` never exceeds the raw rate `R` when `0 ≤ R` and `1 ≤ N`. -/
theorem effectiveRate_le_rate {N : ℕ} (hN : 1 ≤ N) (N_a : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    effectiveRate N N_a R ≤ R := by
  rw [effectiveRate_def]
  refine max_le ?_ hR
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfrac : 0 ≤ (N_a : ℝ) / N := div_nonneg (Nat.cast_nonneg N_a) hNpos.le
  nlinarith

/-- When beam alignment consumes at least all `N` slots (`0 < N` and `N ≤ N_a`) and `0 ≤ R`,
the effective rate vanishes. -/
theorem effectiveRate_eq_zero_of_le {N N_a : ℕ} (hN : 0 < N) (hle : N ≤ N_a) {R : ℝ}
    (hR : 0 ≤ R) :
    effectiveRate N N_a R = 0 := by
  rw [effectiveRate_def]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hge : (1 : ℝ) ≤ (N_a : ℝ) / N := (one_le_div hNpos).mpr (by exact_mod_cast hle)
  have hprod : (1 - (N_a : ℝ) / N) * R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hR
  exact max_eq_right hprod

/-- `effectiveRate` is antitone in the number of alignment slots `N_a` when `0 ≤ R` and
`0 < N`. -/
theorem effectiveRate_antitone_slots {N N_a₁ N_a₂ : ℕ} (hle : N_a₁ ≤ N_a₂) {R : ℝ}
    (hR : 0 ≤ R) (hN : 0 < N) :
    effectiveRate N N_a₂ R ≤ effectiveRate N N_a₁ R := by
  rw [effectiveRate_def, effectiveRate_def]
  refine max_le_max_right 0 ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiv : (N_a₁ : ℝ) / N ≤ (N_a₂ : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) hNpos.le
  exact mul_le_mul_of_nonneg_right (by linarith) hR

/-- Number of alignment slots `⌈N_t N_r / N_b⌉` required by exhaustive beam search when
`N_b` beam pairs are processed per slot (`mainSingleColumn.tex:1278`). -/
def exhaustiveAlignmentSlots (N_t N_r N_b : ℕ) : ℕ :=
  Nat.ceil ((N_t * N_r : ℚ) / N_b)

/-- Definitional formula for `exhaustiveAlignmentSlots`. -/
lemma exhaustiveAlignmentSlots_def (N_t N_r N_b : ℕ) :
    exhaustiveAlignmentSlots N_t N_r N_b = Nat.ceil ((N_t * N_r : ℚ) / N_b) := by rfl

/-- Exhaustive alignment requires at least one slot whenever `1 ≤ N_t`, `1 ≤ N_r`, and
`1 ≤ N_b`. -/
theorem exhaustiveAlignmentSlots_pos {N_t N_r N_b : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r)
    (hNb : 1 ≤ N_b) :
    1 ≤ exhaustiveAlignmentSlots N_t N_r N_b := by
  rw [exhaustiveAlignmentSlots_def]
  have hNtq : (0 : ℚ) < N_t := by exact_mod_cast hNt
  have hNrq : (0 : ℚ) < N_r := by exact_mod_cast hNr
  have hNbq : (0 : ℚ) < N_b := by exact_mod_cast hNb
  exact Nat.ceil_pos.mpr (div_pos (mul_pos hNtq hNrq) hNbq)

/-- Total processed slots `exhaustiveAlignmentSlots N_t N_r N_b * N_b` cover all `N_t * N_r`
exhaustive codebook beam pairs whenever `1 ≤ N_b`. -/
theorem mul_le_exhaustiveAlignmentSlots_mul {N_t N_r N_b : ℕ} (hNb : 1 ≤ N_b) :
    N_t * N_r ≤ exhaustiveAlignmentSlots N_t N_r N_b * N_b := by
  have hNbq : (0 : ℚ) < N_b := by exact_mod_cast hNb
  have hceil : (N_t * N_r : ℚ) / N_b ≤ (exhaustiveAlignmentSlots N_t N_r N_b : ℚ) := by
    rw [exhaustiveAlignmentSlots_def]
    exact Nat.le_ceil ((N_t * N_r : ℚ) / N_b)
  have hdiv : (N_t * N_r : ℚ) ≤ (exhaustiveAlignmentSlots N_t N_r N_b : ℚ) * N_b :=
    (div_le_iff₀ hNbq).mp hceil
  exact_mod_cast hdiv

/-- Increasing the number of beams processed per slot `N_b` cannot increase
`exhaustiveAlignmentSlots`. -/
theorem exhaustiveAlignmentSlots_antitone_beams {N_t N_r N_b₁ N_b₂ : ℕ} (h1 : 1 ≤ N_b₁)
    (hle : N_b₁ ≤ N_b₂) :
    exhaustiveAlignmentSlots N_t N_r N_b₂ ≤ exhaustiveAlignmentSlots N_t N_r N_b₁ := by
  rw [exhaustiveAlignmentSlots_def, exhaustiveAlignmentSlots_def]
  refine Nat.ceil_mono ?_
  have h1q : (0 : ℚ) < N_b₁ := by exact_mod_cast h1
  have hleq : (N_b₁ : ℚ) ≤ N_b₂ := by exact_mod_cast hle
  have hnum : (0 : ℚ) ≤ N_t * N_r := mul_nonneg (Nat.cast_nonneg N_t) (Nat.cast_nonneg N_r)
  exact div_le_div_of_nonneg_left hnum h1q hleq

end

end Papers.arxiv_1907_02197
