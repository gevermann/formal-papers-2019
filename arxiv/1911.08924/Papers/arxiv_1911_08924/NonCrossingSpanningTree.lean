module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Aritra Banik, Sujoy
   Bhore, Martin Nöllenburg, "Geometric Planar Networks on Bichromatic Points",
   arXiv:1911.08924, https://arxiv.org/abs/1911.08924, DOI:
   https://doi.org/10.1016/j.tcs.2021.09.035. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_1911_08924.NonCrossingSTUmbrella
import Mathlib.Tactic.Linarith

/-!
# Section 3.2: Quadratic-Time Algorithm for Minimum 1-Page Non-Crossing Spanning Tree

This module formalizes the dynamic programming algorithm and main theorem of Section 3.2
(`main.tex:399-407`):

- **Algorithm (`ncstDPM`)**: instrumented in `TimeM ℕ` with total cost `≤ 3 * N ^ 2`:
  - `chunkBoundsM`: linear scan extracting monochromatic chunk intervals `(L_c, R_c)`.
  - `umbRowLoopM`, `mergeBestLoopM`, `umbBlockLoopM`, `ncstChunksLoopM`: exact 2D umbrella DP
    coupled with the outer prefix DP across all consecutive monochromatic chunk pairs.
  - `flattenChunkEdgesM`: linear-time flattening of the optimal umbrella edge lists.
- **Theorem (`th-ncst`, `main.tex:405-407`)**: `ncstDP_optimum_quadraticTime` — for any collinear
  bichromatic point set with both colors nonempty (without requiring `|R| = |B|`), `ncstDPM`
  computes a minimum-weight 1-page non-crossing bichromatic spanning tree in quadratic time.
-/

namespace Papers.arxiv_1911_08924

open Cslib.Algorithms.Lean

public section

/-! ### Quadratic-Time Dynamic Programming Algorithm (`ncstDPM` in `TimeM ℕ`) -/

/-- Scan `0 .. N - 1` in `N` ticks to extract monochromatic chunk intervals `(L_c, R_c)`. -/
def chunkBoundsAuxM {N : ℕ} (P : CollinearBichromatic N) :
    (k : ℕ) → k ≤ N → Option (Fin N × Fin N) → List (Fin N × Fin N) →
    TimeM ℕ (List (Fin N × Fin N))
  | k, _hk, cur, acc =>
    if hlt : k < N then
      let i : Fin N := ⟨k, hlt⟩
      let cur' := match cur with
        | none => some (i, i)
        | some (l, r) => if P.color r = P.color i then some (l, i) else some (i, i)
      let acc' := match cur with
        | none => acc
        | some (l, r) => if P.color r = P.color i then acc else (l, r) :: acc
      TimeM.tick 1 *> chunkBoundsAuxM P (k + 1) hlt cur' acc'
    else
      pure (match cur with | none => acc.reverse | some lr => (lr :: acc).reverse)
termination_by k => N - k

/-- Compute all monochromatic chunk intervals `(L_c, R_c)` in left-to-right order in `N` ticks. -/
def chunkBoundsM {N : ℕ} (P : CollinearBichromatic N) : TimeM ℕ (List (Fin N × Fin N)) :=
  chunkBoundsAuxM P 0 (Nat.zero_le N) none []

/-- Single cell update for the 2D umbrella DP row. -/
noncomputable def umbRowCell {N : ℕ} (P : CollinearBichromatic N) (a b : Fin N) (j : ℕ)
    (prevRow : Option (Array (ℝ × List (Fin N × Fin N))))
    (leftCell : Option (ℝ × List (Fin N × Fin N))) : ℝ × List (Fin N × Fin N) := by
  classical
  exact match prevRow, leftCell with
  | some pr, some lc =>
    let dc := pr.getD j (0, [])
    if lc.1 ≤ dc.1 then (P.edgeWeight s(a, b) + lc.1, (a, b) :: lc.2)
    else (P.edgeWeight s(a, b) + dc.1, (a, b) :: dc.2)
  | some pr, none =>
    let dc := pr.getD j (0, [])
    (P.edgeWeight s(a, b) + dc.1, (a, b) :: dc.2)
  | none, some lc => (P.edgeWeight s(a, b) + lc.1, (a, b) :: lc.2)
  | none, none => (P.edgeWeight s(a, b), [(a, b)])

/-- Compute one row of the 2D umbrella DP for fixed left endpoint `a ∈ P_c` and right endpoints
`b = L_{c+1} + j` (`j = 0 .. len - 1`), charging `1` tick per cell. -/
noncomputable def umbRowLoopM {N : ℕ} (P : CollinearBichromatic N) (a : Fin N)
    (lNext : ℕ) (len : ℕ) (hlen : lNext + len ≤ N)
    (prevRow : Option (Array (ℝ × List (Fin N × Fin N)))) :
    (j : ℕ) → j ≤ len → Option (ℝ × List (Fin N × Fin N)) →
    Array (ℝ × List (Fin N × Fin N)) → TimeM ℕ (Array (ℝ × List (Fin N × Fin N)))
  | j, _hj, leftCell, acc =>
    if hlt : j < len then
      let b : Fin N := ⟨lNext + j, by omega⟩
      let cell := umbRowCell P a b j prevRow leftCell
      TimeM.tick 1 *> umbRowLoopM P a lNext len hlen prevRow (j + 1) hlt (some cell) (acc.push cell)
    else
      pure acc
termination_by j => len - j

/-- Merge one umbrella DP row (for `a ∈ P_c` with prefix cost/blocks `prefA`) into the running
minimum `bestNext` over `b ∈ P_{c+1}`, charging `1` tick per `b`. -/
noncomputable def mergeBestLoopM {N : ℕ} (len : ℕ)
    (prefA : ℝ × List (List (Fin N × Fin N)))
    (row : Array (ℝ × List (Fin N × Fin N)))
    (bestNext : Option (Array (ℝ × List (List (Fin N × Fin N))))) :
    (j : ℕ) → j ≤ len → Array (ℝ × List (List (Fin N × Fin N))) →
    TimeM ℕ (Array (ℝ × List (List (Fin N × Fin N))))
  | j, _hj, acc =>
    if hlt : j < len then
      let u := row.getD j (0, [])
      let cand : ℝ × List (List (Fin N × Fin N)) := (prefA.1 + u.1, u.2 :: prefA.2)
      let chosen := by
        classical
        exact match bestNext with
        | none => cand
        | some bn =>
          let cur := bn.getD j (0, [])
          if cand.1 ≤ cur.1 then cand else cur
      TimeM.tick 1 *> mergeBestLoopM len prefA row bestNext (j + 1) hlt (acc.push chosen)
    else
      pure acc
termination_by j => len - j

/-- Single row-merge step of `umbBlockLoopM`. -/
noncomputable def umbBlockStepM {N : ℕ} (lenNext : ℕ) (useAllRows : Bool)
    (bestCur : Array (ℝ × List (List (Fin N × Fin N)))) (rem : ℕ)
    (row : Array (ℝ × List (Fin N × Fin N)))
    (bestNext : Option (Array (ℝ × List (List (Fin N × Fin N))))) :
    TimeM ℕ (Option (Array (ℝ × List (List (Fin N × Fin N))))) :=
  if useAllRows || rem == 0 then do
    let prefA := bestCur.getD rem (0, [])
    let merged ← mergeBestLoopM lenNext prefA row bestNext 0 (Nat.zero_le lenNext) #[]
    pure (some merged)
  else
    pure bestNext

/-- Sweep `a` from `rCur` down to `lCur` (`rem = a - lCur + 1` iterations), computing both the 2D
umbrella table and updating `bestNext` across `b ∈ [lNext, rNext]`. -/
noncomputable def umbBlockLoopM {N : ℕ} (P : CollinearBichromatic N)
    (lCur lNext lenNext : ℕ) (hlenNext : lNext + lenNext ≤ N)
    (useAllRows : Bool)
    (bestCur : Array (ℝ × List (List (Fin N × Fin N)))) :
    (rem : ℕ) → lCur + rem ≤ N →
    Option (Array (ℝ × List (Fin N × Fin N))) →
    Option (Array (ℝ × List (List (Fin N × Fin N)))) →
    TimeM ℕ (Array (ℝ × List (List (Fin N × Fin N))))
  | 0, _, _, bestNext => pure (bestNext.getD #[])
  | rem + 1, hrem, prevRow, bestNext => do
    let a : Fin N := ⟨lCur + rem, by omega⟩
    let row ← umbRowLoopM P a lNext lenNext hlenNext prevRow 0 (Nat.zero_le lenNext) none #[]
    let bestNext' ← umbBlockStepM lenNext useAllRows bestCur rem row bestNext
    umbBlockLoopM P lCur lNext lenNext hlenNext useAllRows bestCur rem (by omega)
      (some row) bestNext'

/-- Process all consecutive chunk pairs in left-to-right order. -/
noncomputable def ncstChunksLoopM {N : ℕ} (P : CollinearBichromatic N) :
    Bool → Fin N × Fin N → Array (ℝ × List (List (Fin N × Fin N))) →
    List (Fin N × Fin N) → TimeM ℕ (Array (ℝ × List (List (Fin N × Fin N))))
  | _, _, bestCur, [] => pure bestCur
  | useAll, (lCur, rCur), bestCur, (lNext, rNext) :: rest => do
    let lenCur := rCur.val - lCur.val + 1
    let lenNext := rNext.val - lNext.val + 1
    if h1 : lCur.val + lenCur ≤ N then
      if h2 : lNext.val + lenNext ≤ N then
        let bestNext ← umbBlockLoopM P lCur.val lNext.val lenNext h2 useAll bestCur lenCur h1
          none none
        ncstChunksLoopM P true (lNext, rNext) bestNext rest
      else pure bestCur
    else pure bestCur

/-- Flatten a list of edges in linear time (`1` tick per edge). -/
def flattenEdgesAuxM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], acc => pure acc
  | x :: xs, acc => TimeM.tick 1 *> flattenEdgesAuxM xs (x :: acc)

/-- Flatten chunk edge lists into a single edge list, charging `1` tick per edge. -/
def flattenChunkEdgesM {α : Type*} : List (List α) → List α → TimeM ℕ (List α)
  | [], acc => pure acc
  | es :: rest, acc => do
    let acc' ← flattenEdgesAuxM es acc
    flattenChunkEdgesM rest acc'

/-- **Section 3.2 Quadratic-Time Non-Crossing MST Algorithm** (`main.tex:386-407`) instrumented in
`TimeM ℕ`: finds monochromatic chunks, runs the exact 2D umbrella DP and outer prefix DP across
all consecutive chunk pairs, and flattens the optimal umbrella edge lists in `≤ 3 * N ^ 2` ticks.
-/
noncomputable def ncstDPM {N : ℕ} (P : CollinearBichromatic N) :
    TimeM ℕ (List (Fin N × Fin N)) := do
  let chunks ← chunkBoundsM P
  match chunks with
  | [] => pure []
  | c0 :: rest =>
    let bestEnd ← ncstChunksLoopM P false c0 #[(0, [])] rest
    let lastEntry := bestEnd.getD (bestEnd.size - 1) (0, [])
    flattenChunkEdgesM lastEntry.2 []

/-! ### Exact Correctness & Quadratic Time Proofs for `ncstDPM` -/

private def IsChunkList {N : ℕ} (P : CollinearBichromatic N) (cs : List (Fin N × Fin N)) : Prop :=
  ∀ c : ℕ, (hc : c < cs.length) →
    (cs[c]).1 ≤ (cs[c]).2 ∧
    (∀ i : Fin N, P.chunkId i = c ↔ (cs[c]).1 ≤ i ∧ i ≤ (cs[c]).2) ∧
    (c = 0 → (cs[c]).1.val = 0) ∧
    (∀ hc1 : c + 1 < cs.length, (cs[c]).2.val + 1 = (cs[c + 1]'hc1).1.val) ∧
    (c + 1 = cs.length → (cs[c]).2.val + 1 = N)

private theorem chunkBoundsAuxM_spec {N : ℕ} (P : CollinearBichromatic N) (hN : 0 < N) :
    ∀ (m k : ℕ) (hk : k ≤ N) (cur : Option (Fin N × Fin N)) (acc : List (Fin N × Fin N)),
      N - k = m →
      (k = 0 → cur = none ∧ acc = []) →
      (0 < k → ∃ l r : Fin N, cur = some (l, r) ∧ r.val + 1 = k ∧ l ≤ r ∧
        (∀ i : Fin N, i.val < k → (P.chunkId i = acc.length ↔ l ≤ i ∧ i ≤ r)) ∧
        (acc.length = 0 → l.val = 0) ∧
        (∀ c (hc : c < acc.length),
          let p := acc.reverse[c]'(by rw [List.length_reverse]; exact hc)
          p.1 ≤ p.2 ∧ p.2.val < l.val ∧
          (∀ i : Fin N, i.val < k → (P.chunkId i = c ↔ p.1 ≤ i ∧ i ≤ p.2)) ∧
          (c = 0 → p.1.val = 0) ∧
          (∀ hc1 : c + 1 < acc.length,
            p.2.val + 1 = (acc.reverse[c + 1]'(by rw [List.length_reverse]; exact hc1)).1.val) ∧
          (c + 1 = acc.length → p.2.val + 1 = l.val))) →
      let res := chunkBoundsAuxM P k hk cur acc
      IsChunkList P res.ret ∧
      res.ret.length = P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ + 1 ∧
      res.time = N - k := by
  intro m
  induction m with
  | zero =>
    intro k hk cur acc hm _ hpos
    have hnot : ¬ k < N := by omega
    rw [chunkBoundsAuxM.eq_def]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    obtain ⟨l, r, hcur, hrk, hlr, hcur_c, hl0, hacc⟩ := hpos (by omega)
    subst hcur
    have hlen : ((l, r) :: acc).reverse.length = acc.length + 1 := by simp
    have hget_last : ((l, r) :: acc).reverse[acc.length]'(by simp) = (l, r) := by
      simp [List.reverse_cons]
    have hget_lt : ∀ c (hc : c < acc.length),
        ((l, r) :: acc).reverse[c]'(by simp; omega) =
        acc.reverse[c]'(by rw [List.length_reverse]; exact hc) := by
      intro c hc
      simp only [List.reverse_cons]
      exact List.getElem_append_left (by rw [List.length_reverse]; exact hc)
    have hchunk_list : IsChunkList P ((l, r) :: acc).reverse := by
      intro c hc
      have hc' : c < acc.length + 1 := by rw [hlen] at hc; exact hc
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hc') with heq | hlt
      · subst heq
        simp only [hget_last]
        refine ⟨hlr, fun i => hcur_c i (by omega), hl0, fun h => by rw [hlen] at h; omega,
          fun _ => by omega⟩
      · simp only [hget_lt c hlt]
        obtain ⟨h1, _, h2, h3, h4, h5⟩ := hacc c hlt
        refine ⟨h1, fun i => h2 i (by omega), h3, fun hlt' => ?_,
          fun heq => by rw [hlen] at heq; omega⟩
        have hlt'' : c + 1 < acc.length + 1 := by rw [hlen] at hlt'; exact hlt'
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt'') with heq | hlt2
        · have hget' : ((l, r) :: acc).reverse[c + 1]'(by simp; omega) = (l, r) := by
            convert hget_last using 2
          rw [hget']; exact h5 heq
        · rw [hget_lt (c + 1) hlt2]; exact h4 hlt2
    have hlast_c : P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = acc.length := by
      have hr_eq : r = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
      exact hr_eq ▸ (hcur_c r (by omega)).mpr ⟨hlr, le_rfl⟩
    exact ⟨hchunk_list, by rw [hlen, hlast_c], by omega⟩
  | succ m ih =>
    intro k hk cur acc hm hzero hpos
    have hlt : k < N := by omega
    cases k with
    | zero =>
      obtain ⟨rfl, rfl⟩ := hzero rfl
      rw [chunkBoundsAuxM.eq_def]
      simp only [hlt, ↓reduceDIte, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
      let i : Fin N := ⟨0, hlt⟩
      have hm' : N - 1 = m := by clear hpos; omega
      have hrec := ih 1 hlt (some (i, i)) [] hm' (fun h => by omega) ?_
      · refine ⟨hrec.1, hrec.2.1, ?_⟩
        have ht : (chunkBoundsAuxM P (0 + 1) hlt (some (⟨0, hlt⟩, ⟨0, hlt⟩)) []).time = N - 1 :=
          hrec.2.2
        omega
      · intro _
        refine ⟨i, i, rfl, rfl, le_rfl, fun x hx => ?_, fun _ => rfl, fun _ hc => by simp at hc⟩
        have hx0 : x = i := Fin.ext (by dsimp only [i]; omega)
        subst hx0
        simp [i, P.chunkId_zero hlt]
    | succ k' =>
      obtain ⟨l, r, hcur, hrk, hlr, hcur_c, hl0, hacc⟩ := hpos (Nat.succ_pos k')
      subst hcur
      rw [chunkBoundsAuxM.eq_def]
      simp only [hlt, ↓reduceDIte, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
      let i : Fin N := ⟨k' + 1, hlt⟩
      have hr_eq : r = ⟨k', by omega⟩ := Fin.ext (by dsimp only; omega)
      have hci_step := P.chunkId_succ (k := k') hlt
      have hr_chunk : P.chunkId r = acc.length := (hcur_c r (by omega)).mpr ⟨hlr, le_rfl⟩
      have hri_eq : (⟨k', Nat.lt_of_succ_lt hlt⟩ : Fin N) = r := hr_eq.symm
      rw [hri_eq] at hci_step
      have hri : r ≤ i := show r.val ≤ i.val by dsimp only [i]; omega
      have hm' : N - (k' + 2) = m := by clear hpos; omega
      by_cases hcol : P.color r = P.color i
      · have hi_chunk : P.chunkId i = acc.length := by
          change P.chunkId i = P.chunkId r + if P.color r = P.color i then 0 else 1 at hci_step
          simp only [hcol, ↓reduceIte, add_zero, hr_chunk] at hci_step
          exact hci_step
        have hcol' : P.color r = P.color ⟨k' + 1, hlt⟩ := hcol
        have hrec := ih (k' + 1 + 1) hlt (some (l, i)) acc hm' (fun h => by omega) ?_
        · simp only [hcol', ↓reduceIte]
          refine ⟨hrec.1, hrec.2.1, ?_⟩
          have ht := hrec.2.2; dsimp only [i] at ht; omega
        · intro _
          refine ⟨l, i, rfl, rfl, le_trans hlr hri, ?_, hl0, ?_⟩
          · intro x hx
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with heq | hlt_x
            · have hxi : x = i := Fin.ext heq; subst hxi
              exact ⟨fun _ => ⟨le_trans hlr hri, le_rfl⟩, fun _ => hi_chunk⟩
            · rw [hcur_c x hlt_x]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans h2 hri⟩
              · rintro ⟨h1, _⟩; exact ⟨h1, show x.val ≤ r.val by omega⟩
          · intro c hc
            obtain ⟨h1, hlt_l, h2, h3, h4, h5⟩ := hacc c hc
            refine ⟨h1, hlt_l, fun x hx => ?_, h3, h4, h5⟩
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with heq | hlt_x
            · have hxi : x = i := Fin.ext heq; subst hxi
              have hne : P.chunkId i ≠ c := by rw [hi_chunk]; omega
              have hlr' : l.val ≤ r.val := hlr
              have hnot_le : ¬ i ≤ (acc.reverse[c]'(by rw [List.length_reverse]; exact hc)).2 := by
                change ¬ k' + 1 ≤ _; omega
              exact ⟨fun h => absurd h hne, fun h => absurd h.2 hnot_le⟩
            · exact h2 x hlt_x
      · have hi_chunk : P.chunkId i = acc.length + 1 := by
          change P.chunkId i = P.chunkId r + if P.color r = P.color i then 0 else 1 at hci_step
          simp only [hcol, ↓reduceIte, hr_chunk] at hci_step
          exact hci_step
        have hcol' : P.color r ≠ P.color ⟨k' + 1, hlt⟩ := hcol
        have hrec := ih (k' + 1 + 1) hlt (some (i, i)) ((l, r) :: acc) hm'
          (fun h => by omega) ?_
        · simp only [hcol', ↓reduceIte]
          refine ⟨hrec.1, hrec.2.1, ?_⟩
          have ht := hrec.2.2; dsimp only [i] at ht; omega
        · intro _
          refine ⟨i, i, rfl, rfl, le_rfl, ?_, by simp, ?_⟩
          · intro x hx
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with heq | hlt_x
            · have hxi : x = i := Fin.ext heq; subst hxi
              exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hi_chunk⟩
            · have hle_r : x ≤ r := show x.val ≤ r.val by omega
              have hcx_le : P.chunkId x ≤ acc.length := by
                have := P.chunkId_mono hle_r; rw [hr_chunk] at this; exact this
              have hne : P.chunkId x ≠ ((l, r) :: acc).length := by simp; omega
              have hnot : ¬ i ≤ x := by change ¬ k' + 1 ≤ x.val; omega
              exact ⟨fun h => absurd h hne, fun h => absurd h.1 hnot⟩
          · intro c hc
            have hc' : c < acc.length + 1 := hc
            have hget_last : ((l, r) :: acc).reverse[acc.length]'(by simp) = (l, r) := by
              simp [List.reverse_cons]
            have hget_lt : ∀ c' (hc' : c' < acc.length),
                ((l, r) :: acc).reverse[c']'(by simp; omega) =
                acc.reverse[c']'(by rw [List.length_reverse]; exact hc') := by
              intro c' hc'
              simp only [List.reverse_cons]
              exact List.getElem_append_left (by rw [List.length_reverse]; exact hc')
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hc') with heq | hlt_c
            · subst heq
              simp only [hget_last]
              refine ⟨hlr, by dsimp only [i]; omega, fun x hx => ?_, hl0,
                fun h => by simp at h, fun _ => by dsimp only [i]; omega⟩
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with heq | hlt_x
              · have hxi : x = i := Fin.ext heq; subst hxi
                have hne : P.chunkId i ≠ acc.length := by rw [hi_chunk]; omega
                have hnot : ¬ i ≤ r := by change ¬ k' + 1 ≤ r.val; omega
                exact ⟨fun h => absurd h hne, fun h => absurd h.2 hnot⟩
              · exact hcur_c x hlt_x
            · simp only [hget_lt c hlt_c]
              obtain ⟨h1, hlt_l, h2, h3, h4, h5⟩ := hacc c hlt_c
              have hlr' : l.val ≤ r.val := hlr
              refine ⟨h1, by dsimp only [i]; omega, fun x hx => ?_, h3, fun hlt' => ?_,
                fun heq => by simp at heq; omega⟩
              · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with heq | hlt_x
                · have hxi : x = i := Fin.ext heq; subst hxi
                  have hne : P.chunkId i ≠ c := by rw [hi_chunk]; omega
                  have hnot : ¬ i ≤
                      (acc.reverse[c]'(by rw [List.length_reverse]; exact hlt_c)).2 := by
                    change ¬ k' + 1 ≤ _; omega
                  exact ⟨fun h => absurd h hne, fun h => absurd h.2 hnot⟩
                · exact h2 x hlt_x
              · have hlt'' : c + 1 < acc.length + 1 := hlt'
                rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt'') with heq | hlt2
                · have hget' : ((l, r) :: acc).reverse[c + 1]'(by simp; omega) = (l, r) := by
                    convert hget_last using 2
                  rw [hget']; exact h5 heq
                · rw [hget_lt (c + 1) hlt2]; exact h4 hlt2

private theorem chunkBoundsM_spec {N : ℕ} (P : CollinearBichromatic N) (hN : 0 < N) :
    IsChunkList P (chunkBoundsM P).ret ∧
    (chunkBoundsM P).ret.length = P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ + 1 ∧
    (chunkBoundsM P).time = N := by
  have h := chunkBoundsAuxM_spec P hN N 0 (Nat.zero_le N) none [] (Nat.sub_zero N)
    (fun _ => ⟨rfl, rfl⟩) (fun h => by omega)
  simpa [chunkBoundsM] using h

private theorem umbRowLoopM_spec {N : ℕ} (P : CollinearBichromatic N)
    (a : Fin N) (c lNext len : ℕ) (hlen : lNext + len ≤ N)
    (ha_c : P.chunkId a = c)
    (hnext_c : ∀ (j : ℕ) (hj : j < len), P.chunkId ⟨lNext + j, by omega⟩ = c + 1)
    (hlNext_bd : ∀ hpos : 0 < lNext, P.chunkId ⟨lNext - 1, by omega⟩ = c)
    (prevRow : Option (Array (ℝ × List (Fin N × Fin N))))
    (hprev_none : prevRow = none → ∀ ha1 : a.val + 1 < N, P.chunkId ⟨a.val + 1, ha1⟩ ≠ c)
    (hprev_some : ∀ pr, prevRow = some pr →
      ∃ ha1 : a.val + 1 < N, P.chunkId ⟨a.val + 1, ha1⟩ = c ∧
      pr.size = len ∧
      ∀ (j : ℕ) (hj : j < len),
        let b : Fin N := ⟨lNext + j, by omega⟩
        let cell := pr.getD j (0, [])
        cell.1 = umbrellaOpt P ⟨a.val + 1, ha1⟩ b ∧
        IsLatticeList P ⟨a.val + 1, ha1⟩ b cell.2 ∧
        edgeListWeight P cell.2 = cell.1) :
    ∀ (m j : ℕ) (hj : j ≤ len) (leftCell : Option (ℝ × List (Fin N × Fin N)))
      (acc : Array (ℝ × List (Fin N × Fin N))),
      len - j = m →
      acc.size = j →
      (j = 0 → leftCell = none) →
      (∀ hj_pos : 0 < j, ∃ lc, leftCell = some lc ∧
        let b1 : Fin N := ⟨lNext + (j - 1), by omega⟩
        lc.1 = umbrellaOpt P a b1 ∧ IsLatticeList P a b1 lc.2 ∧ edgeListWeight P lc.2 = lc.1) →
      (∀ (t : ℕ) (ht : t < j),
        let b : Fin N := ⟨lNext + t, by omega⟩
        let cell := acc.getD t (0, [])
        cell.1 = umbrellaOpt P a b ∧ IsLatticeList P a b cell.2 ∧
          edgeListWeight P cell.2 = cell.1) →
      let res := umbRowLoopM P a lNext len hlen prevRow j hj leftCell acc
      res.ret.size = len ∧
      (∀ (t : ℕ) (ht : t < len),
        let b : Fin N := ⟨lNext + t, by omega⟩
        let cell := res.ret.getD t (0, [])
        cell.1 = umbrellaOpt P a b ∧ IsLatticeList P a b cell.2 ∧
          edgeListWeight P cell.2 = cell.1) ∧
      res.time = len - j := by
  intro m
  induction m with
  | zero =>
    intro j hj leftCell acc hm hsize _ _ hacc
    have hnot : ¬ j < len := by omega
    rw [umbRowLoopM]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, fun t ht => hacc t (by omega), by omega⟩
  | succ m ih =>
    intro j hj leftCell acc hm hsize hzero hleft hacc
    have hlt : j < len := by omega
    rw [umbRowLoopM]
    simp only [hlt, ↓reduceDIte, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
    let b : Fin N := ⟨lNext + j, by omega⟩
    have hcb : P.chunkId b = c + 1 := hnext_c j hlt
    have hab_lt : a.val < b.val := by
      by_contra hge; have := P.chunkId_mono (not_lt.mp hge); rw [ha_c, hcb] at this; omega
    let cell := umbRowCell P a b j prevRow leftCell
    have hcell_spec : cell.1 = umbrellaOpt P a b ∧ IsLatticeList P a b cell.2 ∧
        edgeListWeight P cell.2 = cell.1 := by
      have hb_pred_ne_zero : j = 0 → P.chunkId ⟨b.val - 1, by omega⟩ ≠ P.chunkId b := by
        intro hj0
        have hb_val : b.val = lNext := by dsimp [b]; omega
        have hlNext_pos : 0 < lNext := by omega
        have hc_prev := hlNext_bd hlNext_pos
        have heq : (⟨b.val - 1, by omega⟩ : Fin N) = ⟨lNext - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, hc_prev, hcb]; omega
      cases hpr : prevRow with
      | none =>
        have ha1_ne : P.chunkId ⟨a.val + 1, by omega⟩ ≠ P.chunkId a := by
          rw [ha_c]; exact hprev_none hpr (by omega)
        cases j with
        | zero =>
          have hlc : leftCell = none := hzero rfl
          subst hlc
          have hb1_ne := hb_pred_ne_zero rfl
          have hba1 : b.val = a.val + 1 := by
            by_contra hne
            have hlt1 : a.val + 1 < b.val := by omega
            have h1 := P.chunkId_mono (show a ≤ ⟨a.val + 1, by omega⟩ by
              change a.val ≤ a.val + 1; omega)
            have h2 := P.chunkId_mono
              (show (⟨a.val + 1, by omega⟩ : Fin N) ≤ ⟨b.val - 1, by omega⟩ by
                change a.val + 1 ≤ b.val - 1; omega)
            have h3 := P.chunkId_mono (show (⟨b.val - 1, by omega⟩ : Fin N) ≤ b by
              change b.val - 1 ≤ b.val; omega)
            rw [ha_c] at h1
            rw [hcb] at h3
            have : P.chunkId ⟨a.val + 1, by omega⟩ = c + 1 := by
              have := ha1_ne; rw [ha_c] at this; omega
            have : P.chunkId ⟨b.val - 1, by omega⟩ = c := by
              have := hb1_ne; rw [hcb] at this; omega
            omega
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [cell, umbRowCell]; simp only [hpr]
            exact (umbrellaOpt_base P hab_lt ha1_ne hb1_ne).symm
          · dsimp only [cell, umbRowCell]; simp only [hpr]
            exact IsLatticeList.base hba1 (by rw [ha_c, hcb])
          · dsimp only [cell, umbRowCell]; simp only [hpr, edgeListWeight_cons, edgeListWeight_nil,
              add_zero]
        | succ j' =>
          obtain ⟨lc, hlc, hlc1, hlc2, hlc3⟩ := hleft (Nat.succ_pos j')
          have hb1_eq : (⟨lNext + (j' + 1 - 1), by omega⟩ : Fin N) = ⟨b.val - 1, by omega⟩ :=
            Fin.ext (by dsimp [b])
          have hb1_c : P.chunkId ⟨b.val - 1, by omega⟩ = P.chunkId b := by
            have h1 : (⟨lNext + j', by omega⟩ : Fin N) = ⟨b.val - 1, by omega⟩ :=
              Fin.ext (by dsimp [b])
            rw [← h1, hnext_c j' (by omega), hcb]
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [cell, umbRowCell]; simp only [hpr, hlc]
            rw [umbrellaOpt_stepRight P hab_lt ha1_ne hb1_c, hlc1, hb1_eq]
          · dsimp only [cell, umbRowCell]; simp only [hpr, hlc]
            exact IsLatticeList.stepRight hab_lt (by rw [ha_c, hcb]) hb1_c (hb1_eq ▸ hlc2)
          · dsimp only [cell, umbRowCell]; simp only [hpr, hlc, edgeListWeight_cons, hlc3]
      | some pr =>
        obtain ⟨ha1_lt, ha1_c, _, hpr_spec⟩ := hprev_some pr hpr
        have ha1_eq : P.chunkId ⟨a.val + 1, by omega⟩ = P.chunkId a := by rw [ha1_c, ha_c]
        obtain ⟨hdc1, hdc2, hdc3⟩ := hpr_spec j hlt
        cases j with
        | zero =>
          have hlc : leftCell = none := hzero rfl
          subst hlc
          have hb1_ne := hb_pred_ne_zero rfl
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [cell, umbRowCell]; simp only [hpr]
            rw [umbrellaOpt_stepLeft P hab_lt ha1_eq hb1_ne, hdc1]
          · dsimp only [cell, umbRowCell]; simp only [hpr]
            exact IsLatticeList.stepLeft hab_lt (by rw [ha_c, hcb]) ha1_eq hdc2
          · dsimp only [cell, umbRowCell]; simp only [hpr, edgeListWeight_cons, hdc3]
        | succ j' =>
          obtain ⟨lc, hlc, hlc1, hlc2, hlc3⟩ := hleft (Nat.succ_pos j')
          have hb1_eq : (⟨lNext + (j' + 1 - 1), by omega⟩ : Fin N) = ⟨b.val - 1, by omega⟩ :=
            Fin.ext (by dsimp [b])
          have hb1_c : P.chunkId ⟨b.val - 1, by omega⟩ = P.chunkId b := by
            have h1 : (⟨lNext + j', by omega⟩ : Fin N) = ⟨b.val - 1, by omega⟩ :=
              Fin.ext (by dsimp [b])
            rw [← h1, hnext_c j' (by omega), hcb]
          dsimp only [cell, umbRowCell]; simp only [hpr, hlc]
          split_ifs with hcmp
          · refine ⟨?_, IsLatticeList.stepRight hab_lt (by rw [ha_c, hcb]) hb1_c (hb1_eq ▸ hlc2),
              by simp only [edgeListWeight_cons, hlc3]⟩
            rw [umbrellaOpt_both P hab_lt ha1_eq hb1_c, ← hb1_eq, ← hlc1, ← hdc1, min_eq_left hcmp]
          · refine ⟨?_, IsLatticeList.stepLeft hab_lt (by rw [ha_c, hcb]) ha1_eq hdc2,
              by simp only [edgeListWeight_cons, hdc3]⟩
            rw [umbrellaOpt_both P hab_lt ha1_eq hb1_c, ← hb1_eq, ← hlc1, ← hdc1,
              min_eq_right (le_of_not_ge hcmp)]
    have hacc' : ∀ (t : ℕ) (ht : t < j + 1),
        let bt : Fin N := ⟨lNext + t, by omega⟩
        let c' := (acc.push cell).getD t (0, [])
        c'.1 = umbrellaOpt P a bt ∧ IsLatticeList P a bt c'.2 ∧ edgeListWeight P c'.2 = c'.1 := by
      intro t ht
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with heq | hlt_t
      · have hget : (acc.push cell).getD t (0, []) = cell := by
          subst heq; simp [Array.getD, ← hsize]
        dsimp only; rw [hget]
        have hbt : (⟨lNext + t, by omega⟩ : Fin N) = b := Fin.ext (by dsimp [b]; omega)
        rw [hbt]; exact hcell_spec
      · have hget : (acc.push cell).getD t (0, []) = acc.getD t (0, []) := by
          simp [Array.getD, Array.getElem_push_lt, hsize, hlt_t, Nat.lt_succ_of_lt hlt_t]
        dsimp only; rw [hget]; exact hacc t hlt_t
    have hrec := ih (j + 1) hlt (some cell) (acc.push cell) (by omega) (by simp [hsize])
      (fun h => by omega) (fun _ => ⟨cell, rfl, hcell_spec⟩) hacc'
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have ht := hrec.2.2
    dsimp only [cell, b] at ht
    omega

/-- Invariant for an umbrella-chain decomposition `blocks : List (List (Fin N × Fin N))` spanning
the prefix `[0, b]` (with `b ∈ P_k`, `k ≥ 1`) in reverse chunk order. -/
private def IsUmbrellaPrefix {N : ℕ} (P : CollinearBichromatic N) :
    Fin N → List (List (Fin N × Fin N)) → Prop
  | b, [es] =>
    P.chunkId b = 1 ∧
    IsLatticeList P ⟨0, lt_of_le_of_lt (Nat.zero_le _) b.isLt⟩ b es
  | b, es :: rest =>
    ∃ a : Fin N, 1 ≤ P.chunkId a ∧ P.chunkId b = P.chunkId a + 1 ∧
      IsLatticeList P a b es ∧ IsUmbrellaPrefix P a rest
  | _, [] => False

private theorem isUmbrellaPrefix_weight {N : ℕ} {P : CollinearBichromatic N}
    {blocks : List (List (Fin N × Fin N))} :
    (blocks.map (edgeListWeight P)).sum = edgeListWeight P blocks.flatten := by
  induction blocks with
  | nil => simp
  | cons es rest ih => simp [List.flatten_cons, edgeListWeight_append, ih]

private theorem flattenEdgesAuxM_spec {α : Type*} (xs acc : List α) :
    (flattenEdgesAuxM xs acc).ret = xs.reverse ++ acc ∧
    (flattenEdgesAuxM xs acc).time = xs.length := by
  induction xs generalizing acc with
  | nil => simp [flattenEdgesAuxM]
  | cons x xs ih =>
    simp only [flattenEdgesAuxM, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick,
      ih, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ⟨trivial, by omega⟩

private theorem flattenChunkEdgesM_spec {α : Type*} (blocks : List (List α)) (acc : List α) :
    (∀ x, x ∈ (flattenChunkEdgesM blocks acc).ret ↔ x ∈ acc ∨ ∃ es ∈ blocks, x ∈ es) ∧
    (flattenChunkEdgesM blocks acc).ret.length = acc.length + blocks.flatten.length ∧
    (flattenChunkEdgesM blocks acc).time = blocks.flatten.length := by
  induction blocks generalizing acc with
  | nil => simp [flattenChunkEdgesM]
  | cons es rest ih =>
    simp only [flattenChunkEdgesM, TimeM.ret_bind, TimeM.time_bind, List.flatten_cons,
      List.length_append]
    have h1 := flattenEdgesAuxM_spec es acc
    have h2 := ih (flattenEdgesAuxM es acc).ret
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [h2.1, h1.1, List.mem_append, List.mem_reverse]
      constructor
      · rintro ((hx | hx) | ⟨es', hes', hx⟩)
        · exact Or.inr ⟨es, List.mem_cons_self .., hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨es', List.mem_cons_of_mem _ hes', hx⟩
      · rintro (hx | ⟨es', hes', hx⟩)
        · exact Or.inl (Or.inr hx)
        · rcases List.mem_cons.mp hes' with rfl | hes''
          · exact Or.inl (Or.inl hx)
          · exact Or.inr ⟨es', hes'', hx⟩
    · rw [h2.2.1, h1.1, List.length_append, List.length_reverse]; omega
    · rw [h1.2, h2.2.2]

private theorem isUmbrellaPrefix_tree {N : ℕ} {P : CollinearBichromatic N} (hN : 0 < N)
    {blocks : List (List (Fin N × Fin N))}
    (hb : IsUmbrellaPrefix P ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ blocks) :
    let es := (flattenChunkEdgesM blocks []).ret
    IsNonCrossingSpanningTree P (graphOfEdgePairs es) ∧
      P.totalWeight (graphOfEdgePairs es) = (blocks.map (edgeListWeight P)).sum ∧
      (flattenChunkEdgesM blocks []).time = N - 1 := by
  classical
  have haux : ∀ (b : Fin N) (blks : List (List (Fin N × Fin N))),
      IsUmbrellaPrefix P b blks →
      blks.flatten.length = b.val ∧
      (∀ p ∈ blks.flatten, p.1 < p.2 ∧ p.2 ≤ b ∧ P.chunkId p.2 = P.chunkId p.1 + 1 ∧
        P.chunkId p.1 < P.chunkId b) ∧
      (blks.flatten.map fun p => s(p.1, p.2)).Nodup ∧
      (∀ p₁ ∈ blks.flatten, ∀ p₂ ∈ blks.flatten, ¬ Interleaves p₁.1 p₁.2 p₂.1 p₂.2) ∧
      (∀ z : Fin N, z ≤ b → (graphOfEdgePairs blks.flatten).Reachable z ⟨0, hN⟩) := by
    intro b blks h
    induction blks generalizing b with
    | nil => cases h
    | cons es rest ih =>
      cases rest with
      | nil =>
        obtain ⟨hb1, hl⟩ := h
        have hp := isLatticeList_props hl
        refine ⟨by simpa using hp.1, ?_, by simpa using hp.2.2.1, ?_, ?_⟩
        · intro p hp_mem
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hp_mem
          obtain ⟨_, hlt, hle, hc1, hc2⟩ := hp.2.1 p hp_mem
          rw [P.chunkId_zero hN] at hc1
          exact ⟨hlt, hle, by rw [hc1, hc2, hb1], by rw [hc1, hb1]; omega⟩
        · intro p₁ h₁ p₂ h₂ hinter
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h₁ h₂
          have hlt1 := (hp.2.1 p₁ h₁).2.1
          have hlt2 := (hp.2.1 p₂ h₂).2.1
          rcases hp.2.2.2 p₁ h₁ p₂ h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hinter with ⟨_, _, a3⟩ | ⟨a1, _, _⟩
            · simp only [max_eq_right hlt1.le, max_eq_right hlt2.le] at a3; exact not_lt.mpr h2 a3
            · simp only [min_eq_left hlt1.le, min_eq_left hlt2.le] at a1; exact not_lt.mpr h1 a1
          · rcases hinter with ⟨a1, _, _⟩ | ⟨_, _, a3⟩
            · simp only [min_eq_left hlt1.le, min_eq_left hlt2.le] at a1; exact not_lt.mpr h1 a1
            · simp only [max_eq_right hlt1.le, max_eq_right hlt2.le] at a3; exact not_lt.mpr h2 a3
        · intro z hz
          simpa [List.flatten_cons, List.flatten_nil] using
            isLatticeList_reachable hl z (Nat.zero_le _) hz
      | cons es₂ rest' =>
        obtain ⟨a, ha_pos, hcb, hl, hrest⟩ := h
        have hp := isLatticeList_props hl
        have hih := ih a hrest
        have hab_lt : a < b := by by_contra hge; have := P.chunkId_mono (not_lt.mp hge); omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.flatten_cons, List.length_append, hp.1, hih.1]
          have : a.val < b.val := hab_lt; omega
        · intro p hp_mem
          rw [List.flatten_cons, List.mem_append] at hp_mem
          rcases hp_mem with hp1 | hp2
          · obtain ⟨_, hlt, hle, hc1, hc2⟩ := hp.2.1 p hp1
            exact ⟨hlt, hle, by rw [hc1, hc2, hcb], by rw [hc1, hcb]; omega⟩
          · obtain ⟨hlt, hle, hsucc, hclt⟩ := hih.2.1 p hp2
            exact ⟨hlt, le_trans hle hab_lt.le, hsucc, by omega⟩
        · rw [List.flatten_cons, List.map_append, List.nodup_append]
          refine ⟨hp.2.2.1, hih.2.2.1, ?_⟩
          intro e₁ h₁ e₂ h₂ heq
          obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h₁
          obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp h₂
          have h1 := hp.2.1 p₁ hp₁
          have h2 := hih.2.1 p₂ hp₂
          have hmin_eq : min p₁.1 p₁.2 = min p₂.1 p₂.2 := by
            have := congrArg sym2Min heq; simpa using this
          rw [min_eq_left h1.2.1.le, min_eq_left h2.1.le] at hmin_eq
          have : P.chunkId p₁.1 = P.chunkId p₂.1 := congrArg P.chunkId hmin_eq
          omega
        · intro p₁ h₁ p₂ h₂ hinter
          rw [List.flatten_cons, List.mem_append] at h₁ h₂
          have hdisj_inter : ∀ {x y : Fin N × Fin N}, x.1 < x.2 → y.1 < y.2 → y.2 ≤ x.1 →
              ¬ Interleaves x.1 x.2 y.1 y.2 := by
            intro x y hx hy hyx hi
            rcases hi with ⟨a1, _, _⟩ | ⟨_, a2, _⟩
            · simp only [min_eq_left hx.le, min_eq_left hy.le] at a1
              exact not_lt.mpr (le_trans hy.le hyx) a1
            · simp only [min_eq_left hx.le, max_eq_right hy.le] at a2
              exact not_lt.mpr hyx a2
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
          · have hlt1 := (hp.2.1 p₁ h₁).2.1
            have hlt2 := (hp.2.1 p₂ h₂).2.1
            rcases hp.2.2.2 p₁ h₁ p₂ h₂ with ⟨a1, a2⟩ | ⟨a1, a2⟩
            · rcases hinter with ⟨_, _, b3⟩ | ⟨b1, _, _⟩
              · simp only [max_eq_right hlt1.le, max_eq_right hlt2.le] at b3; exact not_lt.mpr a2 b3
              · simp only [min_eq_left hlt1.le, min_eq_left hlt2.le] at b1; exact not_lt.mpr a1 b1
            · rcases hinter with ⟨b1, _, _⟩ | ⟨_, _, b3⟩
              · simp only [min_eq_left hlt1.le, min_eq_left hlt2.le] at b1; exact not_lt.mpr a1 b1
              · simp only [max_eq_right hlt1.le, max_eq_right hlt2.le] at b3; exact not_lt.mpr a2 b3
          · exact hdisj_inter (hp.2.1 p₁ h₁).2.1 (hih.2.1 p₂ h₂).1
              (le_trans (hih.2.1 p₂ h₂).2.1 (hp.2.1 p₁ h₁).1) hinter
          · exact hdisj_inter (hp.2.1 p₂ h₂).2.1 (hih.2.1 p₁ h₁).1
              (le_trans (hih.2.1 p₁ h₁).2.1 (hp.2.1 p₂ h₂).1) (hinter.elim Or.inr Or.inl)
          · exact hih.2.2.2.1 p₁ h₁ p₂ h₂ hinter
        · intro z hz
          have hle1 : graphOfEdgePairs es ≤ graphOfEdgePairs (es :: es₂ :: rest').flatten := by
            intro x y hxy
            obtain ⟨hne, p, hp', hsym⟩ := (graphOfEdgePairs_adj es x y).mp hxy
            exact (graphOfEdgePairs_adj _ x y).mpr
              ⟨hne, p, by rw [List.flatten_cons]; exact List.mem_append_left _ hp', hsym⟩
          have hle2 : graphOfEdgePairs (es₂ :: rest').flatten ≤
              graphOfEdgePairs (es :: es₂ :: rest').flatten := by
            intro x y hxy
            obtain ⟨hne, p, hp', hsym⟩ := (graphOfEdgePairs_adj _ x y).mp hxy
            exact (graphOfEdgePairs_adj _ x y).mpr
              ⟨hne, p, by rw [List.flatten_cons]; exact List.mem_append_right _ hp', hsym⟩
          rcases le_total z a with hza | haz
          · exact (hih.2.2.2.2 z hza).mono hle2
          · exact ((isLatticeList_reachable hl z haz hz).mono hle1).trans
              ((hih.2.2.2.2 a le_rfl).mono hle2)
  have hflat := flattenChunkEdgesM_spec blocks []
  have hinfo := haux ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ blocks hb
  let es := (flattenChunkEdgesM blocks []).ret
  have hmem_iff : ∀ p, p ∈ es ↔ p ∈ blocks.flatten := fun p => by
    rw [hflat.1]; simp [List.mem_flatten]
  have hG_eq : graphOfEdgePairs es = graphOfEdgePairs blocks.flatten := by
    ext u v
    simp only [graphOfEdgePairs_adj, hmem_iff]
  have hG_bip : graphOfEdgePairs blocks.flatten ≤ P.bipartiteGraph := by
    intro u v huv
    obtain ⟨_, p, hp, hsym⟩ := (graphOfEdgePairs_adj _ u v).mp huv
    obtain ⟨_, _, hsucc, _⟩ := hinfo.2.1 p hp
    have hcol : P.color p.1 ≠ P.color p.2 := by
      intro h; rw [P.color_eq_iff_chunkId_mod_two, hsucc] at h; omega
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (P.bipartiteGraph_adj _ _).mpr hcol
    · exact (P.bipartiteGraph_adj _ _).mpr hcol.symm
  have hG_conn : (graphOfEdgePairs blocks.flatten).Connected := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    refine ⟨fun u v =>
      (hinfo.2.2.2.2 u (by change u.val ≤ N - 1; omega)).trans
      (hinfo.2.2.2.2 v (by change v.val ≤ N - 1; omega)).symm⟩
  have hG_edges : (graphOfEdgePairs blocks.flatten).edgeFinset =
      (blocks.flatten.map fun p => s(p.1, p.2)).toFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, graphOfEdgePairs_adj,
        List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, p, hp, hsym⟩; exact ⟨p, hp, hsym⟩
      · rintro ⟨p, hp, hsym⟩
        have hlt_p := (hinfo.2.1 p hp).1
        refine ⟨?_, p, hp, hsym⟩
        intro heq; subst heq
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hlt_p.ne h.symm
        · exact hlt_p.ne h.symm
  have hG_tree : (graphOfEdgePairs blocks.flatten).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hG_conn, ?_⟩
    have hc : Nat.card (graphOfEdgePairs blocks.flatten).edgeSet =
        (graphOfEdgePairs blocks.flatten).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hc, hG_edges, List.toFinset_card_of_nodup hinfo.2.2.1, List.length_map, hinfo.1,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    dsimp only
    omega
  have hG_nc : IsOnePageNonCrossing P (graphOfEdgePairs blocks.flatten) := by
    rw [isOnePageNonCrossing_iff_not_interleaves]
    intro u v w x huv hwx hinter
    obtain ⟨_, p₁, hp₁, hsym₁⟩ := (graphOfEdgePairs_adj _ u v).mp huv
    obtain ⟨_, p₂, hp₂, hsym₂⟩ := (graphOfEdgePairs_adj _ w x).mp hwx
    have hinter' : Interleaves p₁.1 p₁.2 p₂.1 p₂.2 := by
      rcases Sym2.eq_iff.mp hsym₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hsym₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hinter
      · exact interleaves_comm_right.mp hinter
      · exact interleaves_comm_left.mp hinter
      · exact interleaves_comm_left.mp (interleaves_comm_right.mp hinter)
    exact hinfo.2.2.2.1 p₁ hp₁ p₂ hp₂ hinter'
  have hG_w : P.totalWeight (graphOfEdgePairs blocks.flatten) =
      (blocks.map (edgeListWeight P)).sum := by
    have hsum_elw : ∀ l : List (Fin N × Fin N),
        (l.map fun p => P.edgeWeight s(p.1, p.2)).sum = edgeListWeight P l := by
      intro l
      induction l with
      | nil => simp [edgeListWeight_nil]
      | cons p t ih => simp only [List.map_cons, List.sum_cons, edgeListWeight_cons, ih]
    rw [P.totalWeight_eq_sum, hG_edges, List.sum_toFinset _ hinfo.2.2.1, List.map_map,
      isUmbrellaPrefix_weight (blocks := blocks)]
    exact hsum_elw blocks.flatten
  refine ⟨?_, ?_, ?_⟩
  · rw [hG_eq]
    exact (isNonCrossingSpanningTree_iff P _).mpr
      ⟨(isBichromaticSpanningTree_iff P _).mpr ⟨hG_bip, hG_tree⟩, hG_nc⟩
  · rw [hG_eq]; exact hG_w
  · rw [hflat.2.2, hinfo.1]

private theorem mergeBestLoopM_spec {N : ℕ} (P : CollinearBichromatic N)
    (lNext len : ℕ) (hlen : lNext + len ≤ N)
    (prefA : ℝ × List (List (Fin N × Fin N)))
    (row : Array (ℝ × List (Fin N × Fin N)))
    (hcand_spec : ∀ j (hj : j < len),
      let b : Fin N := ⟨lNext + j, by omega⟩
      let u := row.getD j (0, [])
      IsUmbrellaPrefix P b (u.2 :: prefA.2) ∧
      ((u.2 :: prefA.2).map (edgeListWeight P)).sum = prefA.1 + u.1)
    (bestNext : Option (Array (ℝ × List (List (Fin N × Fin N)))))
    (hbn_spec : ∀ bn, bestNext = some bn →
      ∀ j (hj : j < len),
        let b : Fin N := ⟨lNext + j, by omega⟩
        let e := bn.getD j (0, [])
        IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1) :
    ∀ (m j : ℕ) (hj : j ≤ len) (acc : Array (ℝ × List (List (Fin N × Fin N)))),
      len - j = m →
      acc.size = j →
      (∀ t (ht : t < j),
        let b : Fin N := ⟨lNext + t, by omega⟩
        let e := acc.getD t (0, [])
        IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
        e.1 ≤ prefA.1 + (row.getD t (0, [])).1 ∧
        (∀ bn, bestNext = some bn → e.1 ≤ (bn.getD t (0, [])).1)) →
      let res := mergeBestLoopM len prefA row bestNext j hj acc
      res.ret.size = len ∧
      (∀ t (ht : t < len),
        let b : Fin N := ⟨lNext + t, by omega⟩
        let e := res.ret.getD t (0, [])
        IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
        e.1 ≤ prefA.1 + (row.getD t (0, [])).1 ∧
        (∀ bn, bestNext = some bn → e.1 ≤ (bn.getD t (0, [])).1)) ∧
      res.time = len - j := by
  intro m
  induction m with
  | zero =>
    intro j hj acc hm hsize hacc
    have hnot : ¬ j < len := by omega
    rw [mergeBestLoopM]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, fun t ht => hacc t (by omega), by omega⟩
  | succ m ih =>
    intro j hj acc hm hsize hacc
    have hlt : j < len := by omega
    rw [mergeBestLoopM]
    simp only [hlt, ↓reduceDIte, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
    let b : Fin N := ⟨lNext + j, by omega⟩
    let u := row.getD j (0, [])
    let cand : ℝ × List (List (Fin N × Fin N)) := (prefA.1 + u.1, u.2 :: prefA.2)
    let chosen := by
      classical
      exact match bestNext with
      | none => cand
      | some bn =>
        let cur := bn.getD j (0, [])
        if cand.1 ≤ cur.1 then cand else cur
    have hchosen : IsUmbrellaPrefix P b chosen.2 ∧
        (chosen.2.map (edgeListWeight P)).sum = chosen.1 ∧
        chosen.1 ≤ prefA.1 + u.1 ∧
        (∀ bn, bestNext = some bn → chosen.1 ≤ (bn.getD j (0, [])).1) := by
      cases hbn : bestNext with
      | none =>
        dsimp only [chosen]; simp only [hbn]
        exact ⟨(hcand_spec j hlt).1, (hcand_spec j hlt).2, le_rfl, fun _ h => by cases h⟩
      | some bn =>
        dsimp only [chosen]; simp only [hbn]
        classical
        split_ifs with hcmp
        · refine ⟨(hcand_spec j hlt).1, (hcand_spec j hlt).2, le_rfl, fun bn' h' => ?_⟩
          cases h'; exact hcmp
        · have hcur := hbn_spec bn hbn j hlt
          refine ⟨hcur.1, hcur.2, le_of_not_ge hcmp, fun bn' h' => ?_⟩
          cases h'; exact le_rfl
    have hacc' : ∀ t (ht : t < j + 1),
        let bt : Fin N := ⟨lNext + t, by omega⟩
        let e := (acc.push chosen).getD t (0, [])
        IsUmbrellaPrefix P bt e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
        e.1 ≤ prefA.1 + (row.getD t (0, [])).1 ∧
        (∀ bn, bestNext = some bn → e.1 ≤ (bn.getD t (0, [])).1) := by
      intro t ht
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with heq | hlt_t
      · have hget : (acc.push chosen).getD t (0, []) = chosen := by
          subst heq; simp [Array.getD, ← hsize]
        dsimp only; rw [hget]
        have hbt : (⟨lNext + t, by omega⟩ : Fin N) = b := Fin.ext (by dsimp [b]; omega)
        rw [hbt, heq]; exact hchosen
      · have hget : (acc.push chosen).getD t (0, []) = acc.getD t (0, []) := by
          simp [Array.getD, Array.getElem_push_lt, hsize, hlt_t, Nat.lt_succ_of_lt hlt_t]
        dsimp only; rw [hget]; exact hacc t hlt_t
    have hrec := ih (j + 1) hlt (acc.push chosen) (by omega) (by simp [hsize]) hacc'
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have ht := hrec.2.2
    dsimp only [chosen, cand, u] at ht
    omega

private theorem umbBlockLoopM_spec {N : ℕ} (P : CollinearBichromatic N)
    (c lCur lenCur lNext lenNext : ℕ) (hlenCur : lCur + lenCur ≤ N) (hlenNext : lNext + lenNext ≤ N)
    (hlNext_eq : lCur + lenCur = lNext)
    (hcur_iff : ∀ i : Fin N, P.chunkId i = c ↔ lCur ≤ i.val ∧ i.val < lCur + lenCur)
    (hnext_c : ∀ j (hj : j < lenNext), P.chunkId ⟨lNext + j, by omega⟩ = c + 1)
    (useAllRows : Bool)
    (huse_iff : useAllRows = true ↔ 1 ≤ c)
    (hzero_lCur : c = 0 → lCur = 0)
    (bestCur : Array (ℝ × List (List (Fin N × Fin N))))
    (hbestCur : useAllRows = true →
      ∀ k (hk : k < lenCur),
        let a : Fin N := ⟨lCur + k, by omega⟩
        let e := bestCur.getD k (0, [])
        IsUmbrellaPrefix P a e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧ e.1 ≤ prefixOpt P a)
    (hbestCur0 : useAllRows = false → bestCur.getD 0 (0, []) = (0, []))
    (hpos_cur : 0 < lenCur) :
    ∀ (rem : ℕ) (hrem_le : rem ≤ lenCur) (hremN : lCur + rem ≤ N)
      (prevRow : Option (Array (ℝ × List (Fin N × Fin N))))
      (bestNext : Option (Array (ℝ × List (List (Fin N × Fin N))))),
      (rem = lenCur → prevRow = none ∧ bestNext = none) →
      (rem < lenCur → ∃ pr, prevRow = some pr ∧ pr.size = lenNext ∧
        ∀ j (hj : j < lenNext),
          let a : Fin N := ⟨lCur + rem, by omega⟩
          let b : Fin N := ⟨lNext + j, by omega⟩
          let cell := pr.getD j (0, [])
          cell.1 = umbrellaOpt P a b ∧ IsLatticeList P a b cell.2 ∧
          edgeListWeight P cell.2 = cell.1) →
      (useAllRows = true → rem < lenCur → ∃ bn, bestNext = some bn ∧ bn.size = lenNext ∧
        ∀ j (hj : j < lenNext),
          let b : Fin N := ⟨lNext + j, by omega⟩
          let e := bn.getD j (0, [])
          IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
          ∀ k, rem ≤ k → ∀ (hkl : k < lenCur),
            e.1 ≤ prefixOpt P ⟨lCur + k, by omega⟩ + umbrellaOpt P ⟨lCur + k, by omega⟩ b) →
      (useAllRows = false → 0 < rem → bestNext = none) →
      (useAllRows = false → rem = 0 → ∃ bn, bestNext = some bn ∧ bn.size = lenNext ∧
        ∀ j (hj : j < lenNext),
          let b : Fin N := ⟨lNext + j, by omega⟩
          let e := bn.getD j (0, [])
          IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
          e.1 ≤ prefixOpt P b) →
      let res := umbBlockLoopM P lCur lNext lenNext hlenNext useAllRows bestCur rem hremN
        prevRow bestNext
      res.ret.size = lenNext ∧
      (∀ j (hj : j < lenNext),
        let b : Fin N := ⟨lNext + j, by omega⟩
        let e := res.ret.getD j (0, [])
        IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
        e.1 ≤ prefixOpt P b) ∧
      res.time ≤ 2 * rem * lenNext := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ prevRow bestNext _ _ hbn_true _ hbn_false0
    simp only [umbBlockLoopM, TimeM.ret_pure, TimeM.time_pure]
    cases huse : useAllRows with
    | false =>
      obtain ⟨bn, hbn, hsz, hspec⟩ := hbn_false0 huse rfl
      rw [hbn]
      exact ⟨hsz, hspec, Nat.zero_le _⟩
    | true =>
      obtain ⟨bn, hbn, hsz, hspec⟩ := hbn_true huse hpos_cur
      rw [hbn]
      refine ⟨hsz, fun j hj => ?_, Nat.zero_le _⟩
      obtain ⟨h1, h2, h3⟩ := hspec j hj
      have hc_pos : 1 ≤ c := huse_iff.mp huse
      have hcb : P.chunkId ⟨lNext + j, by omega⟩ = c + 1 := hnext_c j hj
      have hlCur_c : P.chunkId ⟨lCur, by omega⟩ = c :=
        (hcur_iff _).mpr ⟨le_rfl, by dsimp only; omega⟩
      refine ⟨h1, h2, prefixOpt_ge_of_forall P (by omega)
        ⟨⟨lCur, by omega⟩, by omega⟩ fun a ha => ?_⟩
      have ha_c : P.chunkId a = c := by omega
      obtain ⟨ha1, ha2⟩ := (hcur_iff a).mp ha_c
      have ha_eq : a = ⟨lCur + (a.val - lCur), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha_eq]
      exact h3 (a.val - lCur) (Nat.zero_le _) (by omega)
  | succ rem ih =>
    intro hrem_le hremN prevRow bestNext htop hprev hbn_true hbn_fpos _
    simp only [umbBlockLoopM, TimeM.ret_bind, TimeM.time_bind]
    let a : Fin N := ⟨lCur + rem, by omega⟩
    have ha_c : P.chunkId a = c := (hcur_iff a).mpr ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩
    have hlNext_bd : ∀ hpos : 0 < lNext, P.chunkId ⟨lNext - 1, by omega⟩ = c := by
      intro _
      exact (hcur_iff _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hrow_spec := umbRowLoopM_spec P a c lNext lenNext hlenNext ha_c hnext_c hlNext_bd
      prevRow
      (fun hpr ha1 => by
        rcases eq_or_lt_of_le hrem_le with heq | hlt_rem
        · intro hc_eq
          have := ((hcur_iff ⟨a.val + 1, ha1⟩).mp hc_eq).2
          dsimp only [a] at this; omega
        · obtain ⟨pr, hpr', _, _⟩ := hprev hlt_rem
          rw [hpr] at hpr'; cases hpr')
      (fun pr hpr => by
        rcases eq_or_lt_of_le hrem_le with heq | hlt_rem
        · rw [(htop heq).1] at hpr; cases hpr
        · obtain ⟨pr', hpr', hsz, hsp⟩ := hprev hlt_rem
          rw [hpr] at hpr'; cases hpr'
          have h1 : a.val + 1 = lCur + (rem + 1) := by dsimp [a]; omega
          refine ⟨by omega, (hcur_iff _).mpr ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩, hsz,
            fun j hj => ?_⟩
          have h2 := hsp j hj
          have ha1_eq : (⟨lCur + (rem + 1), by omega⟩ : Fin N) = ⟨a.val + 1, by omega⟩ :=
            Fin.ext h1.symm
          rw [ha1_eq] at h2; exact h2)
      lenNext 0 (Nat.zero_le lenNext) none #[] (Nat.sub_zero lenNext) rfl (fun _ => rfl)
      (fun h => by omega) (fun _ ht => by omega)
    let rowM := umbRowLoopM P a lNext lenNext hlenNext prevRow 0 (Nat.zero_le lenNext) none #[]
    let row := rowM.ret
    let bnM := umbBlockStepM lenNext useAllRows bestCur rem row bestNext
    have hbn_next :
        (useAllRows = true → ∃ bn, bnM.ret = some bn ∧ bn.size = lenNext ∧
          ∀ j (hj : j < lenNext),
            let b : Fin N := ⟨lNext + j, by omega⟩
            let e := bn.getD j (0, [])
            IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
            ∀ k (hk : rem ≤ k) (hkl : k < lenCur),
              e.1 ≤ prefixOpt P ⟨lCur + k, by omega⟩ + umbrellaOpt P ⟨lCur + k, by omega⟩ b) ∧
        (useAllRows = false → 0 < rem → bnM.ret = none) ∧
        (useAllRows = false → rem = 0 → ∃ bn, bnM.ret = some bn ∧ bn.size = lenNext ∧
          ∀ j (hj : j < lenNext),
            let b : Fin N := ⟨lNext + j, by omega⟩
            let e := bn.getD j (0, [])
            IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
            e.1 ≤ prefixOpt P b) ∧
        bnM.time ≤ lenNext := by
      cases huse : useAllRows with
      | true =>
        have hpref := hbestCur huse rem (by omega)
        have hcand : ∀ j (hj : j < lenNext),
            let b : Fin N := ⟨lNext + j, by omega⟩
            let u := row.getD j (0, [])
            IsUmbrellaPrefix P b (u.2 :: (bestCur.getD rem (0, [])).2) ∧
            ((u.2 :: (bestCur.getD rem (0, [])).2).map (edgeListWeight P)).sum =
              (bestCur.getD rem (0, [])).1 + u.1 := by
          intro j hj
          have hr := hrow_spec.2.1 j hj
          have hr_w : edgeListWeight P (row.getD j (0, [])).2 = (row.getD j (0, [])).1 := hr.2.2
          refine ⟨?_, ?_⟩
          · cases hpa : (bestCur.getD rem (0, [])).2 with
            | nil => have h1 := hpref.1; rw [hpa] at h1; cases h1
            | cons _ _ =>
              exact ⟨a, by rw [ha_c]; exact huse_iff.mp huse,
                by rw [ha_c, hnext_c j hj], hr.2.1, hpa ▸ hpref.1⟩
          · simp only [List.map_cons, List.sum_cons, hr_w, hpref.2.1]
            linarith
        have hbn_s : ∀ bn, bestNext = some bn →
            ∀ j (hj : j < lenNext),
              let b : Fin N := ⟨lNext + j, by omega⟩
              let e := bn.getD j (0, [])
              IsUmbrellaPrefix P b e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 := by
          intro bn hbn j hj
          rcases eq_or_lt_of_le hrem_le with heq | hlt_rem
          · rw [(htop heq).2] at hbn; cases hbn
          · obtain ⟨bn', hbn', _, hsp⟩ := hbn_true huse hlt_rem
            rw [hbn] at hbn'; cases hbn'
            exact ⟨(hsp j hj).1, (hsp j hj).2.1⟩
        have hm := mergeBestLoopM_spec P lNext lenNext hlenNext (bestCur.getD rem (0, [])) row
          hcand bestNext hbn_s lenNext 0 (Nat.zero_le lenNext) #[] (Nat.sub_zero lenNext) rfl
          (fun _ ht => by omega)
        refine ⟨fun _ => ?_, (fun h => by cases h), (fun h => by cases h), ?_⟩
        · refine ⟨(mergeBestLoopM lenNext (bestCur.getD rem (0, [])) row bestNext 0
            (Nat.zero_le lenNext) #[]).ret, ?_, hm.1, fun j hj => ?_⟩
          · dsimp only [bnM, umbBlockStepM]
            simp only [huse, Bool.true_or, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
          · obtain ⟨h1, h2, h3, h4⟩ := hm.2.1 j hj
            refine ⟨h1, h2, fun k hk hkl => ?_⟩
            rcases Nat.eq_or_lt_of_le hk with heq | hgt
            · subst heq
              have hr := hrow_spec.2.1 j hj
              linarith [hpref.2.2, hr.1]
            · rcases eq_or_lt_of_le hrem_le with heq | hlt_rem
              · omega
              · obtain ⟨bn, hbn, _, hsp⟩ := hbn_true huse hlt_rem
                exact le_trans (h4 bn hbn) ((hsp j hj).2.2 k hgt hkl)
        · dsimp only [bnM, umbBlockStepM]
          simp only [huse, Bool.true_or, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, add_zero]
          have := hm.2.2; omega
      | false =>
        have hc0 : c = 0 := by
          by_contra hne
          have : 1 ≤ c := by omega
          have := huse_iff.mpr this
          rw [huse] at this; cases this
        have hl0 : lCur = 0 := hzero_lCur hc0
        have hbn_none : bestNext = none := hbn_fpos huse (Nat.succ_pos rem)
        cases rem with
        | zero =>
          have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp [a]; omega)
          have hpref0 : bestCur.getD 0 (0, []) = (0, []) := hbestCur0 huse
          have hcand : ∀ j (hj : j < lenNext),
              let b : Fin N := ⟨lNext + j, by omega⟩
              let u := row.getD j (0, [])
              IsUmbrellaPrefix P b (u.2 :: (bestCur.getD 0 (0, [])).2) ∧
              ((u.2 :: (bestCur.getD 0 (0, [])).2).map (edgeListWeight P)).sum =
                (bestCur.getD 0 (0, [])).1 + u.1 := by
            intro j hj
            have hr := hrow_spec.2.1 j hj
            have hr_w : edgeListWeight P (row.getD j (0, [])).2 = (row.getD j (0, [])).1 := hr.2.2
            rw [hpref0]
            refine ⟨?_, ?_⟩
            · exact ⟨by rw [hnext_c j hj, hc0], ha0 ▸ hr.2.1⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                zero_add, hr_w]
          have hm := mergeBestLoopM_spec P lNext lenNext hlenNext (bestCur.getD 0 (0, [])) row
            hcand bestNext (fun _ h => by rw [hbn_none] at h; cases h) lenNext 0
            (Nat.zero_le lenNext) #[] (Nat.sub_zero lenNext) rfl (fun _ ht => by omega)
          refine ⟨(fun h => by cases h), (fun _ h => by omega), fun _ _ => ?_, ?_⟩
          · refine ⟨(mergeBestLoopM lenNext (bestCur.getD 0 (0, [])) row bestNext 0
              (Nat.zero_le lenNext) #[]).ret, ?_, hm.1, fun j hj => ?_⟩
            · dsimp only [bnM, umbBlockStepM]
              simp only [huse, beq_self_eq_true, Bool.false_or, ↓reduceIte,
                TimeM.ret_bind, TimeM.ret_pure]
            · obtain ⟨h1, h2, h3, _⟩ := hm.2.1 j hj
              have hr := hrow_spec.2.1 j hj
              have hb1 : P.chunkId ⟨lNext + j, by omega⟩ = 1 := by rw [hnext_c j hj, hc0]
              refine ⟨h1, h2, ?_⟩
              rw [prefixOpt_chunk_one P hb1]
              rw [hpref0, zero_add] at h3
              rw [hpref0]
              have ha0' :
                  (⟨0, lt_of_le_of_lt (Nat.zero_le _)
                    (⟨lNext + j, by omega⟩ : Fin N).isLt⟩ : Fin N) = a := ha0.symm
              rw [ha0']; linarith [hr.1]
          · dsimp only [bnM, umbBlockStepM]
            simp only [huse, beq_self_eq_true, Bool.false_or, ↓reduceIte,
              TimeM.time_bind, TimeM.time_pure, add_zero]
            have := hm.2.2; omega
        | succ rem' =>
          have hcond : (false || (rem' + 1 == 0)) = false := by simp
          refine ⟨(fun h => by cases h), fun _ _ => ?_, (fun _ h => by omega), ?_⟩
          · dsimp only [bnM, umbBlockStepM]
            simp only [huse, hcond, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, hbn_none]
          · dsimp only [bnM, umbBlockStepM]
            simp only [huse, hcond, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
            exact Nat.zero_le _
    have hrec := ih (Nat.le_of_lt hrem_le) (by omega) (some row) bnM.ret
      (fun h => by omega)
      (fun _ => ⟨row, rfl, hrow_spec.1, hrow_spec.2.1⟩)
      (fun hu _ => hbn_next.1 hu)
      (fun hf hpos => hbn_next.2.1 hf hpos)
      (fun hf h0 => hbn_next.2.2.1 hf h0)
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have ht1 : rowM.time = lenNext - 0 := hrow_spec.2.2
    have ht2 : bnM.time ≤ lenNext := hbn_next.2.2.2
    have ht3 := hrec.2.2
    dsimp only [rowM, bnM, row, a] at ht1 ht2 ht3
    have hmul : 2 * (rem + 1) * lenNext = 2 * lenNext + 2 * rem * lenNext := by ring
    omega

private def sumChunkLens {N : ℕ} : List (Fin N × Fin N) → ℕ
  | [] => 0
  | (l, r) :: rest => (r.val - l.val + 1) + sumChunkLens rest

private theorem ncstChunksLoopM_spec {N : ℕ} (P : CollinearBichromatic N) :
    ∀ (rest : List (Fin N × Fin N)) (c : ℕ) (useAll : Bool) (cur : Fin N × Fin N)
      (bestCur : Array (ℝ × List (List (Fin N × Fin N)))),
      (useAll = true ↔ 1 ≤ c) →
      (c = 0 → cur.1.val = 0) →
      cur.1 ≤ cur.2 →
      (∀ i : Fin N, P.chunkId i = c ↔ cur.1 ≤ i ∧ i ≤ cur.2) →
      (useAll = true →
        bestCur.size = cur.2.val - cur.1.val + 1 ∧
        ∀ k (hk : k < cur.2.val - cur.1.val + 1),
          let a : Fin N := ⟨cur.1.val + k, by omega⟩
          let e := bestCur.getD k (0, [])
          IsUmbrellaPrefix P a e.2 ∧ (e.2.map (edgeListWeight P)).sum = e.1 ∧
          e.1 ≤ prefixOpt P a) →
      (useAll = false → bestCur.getD 0 (0, []) = (0, [])) →
      (∀ idx (hidx : idx < rest.length),
        (rest[idx]).1 ≤ (rest[idx]).2 ∧
        (∀ i : Fin N, P.chunkId i = c + 1 + idx ↔ (rest[idx]).1 ≤ i ∧ i ≤ (rest[idx]).2) ∧
        (idx = 0 → cur.2.val + 1 = (rest[idx]).1.val) ∧
        (∀ hidx1 : idx + 1 < rest.length, (rest[idx]).2.val + 1 = (rest[idx + 1]'hidx1).1.val) ∧
        (idx + 1 = rest.length → (rest[idx]).2.val + 1 = N)) →
      (rest = [] → cur.2.val + 1 = N) →
      let res := ncstChunksLoopM P useAll cur bestCur rest
      (useAll = true ∨ rest ≠ [] →
        0 < res.ret.size ∧
        (∀ hN : 0 < N,
          let e := res.ret.getD (res.ret.size - 1) (0, [])
          IsUmbrellaPrefix P ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ e.2 ∧
          (e.2.map (edgeListWeight P)).sum = e.1 ∧
          e.1 ≤ prefixOpt P ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)) ∧
      res.time ≤ 2 * ((cur.2.val - cur.1.val + 1) + sumChunkLens rest) * sumChunkLens rest := by
  intro rest
  induction rest with
  | nil =>
    intro c useAll cur bestCur _ _ hlr _ hbc _ _ hend
    simp only [ncstChunksLoopM, TimeM.ret_pure, TimeM.time_pure, sumChunkLens, mul_zero]
    refine ⟨fun h => ?_, le_rfl⟩
    have hu : useAll = true := h.resolve_right (fun hn => hn rfl)
    obtain ⟨hsz, hsp⟩ := hbc hu
    have hpos : 0 < bestCur.size := by omega
    refine ⟨hpos, fun hN => ?_⟩
    have hlast_idx : bestCur.size - 1 < cur.2.val - cur.1.val + 1 := by omega
    have hsp' := hsp (bestCur.size - 1) hlast_idx
    have hfin_eq : (⟨cur.1.val + (bestCur.size - 1), by omega⟩ : Fin N) =
        ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := Fin.ext (by
      have := hend rfl
      have : cur.1.val ≤ cur.2.val := hlr
      dsimp only; omega)
    rw [hfin_eq] at hsp'
    exact hsp'
  | cons nxt rest ih =>
    intro c useAll cur bestCur huse h0 hlr hcur_iff hbc hbc0 hrest _
    rcases cur with ⟨lCur, rCur⟩
    rcases nxt with ⟨lNext, rNext⟩
    simp only [ncstChunksLoopM]
    let lenCur := rCur.val - lCur.val + 1
    let lenNext := rNext.val - lNext.val + 1
    have hlr_v : lCur.val ≤ rCur.val := hlr
    have h1 : lCur.val + lenCur ≤ N := by dsimp [lenCur]; omega
    obtain ⟨hnxt_le, hnxt_iff, hlink0, hlink_next, hlink_end⟩ := hrest 0 (Nat.zero_lt_succ _)
    have hnxt_v : lNext.val ≤ rNext.val := hnxt_le
    have h2 : lNext.val + lenNext ≤ N := by dsimp [lenNext]; omega
    have h1' : lCur.val + (rCur.val - lCur.val + 1) ≤ N := h1
    have h2' : lNext.val + (rNext.val - lNext.val + 1) ≤ N := h2
    simp only [h1', h2', ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind]
    have hcur_iff' : ∀ i : Fin N,
        P.chunkId i = c ↔ lCur.val ≤ i.val ∧ i.val < lCur.val + lenCur := by
      intro i; rw [hcur_iff i]; dsimp only [lenCur]
      exact ⟨fun ⟨a, b⟩ => ⟨a, by have : i.val ≤ rCur.val := b; omega⟩,
        fun ⟨a, b⟩ => ⟨a, by change i.val ≤ rCur.val; omega⟩⟩
    have hnext_c : ∀ j (hj : j < lenNext), P.chunkId ⟨lNext.val + j, by omega⟩ = c + 1 := by
      intro j hj
      have := (hnxt_iff ⟨lNext.val + j, by omega⟩).mpr
        ⟨by change lNext.val ≤ lNext.val + j; omega,
         by change lNext.val + j ≤ rNext.val; dsimp [lenNext] at hj; omega⟩
      simpa using this
    have humb := umbBlockLoopM_spec P c lCur.val lenCur lNext.val lenNext h1 h2
      (by have hlink0' : rCur.val + 1 = lNext.val := hlink0 rfl; dsimp [lenCur]; omega)
      hcur_iff' hnext_c useAll huse h0
      bestCur (fun hu => (hbc hu).2) hbc0 (by dsimp [lenCur]; omega)
      lenCur le_rfl h1 none none (fun _ => ⟨rfl, rfl⟩) (fun h => by omega)
      (fun _ h => by omega) (fun _ _ => rfl) (fun _ h => by dsimp [lenCur] at h; omega)
    let bNextM := umbBlockLoopM P lCur.val lNext.val lenNext h2 useAll bestCur lenCur h1 none none
    have hrec := ih (c + 1) true (lNext, rNext) bNextM.ret (by simp) (fun h => by omega) hnxt_le
      (fun i => by simpa using hnxt_iff i)
      (fun _ => ⟨humb.1, humb.2.1⟩) (fun h => by cases h)
      (fun idx hidx => by
        obtain ⟨a1, a2, _, a4, a5⟩ := hrest (idx + 1) (Nat.succ_lt_succ hidx)
        refine ⟨a1, fun i => ?_, fun h0' => ?_, fun hlt' => a4 (Nat.succ_lt_succ hlt'),
          fun heq => a5 (by simp at heq ⊢; omega)⟩
        · have h2' := a2 i
          have hadd : c + 1 + 1 + idx = c + 1 + (idx + 1) := by omega
          rw [hadd]; exact h2'
        · subst h0'; exact hlink_next (by simp; omega))
      (fun hnil => hlink_end (by simp [hnil]))
    refine ⟨fun _ => hrec.1 (Or.inl rfl), ?_⟩
    have ht1 : bNextM.time ≤ 2 * lenCur * lenNext := humb.2.2
    have ht2 := hrec.2
    dsimp only [bNextM, lenCur, lenNext] at ht1 ht2
    simp only [sumChunkLens]
    nlinarith [ht1, ht2]

/-- **Theorem `th-ncst` (`main.tex:405-407`)**: For any collinear bichromatic point set `P` with
both colors nonempty (without requiring `|R| = |B|`), `ncstDPM P` runs in quadratic time
(`≤ 3 * N ^ 2` ticks in `TimeM ℕ`) and computes a minimum-weight 1-page non-crossing bichromatic
spanning tree of `P`. -/
theorem ncstDP_optimum_quadraticTime {N : ℕ} (P : CollinearBichromatic N)
    (hboth : P.HasBothColors) :
    IsMinNonCrossingSpanningTree P (graphOfEdgePairs (ncstDPM P).ret) ∧
      (ncstDPM P).time ≤ 3 * N ^ 2 := by
  classical
  obtain ⟨hN, hm_pos⟩ := hasBothColors_pos_and_chunkId_last hboth
  have hcb := chunkBoundsM_spec P hN
  let cs := (chunkBoundsM P).ret
  have hcs_len : 2 ≤ cs.length := by rw [hcb.2.1]; omega
  cases hcs_eq : cs with
  | nil => rw [hcs_eq] at hcs_len; simp at hcs_len
  | cons c0 rest =>
    have hrest_ne : rest ≠ [] := by
      intro hnil; rw [hcs_eq, hnil] at hcs_len; simp at hcs_len
    have hcl : IsChunkList P (c0 :: rest) := hcs_eq ▸ hcb.1
    obtain ⟨hc0_le, hc0_iff, hc0_0, hc0_link, _⟩ := hcl 0 (Nat.zero_lt_succ _)
    have hloop := ncstChunksLoopM_spec P rest 0 false c0 #[(0, [])] (by simp) (fun _ => hc0_0 rfl)
      hc0_le hc0_iff (fun h => by cases h) (fun _ => rfl)
      (fun idx hidx => by
        obtain ⟨a1, a2, _, a4, a5⟩ := hcl (idx + 1) (Nat.succ_lt_succ hidx)
        refine ⟨a1, fun i => ?_, fun h0' => ?_, fun hlt' => a4 (Nat.succ_lt_succ hlt'),
          fun heq => a5 (by simp at heq ⊢; omega)⟩
        · simpa [Nat.zero_add, Nat.add_comm] using a2 i
        · subst h0'; exact hc0_link (by simp; omega))
      (fun hnil => absurd hnil hrest_ne)
    obtain ⟨_, hlast⟩ := hloop.1 (Or.inr hrest_ne)
    obtain ⟨hu, hsum, hle_pref⟩ := hlast hN
    let bestEndM := ncstChunksLoopM P false c0 #[(0, [])] rest
    let lastEntry := bestEndM.ret.getD (bestEndM.ret.size - 1) (0, [])
    have htree_dp := isUmbrellaPrefix_tree hN hu
    have hret_eq : (ncstDPM P).ret = (flattenChunkEdgesM lastEntry.2 []).ret := by
      have hcb_eq : (chunkBoundsM P).ret = c0 :: rest := hcs_eq
      simp only [ncstDPM, TimeM.ret_bind, hcb_eq]
      simp [bestEndM, lastEntry]
    have htime_eq : (ncstDPM P).time =
        (chunkBoundsM P).time + bestEndM.time + (flattenChunkEdgesM lastEntry.2 []).time := by
      have hcb_eq : (chunkBoundsM P).ret = c0 :: rest := hcs_eq
      simp only [ncstDPM, TimeM.time_bind, hcb_eq]
      simp [bestEndM, lastEntry, add_assoc]
    -- Compute `sumChunkLens (c0 :: rest) = N` by telescoping.
    have hsum_lens : (c0.2.val - c0.1.val + 1) + sumChunkLens rest = N := by
      have haux : ∀ (l : List (Fin N × Fin N)) (start : ℕ),
          (l = [] → start = N) →
          (∀ idx (hidx : idx < l.length),
            (l[idx]).1 ≤ (l[idx]).2 ∧
            (idx = 0 → (l[idx]).1.val = start) ∧
            (∀ hidx1 : idx + 1 < l.length, (l[idx]).2.val + 1 = (l[idx + 1]'hidx1).1.val) ∧
            (idx + 1 = l.length → (l[idx]).2.val + 1 = N)) →
          start + sumChunkLens l = N := by
        intro l
        induction l with
        | nil => intro start h0 _; simp [sumChunkLens, h0 rfl]
        | cons hd tl ih =>
          intro start _ hprop
          obtain ⟨hle_hd, h0_hd, hlink_hd, hend_hd⟩ := hprop 0 (Nat.zero_lt_succ _)
          have hhd_v : hd.1.val ≤ hd.2.val := hle_hd
          have hrec := ih (hd.2.val + 1)
            (fun hnil => hend_hd (by simp [hnil]))
            (fun idx hidx => by
              obtain ⟨a1, _, a3, a4⟩ := hprop (idx + 1) (Nat.succ_lt_succ hidx)
              refine ⟨a1, fun h0' => ?_, fun hlt => a3 (Nat.succ_lt_succ hlt),
                fun heq => a4 (by simp at heq ⊢; omega)⟩
              subst h0'; exact (hlink_hd (by simp; omega)).symm)
          simp only [sumChunkLens]
          have hhd0 : hd.1.val = start := h0_hd rfl
          omega
      have hfull := haux (c0 :: rest) 0 (by simp) (fun idx hidx => by
        obtain ⟨a1, _, a3, a4, a5⟩ := hcl idx hidx
        exact ⟨a1, a3, a4, a5⟩)
      simpa [sumChunkLens] using hfull
    refine ⟨?_, ?_⟩
    · rw [hret_eq]
      let T_dp := graphOfEdgePairs (flattenChunkEdgesM lastEntry.2 []).ret
      have hTdp_nc : IsNonCrossingSpanningTree P T_dp := htree_dp.1
      refine (isMinNonCrossingSpanningTree_iff P T_dp).mpr ⟨hTdp_nc, fun T' hT' => ?_⟩
      -- Pick a minimum-weight 1-page non-crossing spanning tree `Tstar` (nonempty via `T_dp`).
      let ncTrees : Finset (SimpleGraph (Fin N)) :=
        Finset.univ.filter fun G => IsNonCrossingSpanningTree P G
      have hne : ncTrees.Nonempty := ⟨T_dp, by simp [ncTrees, hTdp_nc]⟩
      obtain ⟨Tstar, hTs_mem, hTs_min⟩ :=
        ncTrees.exists_min_image (fun G => P.totalWeight G) hne
      have hTs_nc : IsNonCrossingSpanningTree P Tstar := (Finset.mem_filter.mp hTs_mem).2
      have hTs_opt : IsMinNonCrossingSpanningTree P Tstar :=
        (isMinNonCrossingSpanningTree_iff P Tstar).mpr
          ⟨hTs_nc, fun G hG => hTs_min G (by simp [ncTrees, hG])⟩
      have hTs_consec : IsConsecutiveChunkTree P Tstar := isConsecutiveChunkTree_of_min hTs_opt
      have hlb := consecutiveChunkTree_weight_ge_prefixOpt hboth hTs_consec hN
      have hle_T' : P.totalWeight Tstar ≤ P.totalWeight T' :=
        hTs_min T' (by simp [ncTrees, hT'])
      have hw_dp : P.totalWeight T_dp = lastEntry.1 := htree_dp.2.1.trans hsum
      linarith
    · rw [htime_eq, hcb.2.2, htree_dp.2.2]
      have ht_loop : bestEndM.time ≤
          2 * ((c0.2.val - c0.1.val + 1) + sumChunkLens rest) * sumChunkLens rest := hloop.2
      have hsum_le : sumChunkLens rest ≤ N - 1 := by
        have : c0.1.val ≤ c0.2.val := hc0_le; omega
      have hN2 : 2 ≤ N := by
        have hb := P.hasBothColors_iff.mp hboth
        obtain ⟨r, hr⟩ := hb.1
        obtain ⟨b, hb'⟩ := hb.2
        have hne : r ≠ b := fun h => by
          rw [h] at hr
          have h1 := P.mem_redFinset.mp hr
          have h2 := P.mem_blueFinset.mp hb'
          rw [h1] at h2; exact PointColor.noConfusion h2
        by_contra hlt
        have hr0 : r.val = 0 := by omega
        have hb0 : b.val = 0 := by omega
        exact hne (Fin.ext (hr0.trans hb0.symm))
      rw [hsum_lens] at ht_loop
      have hmul_le : 2 * N * sumChunkLens rest ≤ 2 * N * (N - 1) :=
        Nat.mul_le_mul_left _ hsum_le
      have hsq1 : 2 * N * (N - 1) ≤ 2 * N ^ 2 := by nlinarith [Nat.sub_le N 1]
      have hsq2 : N + (N - 1) ≤ N ^ 2 := by nlinarith [Nat.sub_le N 1]
      omega

/-- Non-vacuity witness for Section 3.2 (`th-ncst`): on the unbalanced 5-point configuration
`R(0), R(2), B(3), B(6), R(10)` (`|R| = 3 ≠ 2 = |B|`), `ncstDPM` produces a minimum-weight
1-page non-crossing bichromatic spanning tree within `≤ 3 * 5 ^ 2 = 75` steps. -/
theorem ncst_nonvacuity_witness :
    ∃ (P : CollinearBichromatic 5),
      P.HasBothColors ∧ ¬ P.IsBalanced ∧
      IsMinNonCrossingSpanningTree P (graphOfEdgePairs (ncstDPM P).ret) ∧
      (ncstDPM P).time ≤ 75 := by
  let P : CollinearBichromatic 5 :=
    { coord := fun i => ![0, 2, 3, 6, 10] i
      coord_strictMono := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
      color := fun i => ![.red, .red, .blue, .blue, .red] i }
  have hboth : P.HasBothColors :=
    P.hasBothColors_iff.mpr ⟨⟨0, P.mem_redFinset.mpr rfl⟩, ⟨2, P.mem_blueFinset.mpr rfl⟩⟩
  have hunbal : ¬ P.IsBalanced := by
    intro hb; have := hb.two_mul_red_eq; omega
  have hmain := ncstDP_optimum_quadraticTime P hboth
  exact ⟨P, hboth, hunbal, hmain.1, hmain.2⟩

end

end Papers.arxiv_1911_08924
