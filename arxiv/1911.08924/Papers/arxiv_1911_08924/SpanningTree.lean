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
public import Papers.arxiv_1911_08924.SpanningTreeDefs
import Mathlib.Tactic.Linarith

/-!
# Section 3.1: Linear-Time Bichromatic Minimum Spanning Tree (with Crossing)

This module formalizes the linear-time two-step algorithm for minimum-weight bichromatic spanning
trees on collinear points in Section 3.1 (`main.tex:326-368`):

- **Algorithm (`mstCrossingM`)**: instrumented in `TimeM ℕ` with total cost `≤ 6 * N`.
  - Step 1 computes each point's nearest opposite-color neighbor using two linear scans
    (`prevOppScanM`, `nextOppScanM`) and `step1LoopM`.
  - Step 2 identifies contiguous-component boundaries via prefix-max and suffix-min scans
    (`prefMaxLoopM`, `suffMinLoopM`) and adds the shortest bichromatic cut edge at each boundary
    (`step2LoopM`).
- **Cut Property (`main.tex:360-362`)**: `mstCrossing_cut_property` proves that every edge added
  by `mstCrossingM` is a minimum-weight bichromatic cut edge.
- **Theorem (`th-stwc`, `main.tex:366-368`)**: `mstCrossing_optimum_linearTime` proves that for
  any collinear bichromatic configuration with both colors nonempty (without requiring `|R| = |B|`),
  `mstCrossingM` computes a minimum-weight bichromatic spanning tree in linear time.
-/

namespace Papers.arxiv_1911_08924

open Cslib.Algorithms.Lean

public section

/-! ### Section 3.1: Linear-time two-step MST algorithm (`main.tex:326-368`) -/

/-- Left-to-right scan finding the nearest opposite-color point strictly to the left of each
index, charging `1` tick per point in `TimeM ℕ`. -/
def prevOppScanAuxM {N : ℕ} (P : CollinearBichromatic N) :
    (k : ℕ) → k ≤ N → Option (Fin N) → Option (Fin N) →
    Array (Option (Fin N)) → TimeM ℕ (Array (Option (Fin N)))
  | k, _hk, lastR, lastB, acc =>
    if hlt : k < N then
      let i : Fin N := ⟨k, hlt⟩
      let res := match P.color i with | .red => lastB | .blue => lastR
      let lastR' := match P.color i with | .red => some i | .blue => lastR
      let lastB' := match P.color i with | .red => lastB | .blue => some i
      TimeM.tick 1 *> prevOppScanAuxM P (k + 1) hlt lastR' lastB' (acc.push res)
    else
      pure acc
termination_by k => N - k

/-- Compute `prevOpp` for all points in `N` ticks (`TimeM ℕ`). -/
def prevOppScanM {N : ℕ} (P : CollinearBichromatic N) : TimeM ℕ (Array (Option (Fin N))) :=
  prevOppScanAuxM P 0 (Nat.zero_le N) none none #[]

/-- Right-to-left scan finding the nearest opposite-color point strictly to the right of each
index, charging `1` tick per point in `TimeM ℕ`. -/
def nextOppScanAuxM {N : ℕ} (P : CollinearBichromatic N) :
    (k : ℕ) → k ≤ N → Option (Fin N) → Option (Fin N) →
    List (Option (Fin N)) → TimeM ℕ (List (Option (Fin N)))
  | 0, _, _, _, acc => pure acc
  | k + 1, hk, nextR, nextB, acc =>
    let i : Fin N := ⟨k, hk⟩
    let res := match P.color i with | .red => nextB | .blue => nextR
    let nextR' := match P.color i with | .red => some i | .blue => nextR
    let nextB' := match P.color i with | .red => nextB | .blue => some i
    TimeM.tick 1 *> nextOppScanAuxM P k (Nat.le_of_lt hk) nextR' nextB' (res :: acc)

/-- Compute `nextOpp` for all points in `N` ticks (`TimeM ℕ`). -/
def nextOppScanM {N : ℕ} (P : CollinearBichromatic N) : TimeM ℕ (Array (Option (Fin N))) := do
  let l ← nextOppScanAuxM P N le_rfl none none []
  pure l.toArray

/-- Choose the nearest opposite-color point to `i` from its left and right opposite-color
neighbors, breaking ties to the left (consistent with `edgeLt`). -/
noncomputable def chooseNearestOpp {N : ℕ} (P : CollinearBichromatic N) (i : Fin N)
    (lOpt rOpt : Option (Fin N)) : Option (Fin N) := by
  classical
  exact match lOpt, rOpt with
  | some l, some r =>
    if P.coord i - P.coord l ≤ P.coord r - P.coord i then some l else some r
  | some l, none => some l
  | none, some r => some r
  | none, none => none

/-- Step 1 loop: pair each vertex `i` with its nearest opposite-color neighbor, charging `1` tick
per vertex. -/
noncomputable def step1LoopM {N : ℕ} (P : CollinearBichromatic N)
    (prevArr nextArr : Array (Option (Fin N))) :
    (k : ℕ) → k ≤ N → Array (Option (Fin N)) → List (Fin N × Fin N) →
    TimeM ℕ (Array (Option (Fin N)) × List (Fin N × Fin N))
  | k, _hk, nearArr, edges =>
    if hlt : k < N then
      let i : Fin N := ⟨k, hlt⟩
      let lOpt := prevArr.getD k none
      let rOpt := nextArr.getD k none
      let jOpt := chooseNearestOpp P i lOpt rOpt
      let edges' := match jOpt with | some j => (i, j) :: edges | none => edges
      TimeM.tick 1 *> step1LoopM P prevArr nextArr (k + 1) hlt (nearArr.push jOpt) edges'
    else
      pure (nearArr, edges)
termination_by k => N - k

/-- Prefix-max loop computing `prefMax[k] = max_{i ≤ k} max(i, near[i])` in `N` ticks. -/
def prefMaxLoopM {N : ℕ} (nearArr : Array (Option (Fin N))) :
    (k : ℕ) → k ≤ N → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | k, _hk, curMax, acc =>
    if hlt : k < N then
      let jVal := match nearArr.getD k none with | some j => j.val | none => k
      let curMax' := max curMax (max k jVal)
      TimeM.tick 1 *> prefMaxLoopM nearArr (k + 1) hlt curMax' (acc.push curMax')
    else
      pure acc
termination_by k => N - k

/-- Suffix-min loop computing `suffMin[k] = min_{j ≥ k} min(j, near[j])` in `N` ticks. -/
def suffMinLoopM {N : ℕ} (nearArr : Array (Option (Fin N))) :
    (k : ℕ) → k ≤ N → ℕ → List ℕ → TimeM ℕ (List ℕ)
  | 0, _, _, acc => pure acc
  | k + 1, hk, curMin, acc =>
    let jVal := match nearArr.getD k none with | some j => j.val | none => k
    let curMin' := min curMin (min k jVal)
    TimeM.tick 1 *> suffMinLoopM nearArr k (Nat.le_of_lt hk) curMin' (curMin' :: acc)

/-- Step 2 loop: at each contiguous-component boundary `(k, k + 1)` where
`prefMax[k] ≤ k ∧ k + 1 ≤ suffMin[k + 1]`, add the shortest bichromatic cut edge (`edgeLt`
tie-breaking), charging `1` tick per boundary check. -/
noncomputable def step2LoopM {N : ℕ} (P : CollinearBichromatic N)
    (prevArr nextArr : Array (Option (Fin N))) (prefMax suffMin : Array ℕ) :
    (k : ℕ) → k ≤ N → List (Fin N × Fin N) → TimeM ℕ (List (Fin N × Fin N))
  | k, _hk, edges =>
    if hlt : k + 1 < N then
      let edges' :=
        if prefMax.getD k N ≤ k ∧ k + 1 ≤ suffMin.getD (k + 1) 0 then
          let u : Fin N := ⟨k, by omega⟩
          let v : Fin N := ⟨k + 1, hlt⟩
          if P.color u ≠ P.color v then
            (u, v) :: edges
          else
            match prevArr.getD (k + 1) none, nextArr.getD k none with
            | some b₁, some b₂ =>
              by
                classical
                exact if P.coord v - P.coord b₁ ≤ P.coord b₂ - P.coord u then
                  (b₁, v) :: edges
                else
                  (u, b₂) :: edges
            | _, _ => edges
        else edges
      TimeM.tick 1 *> step2LoopM P prevArr nextArr prefMax suffMin (k + 1) (Nat.le_of_lt hlt) edges'
    else
      pure edges
termination_by k => N - k

/-- **Section 3.1 linear-time bichromatic MST algorithm** (`main.tex:329-368`) instrumented in
`TimeM ℕ`: performs Step 1 (nearest opposite-color neighbors via two linear scans) and Step 2
(joining consecutive contiguous components across every component boundary), running in
`≤ 6 * N` steps. -/
noncomputable def mstCrossingM {N : ℕ} (P : CollinearBichromatic N) :
    TimeM ℕ (List (Fin N × Fin N)) := do
  let prevArr ← prevOppScanM P
  let nextArr ← nextOppScanM P
  let (nearArr, e1) ← step1LoopM P prevArr nextArr 0 (Nat.zero_le N) #[] []
  let prefMax ← prefMaxLoopM nearArr 0 (Nat.zero_le N) 0 #[]
  let suffMinL ← suffMinLoopM nearArr N le_rfl N []
  let suffMin := suffMinL.toArray
  step2LoopM P prevArr nextArr prefMax suffMin 0 (Nat.zero_le N) e1

/-! ### Specifications of the linear scans and Step 1 / Step 2 correctness -/

/-- Mathematical specification of `prevOpp`: largest opposite-color index strictly `< i`. -/
def IsPrevOpp {N : ℕ} (P : CollinearBichromatic N) (i : Fin N) : Option (Fin N) → Prop
  | none => ∀ j : Fin N, j < i → P.color j = P.color i
  | some l => l < i ∧ P.color l ≠ P.color i ∧ ∀ j : Fin N, l < j → j < i → P.color j = P.color i

/-- Mathematical specification of `nextOpp`: smallest opposite-color index strictly `> i`. -/
def IsNextOpp {N : ℕ} (P : CollinearBichromatic N) (i : Fin N) : Option (Fin N) → Prop
  | none => ∀ j : Fin N, i < j → P.color j = P.color i
  | some r => i < r ∧ P.color r ≠ P.color i ∧ ∀ j : Fin N, i < j → j < r → P.color j = P.color i

private def LastColorSpec {N : ℕ} (P : CollinearBichromatic N) (k : ℕ) (c : PointColor) :
    Option (Fin N) → Prop
  | none => ∀ j : Fin N, j.val < k → P.color j ≠ c
  | some l => l.val < k ∧ P.color l = c ∧ ∀ j : Fin N, l.val < j.val → j.val < k → P.color j ≠ c

private theorem prevOppScanAuxM_spec {N : ℕ} (P : CollinearBichromatic N) :
    ∀ (m k : ℕ) (hk : k ≤ N) (lastR lastB : Option (Fin N)) (acc : Array (Option (Fin N))),
      N - k = m →
      acc.size = k →
      LastColorSpec P k .red lastR →
      LastColorSpec P k .blue lastB →
      (∀ (j : ℕ) (hj : j < k), IsPrevOpp P ⟨j, by omega⟩ (acc.getD j none)) →
      let res := prevOppScanAuxM P k hk lastR lastB acc
      res.ret.size = N ∧
      (∀ i : Fin N, IsPrevOpp P i (res.ret.getD i.val none)) ∧
      res.time = N - k := by
  intro m
  induction m with
  | zero =>
    intro k hk lastR lastB acc hm hsize _ _ hprev
    have hkN : k = N := by omega
    rw [prevOppScanAuxM]
    have hnot : ¬ k < N := by omega
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, fun i => hprev i.val (by omega), by omega⟩
  | succ m ih =>
    intro k hk lastR lastB acc hm hsize hR hB hprev
    have hlt : k < N := by omega
    rw [prevOppScanAuxM]
    simp only [hlt, ↓reduceDIte, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
    let i : Fin N := ⟨k, hlt⟩
    let res := match P.color i with | .red => lastB | .blue => lastR
    let lastR' := match P.color i with | .red => some i | .blue => lastR
    let lastB' := match P.color i with | .red => lastB | .blue => some i
    have hR' : LastColorSpec P (k + 1) .red lastR' := by
      cases hci : P.color i with
      | red =>
        simp only [lastR', hci]
        exact ⟨Nat.lt_succ_self k, hci, fun j h1 h2 => by dsimp only [i] at h1; omega⟩
      | blue =>
        simp only [lastR', hci]
        cases lastR with
        | none =>
          intro j hj
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hltj
          · have : j = i := Fin.ext heq; rw [this, hci]; decide
          · exact hR j hltj
        | some l =>
          refine ⟨Nat.lt_succ_of_lt hR.1, hR.2.1, fun j h1 h2 => ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with heq | hltj
          · have : j = i := Fin.ext heq; rw [this, hci]; decide
          · exact hR.2.2 j h1 hltj
    have hB' : LastColorSpec P (k + 1) .blue lastB' := by
      cases hci : P.color i with
      | blue =>
        simp only [lastB', hci]
        exact ⟨Nat.lt_succ_self k, hci, fun j h1 h2 => by dsimp only [i] at h1; omega⟩
      | red =>
        simp only [lastB', hci]
        cases lastB with
        | none =>
          intro j hj
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hltj
          · have : j = i := Fin.ext heq; rw [this, hci]; decide
          · exact hB j hltj
        | some l =>
          refine ⟨Nat.lt_succ_of_lt hB.1, hB.2.1, fun j h1 h2 => ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with heq | hltj
          · have : j = i := Fin.ext heq; rw [this, hci]; decide
          · exact hB.2.2 j h1 hltj
    have hres_spec : IsPrevOpp P i res := by
      cases hci : P.color i with
      | red =>
        simp only [res, hci]
        cases lastB with
        | none =>
          intro j hj; have hne := hB j hj; cases hc : P.color j <;> simp_all
        | some l =>
          refine ⟨hB.1, by rw [hB.2.1, hci]; decide, fun j h1 h2 => ?_⟩
          have hne := hB.2.2 j h1 h2; cases hc : P.color j <;> simp_all
      | blue =>
        simp only [res, hci]
        cases lastR with
        | none =>
          intro j hj; have hne := hR j hj; cases hc : P.color j <;> simp_all
        | some l =>
          refine ⟨hR.1, by rw [hR.2.1, hci]; decide, fun j h1 h2 => ?_⟩
          have hne := hR.2.2 j h1 h2; cases hc : P.color j <;> simp_all
    have hprev' : ∀ (j : ℕ) (hj : j < k + 1),
        IsPrevOpp P ⟨j, by omega⟩ ((acc.push res).getD j none) := by
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hltj
      · have hget : (acc.push res).getD j none = res := by
          subst heq
          simp [Array.getD, ← hsize]
        rw [hget]
        have hji : (⟨j, by omega⟩ : Fin N) = i := Fin.ext heq
        rw [hji]
        exact hres_spec
      · have hget : (acc.push res).getD j none = acc.getD j none := by
          simp [Array.getD, Array.getElem_push_lt, hsize, hltj, Nat.lt_succ_of_lt hltj]
        rw [hget]
        exact hprev j hltj
    have hrec := ih (k + 1) hlt lastR' lastB' (acc.push res) (by omega)
      (by simp [hsize]) hR' hB' hprev'
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have ht : (prevOppScanAuxM P (k + 1) hlt lastR' lastB' (acc.push res)).time =
        N - (k + 1) := hrec.2.2
    dsimp only [lastR', lastB', res, i] at ht
    omega

private def NextColorSpec {N : ℕ} (P : CollinearBichromatic N) (k : ℕ) (c : PointColor) :
    Option (Fin N) → Prop
  | none => ∀ j : Fin N, k ≤ j.val → P.color j ≠ c
  | some r => k ≤ r.val ∧ P.color r = c ∧ ∀ j : Fin N, k ≤ j.val → j.val < r.val → P.color j ≠ c

private theorem nextOppScanAuxM_spec {N : ℕ} (P : CollinearBichromatic N) :
    ∀ (k : ℕ) (hk : k ≤ N) (nextR nextB : Option (Fin N)) (acc : List (Option (Fin N))),
      acc.length = N - k →
      NextColorSpec P k .red nextR →
      NextColorSpec P k .blue nextB →
      (∀ (j : ℕ) (_hj : k ≤ j) (hjN : j < N),
        IsNextOpp P ⟨j, hjN⟩ (acc.getD (j - k) none)) →
      let res := nextOppScanAuxM P k hk nextR nextB acc
      res.ret.length = N ∧
      (∀ i : Fin N, IsNextOpp P i (res.ret.getD i.val none)) ∧
      res.time = k := by
  intro k
  induction k with
  | zero =>
    intro hk nextR nextB acc hlen _ _ hnext
    simp only [nextOppScanAuxM, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, fun i => by simpa using hnext i.val (Nat.zero_le _) i.isLt, trivial⟩
  | succ k ih =>
    intro hk nextR nextB acc hlen hR hB hnext
    simp only [nextOppScanAuxM, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
    let i : Fin N := ⟨k, hk⟩
    let res := match P.color i with | .red => nextB | .blue => nextR
    let nextR' := match P.color i with | .red => some i | .blue => nextR
    let nextB' := match P.color i with | .red => nextB | .blue => some i
    have hR' : NextColorSpec P k .red nextR' := by
      cases hci : P.color i with
      | red =>
        simp only [nextR', hci]
        exact ⟨le_rfl, hci, fun j h1 h2 => by dsimp only [i] at h2; omega⟩
      | blue =>
        simp only [nextR', hci]
        cases nextR with
        | none =>
          intro j hj
          rcases Nat.eq_or_lt_of_le hj with heq | hgt
          · have : j = i := Fin.ext heq.symm; rw [this, hci]; decide
          · exact hR j hgt
        | some r =>
          refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hR.1), hR.2.1,
            fun j h1 h2 => ?_⟩
          rcases Nat.eq_or_lt_of_le h1 with heq | hgt
          · have : j = i := Fin.ext heq.symm; rw [this, hci]; decide
          · exact hR.2.2 j hgt h2
    have hB' : NextColorSpec P k .blue nextB' := by
      cases hci : P.color i with
      | blue =>
        simp only [nextB', hci]
        exact ⟨le_rfl, hci, fun j h1 h2 => by dsimp only [i] at h2; omega⟩
      | red =>
        simp only [nextB', hci]
        cases nextB with
        | none =>
          intro j hj
          rcases Nat.eq_or_lt_of_le hj with heq | hgt
          · have : j = i := Fin.ext heq.symm; rw [this, hci]; decide
          · exact hB j hgt
        | some r =>
          refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hB.1), hB.2.1,
            fun j h1 h2 => ?_⟩
          rcases Nat.eq_or_lt_of_le h1 with heq | hgt
          · have : j = i := Fin.ext heq.symm; rw [this, hci]; decide
          · exact hB.2.2 j hgt h2
    have hres_spec : IsNextOpp P i res := by
      cases hci : P.color i with
      | red =>
        simp only [res, hci]
        cases nextB with
        | none =>
          intro j hj; have hne := hB j hj
          cases hc : P.color j with | red => exact hci.symm | blue => exact absurd hc hne
        | some r =>
          refine ⟨hB.1, by rw [hB.2.1, hci]; decide, fun j h1 h2 => ?_⟩
          have hne := hB.2.2 j h1 h2
          cases hc : P.color j with | red => exact hci.symm | blue => exact absurd hc hne
      | blue =>
        simp only [res, hci]
        cases nextR with
        | none =>
          intro j hj; have hne := hR j hj
          cases hc : P.color j with | red => exact absurd hc hne | blue => exact hci.symm
        | some r =>
          refine ⟨hR.1, by rw [hR.2.1, hci]; decide, fun j h1 h2 => ?_⟩
          have hne := hR.2.2 j h1 h2
          cases hc : P.color j with | red => exact absurd hc hne | blue => exact hci.symm
    have hnext' : ∀ (j : ℕ) (hj : k ≤ j) (hjN : j < N),
        IsNextOpp P ⟨j, hjN⟩ ((res :: acc).getD (j - k) none) := by
      intro j hj hjN
      rcases Nat.eq_or_lt_of_le hj with heq | hgt
      · have hsub : j - k = 0 := by omega
        rw [hsub]
        have hji : (⟨j, hjN⟩ : Fin N) = i := Fin.ext heq.symm
        rw [hji]
        exact hres_spec
      · have hidx : j - k = (j - (k + 1)) + 1 := by omega
        rw [hidx]
        exact hnext j hgt hjN
    have hrec := ih (Nat.le_of_lt hk) nextR' nextB' (res :: acc)
      (by rw [List.length_cons, hlen]; omega) hR' hB' hnext'
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have ht := hrec.2.2
    dsimp only [nextR', nextB', res, i] at ht
    omega

private theorem prevOppScanM_spec {N : ℕ} (P : CollinearBichromatic N) :
    (prevOppScanM P).ret.size = N ∧
    (∀ i : Fin N, IsPrevOpp P i ((prevOppScanM P).ret.getD i.val none)) ∧
    (prevOppScanM P).time = N := by
  have h := prevOppScanAuxM_spec P N 0 (Nat.zero_le N) none none #[] rfl rfl
    (fun _ hj => by omega) (fun _ hj => by omega) (fun _ hj => by omega)
  simpa [prevOppScanM] using h

private theorem nextOppScanM_spec {N : ℕ} (P : CollinearBichromatic N) :
    (nextOppScanM P).ret.size = N ∧
    (∀ i : Fin N, IsNextOpp P i ((nextOppScanM P).ret.getD i.val none)) ∧
    (nextOppScanM P).time = N := by
  have h := nextOppScanAuxM_spec P N le_rfl none none [] (by simp)
    (fun j hj => by omega) (fun j hj => by omega) (fun j h1 h2 => by omega)
  simp only [nextOppScanM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
    add_zero, List.size_toArray]
  refine ⟨h.1, fun i => ?_, h.2.2⟩
  have hlt : i.val < (nextOppScanAuxM P N le_rfl none none []).ret.length := by
    rw [h.1]; exact i.isLt
  have hget : (nextOppScanAuxM P N le_rfl none none []).ret.toArray.getD i.val none =
      (nextOppScanAuxM P N le_rfl none none []).ret.getD i.val none := by
    simp [Array.getD, List.getD, hlt]
  rw [hget]
  exact h.2.1 i

/-- Every Step-1 edge `(i, j)` chosen by `chooseNearestOpp` is the unique `edgeLt`-minimum
bichromatic edge crossing the singleton cut `{i}`. -/
private theorem chooseNearestOpp_spec {N : ℕ} {P : CollinearBichromatic N}
    (hboth : P.HasBothColors) (i : Fin N) {lOpt rOpt : Option (Fin N)}
    (hl : IsPrevOpp P i lOpt) (hr : IsNextOpp P i rOpt) :
    ∃ j : Fin N, chooseNearestOpp P i lOpt rOpt = some j ∧
      IsUniqueCutMin P {i} i j := by
  classical
  cases lOpt with
  | none =>
    cases rOpt with
    | none =>
      exfalso
      have hsame : ∀ k : Fin N, P.color k = P.color i := by
        intro k
        rcases lt_trichotomy k i with h1 | rfl | h3
        · exact hl k h1
        · rfl
        · exact hr k h3
      have hb := P.hasBothColors_iff.mp hboth
      obtain ⟨r₀, hr₀⟩ := hb.1
      obtain ⟨b₀, hb₀⟩ := hb.2
      have h1 := (P.mem_redFinset.mp hr₀).symm.trans (hsame r₀)
      have h2 := (P.mem_blueFinset.mp hb₀).symm.trans (hsame b₀)
      rw [← h1] at h2
      exact PointColor.noConfusion h2
    | some r =>
      refine ⟨r, by simp [chooseNearestOpp], (isUniqueCutMin_iff ..).mpr ?_⟩
      refine ⟨(P.bipartiteGraph_adj _ _).mpr hr.2.1.symm,
        (crossesCut_iff ..).mpr (Or.inl ⟨rfl, hr.1.ne'⟩), fun a b hab hcross hne => ?_⟩
      have hmk : ∀ k : Fin N, P.color k ≠ P.color i → k ≠ r → edgeLt P s(i, r) s(i, k) := by
        intro k hk hkr
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · exact absurd (hl k hlt) hk
        · exact absurd rfl hk
        · have hrk : r < k := lt_of_le_of_ne (not_lt.mp fun h => hk (hr.2.2 k hgt h)) hkr.symm
          exact (edgeLt_iff ..).mpr (Or.inl (by
            rw [P.edgeWeight_of_le hr.1.le, P.edgeWeight_of_le hgt.le]
            linarith [P.coord_strictMono hrk]))
      rcases (crossesCut_iff ..).mp hcross with ⟨ha, _⟩ | ⟨hb, _⟩
      · simp only [Set.mem_singleton_iff] at ha; subst ha
        exact hmk b ((P.bipartiteGraph_adj _ _).mp hab).symm (fun h => hne (by rw [h]))
      · simp only [Set.mem_singleton_iff] at hb; subst hb
        rw [Sym2.eq_swap (a := a) (b := b)]
        exact hmk a ((P.bipartiteGraph_adj _ _).mp hab) (fun h => hne (by rw [h, Sym2.eq_swap]))
  | some l =>
    cases rOpt with
    | none =>
      refine ⟨l, by simp [chooseNearestOpp], (isUniqueCutMin_iff ..).mpr ?_⟩
      refine ⟨(P.bipartiteGraph_adj _ _).mpr hl.2.1.symm,
        (crossesCut_iff ..).mpr (Or.inl ⟨rfl, hl.1.ne⟩), fun a b hab hcross hne => ?_⟩
      have hmk : ∀ k : Fin N, P.color k ≠ P.color i → k ≠ l → edgeLt P s(i, l) s(i, k) := by
        intro k hk hkl
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · have hkl' : k < l := lt_of_le_of_ne (not_lt.mp fun h => hk (hl.2.2 k h hlt)) hkl
          exact (edgeLt_iff ..).mpr (Or.inl (by
            rw [Sym2.eq_swap, P.edgeWeight_of_le hl.1.le, Sym2.eq_swap, P.edgeWeight_of_le hlt.le]
            linarith [P.coord_strictMono hkl']))
        · exact absurd rfl hk
        · exact absurd (hr k hgt) hk
      rcases (crossesCut_iff ..).mp hcross with ⟨ha, _⟩ | ⟨hb, _⟩
      · simp only [Set.mem_singleton_iff] at ha; subst ha
        exact hmk b ((P.bipartiteGraph_adj _ _).mp hab).symm (fun h => hne (by rw [h]))
      · simp only [Set.mem_singleton_iff] at hb; subst hb
        rw [Sym2.eq_swap (a := a) (b := b)]
        exact hmk a ((P.bipartiteGraph_adj _ _).mp hab) (fun h => hne (by rw [h, Sym2.eq_swap]))
    | some r =>
      by_cases hle_dist : P.coord i - P.coord l ≤ P.coord r - P.coord i
      · refine ⟨l, by simp [chooseNearestOpp, hle_dist], (isUniqueCutMin_iff ..).mpr ?_⟩
        refine ⟨(P.bipartiteGraph_adj _ _).mpr hl.2.1.symm,
          (crossesCut_iff ..).mpr (Or.inl ⟨rfl, hl.1.ne⟩), fun a b hab hcross hne => ?_⟩
        have hmk : ∀ k : Fin N, P.color k ≠ P.color i → k ≠ l → edgeLt P s(i, l) s(i, k) := by
          intro k hk hkl
          rcases lt_trichotomy k i with hlt | rfl | hgt
          · have hkl' : k < l := lt_of_le_of_ne (not_lt.mp fun h => hk (hl.2.2 k h hlt)) hkl
            exact (edgeLt_iff ..).mpr (Or.inl (by
              rw [Sym2.eq_swap, P.edgeWeight_of_le hl.1.le, Sym2.eq_swap, P.edgeWeight_of_le hlt.le]
              linarith [P.coord_strictMono hkl']))
          · exact absurd rfl hk
          · have hrk : r ≤ k := not_lt.mp fun h => hk (hr.2.2 k hgt h)
            have hw1 : P.edgeWeight s(i, l) = P.coord i - P.coord l := by
              rw [Sym2.eq_swap, P.edgeWeight_of_le hl.1.le]
            have hw2 : P.edgeWeight s(i, k) = P.coord k - P.coord i := P.edgeWeight_of_le hgt.le
            have hw_le : P.edgeWeight s(i, l) ≤ P.edgeWeight s(i, k) := by
              rw [hw1, hw2]; linarith [P.coord_strictMono.monotone hrk]
            rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
            · exact (edgeLt_iff ..).mpr (Or.inl hw_lt)
            · refine (edgeLt_iff ..).mpr (Or.inr (Or.inl ⟨hw_eq, ?_⟩))
              simp only [sym2Min_mk, min_eq_right hl.1.le, min_eq_left hgt.le]
              exact hl.1
        rcases (crossesCut_iff ..).mp hcross with ⟨ha, _⟩ | ⟨hb, _⟩
        · simp only [Set.mem_singleton_iff] at ha; subst ha
          exact hmk b ((P.bipartiteGraph_adj _ _).mp hab).symm (fun h => hne (by rw [h]))
        · simp only [Set.mem_singleton_iff] at hb; subst hb
          rw [Sym2.eq_swap (a := a) (b := b)]
          exact hmk a ((P.bipartiteGraph_adj _ _).mp hab) (fun h => hne (by rw [h, Sym2.eq_swap]))
      · refine ⟨r, by simp [chooseNearestOpp, hle_dist], (isUniqueCutMin_iff ..).mpr ?_⟩
        refine ⟨(P.bipartiteGraph_adj _ _).mpr hr.2.1.symm,
          (crossesCut_iff ..).mpr (Or.inl ⟨rfl, hr.1.ne'⟩), fun a b hab hcross hne => ?_⟩
        have hlt_dist : P.coord r - P.coord i < P.coord i - P.coord l := not_le.mp hle_dist
        have hmk : ∀ k : Fin N, P.color k ≠ P.color i → k ≠ r → edgeLt P s(i, r) s(i, k) := by
          intro k hk hkr
          rcases lt_trichotomy k i with hlt | rfl | hgt
          · have hkl : k ≤ l := not_lt.mp fun h => hk (hl.2.2 k h hlt)
            exact (edgeLt_iff ..).mpr (Or.inl (by
              rw [P.edgeWeight_of_le hr.1.le, Sym2.eq_swap, P.edgeWeight_of_le hlt.le]
              linarith [P.coord_strictMono.monotone hkl]))
          · exact absurd rfl hk
          · have hrk : r < k := lt_of_le_of_ne (not_lt.mp fun h => hk (hr.2.2 k hgt h)) hkr.symm
            exact (edgeLt_iff ..).mpr (Or.inl (by
              rw [P.edgeWeight_of_le hr.1.le, P.edgeWeight_of_le hgt.le]
              linarith [P.coord_strictMono hrk]))
        rcases (crossesCut_iff ..).mp hcross with ⟨ha, _⟩ | ⟨hb, _⟩
        · simp only [Set.mem_singleton_iff] at ha; subst ha
          exact hmk b ((P.bipartiteGraph_adj _ _).mp hab).symm (fun h => hne (by rw [h]))
        · simp only [Set.mem_singleton_iff] at hb; subst hb
          rw [Sym2.eq_swap (a := a) (b := b)]
          exact hmk a ((P.bipartiteGraph_adj _ _).mp hab) (fun h => hne (by rw [h, Sym2.eq_swap]))

private theorem step1LoopM_spec {N : ℕ} (P : CollinearBichromatic N)
    (prevArr nextArr : Array (Option (Fin N))) :
    ∀ (m k : ℕ) (hk : k ≤ N) (nearArr : Array (Option (Fin N))) (edges : List (Fin N × Fin N)),
      N - k = m →
      nearArr.size = k →
      (∀ (j : ℕ) (hj : j < k),
        nearArr.getD j none = chooseNearestOpp P ⟨j, by omega⟩
          (prevArr.getD j none) (nextArr.getD j none)) →
      (∀ e : Fin N × Fin N, e ∈ edges ↔
        e.1.val < k ∧
        chooseNearestOpp P e.1 (prevArr.getD e.1.val none) (nextArr.getD e.1.val none) =
          some e.2) →
      let res := step1LoopM P prevArr nextArr k hk nearArr edges
      res.ret.1.size = N ∧
      (∀ i : Fin N, res.ret.1.getD i.val none =
        chooseNearestOpp P i (prevArr.getD i.val none) (nextArr.getD i.val none)) ∧
      (∀ e : Fin N × Fin N, e ∈ res.ret.2 ↔
        chooseNearestOpp P e.1 (prevArr.getD e.1.val none) (nextArr.getD e.1.val none) =
          some e.2) ∧
      res.time = N - k := by
  intro m
  induction m with
  | zero =>
    intro k hk nearArr edges hm hsize hnear hedges
    have hnot : ¬ k < N := by omega
    rw [step1LoopM]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, fun i => hnear i.val (by omega), fun e => by
      rw [hedges]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩, by omega⟩
  | succ m ih =>
    intro k hk nearArr edges hm hsize hnear hedges
    have hlt : k < N := by omega
    rw [step1LoopM]
    simp only [hlt, ↓reduceDIte, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
    let i : Fin N := ⟨k, hlt⟩
    let jOpt := chooseNearestOpp P i (prevArr.getD k none) (nextArr.getD k none)
    let edges' := match jOpt with | some j => (i, j) :: edges | none => edges
    have hnear' : ∀ (j : ℕ) (hj : j < k + 1),
        (nearArr.push jOpt).getD j none =
          chooseNearestOpp P ⟨j, by omega⟩ (prevArr.getD j none) (nextArr.getD j none) := by
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hltj
      · have hget : (nearArr.push jOpt).getD j none = jOpt := by
          subst heq
          simp [Array.getD, ← hsize]
        rw [hget]
        subst heq
        rfl
      · have hget : (nearArr.push jOpt).getD j none = nearArr.getD j none := by
          simp [Array.getD, Array.getElem_push_lt, hsize, hltj, Nat.lt_succ_of_lt hltj]
        rw [hget]
        exact hnear j hltj
    have hedges' : ∀ e : Fin N × Fin N, e ∈ edges' ↔
        e.1.val < k + 1 ∧
        chooseNearestOpp P e.1 (prevArr.getD e.1.val none) (nextArr.getD e.1.val none) =
          some e.2 := by
      intro e
      dsimp only [edges']
      cases hj : jOpt with
      | none =>
        rw [hedges]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h1) with heq | hlt1
          · exfalso
            have hi_eq : e.1 = i := Fin.ext heq
            rw [hi_eq] at h2; dsimp only [jOpt] at hj; rw [hj] at h2; cases h2
          · exact ⟨hlt1, h2⟩
      | some j =>
        simp only [List.mem_cons, hedges]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.lt_succ_self k, hj⟩
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h1) with heq | hlt1
          · left
            have hi_eq : e.1 = i := Fin.ext heq
            rw [hi_eq] at h2; dsimp only [jOpt] at hj; rw [hj, Option.some.injEq] at h2
            exact Prod.ext hi_eq h2.symm
          · exact Or.inr ⟨hlt1, h2⟩
    have hrec := ih (k + 1) hlt (nearArr.push jOpt) edges' (by omega)
      (by simp [hsize]) hnear' hedges'
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
    have ht := hrec.2.2.2
    dsimp only [edges', jOpt, i] at ht
    omega

private abbrev nearVal {N : ℕ} (nearArr : Array (Option (Fin N))) (k : ℕ) : ℕ :=
  match nearArr.getD k none with | some j => j.val | none => k

private def IsBoundary {N : ℕ} (nearArr : Array (Option (Fin N))) (k : ℕ) : Prop :=
  (∀ i : Fin N, i.val ≤ k → nearVal nearArr i.val ≤ k) ∧
  (∀ j : Fin N, k + 1 ≤ j.val → k + 1 ≤ nearVal nearArr j.val)

private theorem prefMaxLoopM_spec {N : ℕ} (nearArr : Array (Option (Fin N))) :
    ∀ (m k : ℕ) (hk : k ≤ N) (curMax : ℕ) (acc : Array ℕ),
      N - k = m →
      acc.size = k →
      (∀ M : ℕ, curMax ≤ M ↔ ∀ i : Fin N, i.val < k → max i.val (nearVal nearArr i.val) ≤ M) →
      (∀ (r : ℕ), r < k →
        (acc.getD r N ≤ r ↔ ∀ i : Fin N, i.val ≤ r → nearVal nearArr i.val ≤ r)) →
      let res := prefMaxLoopM nearArr k hk curMax acc
      res.ret.size = N ∧
      (∀ (r : ℕ), r < N →
        (res.ret.getD r N ≤ r ↔ ∀ i : Fin N, i.val ≤ r → nearVal nearArr i.val ≤ r)) ∧
      res.time = N - k := by
  intro m
  induction m with
  | zero =>
    intro k hk curMax acc hm hsize _ hacc
    have hnot : ¬ k < N := by omega
    rw [prefMaxLoopM]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, fun r hr => hacc r (by omega), by omega⟩
  | succ m ih =>
    intro k hk curMax acc hm hsize hcur hacc
    have hlt : k < N := by omega
    rw [prefMaxLoopM]
    simp only [hlt, ↓reduceDIte, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
    let curMax' := max curMax (max k (nearVal nearArr k))
    have hcur' : ∀ M : ℕ, curMax' ≤ M ↔
        ∀ i : Fin N, i.val < k + 1 → max i.val (nearVal nearArr i.val) ≤ M := by
      intro M
      dsimp only [curMax']
      rw [max_le_iff, max_le_iff, hcur M]
      constructor
      · rintro ⟨h1, h2, h3⟩ i hi
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlti
        · rw [heq]; exact max_le h2 h3
        · exact h1 i hlti
      · intro hall
        have hk' := hall ⟨k, hlt⟩ (Nat.lt_succ_self k)
        exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), le_trans (le_max_left _ _) hk',
          le_trans (le_max_right _ _) hk'⟩
    have hacc' : ∀ r : ℕ, r < k + 1 →
        ((acc.push curMax').getD r N ≤ r ↔
          ∀ i : Fin N, i.val ≤ r → nearVal nearArr i.val ≤ r) := by
      intro r hr
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with heq | hltr
      · have hget : (acc.push curMax').getD r N = curMax' := by
          subst heq
          simp [Array.getD, ← hsize]
        rw [hget, heq, hcur' k]
        constructor
        · intro h i hi
          exact le_trans (le_max_right _ _) (h i (Nat.lt_succ_of_le hi))
        · intro h i hi
          have hle : i.val ≤ k := Nat.lt_succ_iff.mp hi
          exact max_le hle (h i hle)
      · have hget : (acc.push curMax').getD r N = acc.getD r N := by
          simp [Array.getD, Array.getElem_push_lt, hsize, hltr, Nat.lt_succ_of_lt hltr]
        rw [hget]
        exact hacc r hltr
    have hrec := ih (k + 1) hlt curMax' (acc.push curMax') (by omega) (by simp [hsize]) hcur' hacc'
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have ht := hrec.2.2
    dsimp only [curMax', nearVal] at ht
    omega

private theorem suffMinLoopM_spec {N : ℕ} (nearArr : Array (Option (Fin N))) :
    ∀ (k : ℕ) (hk : k ≤ N) (curMin : ℕ) (acc : List ℕ),
      acc.length = N - k →
      (∀ M : ℕ, M ≤ curMin ↔
        M ≤ N ∧ ∀ i : Fin N, k ≤ i.val → M ≤ min i.val (nearVal nearArr i.val)) →
      (∀ (r : ℕ), k ≤ r → r < N →
        (r ≤ acc.getD (r - k) 0 ↔ ∀ i : Fin N, r ≤ i.val → r ≤ nearVal nearArr i.val)) →
      let res := suffMinLoopM nearArr k hk curMin acc
      res.ret.length = N ∧
      (∀ (r : ℕ), r < N →
        (r ≤ res.ret.getD r 0 ↔ ∀ i : Fin N, r ≤ i.val → r ≤ nearVal nearArr i.val)) ∧
      res.time = k := by
  intro k
  induction k with
  | zero =>
    intro hk curMin acc hlen _ hacc
    simp only [suffMinLoopM, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, fun r hr => by simpa using hacc r (Nat.zero_le r) hr, trivial⟩
  | succ k ih =>
    intro hk curMin acc hlen hcur hacc
    simp only [suffMinLoopM, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
    let curMin' := min curMin (min k (nearVal nearArr k))
    have hcur' : ∀ M : ℕ, M ≤ curMin' ↔
        M ≤ N ∧ ∀ i : Fin N, k ≤ i.val → M ≤ min i.val (nearVal nearArr i.val) := by
      intro M
      dsimp only [curMin']
      rw [le_min_iff, le_min_iff, hcur M]
      constructor
      · rintro ⟨⟨hMN, h1⟩, h2, h3⟩
        refine ⟨hMN, fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with heq | hgt
        · rw [← heq]; exact le_min h2 h3
        · exact h1 i hgt
      · rintro ⟨hMN, hall⟩
        have hk' := hall ⟨k, hk⟩ le_rfl
        exact ⟨⟨hMN, fun i hi => hall i (Nat.le_of_lt hi)⟩,
          le_trans hk' (min_le_left _ _), le_trans hk' (min_le_right _ _)⟩
    have hacc' : ∀ r : ℕ, k ≤ r → r < N →
        (r ≤ (curMin' :: acc).getD (r - k) 0 ↔
          ∀ i : Fin N, r ≤ i.val → r ≤ nearVal nearArr i.val) := by
      intro r hr hrN
      rcases Nat.eq_or_lt_of_le hr with heq | hgt
      · have hsub : r - k = 0 := by omega
        rw [hsub, ← heq, List.getD_cons_zero, hcur' k]
        constructor
        · rintro ⟨_, h⟩ i hi
          exact le_trans (h i hi) (min_le_right _ _)
        · intro h
          exact ⟨by omega, fun i hi => le_min hi (h i hi)⟩
      · have hidx : r - k = (r - (k + 1)) + 1 := by omega
        rw [hidx]
        exact hacc r hgt hrN
    have hrec := ih (Nat.le_of_lt hk) curMin' (curMin' :: acc)
      (by rw [List.length_cons, hlen]; omega) hcur' hacc'
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have ht := hrec.2.2
    dsimp only [curMin', nearVal] at ht
    omega

private theorem isPrevOpp_unique {N : ℕ} {P : CollinearBichromatic N} {i : Fin N}
    {o₁ o₂ : Option (Fin N)} (h1 : IsPrevOpp P i o₁) (h2 : IsPrevOpp P i o₂) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some l₂ => exact absurd (h1 l₂ h2.1) h2.2.1
  | some l₁ =>
    cases o₂ with
    | none => exact absurd (h2 l₁ h1.1) h1.2.1
    | some l₂ =>
      congr 1
      rcases lt_trichotomy l₁ l₂ with h | h | h
      · exact absurd (h1.2.2 l₂ h h2.1) h2.2.1
      · exact h
      · exact absurd (h2.2.2 l₁ h h1.1) h1.2.1

private theorem isNextOpp_unique {N : ℕ} {P : CollinearBichromatic N} {i : Fin N}
    {o₁ o₂ : Option (Fin N)} (h1 : IsNextOpp P i o₁) (h2 : IsNextOpp P i o₂) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some r₂ => exact absurd (h1 r₂ h2.1) h2.2.1
  | some r₁ =>
    cases o₂ with
    | none => exact absurd (h2 r₁ h1.1) h1.2.1
    | some r₂ =>
      congr 1
      rcases lt_trichotomy r₁ r₂ with h | h | h
      · exact absurd (h2.2.2 r₁ h1.1 h) h1.2.1
      · exact h
      · exact absurd (h1.2.2 r₂ h2.1 h) h2.2.1

private theorem step2_sameColor_cutMin {N : ℕ} {P : CollinearBichromatic N} {k : ℕ}
    (hlt : k + 1 < N) {b₁ b₂ : Fin N}
    (hb₁ : IsPrevOpp P ⟨k + 1, hlt⟩ (some b₁)) (hb₂ : IsNextOpp P ⟨k, by omega⟩ (some b₂))
    (hcol : P.color ⟨k, by omega⟩ = P.color ⟨k + 1, hlt⟩) :
    let u : Fin N := ⟨k, by omega⟩
    let v : Fin N := ⟨k + 1, hlt⟩
    let S : Set (Fin N) := {i | i.val ≤ k}
    (P.coord v - P.coord b₁ ≤ P.coord b₂ - P.coord u → IsUniqueCutMin P S b₁ v) ∧
    (¬ P.coord v - P.coord b₁ ≤ P.coord b₂ - P.coord u → IsUniqueCutMin P S u b₂) := by
  intro u v S
  have hb₁_lt_u : b₁ < u :=
    lt_of_le_of_ne (show b₁ ≤ u from Nat.lt_succ_iff.mp hb₁.1) fun heq =>
      hb₁.2.1 (by rw [heq, hcol])
  have hv_lt_b₂ : v < b₂ :=
    lt_of_le_of_ne (show v ≤ b₂ from hb₂.1) fun heq =>
      hb₂.2.1 (by rw [← heq, hcol])
  have hcut_aux : ∀ a b : Fin N, P.color a ≠ P.color b → a.val ≤ k → k + 1 ≤ b.val →
      (a ≤ b₁ ∧ v ≤ b) ∨ (a ≤ u ∧ b₂ ≤ b) := by
    intro a b hab ha hb
    by_cases hca : P.color a = P.color v
    · right
      refine ⟨ha, not_lt.mp fun hltb => ?_⟩
      have hcb : P.color b = P.color u := hb₂.2.2 b (by change k < b.val; omega) hltb
      exact hab (hca.trans (hcol.symm.trans hcb.symm))
    · left
      refine ⟨not_lt.mp fun hlta => ?_, hb⟩
      exact hca (hb₁.2.2 a hlta (by change a.val < k + 1; omega))
  have hlt_ord : ∀ {a₁ b₁' a₂ b₂' : Fin N}, a₂ ≤ a₁ → b₁' ≤ b₂' → s(a₁, b₁') ≠ s(a₂, b₂') →
      a₁ < b₁' → P.edgeWeight s(a₁, b₁') < P.edgeWeight s(a₂, b₂') := by
    intro a₁ b₁' a₂ b₂' ha hb hne h1
    have h2 : a₂ < b₂' := lt_of_le_of_lt ha (lt_of_lt_of_le h1 hb)
    rw [P.edgeWeight_of_le h1.le, P.edgeWeight_of_le h2.le]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · linarith [P.coord_strictMono ha', P.coord_strictMono.monotone hb]
    · rcases lt_or_eq_of_le hb with hb' | rfl
      · linarith [P.coord_strictMono hb']
      · exact absurd rfl hne
  constructor
  · intro hle
    refine (isUniqueCutMin_iff ..).mpr ⟨(P.bipartiteGraph_adj _ _).mpr hb₁.2.1,
      (crossesCut_iff ..).mpr (Or.inl ⟨Nat.le_of_lt hb₁_lt_u, by simp [S, v]⟩),
      fun a b hab hcross hne => ?_⟩
    have hmain : ∀ x y : Fin N, P.color x ≠ P.color y → x.val ≤ k → k + 1 ≤ y.val →
        s(x, y) ≠ s(b₁, v) → edgeLt P s(b₁, v) s(x, y) := by
      intro x y hxy hx hy hne'
      rcases hcut_aux x y hxy hx hy with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · exact (edgeLt_iff ..).mpr (Or.inl (hlt_ord hx' hy' hne'.symm hb₁.1))
      · have hxy_lt : x < y := by change x.val < y.val; omega
        have hw1 : P.edgeWeight s(b₁, v) = P.coord v - P.coord b₁ := P.edgeWeight_of_le hb₁.1.le
        have hw2 : P.edgeWeight s(x, y) = P.coord y - P.coord x := P.edgeWeight_of_le hxy_lt.le
        have hw_le : P.edgeWeight s(b₁, v) ≤ P.edgeWeight s(x, y) := by
          rw [hw1, hw2]
          linarith [P.coord_strictMono.monotone hx', P.coord_strictMono.monotone hy']
        rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
        · exact (edgeLt_iff ..).mpr (Or.inl hw_lt)
        · refine (edgeLt_iff ..).mpr (Or.inr (Or.inl ⟨hw_eq, ?_⟩))
          have hmin1 : min b₁ v = b₁ := min_eq_left hb₁.1.le
          have hmin2 : min x y = x := min_eq_left hxy_lt.le
          rw [sym2Min_mk, sym2Min_mk, hmin1, hmin2]
          have hxu : x = u := by
            by_contra hxne
            have hxlt : x < u := lt_of_le_of_ne hx' hxne
            have := P.coord_strictMono hxlt
            have := P.coord_strictMono.monotone hy'
            linarith
          rw [hxu]
          exact hb₁_lt_u
    rcases (crossesCut_iff ..).mp hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have ha' : a.val ≤ k := ha
      have hb' : k + 1 ≤ b.val := by
        have hnot : ¬ b.val ≤ k := hb
        omega
      exact hmain a b ((P.bipartiteGraph_adj _ _).mp hab) ha' hb' hne
    · have hb' : b.val ≤ k := hb
      have ha' : k + 1 ≤ a.val := by
        have hnot : ¬ a.val ≤ k := ha
        omega
      rw [Sym2.eq_swap (a := a) (b := b)]
      exact hmain b a ((P.bipartiteGraph_adj _ _).mp hab).symm hb' ha'
        (fun h => hne (Sym2.eq_swap.trans h))
  · intro hgt
    have hlt_w : P.coord b₂ - P.coord u < P.coord v - P.coord b₁ := not_le.mp hgt
    have huS : u ∈ S := show u.val ≤ k from le_rfl
    have hb₂S : b₂ ∉ S := not_le.mpr hb₂.1
    refine (isUniqueCutMin_iff ..).mpr ⟨(P.bipartiteGraph_adj _ _).mpr hb₂.2.1.symm,
      (crossesCut_iff ..).mpr (Or.inl ⟨huS, hb₂S⟩), fun a b hab hcross hne => ?_⟩
    have hmain : ∀ x y : Fin N, P.color x ≠ P.color y → x.val ≤ k → k + 1 ≤ y.val →
        s(x, y) ≠ s(u, b₂) → edgeLt P s(u, b₂) s(x, y) := by
      intro x y hxy hx hy hne'
      rcases hcut_aux x y hxy hx hy with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · exact (edgeLt_iff ..).mpr (Or.inl (by
          have hxy_lt : x < y := by change x.val < y.val; omega
          rw [P.edgeWeight_of_le hb₂.1.le, P.edgeWeight_of_le hxy_lt.le]
          linarith [P.coord_strictMono.monotone hx', P.coord_strictMono.monotone hy']))
      · exact (edgeLt_iff ..).mpr (Or.inl (hlt_ord hx' hy' hne'.symm hb₂.1))
    rcases (crossesCut_iff ..).mp hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have ha' : a.val ≤ k := ha
      have hb' : k + 1 ≤ b.val := by
        have hnot : ¬ b.val ≤ k := hb
        omega
      exact hmain a b ((P.bipartiteGraph_adj _ _).mp hab) ha' hb' hne
    · have hb' : b.val ≤ k := hb
      have ha' : k + 1 ≤ a.val := by
        have hnot : ¬ a.val ≤ k := ha
        omega
      rw [Sym2.eq_swap (a := a) (b := b)]
      exact hmain b a ((P.bipartiteGraph_adj _ _).mp hab).symm hb' ha'
        (fun h => hne (Sym2.eq_swap.trans h))

private theorem step2_diffColor_cutMin {N : ℕ} {P : CollinearBichromatic N} {k : ℕ}
    (hlt : k + 1 < N) (hcol : P.color ⟨k, by omega⟩ ≠ P.color ⟨k + 1, hlt⟩) :
    IsUniqueCutMin P {i : Fin N | i.val ≤ k} ⟨k, by omega⟩ ⟨k + 1, hlt⟩ := by
  let u : Fin N := ⟨k, by omega⟩
  let v : Fin N := ⟨k + 1, hlt⟩
  have huv : u < v := Nat.lt_succ_self k
  have huS : u ∈ ({i : Fin N | i.val ≤ k} : Set (Fin N)) := show u.val ≤ k from le_rfl
  have hvS : v ∉ ({i : Fin N | i.val ≤ k} : Set (Fin N)) := by simp [v]
  refine (isUniqueCutMin_iff ..).mpr ⟨(P.bipartiteGraph_adj _ _).mpr hcol,
    (crossesCut_iff ..).mpr (Or.inl ⟨huS, hvS⟩), fun a b _ hcross hne => ?_⟩
  have hmain : ∀ x y : Fin N, x.val ≤ k → k + 1 ≤ y.val → s(x, y) ≠ s(u, v) →
      edgeLt P s(u, v) s(x, y) := by
    intro x y hx hy hne'
    have hxy : x < y := by change x.val < y.val; omega
    refine (edgeLt_iff ..).mpr (Or.inl ?_)
    rw [P.edgeWeight_of_le huv.le, P.edgeWeight_of_le hxy.le]
    rcases lt_or_eq_of_le (show x ≤ u from hx) with hx' | rfl
    · linarith [P.coord_strictMono hx', P.coord_strictMono.monotone (show v ≤ y from hy)]
    · rcases lt_or_eq_of_le (show v ≤ y from hy) with hy' | rfl
      · linarith [P.coord_strictMono hy']
      · exact absurd rfl hne'
  rcases (crossesCut_iff ..).mp hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have ha' : a.val ≤ k := ha
    have hb' : k + 1 ≤ b.val := by
      have hnot : ¬ b.val ≤ k := hb
      omega
    exact hmain a b ha' hb' hne
  · have hb' : b.val ≤ k := hb
    have ha' : k + 1 ≤ a.val := by
      have hnot : ¬ a.val ≤ k := ha
      omega
    rw [Sym2.eq_swap (a := a) (b := b)]
    exact hmain b a hb' ha' (fun h => hne (Sym2.eq_swap.trans h))

private theorem step2LoopM_spec {N : ℕ} {P : CollinearBichromatic N}
    (hboth : P.HasBothColors)
    (prevArr nextArr nearArr : Array (Option (Fin N))) (prefMax suffMin : Array ℕ)
    (hprev : ∀ i : Fin N, IsPrevOpp P i (prevArr.getD i.val none))
    (hnext : ∀ i : Fin N, IsNextOpp P i (nextArr.getD i.val none))
    (hnear : ∀ i : Fin N, nearArr.getD i.val none =
      chooseNearestOpp P i (prevArr.getD i.val none) (nextArr.getD i.val none))
    (hpref : ∀ r : ℕ, r < N →
      (prefMax.getD r N ≤ r ↔ ∀ i : Fin N, i.val ≤ r → nearVal nearArr i.val ≤ r))
    (hsuff : ∀ r : ℕ, r < N →
      (r ≤ suffMin.getD r 0 ↔ ∀ i : Fin N, r ≤ i.val → r ≤ nearVal nearArr i.val)) :
    ∀ (m k : ℕ) (hk : k ≤ N) (edges : List (Fin N × Fin N)),
      N - k = m →
      (∀ e ∈ edges, ∃ S : Set (Fin N), IsUniqueCutMin P S e.1 e.2) →
      let res := step2LoopM P prevArr nextArr prefMax suffMin k hk edges
      (∀ e ∈ edges, e ∈ res.ret) ∧
      (∀ e ∈ res.ret, ∃ S : Set (Fin N), IsUniqueCutMin P S e.1 e.2) ∧
      (∀ (r : ℕ) (hr : r + 1 < N), k ≤ r → IsBoundary nearArr r →
        let u : Fin N := ⟨r, by omega⟩
        let v : Fin N := ⟨r + 1, hr⟩
        (P.color u ≠ P.color v → (u, v) ∈ res.ret) ∧
        (P.color u = P.color v →
          ∃ b₁ b₂ : Fin N, prevArr.getD (r + 1) none = some b₁ ∧
            nextArr.getD r none = some b₂ ∧ ((b₁, v) ∈ res.ret ∨ (u, b₂) ∈ res.ret))) ∧
      res.time ≤ N - k := by
  intro m
  induction m with
  | zero =>
    intro k hk edges hm hcut
    have hnot : ¬ k + 1 < N := by omega
    rw [step2LoopM]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨fun _ h => h, hcut, fun r hr hkr => by omega, Nat.zero_le _⟩
  | succ m ih =>
    intro k hk edges hm hcut
    rw [step2LoopM]
    by_cases hlt : k + 1 < N
    · simp only [hlt, ↓reduceDIte, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
      let u : Fin N := ⟨k, by omega⟩
      let v : Fin N := ⟨k + 1, hlt⟩
      let edges' :=
        if prefMax.getD k N ≤ k ∧ k + 1 ≤ suffMin.getD (k + 1) 0 then
          if P.color u ≠ P.color v then (u, v) :: edges
          else
            match prevArr.getD (k + 1) none, nextArr.getD k none with
            | some b₁, some b₂ =>
              by
                classical
                exact if P.coord v - P.coord b₁ ≤ P.coord b₂ - P.coord u then
                  (b₁, v) :: edges else (u, b₂) :: edges
            | _, _ => edges
        else edges
      have hsub : ∀ e ∈ edges, e ∈ edges' := by
        intro e he
        dsimp only [edges']
        split_ifs
        · exact List.mem_cons_of_mem _ he
        · cases prevArr.getD (k + 1) none <;> cases nextArr.getD k none
          · exact he
          · exact he
          · exact he
          · dsimp only; classical split_ifs <;> exact List.mem_cons_of_mem _ he
        · exact he
      have hcut' : ∀ e ∈ edges', ∃ S : Set (Fin N), IsUniqueCutMin P S e.1 e.2 := by
        intro e he
        dsimp only [edges'] at he
        split_ifs at he with hbd hcol
        · rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨{i | i.val ≤ k}, step2_diffColor_cutMin hlt hcol⟩
          · exact hcut e he'
        · have hcol_eq : P.color u = P.color v := not_ne_iff.mp hcol
          cases hpv : prevArr.getD (k + 1) none with
          | none => simp only [hpv] at he; exact hcut e he
          | some b₁ =>
            cases hnu : nextArr.getD k none with
            | none => simp only [hpv, hnu] at he; exact hcut e he
            | some b₂ =>
              simp only [hpv, hnu] at he
              have hb₁ : IsPrevOpp P v (some b₁) := by rw [← hpv]; exact hprev v
              have hb₂ : IsNextOpp P u (some b₂) := by rw [← hnu]; exact hnext u
              have hcm := step2_sameColor_cutMin hlt hb₁ hb₂ hcol_eq
              classical
              split_ifs at he with hdist
              · rcases List.mem_cons.mp he with rfl | he'
                · exact ⟨{i | i.val ≤ k}, hcm.1 hdist⟩
                · exact hcut e he'
              · rcases List.mem_cons.mp he with rfl | he'
                · exact ⟨{i | i.val ≤ k}, hcm.2 hdist⟩
                · exact hcut e he'
        · exact hcut e he
      have hrec := ih (k + 1) (Nat.le_of_lt hlt) edges' (by omega) hcut'
      refine ⟨fun e he => hrec.1 e (hsub e he), hrec.2.1, fun r hr hkr hbd_r => ?_, ?_⟩
      · rcases Nat.eq_or_lt_of_le hkr with heq | hgt
        · subst heq
          have hcond : prefMax.getD k N ≤ k ∧ k + 1 ≤ suffMin.getD (k + 1) 0 :=
            ⟨(hpref k (by omega)).mpr hbd_r.1, (hsuff (k + 1) hr).mpr hbd_r.2⟩
          constructor
          · intro hcol
            have hcol' : P.color u ≠ P.color v := hcol
            have hmem : (u, v) ∈ edges' := by
              dsimp only [edges']
              simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
              split_ifs
              exact List.mem_cons_self ..
            exact hrec.1 (u, v) hmem
          · intro hcol_eq
            have hcol_eq' : P.color u = P.color v := hcol_eq
            obtain ⟨ju, hju_eq, hju_cm⟩ := chooseNearestOpp_spec hboth u (hprev u) (hnext u)
            obtain ⟨jv, hjv_eq, hjv_cm⟩ := chooseNearestOpp_spec hboth v (hprev v) (hnext v)
            have hju_le : ju.val ≤ k := by
              have h1 := hbd_r.1 u le_rfl
              dsimp only [nearVal] at h1
              rw [hnear u, hju_eq] at h1
              exact h1
            have hjv_ge : k + 1 ≤ jv.val := by
              have h1 := hbd_r.2 v le_rfl
              dsimp only [nearVal] at h1
              rw [hnear v, hjv_eq] at h1
              exact h1
            have hex_b₁ : ∃ b₁ : Fin N, prevArr.getD (k + 1) none = some b₁ := by
              cases hpv : prevArr.getD (k + 1) none with
              | some b₁ => exact ⟨b₁, rfl⟩
              | none =>
                exfalso
                have h1 := hprev v
                rw [hpv] at h1
                exact ((P.bipartiteGraph_adj _ _).mp ((isUniqueCutMin_iff ..).mp hju_cm).1)
                  (by rw [h1 ju (by change ju.val < k + 1; omega), hcol_eq'])
            have hex_b₂ : ∃ b₂ : Fin N, nextArr.getD k none = some b₂ := by
              cases hnu : nextArr.getD k none with
              | some b₂ => exact ⟨b₂, rfl⟩
              | none =>
                exfalso
                have h1 := hnext u
                rw [hnu] at h1
                exact ((P.bipartiteGraph_adj _ _).mp ((isUniqueCutMin_iff ..).mp hjv_cm).1)
                  (by rw [h1 jv (by change k < jv.val; omega), hcol_eq'])
            obtain ⟨b₁, hpv⟩ := hex_b₁
            obtain ⟨b₂, hnu⟩ := hex_b₂
            refine ⟨b₁, b₂, hpv, hnu, ?_⟩
            have hmem : (b₁, v) ∈ edges' ∨ (u, b₂) ∈ edges' := by
              dsimp only [edges']
              have hnotcol : ¬ P.color u ≠ P.color v := not_not.mpr hcol_eq'
              simp only [hcond.1, hcond.2, and_self, hnotcol, ↓reduceIte, hpv, hnu]
              classical
              split_ifs
              · exact Or.inl (List.mem_cons_self ..)
              · exact Or.inr (List.mem_cons_self ..)
            exact hmem.elim (fun h => Or.inl (hrec.1 _ h)) (fun h => Or.inr (hrec.1 _ h))
        · exact hrec.2.2.1 r hr hgt hbd_r
      · have ht := hrec.2.2.2
        dsimp only [edges', u, v] at ht
        omega
    · simp only [hlt, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨fun _ h => h, hcut, fun r hr hkr => by omega, Nat.zero_le _⟩

private theorem step1_contiguous_right {N : ℕ} {P : CollinearBichromatic N}
    (prevArr nextArr : Array (Option (Fin N)))
    (hprev : ∀ i : Fin N, IsPrevOpp P i (prevArr.getD i.val none))
    (hnext : ∀ i : Fin N, IsNextOpp P i (nextArr.getD i.val none))
    {a x c : Fin N} (hax : a < x) (hxc : x < c)
    (hnear : chooseNearestOpp P a (prevArr.getD a.val none) (nextArr.getD a.val none) = some c) :
    chooseNearestOpp P x (prevArr.getD x.val none) (nextArr.getD x.val none) = some c := by
  have hac : a < c := lt_trans hax hxc
  have hnext_a : nextArr.getD a.val none = some c := by
    have hp := hprev a
    cases hpa : prevArr.getD a.val none <;> cases hna : nextArr.getD a.val none <;>
      simp only [hpa, hna, chooseNearestOpp] at hnear
    · cases hnear
    · exact congrArg some (Option.some.inj hnear)
    · rw [hpa] at hp; cases hnear; exact absurd hac (not_lt.mpr hp.1.le)
    · classical
      split_ifs at hnear
      · rw [hpa] at hp; cases hnear; exact absurd hac (not_lt.mpr hp.1.le)
      · exact congrArg some (Option.some.inj hnear)
  have hna_spec : IsNextOpp P a (some c) := by rw [← hnext_a]; exact hnext a
  have hcol_x : P.color x = P.color a := hna_spec.2.2 x hax hxc
  have hnext_x : nextArr.getD x.val none = some c :=
    isNextOpp_unique (hnext x) ⟨hxc, by rw [hcol_x]; exact hna_spec.2.1,
      fun w h1 h2 => by rw [hcol_x]; exact hna_spec.2.2 w (lt_trans hax h1) h2⟩
  have hprev_x : prevArr.getD x.val none = prevArr.getD a.val none := by
    apply isPrevOpp_unique (hprev x)
    have hpa_spec := hprev a
    cases hpa : prevArr.getD a.val none with
    | none =>
      rw [hpa] at hpa_spec
      intro w hwx
      rcases lt_trichotomy w a with h1 | rfl | h3
      · rw [hcol_x]; exact hpa_spec w h1
      · exact hcol_x.symm
      · rw [hcol_x]; exact hna_spec.2.2 w h3 (lt_trans hwx hxc)
    | some l =>
      rw [hpa] at hpa_spec
      refine ⟨lt_trans hpa_spec.1 hax, by rw [hcol_x]; exact hpa_spec.2.1, fun w hlw hwx => ?_⟩
      rcases lt_trichotomy w a with h1 | rfl | h3
      · rw [hcol_x]; exact hpa_spec.2.2 w hlw h1
      · exact hcol_x.symm
      · rw [hcol_x]; exact hna_spec.2.2 w h3 (lt_trans hwx hxc)
  rw [hprev_x, hnext_x]
  cases hpa : prevArr.getD a.val none with
  | none => simp [chooseNearestOpp]
  | some l =>
    rw [hpa, hnext_a] at hnear
    have hp := hprev a; rw [hpa] at hp
    have hlc : l ≠ c := (lt_trans hp.1 hac).ne
    simp only [chooseNearestOpp] at hnear ⊢
    classical
    split_ifs at hnear with hle
    · exact absurd (Option.some.inj hnear) hlc
    · have hnot : ¬ P.coord x - P.coord l ≤ P.coord c - P.coord x := by
        linarith [not_le.mp hle, P.coord_strictMono hax]
      simp [hnot]

private theorem step1_contiguous_left {N : ℕ} {P : CollinearBichromatic N}
    (prevArr nextArr : Array (Option (Fin N)))
    (hprev : ∀ i : Fin N, IsPrevOpp P i (prevArr.getD i.val none))
    (hnext : ∀ i : Fin N, IsNextOpp P i (nextArr.getD i.val none))
    {a x c : Fin N} (hax : a < x) (hxc : x < c)
    (hnear : chooseNearestOpp P c (prevArr.getD c.val none) (nextArr.getD c.val none) = some a) :
    chooseNearestOpp P x (prevArr.getD x.val none) (nextArr.getD x.val none) = some a := by
  have hac : a < c := lt_trans hax hxc
  have hprev_c : prevArr.getD c.val none = some a := by
    have hn := hnext c
    cases hpc : prevArr.getD c.val none <;> cases hnc : nextArr.getD c.val none <;>
      simp only [hpc, hnc, chooseNearestOpp] at hnear
    · cases hnear
    · rw [hnc] at hn; cases hnear; exact absurd hac (not_lt.mpr hn.1.le)
    · exact congrArg some (Option.some.inj hnear)
    · classical
      split_ifs at hnear
      · exact congrArg some (Option.some.inj hnear)
      · rw [hnc] at hn; cases hnear; exact absurd hac (not_lt.mpr hn.1.le)
  have hpc_spec : IsPrevOpp P c (some a) := by rw [← hprev_c]; exact hprev c
  have hcol_x : P.color x = P.color c := hpc_spec.2.2 x hax hxc
  have hprev_x : prevArr.getD x.val none = some a :=
    isPrevOpp_unique (hprev x) ⟨hax, by rw [hcol_x]; exact hpc_spec.2.1,
      fun w h1 h2 => by rw [hcol_x]; exact hpc_spec.2.2 w h1 (lt_trans h2 hxc)⟩
  have hnext_x : nextArr.getD x.val none = nextArr.getD c.val none := by
    apply isNextOpp_unique (hnext x)
    have hnc_spec := hnext c
    cases hnc : nextArr.getD c.val none with
    | none =>
      rw [hnc] at hnc_spec
      intro w hxw
      rcases lt_trichotomy w c with h1 | rfl | h3
      · rw [hcol_x]; exact hpc_spec.2.2 w (lt_trans hax hxw) h1
      · exact hcol_x.symm
      · rw [hcol_x]; exact hnc_spec w h3
    | some r =>
      rw [hnc] at hnc_spec
      refine ⟨lt_trans hxc hnc_spec.1, by rw [hcol_x]; exact hnc_spec.2.1, fun w hxw hwr => ?_⟩
      rcases lt_trichotomy w c with h1 | rfl | h3
      · rw [hcol_x]; exact hpc_spec.2.2 w (lt_trans hax hxw) h1
      · exact hcol_x.symm
      · rw [hcol_x]; exact hnc_spec.2.2 w h3 hwr
  rw [hprev_x, hnext_x]
  cases hnc : nextArr.getD c.val none with
  | none => simp [chooseNearestOpp]
  | some r =>
    rw [hprev_c, hnc] at hnear
    have hn := hnext c; rw [hnc] at hn
    have har : r ≠ a := (lt_trans hac hn.1).ne'
    simp only [chooseNearestOpp] at hnear ⊢
    classical
    split_ifs at hnear with hle
    · have hle' : P.coord x - P.coord a ≤ P.coord r - P.coord x := by
        linarith [P.coord_strictMono hxc]
      simp [hle']
    · exact absurd (Option.some.inj hnear) har

/-- **Section 3.1 Observation (`main.tex:360-362`)**: Every edge added by `mstCrossingM` (in
Step 1 or Step 2) is a minimum-weight bichromatic cut edge for some cut `S` (in fact the unique
`edgeLt`-minimum cut edge). -/
theorem mstCrossing_cut_property {N : ℕ} (P : CollinearBichromatic N) (hboth : P.HasBothColors) :
    ∀ e ∈ (mstCrossingM P).ret, ∃ S : Set (Fin N), IsMinCutEdge P S e.1 e.2 := by
  have hprev := prevOppScanM_spec P
  have hnext := nextOppScanM_spec P
  let prevArr := (prevOppScanM P).ret
  let nextArr := (nextOppScanM P).ret
  let s1 := step1LoopM P prevArr nextArr 0 (Nat.zero_le N) #[] []
  let nearArr := s1.ret.1
  let e1 := s1.ret.2
  let pm := prefMaxLoopM nearArr 0 (Nat.zero_le N) 0 #[]
  let sm := suffMinLoopM nearArr N le_rfl N []
  have hs1 := step1LoopM_spec P prevArr nextArr N 0 (Nat.zero_le N) #[] []
    (Nat.sub_zero N) rfl (fun _ hj => by omega) (fun _ => by simp)
  have hpm := prefMaxLoopM_spec nearArr N 0 (Nat.zero_le N) 0 #[] (Nat.sub_zero N) rfl
    (fun M => by simp) (fun _ hr => by omega)
  have hsm := suffMinLoopM_spec nearArr N le_rfl N [] (by simp)
    (fun M => ⟨fun h => ⟨h, fun i hi => by omega⟩, fun h => h.1⟩) (fun _ h1 h2 => by omega)
  have hsm_arr : ∀ r : ℕ, r < N →
      (r ≤ sm.ret.toArray.getD r 0 ↔ ∀ i : Fin N, r ≤ i.val → r ≤ nearVal nearArr i.val) := by
    intro r hr
    have hlt : r < sm.ret.length := by rw [hsm.1]; exact hr
    have hget : sm.ret.toArray.getD r 0 = sm.ret.getD r 0 := by
      simp [Array.getD, List.getD, hlt]
    rw [hget]; exact hsm.2.1 r hr
  have hs1_cut : ∀ e ∈ e1, ∃ S : Set (Fin N), IsUniqueCutMin P S e.1 e.2 := by
    intro e he
    have heq := (hs1.2.2.1 e).mp he
    obtain ⟨j, hj, hcm⟩ := chooseNearestOpp_spec hboth e.1 (hprev.2.1 e.1) (hnext.2.1 e.1)
    rw [heq] at hj; cases hj; exact ⟨{e.1}, hcm⟩
  have hs2 := step2LoopM_spec hboth prevArr nextArr nearArr pm.ret sm.ret.toArray
    hprev.2.1 hnext.2.1 hs1.2.1 hpm.2.1 hsm_arr N 0 (Nat.zero_le N) e1 (Nat.sub_zero N) hs1_cut
  intro e he
  have he' : e ∈ (step2LoopM P prevArr nextArr pm.ret sm.ret.toArray 0 (Nat.zero_le N) e1).ret := by
    simpa [mstCrossingM, prevArr, nextArr, s1, nearArr, e1, pm, sm] using he
  obtain ⟨S, hcm⟩ := hs2.2.1 e he'
  exact ⟨S, isUniqueCutMin_to_isMinCutEdge hcm⟩

/-- **Theorem `th-stwc` (`main.tex:366-368`)**: For any collinear bichromatic point set `P` with
both colors nonempty (without requiring `|R| = |B|`), `mstCrossingM P` runs in linear time
(`≤ 6 * N` steps in `TimeM ℕ`) and computes a minimum-weight bichromatic spanning tree. -/
theorem mstCrossing_optimum_linearTime {N : ℕ} (P : CollinearBichromatic N)
    (hboth : P.HasBothColors) :
    IsMinBichromaticSpanningTree P (graphOfEdgePairs (mstCrossingM P).ret) ∧
      (mstCrossingM P).time ≤ 6 * N := by
  have hprev := prevOppScanM_spec P
  have hnext := nextOppScanM_spec P
  let prevArr := (prevOppScanM P).ret
  let nextArr := (nextOppScanM P).ret
  let s1 := step1LoopM P prevArr nextArr 0 (Nat.zero_le N) #[] []
  let nearArr := s1.ret.1
  let e1 := s1.ret.2
  let pm := prefMaxLoopM nearArr 0 (Nat.zero_le N) 0 #[]
  let sm := suffMinLoopM nearArr N le_rfl N []
  let s2 := step2LoopM P prevArr nextArr pm.ret sm.ret.toArray 0 (Nat.zero_le N) e1
  have hs1 := step1LoopM_spec P prevArr nextArr N 0 (Nat.zero_le N) #[] []
    (Nat.sub_zero N) rfl (fun _ hj => by omega) (fun _ => by simp)
  have hpm := prefMaxLoopM_spec nearArr N 0 (Nat.zero_le N) 0 #[] (Nat.sub_zero N) rfl
    (fun M => by simp) (fun _ hr => by omega)
  have hsm := suffMinLoopM_spec nearArr N le_rfl N [] (by simp)
    (fun M => ⟨fun h => ⟨h, fun i hi => by omega⟩, fun h => h.1⟩) (fun _ h1 h2 => by omega)
  have hsm_arr : ∀ r : ℕ, r < N →
      (r ≤ sm.ret.toArray.getD r 0 ↔ ∀ i : Fin N, r ≤ i.val → r ≤ nearVal nearArr i.val) := by
    intro r hr
    have hlt : r < sm.ret.length := by rw [hsm.1]; exact hr
    have hget : sm.ret.toArray.getD r 0 = sm.ret.getD r 0 := by
      simp [Array.getD, List.getD, hlt]
    rw [hget]; exact hsm.2.1 r hr
  have hs1_cut : ∀ e ∈ e1, ∃ S : Set (Fin N), IsUniqueCutMin P S e.1 e.2 := by
    intro e he
    have heq := (hs1.2.2.1 e).mp he
    obtain ⟨j, hj, hcm⟩ := chooseNearestOpp_spec hboth e.1 (hprev.2.1 e.1) (hnext.2.1 e.1)
    rw [heq] at hj; cases hj; exact ⟨{e.1}, hcm⟩
  have hs2 := step2LoopM_spec hboth prevArr nextArr nearArr pm.ret sm.ret.toArray
    hprev.2.1 hnext.2.1 hs1.2.1 hpm.2.1 hsm_arr N 0 (Nat.zero_le N) e1 (Nat.sub_zero N) hs1_cut
  have hret_eq : (mstCrossingM P).ret = s2.ret := by
    simp [mstCrossingM, s2, sm, pm, e1, s1, nearArr, prevArr, nextArr]
  have htime_eq : (mstCrossingM P).time =
      (prevOppScanM P).time + (nextOppScanM P).time + s1.time + pm.time + sm.time + s2.time := by
    simp [mstCrossingM, s2, sm, pm, e1, s1, nearArr, prevArr, nextArr, add_assoc]
  refine ⟨?_, ?_⟩
  · rw [hret_eq]
    let T := graphOfEdgePairs s2.ret
    have hcut_T : ∀ ⦃u v : Fin N⦄, T.Adj u v → ∃ S : Set (Fin N), IsUniqueCutMin P S u v := by
      intro u v huv
      obtain ⟨_, p, hp, heq⟩ := (graphOfEdgePairs_adj s2.ret u v).mp huv
      obtain ⟨S, hcm⟩ := hs2.2.1 p hp
      have hcm' := (isUniqueCutMin_iff ..).mp hcm
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨S, hcm⟩
      · refine ⟨S, (isUniqueCutMin_iff ..).mpr ⟨hcm'.1.symm,
          (crossesCut_iff ..).mpr (((crossesCut_iff ..).mp hcm'.2.1).elim Or.inr Or.inl),
          fun a b hab hcr hne => ?_⟩⟩
        rw [Sym2.eq_swap]; exact hcm'.2.2 hab hcr (fun h => hne (h.trans Sym2.eq_swap))
    have hT_le : T ≤ P.bipartiteGraph := fun _ _ huv =>
      let ⟨_, hcm⟩ := hcut_T huv
      ((isUniqueCutMin_iff ..).mp hcm).1
    have hT_adj_of_mem : ∀ {x y : Fin N}, (x, y) ∈ s2.ret → T.Adj x y := by
      intro x y hmem
      obtain ⟨_, hcm⟩ := hs2.2.1 (x, y) hmem
      exact (graphOfEdgePairs_adj s2.ret x y).mpr
        ⟨P.bipartiteGraph.ne_of_adj ((isUniqueCutMin_iff ..).mp hcm).1, (x, y), hmem, rfl⟩
    have hadj_succ : ∀ (k : ℕ) (hk : k + 1 < N), T.Reachable ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      intro k hk
      let u : Fin N := ⟨k, by omega⟩
      let v : Fin N := ⟨k + 1, hk⟩
      by_cases hbd : IsBoundary nearArr k
      · have hstep := hs2.2.2.1 k hk (Nat.zero_le k) hbd
        by_cases hcol : P.color u ≠ P.color v
        · exact (hT_adj_of_mem (hstep.1 hcol)).reachable
        · have hcol_eq : P.color u = P.color v := not_ne_iff.mp hcol
          obtain ⟨b₁, b₂, hb₁, hb₂, hmem⟩ := hstep.2 hcol_eq
          have hb₁_spec : IsPrevOpp P v (some b₁) := by rw [← hb₁]; exact hprev.2.1 v
          have hb₂_spec : IsNextOpp P u (some b₂) := by rw [← hb₂]; exact hnext.2.1 u
          have hb₁_lt_u : b₁ < u :=
            lt_of_le_of_ne (show b₁ ≤ u from Nat.lt_succ_iff.mp hb₁_spec.1) fun heq =>
              hb₁_spec.2.1 (by rw [heq, hcol_eq])
          have hv_lt_b₂ : v < b₂ :=
            lt_of_le_of_ne (show v ≤ b₂ from hb₂_spec.1) fun heq =>
              hb₂_spec.2.1 (by rw [← heq, hcol_eq])
          have hpu : prevArr.getD u.val none = some b₁ :=
            isPrevOpp_unique (hprev.2.1 u) ⟨hb₁_lt_u, by rw [hcol_eq]; exact hb₁_spec.2.1,
              fun w h1 h2 => by
                rw [hcol_eq]; exact hb₁_spec.2.2 w h1 (lt_trans h2 (Nat.lt_succ_self k))⟩
          have hnv : nextArr.getD v.val none = some b₂ :=
            isNextOpp_unique (hnext.2.1 v) ⟨hv_lt_b₂, by rw [← hcol_eq]; exact hb₂_spec.2.1,
              fun w h1 h2 => by
                rw [← hcol_eq]; exact hb₂_spec.2.2 w (lt_trans (Nat.lt_succ_self k) h1) h2⟩
          obtain ⟨ju, hju, _⟩ := chooseNearestOpp_spec hboth u (hprev.2.1 u) (hnext.2.1 u)
          obtain ⟨jv, hjv, _⟩ := chooseNearestOpp_spec hboth v (hprev.2.1 v) (hnext.2.1 v)
          have hju_le : ju.val ≤ k := by
            have h1 := hbd.1 u le_rfl; dsimp only [nearVal] at h1
            rw [hs1.2.1 u, hju] at h1; exact h1
          have hjv_ge : k + 1 ≤ jv.val := by
            have h1 := hbd.2 v le_rfl; dsimp only [nearVal] at h1
            rw [hs1.2.1 v, hjv] at h1; exact h1
          have hju_eq : ju = b₁ := by
            have h1 := hju; rw [hpu, hb₂] at h1
            simp only [chooseNearestOpp] at h1
            classical
            split_ifs at h1
            · exact (Option.some.inj h1).symm
            · have := Option.some.inj h1; subst this
              exact absurd hv_lt_b₂ (by change ¬ k + 1 < b₂.val; omega)
          have hjv_eq : jv = b₂ := by
            have h1 := hjv; rw [hb₁, hnv] at h1
            simp only [chooseNearestOpp] at h1
            classical
            split_ifs at h1
            · have := Option.some.inj h1; subst this
              exact absurd hb₁_lt_u (by change ¬ b₁.val < k; omega)
            · exact (Option.some.inj h1).symm
          have hub₁ : T.Adj u b₁ :=
            hT_adj_of_mem (hs2.1 _ ((hs1.2.2.1 (u, b₁)).mpr (hju_eq ▸ hju)))
          have hvb₂ : T.Adj v b₂ :=
            hT_adj_of_mem (hs2.1 _ ((hs1.2.2.1 (v, b₂)).mpr (hjv_eq ▸ hjv)))
          rcases hmem with hb₁v | hub₂
          · exact hub₁.reachable.trans (hT_adj_of_mem hb₁v).reachable
          · exact (hT_adj_of_mem hub₂).reachable.trans hvb₂.symm.reachable
      · dsimp only [IsBoundary] at hbd
        rw [not_and_or] at hbd
        rcases hbd with hL | hR
        · push Not at hL
          obtain ⟨a, ha_le, hgt⟩ := hL
          obtain ⟨c, hc, _⟩ := chooseNearestOpp_spec hboth a (hprev.2.1 a) (hnext.2.1 a)
          dsimp only [nearVal] at hgt; rw [hs1.2.1 a, hc] at hgt
          have hu_reach : T.Reachable u c := by
            rcases eq_or_lt_of_le (show a ≤ u from ha_le) with heq | hau
            · rw [← heq]
              exact (hT_adj_of_mem (hs2.1 _ ((hs1.2.2.1 (a, c)).mpr hc))).reachable
            · have huc := step1_contiguous_right prevArr nextArr hprev.2.1 hnext.2.1 hau hgt hc
              exact (hT_adj_of_mem (hs2.1 _ ((hs1.2.2.1 (u, c)).mpr huc))).reachable
          have hv_reach : T.Reachable v c := by
            rcases eq_or_lt_of_le (show v ≤ c from hgt) with heq | hvc
            · rw [heq]
            · have hav : a < v := by change a.val < k + 1; omega
              have hvc' := step1_contiguous_right prevArr nextArr hprev.2.1 hnext.2.1 hav hvc hc
              exact (hT_adj_of_mem (hs2.1 _ ((hs1.2.2.1 (v, c)).mpr hvc'))).reachable
          exact hu_reach.trans hv_reach.symm
        · push Not at hR
          obtain ⟨c, hc_ge, hlt_c⟩ := hR
          obtain ⟨a, ha, _⟩ := chooseNearestOpp_spec hboth c (hprev.2.1 c) (hnext.2.1 c)
          dsimp only [nearVal] at hlt_c; rw [hs1.2.1 c, ha] at hlt_c
          have hu_reach : T.Reachable u a := by
            rcases eq_or_lt_of_le (show a ≤ u from Nat.lt_succ_iff.mp hlt_c) with heq | hau
            · rw [heq]
            · have huc : u < c := by change k < c.val; omega
              have hua := step1_contiguous_left prevArr nextArr hprev.2.1 hnext.2.1 hau huc ha
              exact (hT_adj_of_mem (hs2.1 _ ((hs1.2.2.1 (u, a)).mpr hua))).reachable
          have hv_reach : T.Reachable v a := by
            rcases eq_or_lt_of_le (show v ≤ c from hc_ge) with heq | hvc
            · rw [heq]
              exact (hT_adj_of_mem (hs2.1 _ ((hs1.2.2.1 (c, a)).mpr ha))).reachable
            · have hva := step1_contiguous_left prevArr nextArr hprev.2.1 hnext.2.1 hlt_c hvc ha
              exact (hT_adj_of_mem (hs2.1 _ ((hs1.2.2.1 (v, a)).mpr hva))).reachable
          exact hu_reach.trans hv_reach.symm
    have hreach_le : ∀ (d : ℕ) (a b : Fin N), b.val - a.val = d → a ≤ b → T.Reachable a b := by
      intro d
      induction d with
      | zero =>
        intro a b hd _
        have : a = b := Fin.ext (by omega)
        subst this; exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        intro a b hd hab
        have ha1 : a.val + 1 < N := by omega
        exact (hadj_succ a.val ha1).trans
          (ih ⟨a.val + 1, ha1⟩ b (by dsimp only; omega) (by change a.val + 1 ≤ b.val; omega))
    have hconn : T.Connected := by
      obtain ⟨r₀, _⟩ := (P.hasBothColors_iff.mp hboth).1
      have : Nonempty (Fin N) := ⟨r₀⟩
      refine ⟨fun a b => ?_⟩
      rcases le_total a b with hab | hba
      · exact hreach_le (b.val - a.val) a b rfl hab
      · exact (hreach_le (a.val - b.val) b a rfl hba).symm
    exact isMinBichromaticSpanningTree_of_uniqueCutMin hT_le hconn hcut_T
  · have h1 := hprev.2.2
    have h2 := hnext.2.2
    have h3 : s1.time = N - 0 := hs1.2.2.2
    have h4 : pm.time = N - 0 := hpm.2.2
    have h5 : sm.time = N := hsm.2.2
    have h6 : s2.time ≤ N - 0 := hs2.2.2.2
    omega

/-- Non-vacuity witness for Section 3.1 (`th-stwc`): an unbalanced 5-point collinear
configuration (`R(0), R(2), B(3), B(6), R(10)`, `|R| = 3 ≠ 2 = |B|`) satisfies `HasBothColors`
and admits a linear-time minimum-weight bichromatic spanning tree via `mstCrossingM`. -/
theorem mstCrossing_nonvacuity_witness :
    ∃ (P : CollinearBichromatic 5),
      P.HasBothColors ∧ ¬ P.IsBalanced ∧
      IsMinBichromaticSpanningTree P (graphOfEdgePairs (mstCrossingM P).ret) ∧
      (mstCrossingM P).time ≤ 30 := by
  let P : CollinearBichromatic 5 :=
    { coord := fun i => ![0, 2, 3, 6, 10] i
      coord_strictMono := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
      color := fun i => ![.red, .red, .blue, .blue, .red] i }
  have hboth : P.HasBothColors :=
    P.hasBothColors_iff.mpr ⟨⟨0, P.mem_redFinset.mpr rfl⟩, ⟨2, P.mem_blueFinset.mpr rfl⟩⟩
  have hunbal : ¬ P.IsBalanced := by
    intro hb
    have h2 := hb.two_mul_red_eq
    omega
  have hmain := mstCrossing_optimum_linearTime P hboth
  exact ⟨P, hboth, hunbal, hmain.1, hmain.2⟩

end

end Papers.arxiv_1911_08924
