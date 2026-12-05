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

public import Papers.arxiv_1903_09358.CostScalingBcp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# 4-BCP Crossing Queries and Rewinding for `Refine` (Section 3.3)

Implements the 4-BCP crossing-arc query (`queryCrossing`), BCP rewinding (`rewindRefineBcp`),
and dual shift preservation (`shift_preserves_opt_and_reaches`, `main.tex:964-1096`).
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

public section

variable {r n : ℕ}

/-- Pick the minimum-reduced-cost candidate from an optional pair. -/
private noncomputable def pickMinCand {c : Fin r × Fin n → ℝ} (θ : ℝ) (π : NetVertex r n → ℝ)
    (o₁ o₂ : Option (CrossingCand r n)) : Option (CrossingCand r n) :=
  match o₁, o₂ with
  | none, y => y
  | x, none => x
  | some c₁, some c₂ => if c₁.rc c θ π ≤ c₂.rc c θ π then some c₁ else some c₂

private theorem pickMinCand_spec {c : Fin r × Fin n → ℝ} {θ : ℝ} {π : NetVertex r n → ℝ}
    {P : CrossingCand r n → Prop} {o₁ o₂ : Option (CrossingCand r n)}
    (h1 : ∀ x, o₁ = some x → P x) (h2 : ∀ y, o₂ = some y → P y) :
    (∀ z, pickMinCand (c := c) θ π o₁ o₂ = some z → P z) ∧
    (∀ z, pickMinCand (c := c) θ π o₁ o₂ = some z →
      (∀ x, o₁ = some x → z.rc c θ π ≤ x.rc c θ π) ∧
      (∀ y, o₂ = some y → z.rc c θ π ≤ y.rc c θ π)) ∧
    (pickMinCand (c := c) θ π o₁ o₂ = none → o₁ = none ∧ o₂ = none) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [pickMinCand]
    | some y =>
      refine ⟨fun z hz => by cases hz; exact h2 y rfl,
        fun z hz => by
          cases hz
          exact ⟨fun _ h => (by cases h), fun _ h => by cases h; exact le_rfl⟩,
        fun h => by cases h⟩
  | some x =>
    cases o₂ with
    | none =>
      refine ⟨fun z hz => by cases hz; exact h1 x rfl,
        fun z hz => by
          cases hz
          exact ⟨fun _ h => by cases h; exact le_rfl, fun _ h => (by cases h)⟩,
        fun h => by cases h⟩
    | some y =>
      dsimp only [pickMinCand]
      split_ifs with hle
      · refine ⟨fun z hz => by cases hz; exact h1 x rfl,
          fun z hz => by
            cases hz
            exact ⟨fun _ h => by cases h; exact le_rfl, fun _ h => by cases h; exact hle⟩,
          fun h => by cases h⟩
      · refine ⟨fun z hz => by cases hz; exact h2 y rfl,
          fun z hz => by
            cases hz
            exact ⟨fun _ h => by cases h; exact le_of_not_ge hle,
              fun _ h => by cases h; exact le_rfl⟩,
          fun h => by cases h⟩

/-- Pure argmin over a `List` of crossing candidates (models the 3 `O(k)` priority queues for
backward arcs, `s → aliveA \ X`, and `aliveB ∩ X → t`, `main.tex:1015-1024`). -/
private noncomputable def argminCandList (c : Fin r × Fin n → ℝ) (θ : ℝ)
    (π : NetVertex r n → ℝ) : List (CrossingCand r n) → Option (CrossingCand r n)
  | [] => none
  | x :: xs => pickMinCand (c := c) θ π (some x) (argminCandList c θ π xs)

private theorem argminCandList_spec (c : Fin r × Fin n → ℝ) (θ : ℝ) (π : NetVertex r n → ℝ) :
    ∀ (xs : List (CrossingCand r n)),
      (∀ z, argminCandList c θ π xs = some z → z ∈ xs ∧ ∀ y ∈ xs, z.rc c θ π ≤ y.rc c θ π) ∧
      (argminCandList c θ π xs = none → xs = [])
  | [] => ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | x :: xs => by
    obtain ⟨ihS, ihN⟩ := argminCandList_spec c θ π xs
    unfold argminCandList
    obtain ⟨hP, hmin, hnone⟩ := pickMinCand_spec (c := c) (θ := θ) (π := π)
      (P := fun z => z ∈ x :: xs) (o₁ := some x) (o₂ := argminCandList c θ π xs)
      (fun z hz => by cases hz; exact List.mem_cons_self)
      (fun y hy => List.mem_cons_of_mem x (ihS y hy).1)
    refine ⟨fun z hz => ⟨hP z hz, fun y hy => ?_⟩, fun h => by cases (hnone h).1⟩
    rcases List.mem_cons.mp hy with hyx | hys
    · rw [hyx]; exact (hmin z hz).1 x rfl
    · cases hrec : argminCandList c θ π xs with
      | none => rw [ihN hrec] at hys; cases hys
      | some w => exact ((hmin z hz).2 w hrec).trans ((ihS w hrec).2 y hys)

/-- Explicit candidate list for the 3 non-BCP length-1 arc types (`PQ_bwd`, `PQ_sA`, `PQ_Bt`). -/
private noncomputable def explicitCrossingCands (k : ℕ) (f : IntPseudoflow r n)
    (X : Finset (NetVertex r n)) : List (CrossingCand r n) :=
  let bwdSrc : List (CrossingCand r n) :=
    ((List.finRange r).filter fun a =>
      decide (f (.srcToLeft a) = true ∧ .left a ∈ X ∧ .source ∉ X)).map
      fun a => .direct ⟨.srcToLeft a, false⟩
  let bwdBip : List (CrossingCand r n) :=
    ((List.finRange r).flatMap fun a =>
      ((List.finRange n).filter fun b =>
        decide (f (.bip a b) = true ∧ .right b ∈ X ∧ .left a ∉ X)).map
        fun b => .direct ⟨.bip a b, false⟩)
  let bwdSnk : List (CrossingCand r n) :=
    ((List.finRange n).filter fun b =>
      decide (f (.rightToSink b) = true ∧ .sink ∈ X ∧ .right b ∉ X)).map
      fun b => .direct ⟨.rightToSink b, false⟩
  let fwdSA : List (CrossingCand r n) :=
    if .source ∈ X then
      ((List.finRange r).filter fun a =>
        decide (a ∈ aliveA k f ∧ f (.srcToLeft a) = false ∧ .left a ∉ X)).map
        fun a => .direct ⟨.srcToLeft a, true⟩
    else []
  let fwdBT : List (CrossingCand r n) :=
    if .sink ∉ X then
      ((List.finRange n).filter fun b =>
        decide (b ∈ aliveB k f ∧ f (.rightToSink b) = false ∧ .right b ∈ X)).map
        fun b => .direct ⟨.rightToSink b, true⟩
    else []
  bwdSrc ++ bwdBip ++ bwdSnk ++ fwdSA ++ fwdBT

private theorem mem_explicitCrossingCands_valid {k : ℕ} {f : IntPseudoflow r n}
    {X : Finset (NetVertex r n)} {cand : CrossingCand r n}
    (hmem : cand ∈ explicitCrossingCands k f X) : cand.Valid k f X := by
  unfold explicitCrossingCands at hmem
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_finRange,
    true_and, decide_eq_true_eq] at hmem
  rcases hmem with ((((⟨a, ⟨hfa, haX, hsX⟩, rfl⟩ | ⟨a, b, ⟨hfab, hbX, haX⟩, rfl⟩) |
      ⟨b, ⟨hfb, htX, hbX⟩, rfl⟩) | hSA) | hBT)
  · refine ⟨by simp [ResArc.inResidual_eq_ite, hfa], ?_, isAlive_source k f, haX, hsX⟩
    exact fun hd => (hd.2.2.2 (.srcToLeft a) (mem_supp.mpr hfa)).2 rfl
  · refine ⟨by simp [ResArc.inResidual_eq_ite, hfab], ?_, ?_, hbX, haX⟩
    · exact fun hd => (hd.2.2.2 (.bip a b) (mem_supp.mpr hfab)).2 rfl
    · exact fun hd => (hd.2.2.2 (.bip a b) (mem_supp.mpr hfab)).1 rfl
  · refine ⟨by simp [ResArc.inResidual_eq_ite, hfb], isAlive_sink k f, ?_, htX, hbX⟩
    exact fun hd => (hd.2.2.2 (.rightToSink b) (mem_supp.mpr hfb)).1 rfl
  · split_ifs at hSA with hsX
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hSA
      rcases hSA with ⟨a, ⟨haA, hfa, haX⟩, rfl⟩
      exact ⟨by simp [ResArc.inResidual_eq_ite, hfa], isAlive_source k f,
        (mem_aliveA_iff k f a).mp haA, hsX, haX⟩
    · cases hSA
  · split_ifs at hBT with htX
    · cases hBT
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hBT
      rcases hBT with ⟨b, ⟨hbA, hfb, hbX⟩, rfl⟩
      exact ⟨by simp [ResArc.inResidual_eq_ite, hfb], (mem_aliveB_iff k f b).mp hbA,
        isAlive_sink k f, hbX, htX⟩

/-- Query the 4 BCP structures and the 3 explicit `O(k)` priority queues to find the
minimum-reduced-cost alive path leaving `st.X` (`main.tex:1000-1086`). -/
noncomputable def queryCrossing (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f : IntPseudoflow r n) (st : RefineSearchState r n) :
    (multiBcpSpec (Fin 4) c).Client (Option (CrossingCand r n)) := do
  let q0 ← bcpCall (0 : Fin 4) BcpOp.query
  let q1 ← bcpCall (1 : Fin 4) BcpOp.query
  let q2 ← bcpCall (2 : Fin 4) BcpOp.query
  let q3 ← bcpCall (3 : Fin 4) BcpOp.query
  tickSteps (Nat.log 2 (r + n + 2) + 1)
  let π := st.truePot k θ f
  let oExp := argminCandList c θ π (explicitCrossingCands k f st.X)
  let o0 : Option (CrossingCand r n) := q0.map fun p => .direct ⟨.bip p.1 p.2, true⟩
  let o1 : Option (CrossingCand r n) :=
    if .source ∈ st.X then q1.map fun p => .deadLeft p.1 p.2 else none
  let o2 : Option (CrossingCand r n) :=
    if .sink ∉ st.X then q2.map fun p => .deadRight p.1 p.2 else none
  let o3 : Option (CrossingCand r n) :=
    if .source ∈ st.X ∧ .sink ∉ st.X then q3.map fun p => .deadBoth p.1 p.2 else none
  let m0 := pickMinCand (c := c) θ π oExp o0
  let m1 := pickMinCand (c := c) θ π m0 o1
  let m2 := pickMinCand (c := c) θ π m1 o2
  pure (pickMinCand (c := c) θ π m2 o3)

theorem costHoare_queryCrossing {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f : IntPseudoflow r n} {π₀ : NetVertex r n → ℝ} {st : RefineSearchState r n}
    (hinv : RefineSearchInv c k θ f π₀ st)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (RefineSearchBcpAligned k f st)
      (queryCrossing c k θ f st)
      (fun oc s =>
        RefineSearchBcpAligned k f st s ∧
        (∀ cand, oc = some cand →
          cand.Valid k f st.X ∧
          ∀ cand' : CrossingCand r n, cand'.Valid k f st.X →
            cand.rc c θ (st.truePot k θ f) ≤ cand'.rc c θ (st.truePot k θ f)) ∧
        (oc = none → ∀ cand' : CrossingCand r n, ¬cand'.Valid k f st.X))
      (fun _ => 4 * B + (Nat.log 2 (r + n + 2) + 1)) := by
  unfold queryCrossing
  set π := st.truePot k θ f
  -- 4 query calls preserve the BCP state verbatim and return exact `bcpQuery` results
  have hq0 := costHoare_bcpCall (c := c) bcpCharge hB 0 BcpOp.query
    (pre := RefineSearchBcpAligned k f st)
    (post := fun q0 s => RefineSearchBcpAligned k f st s ∧ q0 = bcpQuery c (s 0))
    fun s hs => by simpa [Function.update_eq_self] using ⟨hs, rfl⟩
  refine hq0.bind (next := fun _ _ => 3 * B + (Nat.log 2 (r + n + 2) + 1)) (fun q0 => ?_)
    (fun _ _ _ _ _ => by omega)
  have hq1 := costHoare_bcpCall (c := c) bcpCharge hB 1 BcpOp.query
    (pre := fun s => RefineSearchBcpAligned k f st s ∧ q0 = bcpQuery c (s 0))
    (post := fun q1 s => RefineSearchBcpAligned k f st s ∧
      q0 = bcpQuery c (s 0) ∧ q1 = bcpQuery c (s 1))
    fun s hs => by simpa [Function.update_eq_self] using ⟨hs.1, hs.2, rfl⟩
  refine hq1.bind (next := fun _ _ => 2 * B + (Nat.log 2 (r + n + 2) + 1)) (fun q1 => ?_)
    (fun _ _ _ _ _ => by omega)
  have hq2 := costHoare_bcpCall (c := c) bcpCharge hB 2 BcpOp.query
    (pre := fun s => RefineSearchBcpAligned k f st s ∧
      q0 = bcpQuery c (s 0) ∧ q1 = bcpQuery c (s 1))
    (post := fun q2 s => RefineSearchBcpAligned k f st s ∧
      q0 = bcpQuery c (s 0) ∧ q1 = bcpQuery c (s 1) ∧ q2 = bcpQuery c (s 2))
    fun s hs => by simpa [Function.update_eq_self] using ⟨hs.1, hs.2.1, hs.2.2, rfl⟩
  refine hq2.bind (next := fun _ _ => B + (Nat.log 2 (r + n + 2) + 1)) (fun q2 => ?_)
    (fun _ _ _ _ _ => by omega)
  have hq3 := costHoare_bcpCall (c := c) bcpCharge hB 3 BcpOp.query
    (pre := fun s => RefineSearchBcpAligned k f st s ∧
      q0 = bcpQuery c (s 0) ∧ q1 = bcpQuery c (s 1) ∧ q2 = bcpQuery c (s 2))
    (post := fun q3 s => RefineSearchBcpAligned k f st s ∧
      q0 = bcpQuery c (s 0) ∧ q1 = bcpQuery c (s 1) ∧ q2 = bcpQuery c (s 2) ∧
      q3 = bcpQuery c (s 3))
    fun s hs => by simpa [Function.update_eq_self] using ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, rfl⟩
  refine hq3.bind (next := fun _ _ => Nat.log 2 (r + n + 2) + 1) (fun q3 => ?_)
    (fun _ _ _ _ _ => by omega)
  have htick := costHoare_tickSteps (c := c) bcpCharge
    (fun s => RefineSearchBcpAligned k f st s ∧
      q0 = bcpQuery c (s 0) ∧ q1 = bcpQuery c (s 1) ∧ q2 = bcpQuery c (s 2) ∧
      q3 = bcpQuery c (s 3)) (Nat.log 2 (r + n + 2) + 1)
  refine htick.bind (fun _ => StateTransitionSpec.CostHoare.pure _ fun s
      ⟨hal, h0, h1, h2, h3⟩ => ?_) (fun _ _ _ _ _ => le_rfl)
  -- Establish validity and minimality across all 5 candidate sources (`oExp`, `o0`..`o3`)
  set oExp := argminCandList c θ π (explicitCrossingCands k f st.X)
  set o0 : Option (CrossingCand r n) := q0.map fun p => .direct ⟨.bip p.1 p.2, true⟩
  set o1 : Option (CrossingCand r n) :=
    if .source ∈ st.X then q1.map fun p => .deadLeft p.1 p.2 else none
  set o2 : Option (CrossingCand r n) :=
    if .sink ∉ st.X then q2.map fun p => .deadRight p.1 p.2 else none
  set o3 : Option (CrossingCand r n) :=
    if .source ∈ st.X ∧ .sink ∉ st.X then q3.map fun p => .deadBoth p.1 p.2 else none
  have hExp_val : ∀ x, oExp = some x → x.Valid k f st.X := fun x hx =>
    mem_explicitCrossingCands_valid ((argminCandList_spec c θ π _).1 x hx).1
  have h0_val : ∀ x, o0 = some x → x.Valid k f st.X := by
    intro x hx
    cases hq : q0 with
    | none => simp [o0, hq] at hx
    | some p =>
      simp only [o0, hq, Option.map_some, Option.some.injEq] at hx
      subst hx
      have hmem := bcpQuery_some_mem (h0.symm.trans hq)
      rw [hal.act0A, hal.act0B] at hmem
      obtain ⟨haA, haX⟩ := Finset.mem_filter.mp hmem.1
      obtain ⟨hbA, hbX⟩ := Finset.mem_filter.mp hmem.2
      have hidle : f (.bip p.1 p.2) = false :=
        Bool.eq_false_iff.mpr fun h => hbX (hinv.bipClosed p.1 p.2 h haX)
      exact ⟨by simp [ResArc.inResidual_eq_ite, hidle], (mem_aliveA_iff k f p.1).mp haA,
        (mem_aliveB_iff k f p.2).mp hbA, haX, hbX⟩
  have h1_val : ∀ x, o1 = some x → x.Valid k f st.X := by
    intro x hx
    simp only [o1] at hx
    split_ifs at hx with hsX
    cases hq : q1 with
    | none => simp [hq] at hx
    | some p =>
      simp only [hq, Option.map_some, Option.some.injEq] at hx
      subst hx
      have hmem := bcpQuery_some_mem (h1.symm.trans hq)
      rw [hal.act1A, hal.act1B] at hmem
      obtain ⟨hbA, hbX⟩ := Finset.mem_filter.mp hmem.2
      exact ⟨hsX, hmem.1, hbA, hbX⟩
  have h2_val : ∀ x, o2 = some x → x.Valid k f st.X := by
    intro x hx
    simp only [o2] at hx
    split_ifs at hx with htX
    cases hq : q2 with
    | none => simp [hq] at hx
    | some p =>
      simp only [hq, Option.map_some, Option.some.injEq] at hx
      subst hx
      have hmem := bcpQuery_some_mem (h2.symm.trans hq)
      rw [hal.act2A, hal.act2B] at hmem
      obtain ⟨haA, haX⟩ := Finset.mem_filter.mp hmem.1
      exact ⟨haA, haX, hmem.2, htX⟩
  have h3_val : ∀ x, o3 = some x → x.Valid k f st.X := by
    intro x hx
    simp only [o3] at hx
    split_ifs at hx with hst
    cases hq : q3 with
    | none => simp [hq] at hx
    | some p =>
      simp only [hq, Option.map_some, Option.some.injEq] at hx
      subst hx
      have hmem := bcpQuery_some_mem (h3.symm.trans hq)
      rw [hal.act3A, hal.act3B] at hmem
      exact ⟨hst.1, hmem.1, hmem.2, hst.2⟩
  -- Chain `pickMinCand_spec` across `m0`, `m1`, `m2`, `m3`
  obtain ⟨hm0_val, hm0_min, hm0_none⟩ :=
    pickMinCand_spec (c := c) (θ := θ) (π := π) hExp_val h0_val
  obtain ⟨hm1_val, hm1_min, hm1_none⟩ :=
    pickMinCand_spec (c := c) (θ := θ) (π := π) hm0_val h1_val
  obtain ⟨hm2_val, hm2_min, hm2_none⟩ :=
    pickMinCand_spec (c := c) (θ := θ) (π := π) hm1_val h2_val
  obtain ⟨hm3_val, hm3_min, hm3_none⟩ :=
    pickMinCand_spec (c := c) (θ := θ) (π := π) hm2_val h3_val
  -- Helper: any valid `cand'` is dominated by one of `oExp`, `o0`, `o1`, `o2`, `o3`
  have hdom : ∀ cand' : CrossingCand r n, cand'.Valid k f st.X →
      (∃ x, oExp = some x ∧ x.rc c θ π ≤ cand'.rc c θ π) ∨
      (∃ x, o0 = some x ∧ x.rc c θ π ≤ cand'.rc c θ π) ∨
      (∃ x, o1 = some x ∧ x.rc c θ π ≤ cand'.rc c θ π) ∨
      (∃ x, o2 = some x ∧ x.rc c θ π ≤ cand'.rc c θ π) ∨
      (∃ x, o3 = some x ∧ x.rc c θ π ≤ cand'.rc c θ π) := by
    intro cand' hv
    cases cand' with
    | direct e =>
      rcases e with ⟨arc, fwd⟩
      cases fwd
      · left
        have hmem : CrossingCand.direct ⟨arc, false⟩ ∈ explicitCrossingCands k f st.X := by
          have hfa : f arc = true := by simpa [ResArc.inResidual_eq_ite] using hv.1
          cases arc with
          | srcToLeft a =>
            unfold explicitCrossingCands
            simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq]
            left; left; left; left; exact ⟨a, ⟨hfa, hv.2.2.2.1, hv.2.2.2.2⟩, rfl⟩
          | bip a b =>
            unfold explicitCrossingCands
            simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
              List.mem_finRange, true_and, decide_eq_true_eq]
            left; left; left; right; exact ⟨a, b, ⟨hfa, hv.2.2.2.1, hv.2.2.2.2⟩, rfl⟩
          | rightToSink b =>
            unfold explicitCrossingCands
            simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq]
            left; left; right; exact ⟨b, ⟨hfa, hv.2.2.2.1, hv.2.2.2.2⟩, rfl⟩
        cases ho : oExp with
        | none =>
          have hnil := (argminCandList_spec c θ π _).2 ho
          rw [hnil] at hmem; cases hmem
        | some x => exact ⟨x, rfl, ((argminCandList_spec c θ π _).1 x ho).2 _ hmem⟩
      · cases arc with
        | srcToLeft a =>
          left
          have hfa : f (.srcToLeft a) = false := by simpa [ResArc.inResidual_eq_ite] using hv.1
          have haA : a ∈ aliveA k f := (mem_aliveA_iff k f a).mpr hv.2.2.1
          have hsX : NetVertex.source ∈ st.X := hv.2.2.2.1
          have hmem :
              CrossingCand.direct ⟨.srcToLeft a, true⟩ ∈ explicitCrossingCands k f st.X := by
            unfold explicitCrossingCands
            simp only [List.mem_append]
            left; right
            split_ifs
            simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            exact ⟨a, ⟨haA, hfa, hv.2.2.2.2⟩, rfl⟩
          cases ho : oExp with
          | none =>
            have hnil := (argminCandList_spec c θ π _).2 ho
            rw [hnil] at hmem; cases hmem
          | some x => exact ⟨x, rfl, ((argminCandList_spec c θ π _).1 x ho).2 _ hmem⟩
        | rightToSink b =>
          left
          have hfb : f (.rightToSink b) = false := by simpa [ResArc.inResidual_eq_ite] using hv.1
          have hbA : b ∈ aliveB k f := (mem_aliveB_iff k f b).mpr hv.2.1
          have htX : NetVertex.sink ∉ st.X := hv.2.2.2.2
          have hmem :
              CrossingCand.direct ⟨.rightToSink b, true⟩ ∈ explicitCrossingCands k f st.X := by
            unfold explicitCrossingCands
            simp only [List.mem_append]
            right
            split_ifs
            simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            exact ⟨b, ⟨hbA, hfb, hv.2.2.2.1⟩, rfl⟩
          cases ho : oExp with
          | none =>
            have hnil := (argminCandList_spec c θ π _).2 ho
            rw [hnil] at hmem; cases hmem
          | some x => exact ⟨x, rfl, ((argminCandList_spec c θ π _).1 x ho).2 _ hmem⟩
        | bip a b =>
          right; left
          have haM : a ∈ (s 0).activeA := by
            rw [hal.act0A]
            exact Finset.mem_filter.mpr ⟨(mem_aliveA_iff k f a).mpr hv.2.1, hv.2.2.2.1⟩
          have hbM : b ∈ (s 0).activeB := by
            rw [hal.act0B]
            exact Finset.mem_filter.mpr ⟨(mem_aliveB_iff k f b).mpr hv.2.2.1, hv.2.2.2.2⟩
          cases hq : q0 with
          | none =>
            have hem := (bcpQuery_eq_none_iff c (s 0)).mp (h0.symm.trans hq)
            rcases hem with hA | hB'
            · simp [hA] at haM
            · simp [hB'] at hbM
          | some p =>
            refine ⟨.direct ⟨.bip p.1 p.2, true⟩, by simp [o0, hq], ?_⟩
            have hminp := bcpQuery_some_min (h0.symm.trans hq) haM hbM
            have hpm := bcpQuery_some_mem (h0.symm.trans hq)
            rw [hal.act0A, hal.act0B] at hpm
            obtain ⟨hpA, hpAX⟩ := Finset.mem_filter.mp hpm.1
            obtain ⟨hpB, hpBX⟩ := Finset.mem_filter.mp hpm.2
            have hw1 := hal.wt0A p.1 (Finset.mem_filter.mpr ⟨hpA, hpAX⟩)
            have hw2 := hal.wt0B p.2 (Finset.mem_filter.mpr ⟨hpB, hpBX⟩)
            have hw3 := hal.wt0A a (hal.act0A ▸ haM)
            have hw4 := hal.wt0B b (hal.act0B ▸ hbM)
            simp only [bcpPairCost_eq, hw1, hw2, hw3, hw4] at hminp
            have haAl : IsAlive k f (.left a) := hv.2.1
            have hbAl : IsAlive k f (.right b) := hv.2.2.1
            have haX : NetVertex.left a ∈ st.X := hv.2.2.2.1
            have hbX : NetVertex.right b ∉ st.X := hv.2.2.2.2
            simp only [CrossingCand.rc_direct, ResArc.reducedCost_mk_true,
              NetArc.reducedCost_bip, π]
            rw [st.truePot_alive ((mem_aliveA_iff k f p.1).mp hpA),
              st.truePot_alive ((mem_aliveB_iff k f p.2).mp hpB),
              st.truePot_alive haAl, st.truePot_alive hbAl]
            simp only [hpAX, hpBX, haX, hbX, ↓reduceIte]
            linarith
    | deadLeft a b =>
      right; right; left
      have haM : a ∈ (s 1).activeA := hal.act1A.symm ▸ hv.2.1
      have hbM : b ∈ (s 1).activeB := by
        rw [hal.act1B]; exact Finset.mem_filter.mpr ⟨hv.2.2.1, hv.2.2.2⟩
      cases hq : q1 with
      | none =>
        have hem := (bcpQuery_eq_none_iff c (s 1)).mp (h1.symm.trans hq)
        rcases hem with hA | hB'
        · simp [hA] at haM
        · simp [hB'] at hbM
      | some p =>
        refine ⟨.deadLeft p.1 p.2, by simp [o1, hv.1, hq], ?_⟩
        have hminp := bcpQuery_some_min (h1.symm.trans hq) haM hbM
        have hpm := bcpQuery_some_mem (h1.symm.trans hq)
        rw [hal.act1A, hal.act1B] at hpm
        obtain ⟨hpB, hpBX⟩ := Finset.mem_filter.mp hpm.2
        have hw1 := hal.wt1A p.1 hpm.1
        have hw2 := hal.wt1B p.2 (Finset.mem_filter.mpr ⟨hpB, hpBX⟩)
        have hw3 := hal.wt1A a hv.2.1
        have hw4 := hal.wt1B b (hal.act1B ▸ hbM)
        simp only [bcpPairCost_eq, hw1, hw2, hw3, hw4] at hminp
        simp only [CrossingCand.rc_deadLeft, π]
        rw [st.truePot_alive ((mem_aliveB_iff k f p.2).mp hpB),
          st.truePot_alive ((mem_aliveB_iff k f b).mp hv.2.2.1)]
        simp only [hpBX, hv.2.2.2, ↓reduceIte]
        linarith
    | deadRight a b =>
      right; right; right; left
      have haM : a ∈ (s 2).activeA := by
        rw [hal.act2A]; exact Finset.mem_filter.mpr ⟨hv.1, hv.2.1⟩
      have hbM : b ∈ (s 2).activeB := hal.act2B.symm ▸ hv.2.2.1
      cases hq : q2 with
      | none =>
        have hem := (bcpQuery_eq_none_iff c (s 2)).mp (h2.symm.trans hq)
        rcases hem with hA | hB'
        · simp [hA] at haM
        · simp [hB'] at hbM
      | some p =>
        refine ⟨.deadRight p.1 p.2, by simp [o2, hv.2.2.2, hq], ?_⟩
        have hminp := bcpQuery_some_min (h2.symm.trans hq) haM hbM
        have hpm := bcpQuery_some_mem (h2.symm.trans hq)
        rw [hal.act2A, hal.act2B] at hpm
        obtain ⟨hpA, hpAX⟩ := Finset.mem_filter.mp hpm.1
        have hw1 := hal.wt2A p.1 (Finset.mem_filter.mpr ⟨hpA, hpAX⟩)
        have hw2 := hal.wt2B p.2 hpm.2
        have hw3 := hal.wt2A a (hal.act2A ▸ haM)
        have hw4 := hal.wt2B b hv.2.2.1
        simp only [bcpPairCost_eq, hw1, hw2, hw3, hw4] at hminp
        simp only [CrossingCand.rc_deadRight, π]
        rw [st.truePot_alive ((mem_aliveA_iff k f p.1).mp hpA),
          st.truePot_alive ((mem_aliveA_iff k f a).mp hv.1)]
        simp only [hpAX, hv.2.1, ↓reduceIte]
        linarith
    | deadBoth a b =>
      right; right; right; right
      have haM : a ∈ (s 3).activeA := hal.act3A.symm ▸ hv.2.1
      have hbM : b ∈ (s 3).activeB := hal.act3B.symm ▸ hv.2.2.1
      cases hq : q3 with
      | none =>
        have hem := (bcpQuery_eq_none_iff c (s 3)).mp (h3.symm.trans hq)
        rcases hem with hA | hB'
        · simp [hA] at haM
        · simp [hB'] at hbM
      | some p =>
        refine ⟨.deadBoth p.1 p.2, by simp [o3, hv.1, hv.2.2.2, hq], ?_⟩
        have hminp := bcpQuery_some_min (h3.symm.trans hq) haM hbM
        have hpm := bcpQuery_some_mem (h3.symm.trans hq)
        rw [hal.act3A, hal.act3B] at hpm
        have hw1 := hal.wt3A p.1 hpm.1
        have hw2 := hal.wt3B p.2 hpm.2
        have hw3 := hal.wt3A a hv.2.1
        have hw4 := hal.wt3B b hv.2.2.1
        simp only [bcpPairCost_eq, hw1, hw2, hw3, hw4] at hminp
        simp only [CrossingCand.rc_deadBoth]
        linarith
  refine ⟨hal, fun cand hcand => ⟨hm3_val cand hcand, fun cand' hv' => ?_⟩,
    fun hnone cand' hv' => ?_⟩
  · -- Transitivity of the 4 `pickMinCand` comparisons
    set m0 := pickMinCand (c := c) θ π oExp o0
    set m1 := pickMinCand (c := c) θ π m0 o1
    set m2 := pickMinCand (c := c) θ π m1 o2
    have hle_oExp : ∀ x, oExp = some x → cand.rc c θ π ≤ x.rc c θ π := fun x hx => by
      cases hm0 : m0 with
      | none => exact absurd (hm0_none hm0).1 (by simp [hx])
      | some c0 =>
        cases hm1 : m1 with
        | none => exact absurd (hm1_none hm1).1 (by simp [hm0])
        | some c1 =>
          cases hm2 : m2 with
          | none => exact absurd (hm2_none hm2).1 (by simp [hm1])
          | some c2 =>
            exact ((hm3_min cand hcand).1 c2 hm2).trans
              (((hm2_min c2 hm2).1 c1 hm1).trans
                (((hm1_min c1 hm1).1 c0 hm0).trans ((hm0_min c0 hm0).1 x hx)))
    have hle_o0 : ∀ x, o0 = some x → cand.rc c θ π ≤ x.rc c θ π := fun x hx => by
      cases hm0 : m0 with
      | none => exact absurd (hm0_none hm0).2 (by simp [hx])
      | some c0 =>
        cases hm1 : m1 with
        | none => exact absurd (hm1_none hm1).1 (by simp [hm0])
        | some c1 =>
          cases hm2 : m2 with
          | none => exact absurd (hm2_none hm2).1 (by simp [hm1])
          | some c2 =>
            exact ((hm3_min cand hcand).1 c2 hm2).trans
              (((hm2_min c2 hm2).1 c1 hm1).trans
                (((hm1_min c1 hm1).1 c0 hm0).trans ((hm0_min c0 hm0).2 x hx)))
    have hle_o1 : ∀ x, o1 = some x → cand.rc c θ π ≤ x.rc c θ π := fun x hx => by
      cases hm1 : m1 with
      | none => exact absurd (hm1_none hm1).2 (by simp [hx])
      | some c1 =>
        cases hm2 : m2 with
        | none => exact absurd (hm2_none hm2).1 (by simp [hm1])
        | some c2 =>
          exact ((hm3_min cand hcand).1 c2 hm2).trans
            (((hm2_min c2 hm2).1 c1 hm1).trans ((hm1_min c1 hm1).2 x hx))
    have hle_o2 : ∀ x, o2 = some x → cand.rc c θ π ≤ x.rc c θ π := fun x hx => by
      cases hm2 : m2 with
      | none => exact absurd (hm2_none hm2).2 (by simp [hx])
      | some c2 => exact ((hm3_min cand hcand).1 c2 hm2).trans ((hm2_min c2 hm2).2 x hx)
    have hle_o3 : ∀ x, o3 = some x → cand.rc c θ π ≤ x.rc c θ π := fun x hx =>
      (hm3_min cand hcand).2 x hx
    rcases hdom cand' hv' with ⟨x, hx, hle⟩ | ⟨x, hx, hle⟩ | ⟨x, hx, hle⟩ | ⟨x, hx, hle⟩ |
        ⟨x, hx, hle⟩
    · exact (hle_oExp x hx).trans hle
    · exact (hle_o0 x hx).trans hle
    · exact (hle_o1 x hx).trans hle
    · exact (hle_o2 x hx).trans hle
    · exact (hle_o3 x hx).trans hle
  · obtain ⟨hm2n, ho3n⟩ := hm3_none hnone
    obtain ⟨hm1n, ho2n⟩ := hm2_none hm2n
    obtain ⟨hm0n, ho1n⟩ := hm1_none hm1n
    obtain ⟨hoEn, ho0n⟩ := hm0_none hm0n
    rcases hdom cand' hv' with ⟨x, hx, _⟩ | ⟨x, hx, _⟩ | ⟨x, hx, _⟩ | ⟨x, hx, _⟩ | ⟨x, hx, _⟩
    · rw [hoEn] at hx; cases hx
    · rw [ho0n] at hx; cases hx
    · rw [ho1n] at hx; cases hx
    · rw [ho2n] at hx; cases hx
    · rw [ho3n] at hx; cases hx

/-- Rewind the 4 BCPs after Hungarian search: remove `visitedA` from BCP 0 & 2, reinsert
`visitedB` into BCP 0 & 1 with their updated potentials, and update `excA` weights in BCP 0 & 2.
Total cost: `≤ 2 * (|visitedA| + |visitedB| + |excA|) * B = O(k * B)`. -/
noncomputable def rewindRefineBcp (c : Fin r × Fin n → ℝ) (k : ℕ) (f : IntPseudoflow r n)
    (st : RefineSearchState r n) (π_final : NetVertex r n → ℝ) :
    (multiBcpSpec (Fin 4) c).Client Unit := do
  let xsExc := (List.finRange r).filter fun a => decide (a ∈ excA k f)
  deleteListA (0 : Fin 4) st.visitedA
  deleteListA (2 : Fin 4) st.visitedA
  insertListB (0 : Fin 4) (fun b => π_final (.right b)) st.visitedB
  insertListB (1 : Fin 4) (fun b => π_final (.right b)) st.visitedB
  insertListA (0 : Fin 4) (fun a => π_final (.left a)) xsExc
  insertListA (2 : Fin 4) (fun a => π_final (.left a)) xsExc

theorem costHoare_rewindRefineBcp {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f : IntPseudoflow r n} {π₀ : NetVertex r n → ℝ} {st : RefineSearchState r n}
    (hinv : RefineSearchInv c k θ f π₀ st) (Δ : ℝ)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    let st₁ := { st with δ := st.δ + Δ }
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (RefineSearchBcpAligned k f st)
      (rewindRefineBcp c k f st (st₁.truePot k θ f))
      (fun _ s => RefineBcpAligned k f (st₁.truePot k θ f) s)
      (fun _ => 2 * B * (st.visitedA.length + st.visitedB.length + (excA k f).card)) := by
  dsimp only
  set st₁ := { st with δ := st.δ + Δ }
  set π₁ := st₁.truePot k θ f
  set xsExc := (List.finRange r).filter fun a => decide (a ∈ excA k f)
  have hxs_set : xsExc.toFinset = excA k f := by ext a; simp [xsExc]
  have hxs_mem : ∀ a, a ∈ xsExc ↔ a ∈ excA k f := fun a => by simp [xsExc]
  have hxs_len : xsExc.length = (excA k f).card := by
    have hnd : xsExc.Nodup := (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnd, hxs_set]
  have hdiffA : ((aliveA k f).filter (fun a => .left a ∈ st.X)) \ st.visitedA.toFinset =
      excA k f := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset, hinv.visA_iff, mem_excA_iff]
    constructor
    · rintro ⟨⟨haA, haX⟩, hnot⟩
      by_contra hne
      exact hnot ⟨haA, haX, hne⟩
    · intro he
      exact ⟨⟨(mem_aliveA_iff k f a).mpr (isAlive_of_isExcess he), (hinv.exc_in _ he).1⟩,
        fun h => h.2.2 he⟩
  have hunionB : ((aliveB k f).filter (fun b => .right b ∉ st.X)) ∪ st.visitedB.toFinset =
      aliveB k f \ excB k f := by
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, hinv.visB_iff,
      Finset.mem_sdiff, mem_excB_iff]
    constructor
    · rintro (⟨hbA, hbX⟩ | ⟨hbA, _, hne⟩)
      · exact ⟨hbA, fun he => hbX (hinv.exc_in _ he).1⟩
      · exact ⟨hbA, hne⟩
    · rintro ⟨hbA, hne⟩
      by_cases hbX : .right b ∈ st.X
      · exact Or.inr ⟨hbA, hbX, hne⟩
      · exact Or.inl ⟨hbA, hbX⟩
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hall : ∀ s₀, RefineSearchBcpAligned k f st s₀ →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (rewindRefineBcp c k f st π₁)
        (fun _ s => RefineBcpAligned k f π₁ s)
        (fun _ => 2 * B * (st.visitedA.length + st.visitedB.length + (excA k f).card)) := by
    intro s₀ hal0
    unfold rewindRefineBcp
    -- Execute the 6 list ops sequentially via `costHoare_deleteListA`, `costHoare_insertListB`,
    -- `costHoare_insertListA`
    have h1 := costHoare_deleteListA (c := c) bcpCharge hB 0 st.visitedA s₀
    refine h1.bind (next := fun _ _ =>
      B * st.visitedA.length + 2 * B * st.visitedB.length + 2 * B * xsExc.length)
      (fun _ => ?_) (fun _ _ _ _ _ => by rw [hxs_len]; ring_nf; omega)
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    have hstep2 : ∀ s₁,
        ((∀ j, j ≠ 0 → s₁ j = s₀ j) ∧ (s₁ 0).activeA = (s₀ 0).activeA \ st.visitedA.toFinset ∧
          (s₁ 0).activeB = (s₀ 0).activeB ∧ (s₁ 0).weightA = (s₀ 0).weightA ∧
          (s₁ 0).weightB = (s₀ 0).weightB) →
        (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
          (do
            deleteListA (2 : Fin 4) st.visitedA
            insertListB (0 : Fin 4) (fun b => π₁ (.right b)) st.visitedB
            insertListB (1 : Fin 4) (fun b => π₁ (.right b)) st.visitedB
            insertListA (0 : Fin 4) (fun a => π₁ (.left a)) xsExc
            insertListA (2 : Fin 4) (fun a => π₁ (.left a)) xsExc)
          (fun _ s => RefineBcpAligned k f π₁ s)
          (fun _ =>
            B * st.visitedA.length + 2 * B * st.visitedB.length + 2 * B * xsExc.length) := by
      intro s₁ hs₁
      have h2 := costHoare_deleteListA (c := c) bcpCharge hB 2 st.visitedA s₁
      refine h2.bind (next := fun _ _ => 2 * B * st.visitedB.length + 2 * B * xsExc.length)
        (fun _ => ?_) (fun _ _ _ _ _ => by omega)
      rw [StateTransitionSpec.costHoare_iff_ofFn]
      have hstep3 : ∀ s₂,
          ((∀ j, j ≠ 2 → s₂ j = s₁ j) ∧ (s₂ 2).activeA = (s₁ 2).activeA \ st.visitedA.toFinset ∧
            (s₂ 2).activeB = (s₁ 2).activeB ∧ (s₂ 2).weightA = (s₁ 2).weightA ∧
            (s₂ 2).weightB = (s₁ 2).weightB) →
          (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₂)
            (do
              insertListB (0 : Fin 4) (fun b => π₁ (.right b)) st.visitedB
              insertListB (1 : Fin 4) (fun b => π₁ (.right b)) st.visitedB
              insertListA (0 : Fin 4) (fun a => π₁ (.left a)) xsExc
              insertListA (2 : Fin 4) (fun a => π₁ (.left a)) xsExc)
            (fun _ s => RefineBcpAligned k f π₁ s)
            (fun _ => 2 * B * st.visitedB.length + 2 * B * xsExc.length) := by
        intro s₂ hs₂
        have h3 := costHoare_insertListB (c := c) bcpCharge hB 0 (fun b => π₁ (.right b))
          st.visitedB s₂
        refine h3.bind (next := fun _ _ => B * st.visitedB.length + 2 * B * xsExc.length)
          (fun _ => ?_) (fun _ _ _ _ _ => by ring_nf; omega)
        rw [StateTransitionSpec.costHoare_iff_ofFn]
        have hstep4 : ∀ s₃,
            ((∀ j, j ≠ 0 → s₃ j = s₂ j) ∧ (s₃ 0).activeA = (s₂ 0).activeA ∧
              (s₃ 0).activeB = (s₂ 0).activeB ∪ st.visitedB.toFinset ∧
              (s₃ 0).weightA = (s₂ 0).weightA ∧
              (∀ b, (s₃ 0).weightB b =
                if b ∈ st.visitedB then π₁ (.right b) else (s₂ 0).weightB b)) →
            (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₃)
              (do
                insertListB (1 : Fin 4) (fun b => π₁ (.right b)) st.visitedB
                insertListA (0 : Fin 4) (fun a => π₁ (.left a)) xsExc
                insertListA (2 : Fin 4) (fun a => π₁ (.left a)) xsExc)
              (fun _ s => RefineBcpAligned k f π₁ s)
              (fun _ => B * st.visitedB.length + 2 * B * xsExc.length) := by
          intro s₃ hs₃
          have h4 := costHoare_insertListB (c := c) bcpCharge hB 1 (fun b => π₁ (.right b))
            st.visitedB s₃
          refine h4.bind (next := fun _ _ => 2 * B * xsExc.length)
            (fun _ => ?_) (fun _ _ _ _ _ => by omega)
          rw [StateTransitionSpec.costHoare_iff_ofFn]
          have hstep5 : ∀ s₄,
              ((∀ j, j ≠ 1 → s₄ j = s₃ j) ∧ (s₄ 1).activeA = (s₃ 1).activeA ∧
                (s₄ 1).activeB = (s₃ 1).activeB ∪ st.visitedB.toFinset ∧
                (s₄ 1).weightA = (s₃ 1).weightA ∧
                (∀ b, (s₄ 1).weightB b =
                  if b ∈ st.visitedB then π₁ (.right b) else (s₃ 1).weightB b)) →
              (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₄)
                (do
                  insertListA (0 : Fin 4) (fun a => π₁ (.left a)) xsExc
                  insertListA (2 : Fin 4) (fun a => π₁ (.left a)) xsExc)
                (fun _ s => RefineBcpAligned k f π₁ s)
                (fun _ => 2 * B * xsExc.length) := by
            intro s₄ hs₄
            have h5 := costHoare_insertListA (c := c) bcpCharge hB 0 (fun a => π₁ (.left a))
              xsExc s₄
            refine h5.bind (next := fun _ _ => B * xsExc.length)
              (fun _ => ?_) (fun _ _ _ _ _ => by ring_nf; omega)
            rw [StateTransitionSpec.costHoare_iff_ofFn]
            have hstep6 : ∀ s₅,
                ((∀ j, j ≠ 0 → s₅ j = s₄ j) ∧ (s₅ 0).activeA = (s₄ 0).activeA ∪ xsExc.toFinset ∧
                  (s₅ 0).activeB = (s₄ 0).activeB ∧
                  (∀ a, (s₅ 0).weightA a =
                    if a ∈ xsExc then π₁ (.left a) else (s₄ 0).weightA a) ∧
                  (s₅ 0).weightB = (s₄ 0).weightB) →
                (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₅)
                  (insertListA (2 : Fin 4) (fun a => π₁ (.left a)) xsExc)
                  (fun _ s => RefineBcpAligned k f π₁ s)
                  (fun _ => B * xsExc.length) := by
              intro s₅ hs₅
              have h6 := costHoare_insertListA (c := c) bcpCharge hB 2 (fun a => π₁ (.left a))
                xsExc s₅
              refine h6.consequence (fun _ h => h) (fun _ s₆ hs₆ => ?_) (fun _ _ => le_rfl)
              -- Verify all 16 fields of `RefineBcpAligned k f π₁ s₆`
              have h0_eq : s₆ 0 = s₅ 0 := hs₆.1 0 (by decide)
              have h1_eq : s₆ 1 = s₄ 1 := (hs₆.1 1 (by decide)).trans (hs₅.1 1 (by decide))
              have h3_eq : s₆ 3 = s₀ 3 :=
                (hs₆.1 3 (by decide)).trans ((hs₅.1 3 (by decide)).trans
                  ((hs₄.1 3 (by decide)).trans ((hs₃.1 3 (by decide)).trans
                    ((hs₂.1 3 (by decide)).trans (hs₁.1 3 (by decide))))))
              have hs₄0 : s₄ 0 = s₃ 0 := hs₄.1 0 (by decide)
              have hs₂0 : s₂ 0 = s₁ 0 := hs₂.1 0 (by decide)
              have hs₃1 : s₃ 1 = s₀ 1 :=
                (hs₃.1 1 (by decide)).trans ((hs₂.1 1 (by decide)).trans (hs₁.1 1 (by decide)))
              have hs₅2 : s₅ 2 = s₂ 2 :=
                (hs₅.1 2 (by decide)).trans ((hs₄.1 2 (by decide)).trans (hs₃.1 2 (by decide)))
              have hs₁2 : s₁ 2 = s₀ 2 := hs₁.1 2 (by decide)
              have hwb : ∀ b ∈ aliveB k f \ excB k f,
                  (if b ∈ st.visitedB then π₁ (.right b) else (s₀ 0).weightB b) =
                    π₁ (.right b) := by
                intro b hb
                by_cases hbv : b ∈ st.visitedB
                · simp [hbv]
                · simp only [hbv, ↓reduceIte]
                  obtain ⟨hbA, hbne⟩ := Finset.mem_sdiff.mp hb
                  have hbX : .right b ∉ st.X := fun hm =>
                    hbv ((hinv.visB_iff b).mpr
                      ⟨hbA, hm, fun h => hbne ((mem_excB_iff k f b).mpr h)⟩)
                  have hbm : b ∈ (aliveB k f).filter (fun b => .right b ∉ st.X) :=
                    Finset.mem_filter.mpr ⟨hbA, hbX⟩
                  rw [hal0.wt0B b hbm]
                  have hpi : π₁ (.right b) = st.stored (.right b) := by
                    simp only [π₁]
                    rw [st₁.truePot_alive ((mem_aliveB_iff k f b).mp hbA)]
                    simp [st₁, hbX]
                  exact hpi.symm
              have hwb1 : ∀ b ∈ aliveB k f \ excB k f,
                  (if b ∈ st.visitedB then π₁ (.right b) else (s₀ 1).weightB b) =
                    π₁ (.right b) := by
                intro b hb
                by_cases hbv : b ∈ st.visitedB
                · simp [hbv]
                · simp only [hbv, ↓reduceIte]
                  obtain ⟨hbA, hbne⟩ := Finset.mem_sdiff.mp hb
                  have hbX : .right b ∉ st.X := fun hm =>
                    hbv ((hinv.visB_iff b).mpr
                      ⟨hbA, hm, fun h => hbne ((mem_excB_iff k f b).mpr h)⟩)
                  have hbm : b ∈ (aliveB k f).filter (fun b => .right b ∉ st.X) :=
                    Finset.mem_filter.mpr ⟨hbA, hbX⟩
                  rw [hal0.wt1B b hbm]
                  have hpi : π₁ (.right b) = st.stored (.right b) := by
                    simp only [π₁]
                    rw [st₁.truePot_alive ((mem_aliveB_iff k f b).mp hbA)]
                    simp [st₁, hbX]
                  exact hpi.symm
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [h0_eq, hs₅.2.1, hs₄0, hs₃.2.1, hs₂0, hs₁.2.1, hal0.act0A, hdiffA, hxs_set,
                  Finset.union_idempotent]
              · rw [h0_eq, hs₅.2.2.1, hs₄0, hs₃.2.2.1, hs₂0, hs₁.2.2.1, hal0.act0B, hunionB]
              · intro a ha; rw [h0_eq, hs₅.2.2.2.1 a]; simp [(hxs_mem a).mpr ha]
              · intro b hb; rw [h0_eq, hs₅.2.2.2.2, hs₄0, hs₃.2.2.2.2 b, hs₂0, hs₁.2.2.2.2]
                exact hwb b hb
              · rw [h1_eq, hs₄.2.1, hs₃1, hal0.act1A]
              · rw [h1_eq, hs₄.2.2.1, hs₃1, hal0.act1B, hunionB]
              · intro a ha; rw [h1_eq, hs₄.2.2.2.1, hs₃1]; exact hal0.wt1A a ha
              · intro b hb; rw [h1_eq, hs₄.2.2.2.2 b, hs₃1]; exact hwb1 b hb
              · rw [hs₆.2.1, hs₅2, hs₂.2.1, hs₁2, hal0.act2A, hdiffA, hxs_set,
                  Finset.union_idempotent]
              · rw [hs₆.2.2.1, hs₅2, hs₂.2.2.1, hs₁2, hal0.act2B]
              · intro a ha; rw [hs₆.2.2.2.1 a]; simp [(hxs_mem a).mpr ha]
              · intro b hb; rw [hs₆.2.2.2.2, hs₅2, hs₂.2.2.2.2, hs₁2]; exact hal0.wt2B b hb
              · rw [h3_eq]; exact hal0.act3A
              · rw [h3_eq]; exact hal0.act3B
              · intro a ha; rw [h3_eq]; exact hal0.wt3A a ha
              · intro b hb; rw [h3_eq]; exact hal0.wt3B b hb
            refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₅ hs₅ =>
              ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
                ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep6 s₅ hs₅)).1) s₅ rfl,
              fun s₅ hs₅ =>
                ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep6 s₅ hs₅)).2 s₅ rfl⟩
          refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₄ hs₄ =>
            ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
              ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep5 s₄ hs₄)).1) s₄ rfl,
            fun s₄ hs₄ =>
              ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep5 s₄ hs₄)).2 s₄ rfl⟩
        refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₃ hs₃ =>
          ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
            ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep4 s₃ hs₃)).1) s₃ rfl,
          fun s₃ hs₃ =>
            ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep4 s₃ hs₃)).2 s₃ rfl⟩
      refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₂ hs₂ =>
        ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
          ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep3 s₂ hs₂)).1) s₂ rfl,
        fun s₂ hs₂ =>
          ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep3 s₂ hs₂)).2 s₂ rfl⟩
    refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
      ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep2 s₁ hs₁)).1) s₁ rfl,
      fun s₁ hs₁ =>
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep2 s₁ hs₁)).2 s₁ rfl⟩
  refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₀ h =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ h)).1) s₀ rfl,
    fun s₀ h => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ h)).2 s₀ rfl⟩

/-- Helper lemma: shifting `st.δ` by `Δ = shiftDelta θ (cand.rc)` preserves `IsThetaOptimal` and
makes `cand.dst` strictly admissibly reachable from an excess node. -/
theorem shift_preserves_opt_and_reaches {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) {f : IntPseudoflow r n} {π₀ : NetVertex r n → ℝ} {st : RefineSearchState r n}
    (hinv : RefineSearchInv c k θ f π₀ st) {cand : CrossingCand r n}
    (hval : cand.Valid k f st.X)
    (hmin : ∀ cand' : CrossingCand r n, cand'.Valid k f st.X →
      cand.rc c θ (st.truePot k θ f) ≤ cand'.rc c θ (st.truePot k θ f)) :
    let Δ := shiftDelta θ (cand.rc c θ (st.truePot k θ f))
    let st₁ := { st with δ := st.δ + Δ }
    IsThetaOptimal c θ f (st₁.truePot k θ f) ∧
    (∀ v ∈ st.X, ∃ u, IsExcess k f u ∧ StrictAdmissibleReach c f (st₁.truePot k θ f) u v) ∧
    (∃ u, IsExcess k f u ∧ StrictAdmissibleReach c f (st₁.truePot k θ f) u cand.dst) := by
  dsimp only
  set rc₀ := cand.rc c θ (st.truePot k θ f)
  set Δ := shiftDelta θ rc₀
  set st₁ := { st with δ := st.δ + Δ }
  have hΔ_nn : 0 ≤ Δ := shiftDelta_nonneg hθ
  have hopt₁ : IsThetaOptimal c θ f (st₁.truePot k θ f) := by
    intro ⟨arc, fwd⟩ hres
    have hbase := hinv.thetaOpt ⟨arc, fwd⟩ hres
    have hsrc_eq := st.truePot_shift k θ f Δ (ResArc.mk arc fwd).src
    have hdst_eq := st.truePot_shift k θ f Δ (ResArc.mk arc fwd).dst
    have hrc_eq : (ResArc.mk arc fwd).reducedCost c (st₁.truePot k θ f) =
        (ResArc.mk arc fwd).reducedCost c (st.truePot k θ f) -
          (if (ResArc.mk arc fwd).src ∈ fullCut k f st.X then Δ else 0) +
          (if (ResArc.mk arc fwd).dst ∈ fullCut k f st.X then Δ else 0) := by
      cases fwd <;>
        simp only [ResArc.reducedCost_eq_ite, ResArc.src_eq_ite, ResArc.dst_eq_ite, ↓reduceIte,
          Bool.false_eq_true, NetArc.reducedCost_eq] at hsrc_eq hdst_eq ⊢ <;>
        rw [hsrc_eq, hdst_eq] <;> split_ifs <;> ring
    rw [hrc_eq]
    by_cases hs : (ResArc.mk arc fwd).src ∈ fullCut k f st.X <;>
      by_cases hd : (ResArc.mk arc fwd).dst ∈ fullCut k f st.X
    · simp only [hs, hd, ↓reduceIte]; linarith
    · simp only [hs, hd, ↓reduceIte]
      obtain ⟨cand', hval', hrc'⟩ :=
        crossingCand_of_crossingArc (st.deadPotStrictInv k θ f) hres hs hd
      have hle : rc₀ ≤ (ResArc.mk arc fwd).reducedCost c (st.truePot k θ f) :=
        hrc' ▸ hmin cand' hval'
      have hrc₀_ge : -θ ≤ rc₀ := by
        -- `cand` corresponds to an actual residual arc, or check directly by cases on `cand`
        cases cand with
        | direct e => exact hinv.thetaOpt e hval.1
        | deadLeft a b =>
          have hda := (mem_deadA_iff k f a).mp hval.2.1
          have hidle : f (.bip a b) = false :=
            Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
          have h1 := hinv.thetaOpt ⟨.bip a b, true⟩ (by simp [ResArc.inResidual_eq_ite, hidle])
          simpa [rc₀, ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
            (st.deadPotStrictInv k θ f).1 a hval.2.1] using h1
        | deadRight a b =>
          have hdb := (mem_deadB_iff k f b).mp hval.2.2.1
          have hidle : f (.bip a b) = false :=
            Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.bip a b) (mem_supp.mpr h)).2 rfl
          have h1 := hinv.thetaOpt ⟨.bip a b, true⟩ (by simp [ResArc.inResidual_eq_ite, hidle])
          simpa [rc₀, ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
            (st.deadPotStrictInv k θ f).2 b hval.2.2.1] using h1
        | deadBoth a b =>
          have hda := (mem_deadA_iff k f a).mp hval.2.1
          have hidle : f (.bip a b) = false :=
            Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
          have h1 := hinv.thetaOpt ⟨.bip a b, true⟩ (by simp [ResArc.inResidual_eq_ite, hidle])
          simpa [rc₀, ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
            (st.deadPotStrictInv k θ f).1 a hval.2.1,
            (st.deadPotStrictInv k θ f).2 b hval.2.2.1] using h1
      linarith [neg_le_sub_shiftDelta hθ hrc₀_ge]
    · simp only [hs, hd, ↓reduceIte]; linarith
    · simp only [hs, hd, ↓reduceIte]; linarith
  -- Shifting `fullCut k f st.X` by `+Δ` only decreases or preserves reduced cost of any arc
  -- staying inside `fullCut`, wait: any path from `u ∈ fullCut` to `v ∈ fullCut`? Wait: a path
  -- inside `N_f` from `u` to `v` might pass through `w ∉ fullCut`? No! Look: we prove the stronger
  -- reachability lemma: if `e` has `e.src ∈ fullCut` and `e.dst ∈ fullCut`, `c_{π₁}(e) = c_π(e)`.
  -- Even better: for ANY `u ∈ X`, the path from `u` to `v ∈ X` only needs vertices in `fullCut`!
  -- Wait: if `u ⇝ v` is ANY strictly admissible path under `π` and `u ∈ fullCut`, could it leave
  -- `fullCut`? If it left `fullCut` at an arc `e`, then `c_π(e) < 0` so `rc₀ < 0` and `Δ = 0`!
  have hreach_shift : ∀ v ∈ st.X,
      ∃ u, IsExcess k f u ∧ StrictAdmissibleReach c f (st₁.truePot k θ f) u v := by
    intro v hv
    obtain ⟨u, hu, hru⟩ := hinv.reach v hv
    refine ⟨u, hu, ?_⟩
    by_cases hneg : rc₀ < 0
    · have hΔ0 : Δ = 0 := shiftDelta_of_neg hneg
      have hst_eq : st₁ = st := by simp [st₁, hΔ0]
      rwa [hst_eq]
    · -- Since `0 ≤ rc₀`, NO residual arc leaving `fullCut` is `< 0`-admissible under `π`, so every
      -- `< 0`-admissible path starting in `fullCut` stays inside `fullCut`, where `c_{π₁} = c_π`!
      have hclosed : ∀ x y, x ∈ fullCut k f st.X →
          (∃ e : ResArc r n, IsStrictAdmissibleResArc c f (st.truePot k θ f) e ∧
            e.src = x ∧ e.dst = y) →
          y ∈ fullCut k f st.X ∧
          (∃ e : ResArc r n, IsStrictAdmissibleResArc c f (st₁.truePot k θ f) e ∧
            e.src = x ∧ e.dst = y) := by
        rintro x y hx ⟨e, ⟨hres, hrc⟩, hsrc, hdst⟩
        have hy : y ∈ fullCut k f st.X := by
          by_contra hnot
          obtain ⟨cand', hval', hrc'⟩ :=
            crossingCand_of_crossingArc (st.deadPotStrictInv k θ f) hres (hsrc ▸ hx) (hdst ▸ hnot)
          have hle := hmin cand' hval'
          linarith
        refine ⟨hy, e, ⟨hres, ?_⟩, hsrc, hdst⟩
        have hs1 := st.truePot_shift k θ f Δ e.src
        have hd1 := st.truePot_shift k θ f Δ e.dst
        simp only [hsrc ▸ hx, hdst ▸ hy, ↓reduceIte] at hs1 hd1
        rcases e with ⟨arc, fwd⟩
        cases fwd <;>
          simp only [ResArc.reducedCost_eq_ite, ResArc.src_eq_ite, ResArc.dst_eq_ite, ↓reduceIte,
            Bool.false_eq_true, NetArc.reducedCost_eq] at hs1 hd1 hrc ⊢ <;>
          rw [hs1, hd1] <;> linarith
      have hu_cut : u ∈ fullCut k f st.X :=
        (mem_fullCut_of_alive (isAlive_of_isExcess hu)).mpr (hinv.exc_in u hu).1
      suffices h : ∀ w, StrictAdmissibleReach c f (st.truePot k θ f) u w →
          w ∈ fullCut k f st.X ∧ StrictAdmissibleReach c f (st₁.truePot k θ f) u w from
        (h v hru).2
      intro w hw
      induction hw with
      | refl => exact ⟨hu_cut, .refl⟩
      | @tail y z _ hstep ih =>
        obtain ⟨hz_cut, hstep₁⟩ := hclosed y z ih.1 hstep
        exact ⟨hz_cut, ih.2.tail hstep₁⟩
  -- Now prove `cand.dst` is strictly admissibly reachable under `st₁.truePot`!
  have hrc₁_neg : rc₀ - Δ < 0 := sub_shiftDelta_neg hθ
  have hdst_reach :
      ∃ u, IsExcess k f u ∧ StrictAdmissibleReach c f (st₁.truePot k θ f) u cand.dst := by
    have lift1 : ∀ e : ResArc r n, IsStrictAdmissibleResArc c f (st₁.truePot k θ f) e →
        StrictAdmissibleReach c f (st₁.truePot k θ f) e.src e.dst := fun e he =>
      Relation.ReflTransGen.single ⟨e, he, rfl, rfl⟩
    cases cand with
    | direct e =>
      obtain ⟨u, hu, hru⟩ := hreach_shift e.src hval.2.2.2.1
      have hs1 := st.truePot_shift k θ f Δ e.src
      have hd1 := st.truePot_shift k θ f Δ e.dst
      have hs_in : e.src ∈ fullCut k f st.X :=
        (mem_fullCut_of_alive hval.2.1).mpr hval.2.2.2.1
      have hd_out : e.dst ∉ fullCut k f st.X :=
        mt (mem_fullCut_of_alive hval.2.2.1).mp hval.2.2.2.2
      simp only [hs_in, hd_out, ↓reduceIte] at hs1 hd1
      have hrc1 : e.reducedCost c (st₁.truePot k θ f) = rc₀ - Δ := by
        rcases e with ⟨arc, fwd⟩
        cases fwd <;>
          simp only [rc₀, CrossingCand.rc_direct, ResArc.reducedCost_eq_ite, ResArc.src_eq_ite,
            ResArc.dst_eq_ite, ↓reduceIte, Bool.false_eq_true,
            NetArc.reducedCost_eq] at hs1 hd1 ⊢ <;>
          rw [hs1, hd1] <;> ring
      exact ⟨u, hu, hru.trans (lift1 e ⟨hval.1, hrc1 ▸ hrc₁_neg⟩)⟩
    | deadLeft a b =>
      obtain ⟨u, hu, hru⟩ := hreach_shift .source hval.1
      have hda := (mem_deadA_iff k f a).mp hval.2.1
      have hsa_idle : f (.srcToLeft a) = false :=
        Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.srcToLeft a) (mem_supp.mpr h)).2 rfl
      have hab_idle : f (.bip a b) = false :=
        Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
      have hsa : IsStrictAdmissibleResArc c f (st₁.truePot k θ f) ⟨.srcToLeft a, true⟩ := by
        refine ⟨by simp [ResArc.inResidual_eq_ite, hsa_idle], ?_⟩
        simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_srcToLeft,
          (st₁.deadPotStrictInv k θ f).1 a hval.2.1]
        linarith
      have hab : IsStrictAdmissibleResArc c f (st₁.truePot k θ f) ⟨.bip a b, true⟩ := by
        refine ⟨by simp [ResArc.inResidual_eq_ite, hab_idle], ?_⟩
        have hs1 := st.truePot_shift k θ f Δ .source
        have hb1 := st.truePot_shift k θ f Δ (.right b)
        have hs_in : .source ∈ fullCut k f st.X :=
          (mem_fullCut_of_alive (isAlive_source k f)).mpr hval.1
        have hb_out : .right b ∉ fullCut k f st.X :=
          mt (mem_fullCut_of_alive ((mem_aliveB_iff k f b).mp hval.2.2.1)).mp hval.2.2.2
        simp only [hs_in, hb_out, ↓reduceIte] at hs1 hb1
        simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip,
          (st₁.deadPotStrictInv k θ f).1 a hval.2.1]
        change c (a, b) - ({ st with δ := st.δ + Δ }.truePot k θ f .source - θ) +
          { st with δ := st.δ + Δ }.truePot k θ f (.right b) < 0
        rw [hs1, hb1]
        have : c (a, b) - (st.truePot k θ f .source + Δ - θ) + st.truePot k θ f (.right b) =
            rc₀ - Δ := by simp [rc₀]; ring
        linarith
      exact ⟨u, hu, hru.trans ((lift1 _ hsa).trans (lift1 _ hab))⟩
    | deadRight a b =>
      obtain ⟨u, hu, hru⟩ := hreach_shift (.left a) hval.2.1
      have hdb := (mem_deadB_iff k f b).mp hval.2.2.1
      have hab_idle : f (.bip a b) = false :=
        Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.bip a b) (mem_supp.mpr h)).2 rfl
      have hbt_idle : f (.rightToSink b) = false :=
        Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
      have hbt : IsStrictAdmissibleResArc c f (st₁.truePot k θ f) ⟨.rightToSink b, true⟩ := by
        refine ⟨by simp [ResArc.inResidual_eq_ite, hbt_idle], ?_⟩
        simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_rightToSink,
          (st₁.deadPotStrictInv k θ f).2 b hval.2.2.1]
        linarith
      have hab : IsStrictAdmissibleResArc c f (st₁.truePot k θ f) ⟨.bip a b, true⟩ := by
        refine ⟨by simp [ResArc.inResidual_eq_ite, hab_idle], ?_⟩
        have ha1 := st.truePot_shift k θ f Δ (.left a)
        have ht1 := st.truePot_shift k θ f Δ .sink
        have ha_in : .left a ∈ fullCut k f st.X :=
          (mem_fullCut_of_alive ((mem_aliveA_iff k f a).mp hval.1)).mpr hval.2.1
        have ht_out : .sink ∉ fullCut k f st.X :=
          mt (mem_fullCut_of_alive (isAlive_sink k f)).mp hval.2.2.2
        simp only [ha_in, ht_out, ↓reduceIte] at ha1 ht1
        simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip,
          (st₁.deadPotStrictInv k θ f).2 b hval.2.2.1]
        change c (a, b) - { st with δ := st.δ + Δ }.truePot k θ f (.left a) +
          ({ st with δ := st.δ + Δ }.truePot k θ f .sink + θ) < 0
        rw [ha1, ht1]
        have : c (a, b) - (st.truePot k θ f (.left a) + Δ) + (st.truePot k θ f .sink + θ) =
            rc₀ - Δ := by simp [rc₀]; ring
        linarith
      exact ⟨u, hu, hru.trans ((lift1 _ hab).trans (lift1 _ hbt))⟩
    | deadBoth a b =>
      obtain ⟨u, hu, hru⟩ := hreach_shift .source hval.1
      have hda := (mem_deadA_iff k f a).mp hval.2.1
      have hdb := (mem_deadB_iff k f b).mp hval.2.2.1
      have hsa_idle : f (.srcToLeft a) = false :=
        Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.srcToLeft a) (mem_supp.mpr h)).2 rfl
      have hab_idle : f (.bip a b) = false :=
        Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
      have hbt_idle : f (.rightToSink b) = false :=
        Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
      have hsa : IsStrictAdmissibleResArc c f (st₁.truePot k θ f) ⟨.srcToLeft a, true⟩ := by
        refine ⟨by simp [ResArc.inResidual_eq_ite, hsa_idle], ?_⟩
        simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_srcToLeft,
          (st₁.deadPotStrictInv k θ f).1 a hval.2.1]
        linarith
      have hbt : IsStrictAdmissibleResArc c f (st₁.truePot k θ f) ⟨.rightToSink b, true⟩ := by
        refine ⟨by simp [ResArc.inResidual_eq_ite, hbt_idle], ?_⟩
        simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_rightToSink,
          (st₁.deadPotStrictInv k θ f).2 b hval.2.2.1]
        linarith
      have hab : IsStrictAdmissibleResArc c f (st₁.truePot k θ f) ⟨.bip a b, true⟩ := by
        refine ⟨by simp [ResArc.inResidual_eq_ite, hab_idle], ?_⟩
        have hs1 := st.truePot_shift k θ f Δ .source
        have ht1 := st.truePot_shift k θ f Δ .sink
        have hs_in : .source ∈ fullCut k f st.X :=
          (mem_fullCut_of_alive (isAlive_source k f)).mpr hval.1
        have ht_out : .sink ∉ fullCut k f st.X :=
          mt (mem_fullCut_of_alive (isAlive_sink k f)).mp hval.2.2.2
        simp only [hs_in, ht_out, ↓reduceIte] at hs1 ht1
        simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip,
          (st₁.deadPotStrictInv k θ f).1 a hval.2.1,
          (st₁.deadPotStrictInv k θ f).2 b hval.2.2.1]
        change c (a, b) - ({ st with δ := st.δ + Δ }.truePot k θ f .source - θ) +
          ({ st with δ := st.δ + Δ }.truePot k θ f .sink + θ) < 0
        rw [hs1, ht1]
        have : c (a, b) - (st.truePot k θ f .source + Δ - θ) + (st.truePot k θ f .sink + θ) =
            rc₀ - Δ := by simp [rc₀]; ring
        linarith
      exact ⟨u, hu, hru.trans ((lift1 _ hsa).trans ((lift1 _ hab).trans (lift1 _ hbt)))⟩
  exact ⟨hopt₁, hreach_shift, hdst_reach⟩


end

end Papers.arxiv_1903_09358
