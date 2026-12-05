module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.MPCEngineDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness and Correctness of the `MPC` `B`-ary Segmented-Tree Engine

This module proves that the `B`-ary segmented-tree protocol `mpcTreeRelaxProto` (defined in
`MPCEngineDefs.lean`) satisfies `ValidMPC` with per-machine memory `S = 4 * B` and computes
exact synchronous iterations `(A.step G)^[numIters] initVal` in
`numIters * (2 * mpcTreeHeight B L + 1)` MPC rounds (Section 6, `main.tex:299-318`).

## Main results

* `mpcTreeRelaxProto_valid`: strict `ValidMPC` resource guarantee with per-machine memory `4 * B`.
* `mpcTreeRelaxProto_correct`: exact output equality with `(A.step G)^[numIters] initVal`.
-/

public section

namespace Papers.arxiv_1911_07154

universe u v

private theorem mpcTreeRelaxProto_one_iter {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ Fintype.card V)
    (initVal : V → α) (iter : ℕ) (val : V → α)
    (hstart : ∀ (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B))),
      let N := (mpcSortedItems G).length
      let L := (N + B - 1) / B
      let d := mpcTreeHeight B L
      let P := mpcTreeRelaxProto G A B hB hn
      let st := P.exec (mpcTreeInitInput G B initVal) (iter * (2 * d + 1)) m
      let dec := mpcDecodeNode B L m
      (dec.1.val = 0 → st.items = (mpcLeafPositions B N dec.2.val).map fun p ↦
        (p, val ((mpcSortedItems G).get p).1, val ((mpcSortedItems G).get p).1)) ∧
      (dec.1.val ≠ 0 → st.items = []) ∧
      st.items.length + st.childBounds.length ≤ 2 * B) :
    let N := (mpcSortedItems G).length
    let L := (N + B - 1) / B
    let d := mpcTreeHeight B L
    let P := mpcTreeRelaxProto G A B hB hn
    let inp := mpcTreeInitInput G B initVal
    let r0 := iter * (2 * d + 1)
    let val' := A.step G val
    (∀ k < 2 * d + 1, ∀ m, P.stateSize (P.exec inp (r0 + k) m) ≤ 4 * B) ∧
    (∀ k < 2 * d + 1, ∀ m, (P.send (r0 + k) m (P.exec inp (r0 + k) m)).length ≤ 4 * B) ∧
    (∀ k < 2 * d + 1, ∀ m, (P.inboxOf (r0 + k) (P.exec inp (r0 + k)) m).length ≤ 4 * B) ∧
    (∀ m,
      let st := P.exec inp (r0 + (2 * d + 1)) m
      let dec := mpcDecodeNode B L m
      (dec.1.val = 0 → st.items = (mpcLeafPositions B N dec.2.val).map fun p ↦
        (p, val' ((mpcSortedItems G).get p).1, val' ((mpcSortedItems G).get p).1)) ∧
      (dec.1.val ≠ 0 → st.items = []) ∧
      st.items.length + st.childBounds.length ≤ 2 * B) := by
  classical
  intro N L d P inp r0 val'
  have hN : 1 ≤ N := by have := length_mpcSortedItems G; omega
  have hL : 1 ≤ L := Nat.div_pos (by omega) (by omega)
  have hmod : ∀ k < 2 * d + 1, (r0 + k) % (2 * d + 1) = k := fun k hk ↦ by
    dsimp only [r0]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
  let cand : Fin N → α := fun p ↦
    let item := (mpcSortedItems G).get p
    if item.1 = item.2 then val item.1 else A.relax item.1 item.2 (val item.2)
  have hglobal_eq : ∀ u : V, globalAgg G A cand u = val' u := fun u ↦
    globalAgg_relax_eq_step G A val u
  have hsz_of : ∀ (st : MPCTreeState V α N),
      st.items.length + st.childBounds.length ≤ 2 * B → P.stateSize st ≤ 4 * B := by
    intro st hsum; rw [mpcTreeRelaxProto_stateSize]; omega
  -- === Phase 0: Round `r0` (Edge Exchange) ===
  have hm0_mod : r0 % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) = 0 := by
    simpa using hmod 0 (by omega)
  have hst0_sz : ∀ m, P.stateSize (P.exec inp r0 m) ≤ 4 * B := fun m ↦
    hsz_of _ (hstart m).2.2
  have hsend0_len : ∀ m, (P.send r0 m (P.exec inp r0 m)).length ≤ 4 * B := by
    intro m
    rw [mpcTreeRelaxProto_send_phase0 G A B hB hn hm0_mod]
    split_ifs with h0
    · rw [List.length_map, (hstart m).1 h0, List.length_map]
      exact (mpcLeafPositions_length_le (by omega) N _).trans (by omega)
    · simp
  have hsend0_mem : ∀ m dest w, (dest, w) ∈ P.send r0 m (P.exec inp r0 m) ↔
      ∃ (p : Fin N), (mpcDecodeNode B L m).1.val = 0 ∧ p.val / B = (mpcDecodeNode B L m).2.val ∧
        dest = mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩
          ⟨(mpcPartner G p).val / B, div_lt_leafCount hB (mpcPartner G p)⟩ ∧
        w = MPCTreeWord.edgeVal (mpcPartner G p) (val ((mpcSortedItems G).get p).1) := by
    intro m dest w
    rw [mpcTreeRelaxProto_send_phase0 G A B hB hn hm0_mod]
    by_cases h0 : (mpcDecodeNode B L m).1.val = 0
    · have h0' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val = 0 := h0
      simp only [h0', ↓reduceIte]
      rw [(hstart m).1 h0, List.map_map]
      simp only [List.mem_map, Function.comp_apply, mem_mpcLeafPositions_iff]
      exact ⟨fun ⟨p, hp, hEq⟩ ↦ ⟨p, h0, hp, (congrArg Prod.fst hEq).symm,
          (congrArg Prod.snd hEq).symm⟩,
        fun ⟨p, _, hp, h1, h2⟩ ↦ ⟨p, hp, Prod.ext h1.symm h2.symm⟩⟩
    · have h0' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val ≠ 0 := h0
      simp only [h0', ↓reduceIte, List.not_mem_nil, false_iff, not_exists]
      intro _ h; exact h0 h.1
  have hinbox0_mem : ∀ j src w, (src, w) ∈ P.inboxOf r0 (P.exec inp r0) j ↔
      ∃ (q : Fin N), (mpcDecodeNode B L j).1.val = 0 ∧ q.val / B = (mpcDecodeNode B L j).2.val ∧
        src = mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩
          ⟨(mpcPartner G q).val / B, div_lt_leafCount hB (mpcPartner G q)⟩ ∧
        w = MPCTreeWord.edgeVal q (val ((mpcSortedItems G).get q).2) := by
    intro j src w; rw [mem_inboxOf_iff, hsend0_mem]
    constructor
    · rintro ⟨p, h0, hp, hmsg1, hmsg2⟩
      refine ⟨mpcPartner G p, by rw [hmsg1, mpcDecodeNode_id_fst],
        by rw [hmsg1, mpcDecodeNode_id_snd], ?_, by rw [hmsg2, mpcPartner_get]⟩
      rw [mpcPartner_involutive]
      exact mpcNodeId_of_decode_eq (Nat.zero_lt_succ d) (div_lt_leafCount hB p) h0 hp.symm
    · rintro ⟨q, h0, hq, rfl, rfl⟩
      let p := mpcPartner G q
      have hpq : mpcPartner G p = q := mpcPartner_involutive G q
      have hj_eq : j = mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩ ⟨q.val / B, div_lt_leafCount hB q⟩ :=
        mpcNodeId_of_decode_eq (Nat.zero_lt_succ d) (div_lt_leafCount hB q) h0 hq.symm
      exact ⟨p, mpcDecodeNode_id_fst ⟨0, _⟩ ⟨_, _⟩,
        (mpcDecodeNode_id_snd ⟨0, _⟩ ⟨p.val / B, div_lt_leafCount hB p⟩).symm,
        by rw [hpq]; exact hj_eq, by rw [hpq]; dsimp only [p]; rw [mpcPartner_get]⟩
  have hinbox0_len : ∀ j, (P.inboxOf r0 (P.exec inp r0) j).length ≤ 4 * B := by
    intro j
    by_cases hj0 : (mpcDecodeNode B L j).1.val = 0
    · rw [MPCProtocol.inboxOf_eq]
      let g : Fin (mpcTreeMachines B L) × MPCTreeWord V α N → Option (Fin N) := fun msg ↦
        match msg.2 with | MPCTreeWord.edgeVal q _ => some q | _ => none
      have hle := length_flatMap_le_of_nodup_key (List.finRange (mpcTreeMachines B L))
        (fun s ↦ ((P.send r0 s (P.exec inp r0 s)).filter fun msg ↦ decide (msg.1 = j)).map
          fun msg ↦ (s, msg.2))
        g ((mpcLeafPositions B N (mpcDecodeNode B L j).2.val).map some)
        (List.nodup_finRange _)
        (fun s _ ↦ by
          rw [mpcTreeRelaxProto_send_phase0 G A B hB hn hm0_mod]
          split_ifs with h0
          · rw [(hstart s).1 h0, List.map_map, List.map_map, List.filter_map, List.map_map]
            change (List.map (fun p ↦ some (mpcPartner G p)) _).Nodup
            refine ((List.Nodup.filter _ (List.nodup_finRange N)).filter _).map fun p₁ p₂ hEq ↦ ?_
            have := congrArg (mpcPartner G) (Option.some.inj hEq)
            rwa [mpcPartner_involutive, mpcPartner_involutive] at this
          · simp)
        (fun s₁ _ s₂ _ b₁ hb₁ b₂ hb₂ hEq ↦ by
          rcases List.mem_map.mp hb₁ with ⟨m₁, hm₁, rfl⟩
          rcases List.mem_map.mp hb₂ with ⟨m₂, hm₂, rfl⟩
          rcases (hsend0_mem s₁ m₁.1 m₁.2).mp (List.mem_filter.mp hm₁).1 with ⟨p₁, h0₁, hp₁, _, hw₁⟩
          rcases (hsend0_mem s₂ m₂.1 m₂.2).mp (List.mem_filter.mp hm₂).1 with ⟨p₂, h0₂, hp₂, _, hw₂⟩
          dsimp only [g] at hEq; rw [hw₁, hw₂] at hEq
          have hp : p₁ = p₂ := by
            have := congrArg (mpcPartner G) (Option.some.inj hEq)
            rwa [mpcPartner_involutive, mpcPartner_involutive] at this
          subst hp
          exact (mpcDecodeNode_eq_iff s₁ s₂).mpr ⟨h0₁.trans h0₂.symm, hp₁.symm.trans hp₂⟩)
        (fun s _ b hb ↦ by
          rcases List.mem_map.mp hb with ⟨m, hm, rfl⟩
          rcases List.mem_filter.mp hm with ⟨hs, hd⟩
          have hd' : m.1 = j := decide_eq_true_eq.mp hd
          rcases (hsend0_mem s m.1 m.2).mp hs with ⟨p, _, _, hm1, hm2⟩
          rw [hd'] at hm1
          dsimp only [g]; rw [hm2]
          refine List.mem_map.mpr ⟨mpcPartner G p, ?_, rfl⟩
          rw [mem_mpcLeafPositions_iff, hm1, mpcDecodeNode_id_snd])
      exact hle.trans (by
        rw [List.length_map]
        exact (mpcLeafPositions_length_le (by omega) N _).trans (by omega))
    · rw [inboxOf_eq_nil_of_no_sender P r0 (P.exec inp r0) j fun s w hmem ↦
        hj0 ((hinbox0_mem j s w).mp hmem).choose_spec.1]; simp
  -- State after Round `r0` (`r0 + 1`):
  have hexec1_leaf : ∀ (m : Fin (mpcTreeMachines B L)), (mpcDecodeNode B L m).1.val = 0 →
      let j := (mpcDecodeNode B L m).2.val
      let items' := (mpcLeafPositions B N j).map fun p ↦
        (p, val ((mpcSortedItems G).get p).1, cand p)
      let st1 := P.exec inp (r0 + 1) m
      st1.childBounds = [] ∧
      st1.fullBounds = none ∧
      st1.ownBounds = subSummOpt G A B cand 0 j ∧
      (d = 0 → st1.items = (mpcLeafPositions B N j).map fun p ↦
        (p, val' ((mpcSortedItems G).get p).1, val' ((mpcSortedItems G).get p).1)) ∧
      (d ≠ 0 → st1.items = items') := by
    intro m hm0
    have hj_lt : (mpcDecodeNode B L m).2.val < mpcLevelSize B L 0 := mpcDecodeNode_snd_lt hm0
    have hm0' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val = 0 := hm0
    rw [MPCProtocol.exec_succ, mpcTreeRelaxProto_recv_phase0 G A B hB hn hm0_mod]
    simp only [hm0', ↓reduceIte]
    have hst_items := (hstart m).1 hm0
    have hitems_eq : ((P.exec inp r0 m).items.map fun e ↦
          let item := (mpcSortedItems G).get e.1
          let recvVal := recvEdgeVal (P.inboxOf r0 (P.exec inp r0) m) e.1 e.2.1
          let c := if item.1 = item.2 then e.2.1 else A.relax item.1 item.2 recvVal
          (e.1, e.2.1, c)) =
        (mpcLeafPositions B N (mpcDecodeNode B L m).2.val).map fun p ↦
          (p, val ((mpcSortedItems G).get p).1, cand p) := by
      rw [hst_items, List.map_map]
      refine List.map_congr_left fun p hp ↦ ?_
      dsimp only [Function.comp_apply]
      have hp_div : p.val / B = (mpcDecodeNode B L m).2.val :=
        decide_eq_true_eq.mp (List.mem_filter.mp hp).2
      have hrv : recvEdgeVal (P.inboxOf r0 (P.exec inp r0) m) p
            (val ((mpcSortedItems G).get p).1) = val ((mpcSortedItems G).get p).2 :=
        recvEdgeVal_eq_of_unique _ p _ _
          ⟨_, (hinbox0_mem m _ _).mpr ⟨p, hm0, hp_div, rfl, rfl⟩⟩
          (fun src v hmem ↦ by
            rcases (hinbox0_mem m src _).mp hmem with ⟨q, _, _, _, hw⟩
            rcases MPCTreeWord.edgeVal.inj hw with ⟨rfl, rfl⟩; rfl)
      rw [hrv]
    rw [hitems_eq]
    have hsumm : leafSummaryOf G A ((mpcLeafPositions B N (mpcDecodeNode B L m).2.val).map fun p ↦
        (p, val ((mpcSortedItems G).get p).1, cand p)) =
        subSummOpt G A B cand 0 (mpcDecodeNode B L m).2.val :=
      leafSummaryOf_eq_subSummOpt G A hB hN rfl hj_lt val cand
    split_ifs with hd0
    · refine ⟨rfl, rfl, hsumm, fun _ ↦ ?_, fun h ↦ (h hd0).elim⟩
      rw [List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      dsimp only [Function.comp_apply]
      have hroot : mpcLeafPositions B N (mpcDecodeNode B L m).2.val = List.finRange N := by
        have hj0 : (mpcDecodeNode B L m).2.val = 0 := by
          have h1 := mpcLevelSize_height hB hL
          have h2 : mpcLevelSize B L 0 = 1 := hd0 ▸ h1
          omega
        have h1 := subtreePositions_root hB hN (L := L) rfl
        rw [show mpcTreeHeight B L = 0 from hd0, subtreePositions_zero] at h1
        rwa [hj0]
      have hfold_eq : foldKeyList A (List.map (fun e : Fin N × α × α ↦
            (((mpcSortedItems G).get e.1).1, e.2.2))
          ((mpcLeafPositions B N (mpcDecodeNode B L m).2.val).map fun p ↦
            (p, val ((mpcSortedItems G).get p).1, cand p)))
          ((mpcSortedItems G).get p).1 =
          globalAgg G A cand ((mpcSortedItems G).get p).1 := by
        rw [hroot, List.map_map, globalAgg_eq_foldKeyList]; rfl
      rw [hfold_eq, hglobal_eq]
    · exact ⟨rfl, rfl, hsumm, fun h ↦ (hd0 h).elim, fun _ ↦ rfl⟩
  have hexec1_int : ∀ m, (mpcDecodeNode B L m).1.val ≠ 0 →
      (P.exec inp (r0 + 1) m).items = [] ∧ (P.exec inp (r0 + 1) m).childBounds = [] ∧
      (P.exec inp (r0 + 1) m).ownBounds = none ∧ (P.exec inp (r0 + 1) m).fullBounds = none := by
    intro m hm0
    have hm0' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val ≠ 0 := hm0
    rw [MPCProtocol.exec_succ, mpcTreeRelaxProto_recv_phase0 G A B hB hn hm0_mod]
    simp only [hm0', ↓reduceIte]
    rw [(hstart m).2.1 hm0]
    simp
  by_cases hd0 : d = 0
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk m; have hk0 : k = 0 := by omega
      subst hk0; simpa using hst0_sz m
    · intro k hk m; have hk0 : k = 0 := by omega
      subst hk0; simpa using hsend0_len m
    · intro k hk m; have hk0 : k = 0 := by omega
      subst hk0; simpa using hinbox0_len m
    · intro m
      rw [show 2 * d + 1 = 1 by omega]
      by_cases hm0 : (mpcDecodeNode B L m).1.val = 0
      · obtain ⟨hcb, _, _, hf, _⟩ := hexec1_leaf m hm0
        refine ⟨fun _ ↦ hf hd0, fun h ↦ (h hm0).elim, ?_⟩
        rw [hf hd0, hcb, List.length_map, List.length_nil, add_zero]
        exact (mpcLeafPositions_length_le (by omega) N _).trans (by omega)
      · obtain ⟨hi, hcb, _, _⟩ := hexec1_int m hm0
        exact ⟨fun h ↦ (hm0 h).elim, fun _ ↦ hi, by rw [hi, hcb]; simp⟩
  -- === General case `d ≥ 1`: Up-Tree (`k = 0 .. d`) and Down-Tree (`t = 0 .. d`) ===
  let UpInv : ℕ → Prop := fun k ↦
    ∀ m,
      let st := P.exec inp (r0 + 1 + k) m
      let dec := mpcDecodeNode B L m
      (dec.1.val = 0 → st.items = (mpcLeafPositions B N dec.2.val).map fun p ↦
        (p, val ((mpcSortedItems G).get p).1, cand p)) ∧
      (dec.1.val ≠ 0 → st.items = []) ∧
      st.items.length + st.childBounds.length ≤ 2 * B ∧
      (dec.1.val ≤ k → st.ownBounds = subSummOpt G A B cand dec.1.val dec.2.val) ∧
      (1 ≤ dec.1.val → dec.1.val ≤ k →
        ∀ c isL k_v a, (c, isL, k_v, a) ∈ st.childBounds ↔
          ∃ (hc : c < mpcLevelSize B L (dec.1.val - 1)), c / B = dec.2.val ∧
            let pos := subtreePositions B N (dec.1.val - 1) c
            let hne : pos ≠ [] := subtreePositions_nonempty hB hN rfl hc
            (isL = true ∧ k_v = ((mpcSortedItems G).get (pos.head hne)).1 ∧
              a = subtreeAgg G A B (dec.1.val - 1) c cand k_v) ∨
            (isL = false ∧ k_v = ((mpcSortedItems G).get (pos.getLast hne)).1 ∧
              a = subtreeAgg G A B (dec.1.val - 1) c cand k_v)) ∧
      (k = d → dec.1.val = d → st.fullBounds = subFullOpt G A B cand dec.1.val dec.2.val)
  have hUp : ∀ k ≤ d, UpInv k ∧
      (∀ t < k, ∀ m, (P.send (r0 + 1 + t) m (P.exec inp (r0 + 1 + t) m)).length ≤ 4 * B) ∧
      (∀ t < k, ∀ m, (P.inboxOf (r0 + 1 + t) (P.exec inp (r0 + 1 + t)) m).length ≤ 4 * B) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun m ↦ ?_, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim,
        fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
      by_cases hm0 : (mpcDecodeNode B L m).1.val = 0
      · obtain ⟨hcb, _, hown, _, hit⟩ := hexec1_leaf m hm0
        refine ⟨fun _ ↦ hit hd0, fun h ↦ (h hm0).elim, ?_,
          fun _ ↦ hown.trans (subSummOpt_congr_fst G A B cand hm0.symm),
          fun h1 h2 ↦ by omega, fun h ↦ (hd0 h.symm).elim⟩
        rw [hit hd0, hcb, List.length_map, List.length_nil, add_zero]
        exact (mpcLeafPositions_length_le (by omega) N _).trans (by omega)
      · obtain ⟨hit, hcb, _, _⟩ := hexec1_int m hm0
        exact ⟨fun h ↦ (hm0 h).elim, fun _ ↦ hit, by rw [hit, hcb]; simp,
          fun h ↦ by omega, fun h1 h2 ↦ by omega, fun h ↦ (hd0 h.symm).elim⟩
    | succ k ih =>
      intro hk1
      obtain ⟨hinv_k, hsend_prev, hinbox_prev⟩ := ih (by omega)
      have hphase : (r0 + 1 + k) %
          (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) = k + 1 := by
        rw [show r0 + 1 + k = r0 + (k + 1) by omega]; exact hmod (k + 1) (by omega)
      have hne0 : k + 1 ≠ 0 := by omega
      have hle_d : k + 1 ≤ mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) := by
        dsimp only [d, L, N] at hk1; omega
      have hsend_k_len : ∀ m, (P.send (r0 + 1 + k) m (P.exec inp (r0 + 1 + k) m)).length ≤
          4 * B := by
        intro m
        rw [mpcTreeRelaxProto_send_up G A B hB hn hphase hle_d]
        split_ifs with hdec
        · have hdec_L : (mpcDecodeNode B L m).1.val = k := hdec
          rw [(hinv_k m).2.2.2.1 (by omega), subSummOpt_congr_fst G A B cand hdec_L]
          have hc : (mpcDecodeNode B L m).2.val < mpcLevelSize B L k := mpcDecodeNode_snd_lt hdec_L
          rw [subSummOpt_eq_some G A hB hN rfl hc cand]; simp; omega
        · simp
      have hsend_k_mem : ∀ m dest w,
          (dest, w) ∈ P.send (r0 + 1 + k) m (P.exec inp (r0 + 1 + k) m) ↔
            ∃ (hc : (mpcDecodeNode B L m).2.val < mpcLevelSize B L k),
              (mpcDecodeNode B L m).1.val = k ∧
              dest = mpcNodeId B L ⟨k + 1, by omega⟩
                ⟨(mpcDecodeNode B L m).2.val / B, div_lt_mpcLevelSize_succ hB hL hc⟩ ∧
              let pos := subtreePositions B N k (mpcDecodeNode B L m).2.val
              let hne : pos ≠ [] := subtreePositions_nonempty hB hN rfl hc
              let lk := ((mpcSortedItems G).get (pos.head hne)).1
              let rk := ((mpcSortedItems G).get (pos.getLast hne)).1
              (w = MPCTreeWord.upLeft (mpcDecodeNode B L m).2.val lk
                  (subtreeAgg G A B k (mpcDecodeNode B L m).2.val cand lk) ∨
               w = MPCTreeWord.upRight (mpcDecodeNode B L m).2.val rk
                  (subtreeAgg G A B k (mpcDecodeNode B L m).2.val cand rk)) := by
        intro m dest w
        rw [mpcTreeRelaxProto_send_up G A B hB hn hphase hle_d]
        by_cases hdec : (mpcDecodeNode B L m).1.val = k
        · have hdec' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val = k :=
            hdec
          have hc : (mpcDecodeNode B L m).2.val < mpcLevelSize B L k := mpcDecodeNode_snd_lt hdec
          have hown : (P.exec inp (r0 + 1 + k) m).ownBounds =
              subSummOpt G A B cand k (mpcDecodeNode B L m).2.val :=
            ((hinv_k m).2.2.2.1 (by omega)).trans (subSummOpt_congr_fst G A B cand hdec)
          simp only [hdec', ↓reduceDIte, hown, subSummOpt_eq_some G A hB hN rfl hc cand,
            List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨hc, hdec, h1, Or.inl h2⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨hc, hdec, h1, Or.inr h2⟩),
            fun ⟨_, _, h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h1, h⟩)⟩
        · have hdec' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val ≠ k :=
            hdec
          simp only [hdec', ↓reduceDIte, List.not_mem_nil, false_iff, not_exists]
          intro _ h; exact hdec h.1
      have hinbox_k_mem : ∀ j src w,
          (src, w) ∈ P.inboxOf (r0 + 1 + k) (P.exec inp (r0 + 1 + k)) j ↔
            (mpcDecodeNode B L j).1.val = k + 1 ∧
            ∃ (c : ℕ) (hc : c < mpcLevelSize B L k), c / B = (mpcDecodeNode B L j).2.val ∧
              src = mpcNodeId B L ⟨k, by omega⟩ ⟨c, hc⟩ ∧
              let pos := subtreePositions B N k c
              let hne : pos ≠ [] := subtreePositions_nonempty hB hN rfl hc
              let lk := ((mpcSortedItems G).get (pos.head hne)).1
              let rk := ((mpcSortedItems G).get (pos.getLast hne)).1
              (w = MPCTreeWord.upLeft c lk (subtreeAgg G A B k c cand lk) ∨
               w = MPCTreeWord.upRight c rk (subtreeAgg G A B k c cand rk)) := by
        intro j src w; rw [mem_inboxOf_iff, hsend_k_mem]
        constructor
        · rintro ⟨hc, hℓs, hdest_eq, hwor⟩
          refine ⟨by rw [hdest_eq, mpcDecodeNode_id_fst], (mpcDecodeNode B L src).2.val, hc,
            by rw [hdest_eq, mpcDecodeNode_id_snd],
            mpcNodeId_of_decode_eq (by omega) hc hℓs rfl, hwor⟩
        · rintro ⟨hj_lv, c, hc, hc_div, rfl, hwor⟩
          have hj_eq : j = mpcNodeId B L ⟨k + 1, by omega⟩
              ⟨c / B, div_lt_mpcLevelSize_succ hB hL hc⟩ :=
            mpcNodeId_of_decode_eq (by omega) (div_lt_mpcLevelSize_succ hB hL hc) hj_lv hc_div.symm
          have h1 := mpcDecodeNode_id_fst (B := B) (L := L) ⟨k, by omega⟩ ⟨c, hc⟩
          have h2 := mpcDecodeNode_id_snd (B := B) (L := L) ⟨k, by omega⟩ ⟨c, hc⟩
          refine ⟨by rw [h2]; exact hc, h1, ?_, by simpa only [h2] using hwor⟩
          exact hj_eq.trans (congrArg (mpcNodeId B L ⟨k + 1, by omega⟩)
            (Fin.ext (by dsimp only; rw [h2])))
      have hinbox_k_len : ∀ j,
          (P.inboxOf (r0 + 1 + k) (P.exec inp (r0 + 1 + k)) j).length ≤ 2 * B := by
        intro j
        by_cases hj : (mpcDecodeNode B L j).1.val = k + 1
        · rw [MPCProtocol.inboxOf_eq]
          let g : Fin (mpcTreeMachines B L) × MPCTreeWord V α N → ℕ × Bool := fun msg ↦
            match msg.2 with
            | MPCTreeWord.upLeft c _ _ => (c, true)
            | MPCTreeWord.upRight c _ _ => (c, false)
            | _ => (0, true)
          let tgt : List (ℕ × Bool) :=
            ((List.range B).map fun t ↦ ((mpcDecodeNode B L j).2.val * B + t, true)) ++
            ((List.range B).map fun t ↦ ((mpcDecodeNode B L j).2.val * B + t, false))
          have hle := length_flatMap_le_of_nodup_key (List.finRange (mpcTreeMachines B L))
            (fun s ↦ ((P.send (r0 + 1 + k) s (P.exec inp (r0 + 1 + k) s)).filter
              fun msg ↦ decide (msg.1 = j)).map fun msg ↦ (s, msg.2))
            g tgt (List.nodup_finRange _)
            (fun s _ ↦ by
              rw [mpcTreeRelaxProto_send_up G A B hB hn hphase hle_d]
              split_ifs with hdec
              · have hdec_L : (mpcDecodeNode B L s).1.val = k := hdec
                have hc : (mpcDecodeNode B L s).2.val < mpcLevelSize B L k :=
                  mpcDecodeNode_snd_lt hdec_L
                rw [(hinv_k s).2.2.2.1 (by omega), subSummOpt_congr_fst G A B cand hdec_L,
                  subSummOpt_eq_some G A hB hN rfl hc cand]
                simp only [List.filter_cons, List.filter_nil]
                split_ifs <;> simp [g]
              · simp)
            (fun s₁ _ s₂ _ b₁ hb₁ b₂ hb₂ hEq ↦ by
              rcases List.mem_map.mp hb₁ with ⟨m₁, hm₁, rfl⟩
              rcases List.mem_map.mp hb₂ with ⟨m₂, hm₂, rfl⟩
              rcases (hsend_k_mem s₁ m₁.1 m₁.2).mp (List.mem_filter.mp hm₁).1 with
                ⟨_, hℓ₁, _, hw₁⟩
              rcases (hsend_k_mem s₂ m₂.1 m₂.2).mp (List.mem_filter.mp hm₂).1 with
                ⟨_, hℓ₂, _, hw₂⟩
              have hc_eq : (mpcDecodeNode B L s₁).2.val = (mpcDecodeNode B L s₂).2.val := by
                rcases hw₁ with h1 | h1 <;> rcases hw₂ with h2 | h2 <;>
                  (dsimp only [g] at hEq; rw [h1, h2] at hEq; exact congrArg Prod.fst hEq)
              exact (mpcDecodeNode_eq_iff s₁ s₂).mpr ⟨hℓ₁.trans hℓ₂.symm, hc_eq⟩)
            (fun s _ b hb ↦ by
              rcases List.mem_map.mp hb with ⟨m, hm, rfl⟩
              rcases List.mem_filter.mp hm with ⟨hs, hd⟩
              have hd' : m.1 = j := decide_eq_true_eq.mp hd
              rcases (hsend_k_mem s m.1 m.2).mp hs with ⟨_, _, hm1, hwor⟩
              rw [hd'] at hm1
              have hdiv : (mpcDecodeNode B L s).2.val / B = (mpcDecodeNode B L j).2.val := by
                rw [hm1, mpcDecodeNode_id_snd]
              have hmod_lt : (mpcDecodeNode B L s).2.val % B < B := Nat.mod_lt _ (by omega)
              have hre : (mpcDecodeNode B L j).2.val * B + (mpcDecodeNode B L s).2.val % B =
                  (mpcDecodeNode B L s).2.val := by
                have := Nat.div_add_mod (mpcDecodeNode B L s).2.val B
                rw [hdiv, mul_comm] at this; exact this
              rcases hwor with h | h
              · dsimp only [g, tgt]; rw [h]
                exact List.mem_append_left _ (List.mem_map.mpr
                  ⟨(mpcDecodeNode B L s).2.val % B, List.mem_range.mpr hmod_lt, Prod.ext hre rfl⟩)
              · dsimp only [g, tgt]; rw [h]
                exact List.mem_append_right _ (List.mem_map.mpr
                  ⟨(mpcDecodeNode B L s).2.val % B, List.mem_range.mpr hmod_lt, Prod.ext hre rfl⟩))
          exact hle.trans (by simp [tgt]; omega)
        · rw [inboxOf_eq_nil_of_no_sender P (r0 + 1 + k) (P.exec inp (r0 + 1 + k)) j
            fun s w hmem ↦ hj ((hinbox_k_mem j s w).mp hmem).1]; simp
      refine ⟨?_, ?_, ?_⟩
      · intro m
        rw [show r0 + 1 + (k + 1) = (r0 + 1 + k) + 1 by omega, MPCProtocol.exec_succ,
          mpcTreeRelaxProto_recv_up G A B hB hn hphase hle_d]
        by_cases hm_lv : (mpcDecodeNode B L m).1.val = k + 1
        · have hm_lv' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val =
              k + 1 := hm_lv
          simp only [hm_lv', ↓reduceIte]
          let bounds := (P.inboxOf (r0 + 1 + k) (P.exec inp (r0 + 1 + k)) m).filterMap fun msg ↦
            match msg.2 with
            | MPCTreeWord.upLeft cIdx k_v a => some (cIdx, true, k_v, a)
            | MPCTreeWord.upRight cIdx k_v a => some (cIdx, false, k_v, a)
            | _ => none
          have hbounds_len : bounds.length ≤ 2 * B :=
            (List.length_filterMap_le _ _).trans (hinbox_k_len m)
          have hbounds_mem : ∀ c isL k_v a, (c, isL, k_v, a) ∈ bounds ↔
              ∃ (hc : c < mpcLevelSize B L k), c / B = (mpcDecodeNode B L m).2.val ∧
                let pos := subtreePositions B N k c
                let hne : pos ≠ [] := subtreePositions_nonempty hB hN rfl hc
                (isL = true ∧ k_v = ((mpcSortedItems G).get (pos.head hne)).1 ∧
                  a = subtreeAgg G A B k c cand k_v) ∨
                (isL = false ∧ k_v = ((mpcSortedItems G).get (pos.getLast hne)).1 ∧
                  a = subtreeAgg G A B k c cand k_v) := by
            intro c isL k_v a
            simp only [bounds, List.mem_filterMap, Prod.exists]
            constructor
            · rintro ⟨src, w, hmem, hsome⟩
              rcases (hinbox_k_mem m src w).mp hmem with ⟨_, c', hc', hc'_div, _, rfl | rfl⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                rcases hsome with ⟨rfl, rfl, rfl, rfl⟩
                exact ⟨hc', hc'_div, Or.inl ⟨rfl, rfl, rfl⟩⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                rcases hsome with ⟨rfl, rfl, rfl, rfl⟩
                exact ⟨hc', hc'_div, Or.inr ⟨rfl, rfl, rfl⟩⟩
            · rintro ⟨hc, hc_div, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
              · exact ⟨mpcNodeId B L ⟨k, by omega⟩ ⟨c, hc⟩, MPCTreeWord.upLeft c _ _,
                  (hinbox_k_mem m _ _).mpr ⟨hm_lv, c, hc, hc_div, rfl, Or.inl rfl⟩, rfl⟩
              · exact ⟨mpcNodeId B L ⟨k, by omega⟩ ⟨c, hc⟩, MPCTreeWord.upRight c _ _,
                  (hinbox_k_mem m _ _).mpr ⟨hm_lv, c, hc, hc_div, rfl, Or.inr rfl⟩, rfl⟩
          have hi_lt : (mpcDecodeNode B L m).2.val < mpcLevelSize B L (k + 1) :=
            mpcDecodeNode_snd_lt hm_lv
          let cMin := (mpcDecodeNode B L m).2.val * B
          let cMax := min (mpcLevelSize B L k - 1) ((mpcDecodeNode B L m).2.val * B + B - 1)
          have hcMin_lt : cMin < mpcLevelSize B L k := by
            rw [lt_mpcLevelSize_iff (by omega) hL] at hi_lt ⊢
            dsimp only [cMin]; calc (mpcDecodeNode B L m).2.val * B * B ^ k =
                (mpcDecodeNode B L m).2.val * B ^ (k + 1) := by rw [pow_succ']; ring
              _ < L := hi_lt
          have hsz_pos : 1 ≤ mpcLevelSize B L k := one_le_mpcLevelSize (by omega) hL k
          have hcMax_lt : cMax < mpcLevelSize B L k := by dsimp only [cMax]; omega
          have hcMin_div : cMin / B = (mpcDecodeNode B L m).2.val := Nat.mul_div_cancel _ (by omega)
          have hcMax_div : cMax / B = (mpcDecodeNode B L m).2.val := by
            have hlo : (mpcDecodeNode B L m).2.val * B ≤ cMax := by dsimp only [cMax]; omega
            have hhi : cMax < ((mpcDecodeNode B L m).2.val + 1) * B := by
              have hmul : ((mpcDecodeNode B L m).2.val + 1) * B =
                  (mpcDecodeNode B L m).2.val * B + B := by ring
              dsimp only [cMax]; omega
            have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr hlo
            have h2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr hhi
            omega
          have hneP := subtreePositions_nonempty hB hN rfl hi_lt
          have hneMin := subtreePositions_nonempty hB hN rfl hcMin_lt
          have hneMax := subtreePositions_nonempty hB hN rfl hcMax_lt
          have hhead_eq : (subtreePositions B N (k + 1) (mpcDecodeNode B L m).2.val).head hneP =
              (subtreePositions B N k cMin).head hneMin := by
            have h := subtreePositions_head_eq_minChild hB hN (L := L) rfl hi_lt
            rw [List.head?_eq_some_head hneP, List.head?_eq_some_head hneMin] at h
            exact Option.some.inj h
          have hlast_eq : (subtreePositions B N (k + 1) (mpcDecodeNode B L m).2.val).getLast hneP =
              (subtreePositions B N k cMax).getLast hneMax := by
            have h := subtreePositions_last_eq_maxChild hB hN (L := L) rfl hi_lt
            dsimp only at h
            rw [List.getLast?_eq_some_getLast hneP, List.getLast?_eq_some_getLast hneMax] at h
            exact Option.some.inj h
          have hfind_min := find?_unique_val bounds
            (fun b ↦ decide (b.1 = cMin) && b.2.1) (fun b ↦ b.2.2.1)
            ((mpcSortedItems G).get ((subtreePositions B N k cMin).head hneMin)).1
            ⟨(cMin, true, _, _), (hbounds_mem cMin true _ _).mpr
              ⟨hcMin_lt, hcMin_div, Or.inl ⟨rfl, rfl, rfl⟩⟩, by simp⟩
            (fun b hb hpred ↦ by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
              rcases (hbounds_mem b.1 b.2.1 b.2.2.1 b.2.2.2).mp hb with ⟨hc_b, _, ⟨_, hk_eq, _⟩ |
                ⟨hf, _⟩⟩
              · exact hk_eq.trans (congrArg (fun x ↦ ((mpcSortedItems G).get x).1)
                  (Option.some.inj (by
                    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, hpred.1])))
              · simp [hpred.2] at hf)
          have hfind_max := find?_unique_val bounds
            (fun b ↦ decide (b.1 = cMax) && !b.2.1) (fun b ↦ b.2.2.1)
            ((mpcSortedItems G).get ((subtreePositions B N k cMax).getLast hneMax)).1
            ⟨(cMax, false, _, _), (hbounds_mem cMax false _ _).mpr
              ⟨hcMax_lt, hcMax_div, Or.inr ⟨rfl, rfl, rfl⟩⟩, by simp⟩
            (fun b hb hpred ↦ by
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpred
              rcases (hbounds_mem b.1 b.2.1 b.2.2.1 b.2.2.2).mp hb with ⟨hc_b, _, ⟨ht, _⟩ |
                ⟨_, hk_eq, _⟩⟩
              · simp [hpred.2] at ht
              · exact hk_eq.trans (congrArg (fun x ↦ ((mpcSortedItems G).get x).1)
                  (Option.some.inj (by
                    rw [← List.getLast?_eq_some_getLast, ← List.getLast?_eq_some_getLast,
                      hpred.1]))))
          have hpsumm : parentSummaryOf A cMin cMax bounds =
              subSummOpt G A B cand (k + 1) (mpcDecodeNode B L m).2.val := by
            rcases hfind_min with ⟨lmin, hlmin, hlmin_k⟩
            rcases hfind_max with ⟨rmax, hrmax, hrmax_k⟩
            rw [parentSummaryOf_eq, hlmin, hrmax, subSummOpt_eq_some G A hB hN rfl hi_lt cand]
            dsimp only
            have hlk : lmin.2.2.1 = ((mpcSortedItems G).get
                ((subtreePositions B N (k + 1) (mpcDecodeNode B L m).2.val).head hneP)).1 := by
              rw [hlmin_k, hhead_eq]
            have hrk : rmax.2.2.1 = ((mpcSortedItems G).get
                ((subtreePositions B N (k + 1) (mpcDecodeNode B L m).2.val).getLast hneP)).1 := by
              rw [hrmax_k, hlast_eq]
            have haggL := foldKeyList_childBounds_eq_subtreeAgg G A hB hN rfl cand bounds
              hbounds_mem ⟨lmin.1, lmin.2.1, lmin.2.2.2, List.mem_of_find?_eq_some hlmin⟩
            have haggR := foldKeyList_childBounds_eq_subtreeAgg G A hB hN rfl cand bounds
              hbounds_mem ⟨rmax.1, rmax.2.1, rmax.2.2.2, List.mem_of_find?_eq_some hrmax⟩
            rw [haggL, haggR, hlk, hrk]
          refine ⟨fun h ↦ by omega, fun _ ↦ (hinv_k m).2.1 (by omega),
            by rw [(hinv_k m).2.1 (by omega), List.length_nil, zero_add]; exact hbounds_len,
            fun _ ↦ hpsumm.trans (subSummOpt_congr_fst G A B cand hm_lv.symm),
            fun _ _ c isL k_v a ↦ ?_,
            fun hkd _ ↦ ?_⟩
          · have hsub : (mpcDecodeNode B L m).1.val - 1 = k := by omega
            change (c, isL, k_v, a) ∈ bounds ↔ _
            rw [hsub]; exact hbounds_mem c isL k_v a
          · have hkd' : k + 1 = mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) := hkd
            simp only [hkd', ↓reduceIte]
            change (match parentSummaryOf A cMin cMax bounds with
              | some (_, la, _, ra) => some (la, ra) | none => none) = _
            rw [hpsumm, subFullOpt_congr_fst G A B cand (hm_lv.trans hkd),
              subSummOpt_congr_fst G A B cand hkd,
              subSummOpt_eq_some G A hB hN rfl (hkd ▸ hi_lt) cand,
              subFullOpt_eq_some G A hB hN rfl (hkd ▸ hi_lt) cand]
            have hm0 : (mpcDecodeNode B L m).2.val = 0 := by
              have := hkd ▸ hi_lt; rw [mpcLevelSize_height hB hL] at this; omega
            have hpos := subtreePositions_root hB hN (L := L) rfl
            have hagg_eq : ∀ v, subtreeAgg G A B d (mpcDecodeNode B L m).2.val cand v =
                globalAgg G A cand v := fun v ↦ by
              rw [subtreeAgg_eq_foldKeyList, globalAgg_eq_foldKeyList, hm0, hpos]
            simp only [hagg_eq]
        · have hm_lv' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val ≠
              k + 1 := hm_lv
          simp only [hm_lv', ↓reduceIte]
          obtain ⟨h1, h2, h3, h4, h5, _⟩ := hinv_k m
          exact ⟨h1, h2, h3, fun hle ↦ h4 (by omega), fun hge hle ↦ h5 hge (by omega),
            fun hkd hmd ↦ by omega⟩
      · intro t ht m
        by_cases htk : t < k
        · exact hsend_prev t htk m
        · have ht_eq : t = k := by omega
          subst ht_eq; exact hsend_k_len m
      · intro t ht m
        by_cases htk : t < k
        · exact hinbox_prev t htk m
        · have ht_eq : t = k := by omega
          subst ht_eq; exact (hinbox_k_len m).trans (by omega)
  obtain ⟨hUp_d, hUp_send, hUp_inbox⟩ := hUp d le_rfl
  -- Down-tree invariant at round `r0 + 1 + d + t` for `0 ≤ t ≤ d`:
  let DownInv : ℕ → Prop := fun t ↦
    ∀ m,
      let st := P.exec inp (r0 + 1 + d + t) m
      let dec := mpcDecodeNode B L m
      (t < d → dec.1.val = 0 → st.items = (mpcLeafPositions B N dec.2.val).map fun p ↦
        (p, val ((mpcSortedItems G).get p).1, cand p)) ∧
      (t = d → dec.1.val = 0 → st.items = (mpcLeafPositions B N dec.2.val).map fun p ↦
        (p, val' ((mpcSortedItems G).get p).1, val' ((mpcSortedItems G).get p).1)) ∧
      (dec.1.val ≠ 0 → st.items = []) ∧
      st.items.length + st.childBounds.length ≤ 2 * B ∧
      st.ownBounds = subSummOpt G A B cand dec.1.val dec.2.val ∧
      (1 ≤ dec.1.val →
        ∀ c isL k_v a, (c, isL, k_v, a) ∈ st.childBounds ↔
          ∃ (hc : c < mpcLevelSize B L (dec.1.val - 1)), c / B = dec.2.val ∧
            let pos := subtreePositions B N (dec.1.val - 1) c
            let hne : pos ≠ [] := subtreePositions_nonempty hB hN rfl hc
            (isL = true ∧ k_v = ((mpcSortedItems G).get (pos.head hne)).1 ∧
              a = subtreeAgg G A B (dec.1.val - 1) c cand k_v) ∨
            (isL = false ∧ k_v = ((mpcSortedItems G).get (pos.getLast hne)).1 ∧
              a = subtreeAgg G A B (dec.1.val - 1) c cand k_v)) ∧
      (d - t ≤ dec.1.val → st.fullBounds = subFullOpt G A B cand dec.1.val dec.2.val)
  have hDown : ∀ t ≤ d, DownInv t ∧
      (∀ u < t, ∀ m, (P.send (r0 + 1 + d + u) m (P.exec inp (r0 + 1 + d + u) m)).length ≤ 4 * B) ∧
      (∀ u < t, ∀ m, (P.inboxOf (r0 + 1 + d + u) (P.exec inp (r0 + 1 + d + u)) m).length ≤
        4 * B) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun m ↦ ?_, fun _ hu ↦ (Nat.not_lt_zero _ hu).elim,
        fun _ hu ↦ (Nat.not_lt_zero _ hu).elim⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hUp_d m
      have hle_d : (mpcDecodeNode B L m).1.val ≤ d := Nat.le_of_lt_succ (mpcDecodeNode B L m).1.isLt
      exact ⟨fun _ ↦ h1, fun h ↦ by omega, h2, h3, h4 hle_d, fun hge ↦ h5 hge hle_d,
        fun hge ↦ h6 rfl (by omega)⟩
    | succ t ih =>
      intro ht1
      obtain ⟨hinv_t, hsend_prev, hinbox_prev⟩ := ih (by omega)
      let ℓ := d - 1 - t
      have hphase : (r0 + 1 + d + t) %
          (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) = d + 1 + t := by
        rw [show r0 + 1 + d + t = r0 + (d + 1 + t) by omega]; exact hmod (d + 1 + t) (by omega)
      have hne0 : d + 1 + t ≠ 0 := by omega
      have hnot_up : ¬ (d + 1 + t ≤
          mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B)) := by
        dsimp only [d, L, N]; omega
      have h2d_sub : 2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) - (d + 1 + t) =
          ℓ := by dsimp only [ℓ, d, L, N]; omega
      have hsend_t_len : ∀ m,
          (P.send (r0 + 1 + d + t) m (P.exec inp (r0 + 1 + d + t) m)).length ≤ 4 * B := by
        intro m
        rw [mpcTreeRelaxProto_send_down G A B hB hn (by dsimp only [d, L, N] at ht1; omega) hphase]
        split_ifs with hdec
        · have hdec_L : (mpcDecodeNode B L m).1.val = ℓ + 1 := hdec
          obtain ⟨_, _, _, hcb, hown, _, hfull⟩ := hinv_t m
          have hi_lt : (mpcDecodeNode B L m).2.val < mpcLevelSize B L (ℓ + 1) :=
            mpcDecodeNode_snd_lt hdec_L
          rw [hown, hfull (by dsimp only [ℓ] at hdec_L; omega),
            subSummOpt_congr_fst G A B cand hdec_L, subFullOpt_congr_fst G A B cand hdec_L,
            subSummOpt_eq_some G A hB hN rfl hi_lt cand,
            subFullOpt_eq_some G A hB hN rfl hi_lt cand]
          dsimp only; rw [List.length_append]
          exact (add_le_add ((List.length_filterMap_le _ _).trans (List.length_filter_le _ _))
            ((List.length_filterMap_le _ _).trans (List.length_filter_le _ _))).trans (by omega)
        · simp
      have hsend_t_mem : ∀ m dest w,
          (dest, w) ∈ P.send (r0 + 1 + d + t) m (P.exec inp (r0 + 1 + d + t) m) ↔
            (mpcDecodeNode B L m).1.val = ℓ + 1 ∧
            ∃ (c : ℕ) (hc : c < mpcLevelSize B L ℓ), c / B = (mpcDecodeNode B L m).2.val ∧
              dest = mpcNodeId B L ⟨ℓ, by omega⟩ ⟨c, hc⟩ ∧
              let pos := subtreePositions B N ℓ c
              let hne : pos ≠ [] := subtreePositions_nonempty hB hN rfl hc
              (w = MPCTreeWord.downLeft
                  (globalAgg G A cand ((mpcSortedItems G).get (pos.head hne)).1) ∨
               w = MPCTreeWord.downRight
                  (globalAgg G A cand ((mpcSortedItems G).get (pos.getLast hne)).1)) := by
        intro m dest w
        rw [mpcTreeRelaxProto_send_down G A B hB hn (by dsimp only [d, L, N] at ht1; omega) hphase]
        by_cases hdec : (mpcDecodeNode B L m).1.val = ℓ + 1
        · have hdec' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val =
              mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) - 1 - t + 1 := hdec
          obtain ⟨_, _, _, _, hown, hcb_mem, hfull⟩ := hinv_t m
          have hi_lt : (mpcDecodeNode B L m).2.val < mpcLevelSize B L (ℓ + 1) :=
            mpcDecodeNode_snd_lt hdec
          have hneP := subtreePositions_nonempty hB hN rfl hi_lt
          have hfull' := hfull (by dsimp only [ℓ] at hdec; omega)
          rw [subSummOpt_congr_fst G A B cand hdec,
            subSummOpt_eq_some G A hB hN rfl hi_lt cand] at hown
          rw [subFullOpt_congr_fst G A B cand hdec,
            subFullOpt_eq_some G A hB hN rfl hi_lt cand] at hfull'
          simp only [hdec', ↓reduceDIte, hown, hfull']
          have hcb_m : ∀ c isL k_v a,
              (c, isL, k_v, a) ∈ (P.exec inp (r0 + 1 + d + t) m).childBounds ↔
                ∃ (hc : c < mpcLevelSize B L ℓ), c / B = (mpcDecodeNode B L m).2.val ∧
                  let pos := subtreePositions B N ℓ c
                  let hne : pos ≠ [] := subtreePositions_nonempty hB hN rfl hc
                  (isL = true ∧ k_v = ((mpcSortedItems G).get (pos.head hne)).1 ∧
                    a = subtreeAgg G A B ℓ c cand k_v) ∨
                  (isL = false ∧ k_v = ((mpcSortedItems G).get (pos.getLast hne)).1 ∧
                    a = subtreeAgg G A B ℓ c cand k_v) := fun c isL k_v a ↦ by
            have hsub : (mpcDecodeNode B L m).1.val - 1 = ℓ := by omega
            have h1 := hcb_mem (by omega) c isL k_v a
            rwa [hsub] at h1
          let lkP := ((mpcSortedItems G).get
            ((subtreePositions B N (ℓ + 1) (mpcDecodeNode B L m).2.val).head hneP)).1
          let rkP := ((mpcSortedItems G).get
            ((subtreePositions B N (ℓ + 1) (mpcDecodeNode B L m).2.val).getLast hneP)).1
          have hresolve : ∀ b ∈ (P.exec inp (r0 + 1 + d + t) m).childBounds,
              resolveChildKey A lkP rkP (globalAgg G A cand lkP) (globalAgg G A cand rkP)
                (P.exec inp (r0 + 1 + d + t) m).childBounds b.2.2.1 =
                globalAgg G A cand b.2.2.1 := by
            intro b hb
            rw [resolveChildKey_eq]
            split_ifs with h1 h2
            · rw [h1]
            · rw [h2]
            · rw [foldKeyList_childBounds_eq_subtreeAgg G A hB hN rfl cand _ hcb_m
                ⟨b.1, b.2.1, b.2.2.2, hb⟩]
              rcases (hcb_m b.1 b.2.1 b.2.2.1 b.2.2.2).mp hb with ⟨hc, hc_div, hcas⟩
              have hneC := subtreePositions_nonempty hB hN rfl hc
              have hex_p : ∃ p ∈ subtreePositions B N (ℓ + 1) (mpcDecodeNode B L m).2.val,
                  ((mpcSortedItems G).get p).1 = b.2.2.1 := by
                have hmem_in_P : ∀ q ∈ subtreePositions B N ℓ b.1,
                    q ∈ subtreePositions B N (ℓ + 1) (mpcDecodeNode B L m).2.val := by
                  intro q hq
                  have hq_div : q.val / B ^ (ℓ + 1) = b.1 :=
                    (mem_subtreePositions_iff _ _ _ _ _).mp hq
                  rw [mem_subtreePositions_iff, pow_succ, ← Nat.div_div_eq_div_mul, hq_div, hc_div]
                rcases hcas with ⟨_, hk, _⟩ | ⟨_, hk, _⟩
                · exact ⟨_, hmem_in_P _ (List.head_mem hneC), hk.symm⟩
                · exact ⟨_, hmem_in_P _ (List.getLast_mem hneC), hk.symm⟩
              exact subtreeAgg_eq_globalAgg_of_strict G A cand
                (List.head?_eq_some_head hneP) (List.getLast?_eq_some_getLast hneP)
                (fun h ↦ h1 h.symm) (fun h ↦ h2 h.symm) hex_p
          simp only [List.mem_append, List.mem_filterMap, List.mem_filter]
          constructor
          · rintro (⟨b, ⟨hb, hbL⟩, hsome⟩ | ⟨b, ⟨hb, hbR⟩, hsome⟩)
            · split_ifs at hsome with hc
              · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                rcases (hcb_m b.1 b.2.1 b.2.2.1 b.2.2.2).mp hb with
                  ⟨_, hc_div, ⟨_, hk_eq, _⟩ | ⟨hf, _⟩⟩
                · refine ⟨hdec, b.1, hc, hc_div, hsome.1.symm, Or.inl ?_⟩
                  rw [← hsome.2, hresolve b hb, hk_eq]
                · simp [hbL] at hf
            · split_ifs at hsome with hc
              · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                rcases (hcb_m b.1 b.2.1 b.2.2.1 b.2.2.2).mp hb with
                  ⟨_, hc_div, ⟨ht, _⟩ | ⟨_, hk_eq, _⟩⟩
                · simp at hbR; simp [hbR] at ht
                · refine ⟨hdec, b.1, hc, hc_div, hsome.1.symm, Or.inr ?_⟩
                  rw [← hsome.2, hresolve b hb, hk_eq]
          · rintro ⟨_, c, hc, hc_div, rfl, rfl | rfl⟩
            · left
              have hneC := subtreePositions_nonempty hB hN rfl hc
              let kL := ((mpcSortedItems G).get ((subtreePositions B N ℓ c).head hneC)).1
              let b := (c, true, kL, subtreeAgg G A B ℓ c cand kL)
              have hb : b ∈ (P.exec inp (r0 + 1 + d + t) m).childBounds :=
                (hcb_m c true kL _).mpr ⟨hc, hc_div, Or.inl ⟨rfl, rfl, rfl⟩⟩
              refine ⟨b, ⟨hb, rfl⟩, ?_⟩
              have hc' : c < mpcLevelSize B (((mpcSortedItems G).length + B - 1) / B)
                  (mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) - 1 - t) := hc
              dsimp only [b]
              simp only [hc', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
              exact ⟨rfl, congrArg MPCTreeWord.downLeft (hresolve b hb)⟩
            · right
              have hneC := subtreePositions_nonempty hB hN rfl hc
              let kR := ((mpcSortedItems G).get ((subtreePositions B N ℓ c).getLast hneC)).1
              let b := (c, false, kR, subtreeAgg G A B ℓ c cand kR)
              have hb : b ∈ (P.exec inp (r0 + 1 + d + t) m).childBounds :=
                (hcb_m c false kR _).mpr ⟨hc, hc_div, Or.inr ⟨rfl, rfl, rfl⟩⟩
              refine ⟨b, ⟨hb, rfl⟩, ?_⟩
              have hc' : c < mpcLevelSize B (((mpcSortedItems G).length + B - 1) / B)
                  (mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) - 1 - t) := hc
              dsimp only [b]
              simp only [hc', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
              exact ⟨rfl, congrArg MPCTreeWord.downRight (hresolve b hb)⟩
        · have hdec' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val ≠
              mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) - 1 - t + 1 := hdec
          simp only [hdec', ↓reduceDIte, List.not_mem_nil, false_iff]
          intro h; exact hdec h.1
      have hinbox_t_mem : ∀ j src w,
          (src, w) ∈ P.inboxOf (r0 + 1 + d + t) (P.exec inp (r0 + 1 + d + t)) j ↔
            ∃ (hc : (mpcDecodeNode B L j).2.val < mpcLevelSize B L ℓ),
              (mpcDecodeNode B L j).1.val = ℓ ∧
              src = mpcNodeId B L ⟨ℓ + 1, by omega⟩
                ⟨(mpcDecodeNode B L j).2.val / B, div_lt_mpcLevelSize_succ hB hL hc⟩ ∧
              let pos := subtreePositions B N ℓ (mpcDecodeNode B L j).2.val
              let hne : pos ≠ [] := subtreePositions_nonempty hB hN rfl hc
              (w = MPCTreeWord.downLeft
                  (globalAgg G A cand ((mpcSortedItems G).get (pos.head hne)).1) ∨
               w = MPCTreeWord.downRight
                  (globalAgg G A cand ((mpcSortedItems G).get (pos.getLast hne)).1)) := by
        intro j src w; rw [mem_inboxOf_iff, hsend_t_mem]
        constructor
        · rintro ⟨hℓs, c, hc, hc_div, hdest_eq, hwor⟩
          have hj_lv : (mpcDecodeNode B L j).1.val = ℓ := by rw [hdest_eq, mpcDecodeNode_id_fst]
          have hj_c : (mpcDecodeNode B L j).2.val = c := by rw [hdest_eq, mpcDecodeNode_id_snd]
          refine ⟨hj_c.symm ▸ hc, hj_lv, ?_, by simpa [hj_c] using hwor⟩
          have hpar := mpcNodeId_of_decode_eq (by omega : ℓ + 1 < d + 1)
            (div_lt_mpcLevelSize_succ hB hL hc) hℓs hc_div.symm
          simpa [hj_c] using hpar
        · rintro ⟨hc, hj_lv, rfl, hwor⟩
          have hj_eq : j = mpcNodeId B L ⟨ℓ, by omega⟩ ⟨(mpcDecodeNode B L j).2.val, hc⟩ :=
            mpcNodeId_of_decode_eq (by omega) hc hj_lv rfl
          exact ⟨mpcDecodeNode_id_fst ⟨ℓ + 1, _⟩ ⟨_, _⟩, (mpcDecodeNode B L j).2.val, hc,
            (mpcDecodeNode_id_snd ⟨ℓ + 1, _⟩
              ⟨(mpcDecodeNode B L j).2.val / B, div_lt_mpcLevelSize_succ hB hL hc⟩).symm,
            hj_eq, hwor⟩
      have hinbox_t_len : ∀ j,
          (P.inboxOf (r0 + 1 + d + t) (P.exec inp (r0 + 1 + d + t)) j).length ≤ 4 * B := by
        intro j
        by_cases hj : (mpcDecodeNode B L j).1.val = ℓ
        · have hc : (mpcDecodeNode B L j).2.val < mpcLevelSize B L ℓ := mpcDecodeNode_snd_lt hj
          let par := mpcNodeId B L ⟨ℓ + 1, by omega⟩
            ⟨(mpcDecodeNode B L j).2.val / B, div_lt_mpcLevelSize_succ hB hL hc⟩
          exact (inboxOf_length_le_of_unique_sender P (r0 + 1 + d + t)
            (P.exec inp (r0 + 1 + d + t)) j par fun s w hmem ↦
            ((hinbox_t_mem j s w).mp hmem).choose_spec.2.1).trans (hsend_t_len par)
        · rw [inboxOf_eq_nil_of_no_sender P (r0 + 1 + d + t) (P.exec inp (r0 + 1 + d + t)) j
            fun s w hmem ↦ hj ((hinbox_t_mem j s w).mp hmem).choose_spec.1]; simp
      refine ⟨?_, ?_, ?_⟩
      · intro m
        rw [show r0 + 1 + d + (t + 1) = (r0 + 1 + d + t) + 1 by omega, MPCProtocol.exec_succ,
          mpcTreeRelaxProto_recv_down G A B hB hn (by dsimp only [d, L, N] at ht1; omega) hphase]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv_t m
        by_cases hm_lv : (mpcDecodeNode B L m).1.val = ℓ
        · have hm_lv' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val =
              mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) - 1 - t := hm_lv
          have hc : (mpcDecodeNode B L m).2.val < mpcLevelSize B L ℓ := mpcDecodeNode_snd_lt hm_lv
          have hneC := subtreePositions_nonempty hB hN rfl hc
          simp only [hm_lv', ↓reduceIte]
          have hL_eq : findDownLeft (P.inboxOf (r0 + 1 + d + t) (P.exec inp (r0 + 1 + d + t)) m)
                A.bot = globalAgg G A cand ((mpcSortedItems G).get
                  ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).head hneC)).1 :=
            findDownLeft_eq_of_unique _ A.bot _
              ⟨_, (hinbox_t_mem m _ _).mpr ⟨hc, hm_lv, rfl, Or.inl rfl⟩⟩
              (fun src v hmem ↦ by
                rcases (hinbox_t_mem m src _).mp hmem with ⟨_, _, _, hw | hw⟩
                · exact MPCTreeWord.downLeft.inj hw
                · cases hw)
          have hR_eq : findDownRight (P.inboxOf (r0 + 1 + d + t) (P.exec inp (r0 + 1 + d + t)) m)
                A.bot = globalAgg G A cand ((mpcSortedItems G).get
                  ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).getLast hneC)).1 :=
            findDownRight_eq_of_unique _ A.bot _
              ⟨_, (hinbox_t_mem m _ _).mpr ⟨hc, hm_lv, rfl, Or.inr rfl⟩⟩
              (fun src v hmem ↦ by
                rcases (hinbox_t_mem m src _).mp hmem with ⟨_, _, _, hw | hw⟩
                · cases hw
                · exact MPCTreeWord.downRight.inj hw)
          rw [hL_eq, hR_eq]
          have hfull_eq : some (globalAgg G A cand ((mpcSortedItems G).get
                ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).head hneC)).1,
              globalAgg G A cand ((mpcSortedItems G).get
                ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).getLast hneC)).1) =
              subFullOpt G A B cand (mpcDecodeNode B L m).1.val (mpcDecodeNode B L m).2.val := by
            rw [subFullOpt_congr_fst G A B cand hm_lv,
              subFullOpt_eq_some G A hB hN rfl hc cand]
          by_cases hℓ0 : ℓ = 0
          · have hown_eq : (P.exec inp (r0 + 1 + d + t) m).ownBounds =
                some (((mpcSortedItems G).get
                    ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).head hneC)).1,
                  subtreeAgg G A B ℓ (mpcDecodeNode B L m).2.val cand
                    ((mpcSortedItems G).get
                      ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).head hneC)).1,
                  ((mpcSortedItems G).get
                    ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).getLast hneC)).1,
                  subtreeAgg G A B ℓ (mpcDecodeNode B L m).2.val cand
                    ((mpcSortedItems G).get
                      ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).getLast hneC)).1) := by
              rw [h5, subSummOpt_congr_fst G A B cand hm_lv,
                subSummOpt_eq_some G A hB hN rfl hc cand]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hℓ0), hown_eq]
            dsimp only
            have hm0 : (mpcDecodeNode B L m).1.val = 0 := hm_lv.trans hℓ0
            have hitems_prev := h1 (by omega) hm0
            have hfinal : ((P.exec inp (r0 + 1 + d + t) m).items.map fun e ↦
                let v := ((mpcSortedItems G).get e.1).1
                let kvs := (P.exec inp (r0 + 1 + d + t) m).items.map fun e' ↦
                  (((mpcSortedItems G).get e'.1).1, e'.2.2)
                let lk := ((mpcSortedItems G).get
                  ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).head hneC)).1
                let rk := ((mpcSortedItems G).get
                  ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).getLast hneC)).1
                let nv := if v = lk then globalAgg G A cand lk
                  else if v = rk then globalAgg G A cand rk
                  else foldKeyList A kvs v
                (e.1, nv, nv)) =
                (mpcLeafPositions B N (mpcDecodeNode B L m).2.val).map fun p ↦
                  (p, val' ((mpcSortedItems G).get p).1, val' ((mpcSortedItems G).get p).1) := by
              rw [hitems_prev, List.map_map]
              refine List.map_congr_left fun p hp ↦ ?_
              dsimp only [Function.comp_apply]
              have hp_sub : p ∈ subtreePositions B N ℓ (mpcDecodeNode B L m).2.val := by
                rw [hℓ0, subtreePositions_zero]; exact hp
              have hnv : (let v := ((mpcSortedItems G).get p).1
                  let kvs := ((mpcLeafPositions B N (mpcDecodeNode B L m).2.val).map fun p' ↦
                    (p', val ((mpcSortedItems G).get p').1, cand p')).map fun e' ↦
                    (((mpcSortedItems G).get e'.1).1, e'.2.2)
                  let lk := ((mpcSortedItems G).get
                    ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).head hneC)).1
                  let rk := ((mpcSortedItems G).get
                    ((subtreePositions B N ℓ (mpcDecodeNode B L m).2.val).getLast hneC)).1
                  if v = lk then globalAgg G A cand lk
                  else if v = rk then globalAgg G A cand rk
                  else foldKeyList A kvs v) = val' ((mpcSortedItems G).get p).1 := by
                dsimp only
                split_ifs with hv1 hv2
                · rw [← hglobal_eq, hv1]
                · rw [← hglobal_eq, hv2]
                · have hfold_sub : foldKeyList A
                      (((mpcLeafPositions B N (mpcDecodeNode B L m).2.val).map fun p' ↦
                        (p', val ((mpcSortedItems G).get p').1, cand p')).map fun e' ↦
                        (((mpcSortedItems G).get e'.1).1, e'.2.2))
                      ((mpcSortedItems G).get p).1 =
                      subtreeAgg G A B ℓ (mpcDecodeNode B L m).2.val cand
                        ((mpcSortedItems G).get p).1 := by
                    rw [List.map_map, subtreeAgg_eq_foldKeyList, hℓ0, subtreePositions_zero]; rfl
                  rw [hfold_sub, ← hglobal_eq]
                  exact subtreeAgg_eq_globalAgg_of_strict G A cand
                    (List.head?_eq_some_head hneC) (List.getLast?_eq_some_getLast hneC)
                    (fun h ↦ hv1 h.symm) (fun h ↦ hv2 h.symm) ⟨p, hp_sub, rfl⟩
              exact Prod.ext rfl (Prod.ext hnv hnv)
            exact ⟨fun h ↦ by dsimp only [ℓ] at hℓ0; omega, fun _ _ ↦ hfinal,
              fun h ↦ (h hm0).elim, by simpa only [List.length_map] using h4,
              hown_eq.symm.trans h5, h6, fun _ ↦ hfull_eq⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hℓ0)]
            exact ⟨fun _ ↦ h1 (by omega), fun h ↦ by dsimp only [ℓ] at hℓ0; omega,
              h3, h4, h5, h6, fun _ ↦ hfull_eq⟩
        · have hm_lv' : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val ≠
              mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) - 1 - t := hm_lv
          simp only [hm_lv', ↓reduceIte]
          exact ⟨fun _ ↦ h1 (by omega), fun ht_eq hm0 ↦ by dsimp only [ℓ] at hm_lv; omega,
            h3, h4, h5, h6, fun hge ↦ h7 (by dsimp only [ℓ] at hm_lv; omega)⟩
      · intro u hu m
        by_cases hut : u < t
        · exact hsend_prev u hut m
        · have hu_eq : u = t := by omega
          subst hu_eq; exact hsend_t_len m
      · intro u hu m
        by_cases hut : u < t
        · exact hinbox_prev u hut m
        · have hu_eq : u = t := by omega
          subst hu_eq; exact hinbox_t_len m
  obtain ⟨hDown_d, hDown_send, hDown_inbox⟩ := hDown d le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk m
    by_cases hk0 : k = 0
    · subst hk0; simpa using hst0_sz m
    · by_cases hup : k ≤ d
      · have hinv := (hUp (k - 1) (by omega)).1 m
        rw [show r0 + k = r0 + 1 + (k - 1) by omega]
        exact hsz_of _ hinv.2.2.1
      · have hinv := (hDown (k - 1 - d) (by omega)).1 m
        rw [show r0 + k = r0 + 1 + d + (k - 1 - d) by omega]
        exact hsz_of _ hinv.2.2.2.1
  · intro k hk m
    by_cases hk0 : k = 0
    · subst hk0; simpa using hsend0_len m
    · by_cases hup : k ≤ d
      · rw [show r0 + k = r0 + 1 + (k - 1) by omega]; exact hUp_send (k - 1) (by omega) m
      · rw [show r0 + k = r0 + 1 + d + (k - 1 - d) by omega]
        exact hDown_send (k - 1 - d) (by omega) m
  · intro k hk m
    by_cases hk0 : k = 0
    · subst hk0; simpa using hinbox0_len m
    · by_cases hup : k ≤ d
      · rw [show r0 + k = r0 + 1 + (k - 1) by omega]; exact hUp_inbox (k - 1) (by omega) m
      · rw [show r0 + k = r0 + 1 + d + (k - 1 - d) by omega]
        exact hDown_inbox (k - 1 - d) (by omega) m
  · intro m
    rw [show r0 + (2 * d + 1) = r0 + 1 + d + d by omega]
    obtain ⟨_, h2, h3, h4, _, _, _⟩ := hDown_d m
    exact ⟨h2 rfl, h3, h4⟩

private theorem mpcTreeRelaxProto_iter_inv {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ Fintype.card V) (initVal : V → α) :
    let N := (mpcSortedItems G).length
    let L := (N + B - 1) / B
    let d := mpcTreeHeight B L
    let P := mpcTreeRelaxProto G A B hB hn
    let inp := mpcTreeInitInput G B initVal
    ∀ numIters : ℕ,
      (∀ r ≤ numIters * (2 * d + 1), ∀ m, P.stateSize (P.exec inp r m) ≤ 4 * B) ∧
      (∀ r < numIters * (2 * d + 1), ∀ m, (P.send r m (P.exec inp r m)).length ≤ 4 * B) ∧
      (∀ r < numIters * (2 * d + 1), ∀ m, (P.inboxOf r (P.exec inp r) m).length ≤ 4 * B) ∧
      (∀ m,
        let st := P.exec inp (numIters * (2 * d + 1)) m
        let dec := mpcDecodeNode B L m
        let cur := (A.step G)^[numIters] initVal
        (dec.1.val = 0 → st.items = (mpcLeafPositions B N dec.2.val).map fun p ↦
          (p, cur ((mpcSortedItems G).get p).1, cur ((mpcSortedItems G).get p).1)) ∧
        (dec.1.val ≠ 0 → st.items = []) ∧
        st.items.length + st.childBounds.length ≤ 2 * B) := by
  intro N L d P inp numIters
  induction numIters with
  | zero =>
    have h0 : ∀ m,
        let st := P.exec inp 0 m
        let dec := mpcDecodeNode B L m
        (dec.1.val = 0 → st.items = (mpcLeafPositions B N dec.2.val).map fun p ↦
          (p, initVal ((mpcSortedItems G).get p).1, initVal ((mpcSortedItems G).get p).1)) ∧
        (dec.1.val ≠ 0 → st.items = []) ∧
        st.items.length + st.childBounds.length ≤ 2 * B := by
      intro m
      rw [MPCProtocol.exec_zero, mpcTreeRelaxProto_init]
      dsimp only [inp]; rw [mpcTreeInitInput_eq]
      by_cases h0 : (mpcDecodeNode B (((mpcSortedItems G).length + B - 1) / B) m).1.val = 0
      · simp only [h0, ↓reduceIte, List.filterMap_map]
        have hfm : List.filterMap (fun p ↦ some
            (p, initVal ((mpcSortedItems G).get p).1, initVal ((mpcSortedItems G).get p).1))
            (mpcLeafPositions B N (mpcDecodeNode B L m).2.val) =
            (mpcLeafPositions B N (mpcDecodeNode B L m).2.val).map fun p ↦
              (p, initVal ((mpcSortedItems G).get p).1, initVal ((mpcSortedItems G).get p).1) := by
          induction (mpcLeafPositions B N (mpcDecodeNode B L m).2.val) <;> simp
        refine ⟨fun _ ↦ hfm, fun h ↦ (h h0).elim, ?_⟩
        change (List.filterMap (fun p ↦ some
            (p, initVal ((mpcSortedItems G).get p).1, initVal ((mpcSortedItems G).get p).1))
            (mpcLeafPositions B N (mpcDecodeNode B L m).2.val)).length + [].length ≤ 2 * B
        rw [hfm, List.length_map, List.length_nil, add_zero]
        exact (mpcLeafPositions_length_le (by omega) N _).trans (by omega)
      · simp only [h0, ↓reduceIte]
        exact ⟨fun h ↦ (h0 h).elim, fun _ ↦ rfl, by simp⟩
    refine ⟨fun r hr m ↦ ?_, fun _ hr ↦ by simp at hr, fun _ hr ↦ by simp at hr,
      fun m ↦ by simpa using h0 m⟩
    have hr0 : r = 0 := by omega
    subst hr0
    have hcb : (P.exec inp 0 m).items.length + (P.exec inp 0 m).childBounds.length ≤ 2 * B :=
      (h0 m).2.2
    rw [mpcTreeRelaxProto_stateSize]; omega
  | succ t ih =>
    obtain ⟨hst_t, hsend_t, hinbox_t, hinv_t⟩ := ih
    obtain ⟨hst_1, hsend_1, hinbox_1, hinv_1⟩ :=
      mpcTreeRelaxProto_one_iter G A B hB hn initVal t ((A.step G)^[t] initVal) hinv_t
    have hmul : (t + 1) * (2 * d + 1) = t * (2 * d + 1) + (2 * d + 1) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr m
      by_cases hlt : r < t * (2 * d + 1)
      · exact hst_t r hlt.le m
      · by_cases hlt2 : r < t * (2 * d + 1) + (2 * d + 1)
        · have hr_eq : r = t * (2 * d + 1) + (r - t * (2 * d + 1)) := by omega
          rw [hr_eq]
          exact hst_1 (r - t * (2 * d + 1)) (by dsimp only [d, L, N] at *; omega) m
        · have hr_eq : r = t * (2 * d + 1) + (2 * d + 1) := by omega
          rw [hr_eq]
          have hcb : (P.exec inp (t * (2 * d + 1) + (2 * d + 1)) m).items.length +
              (P.exec inp (t * (2 * d + 1) + (2 * d + 1)) m).childBounds.length ≤ 2 * B :=
            (hinv_1 m).2.2
          rw [mpcTreeRelaxProto_stateSize]; omega
    · intro r hr m
      by_cases hlt : r < t * (2 * d + 1)
      · exact hsend_t r hlt m
      · have hr_eq : r = t * (2 * d + 1) + (r - t * (2 * d + 1)) := by omega
        rw [hr_eq]
        exact hsend_1 (r - t * (2 * d + 1)) (by dsimp only [d, L, N] at *; omega) m
    · intro r hr m
      by_cases hlt : r < t * (2 * d + 1)
      · exact hinbox_t r hlt m
      · have hr_eq : r = t * (2 * d + 1) + (r - t * (2 * d + 1)) := by omega
        rw [hr_eq]
        exact hinbox_1 (r - t * (2 * d + 1)) (by dsimp only [d, L, N] at *; omega) m
    · intro m
      rw [hmul, Function.iterate_succ_apply']
      exact hinv_1 m

/-! ### Main Theorems: `mpcTreeRelaxProto_valid` and `mpcTreeRelaxProto_correct` -/

/-- `mpcTreeRelaxProto` satisfies `ValidMPC` with per-machine memory `4 * B` across any `numIters`
iterations (`numIters * (2 * mpcTreeHeight B L + 1)` rounds). -/
theorem mpcTreeRelaxProto_valid {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ Fintype.card V) (initVal : V → α) (numIters : ℕ) :
    (mpcTreeRelaxProto G A B hB hn).ValidMPC (4 * B) (mpcTreeInitInput G B initVal)
      (numIters * (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1)) := by
  obtain ⟨hst, hsend, hinbox, _⟩ := mpcTreeRelaxProto_iter_inv G A B hB hn initVal numIters
  refine ⟨fun m ↦ ?_, hst, hsend, hinbox⟩
  rw [mpcTreeInitInput_eq]
  split_ifs
  · rw [List.length_map]
    exact (mpcLeafPositions_length_le (by omega) _ _).trans (by omega)
  · simp

/-- Exactness of `mpcTreeRelaxProto`: after `numIters * (2 * d + 1)` MPC rounds, every vertex
outputs `(A.step G)^[numIters] initVal u`. -/
theorem mpcTreeRelaxProto_correct {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ Fintype.card V) (initVal : V → α) (numIters : ℕ) (u : V) :
    (mpcTreeRelaxProto G A B hB hn).run (mpcTreeInitInput G B initVal)
        (numIters * (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1)) u =
      (A.step G)^[numIters] initVal u := by
  obtain ⟨_, _, _, hinv⟩ := mpcTreeRelaxProto_iter_inv G A B hB hn initVal numIters
  let N := (mpcSortedItems G).length
  let L := (N + B - 1) / B
  let d := mpcTreeHeight B L
  let p := mpcSelfPos G u
  let leafId := mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩ ⟨p.val / B, div_lt_leafCount hB p⟩
  have hleaf := (hinv leafId).1 (mpcDecodeNode_id_fst _ _)
  have hdec : (mpcDecodeNode B L leafId).2.val = p.val / B := mpcDecodeNode_id_snd _ _
  rw [MPCProtocol.run_eq, mpcTreeRelaxProto_output]
  dsimp only
  rw [show leafId = mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩ ⟨p.val / B, div_lt_leafCount hB p⟩
    from rfl] at hleaf hdec
  rw [hleaf, hdec]
  have hp_mem : p ∈ mpcLeafPositions B N (p.val / B) := (mem_mpcLeafPositions_iff _ _ _ _).mpr rfl
  have hfind := find?_unique_val
    ((mpcLeafPositions B N (p.val / B)).map fun q ↦
      (q, ((A.step G)^[numIters] initVal) ((mpcSortedItems G).get q).1,
        ((A.step G)^[numIters] initVal) ((mpcSortedItems G).get q).1))
    (fun e ↦ decide (e.1 = p)) (fun e ↦ e.2.1) ((A.step G)^[numIters] initVal u)
    ⟨(p, _, _), List.mem_map.mpr ⟨p, hp_mem, rfl⟩, by simp⟩
    (fun e he hdec_p ↦ by
      rcases List.mem_map.mp he with ⟨q, _, rfl⟩
      have hqp : q = p := decide_eq_true_eq.mp hdec_p
      subst hqp
      dsimp only [p]
      rw [mpcSelfPos_get])
  rcases hfind with ⟨e, heq, hval⟩
  rw [heq]
  exact hval

end Papers.arxiv_1911_07154

end
