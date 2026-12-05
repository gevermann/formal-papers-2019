module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.BoundedCycleNet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Section 8.2 (Part 2b): Exact Bounded-Cycle Permanent Evaluation of Constraint Networks

Proves `sum_external_net` and combines it with `sum_boundedCycles_couplerBlocks` to establish
`boundedCyclePerm_constraintNet`: the exact evaluation of the bounded-cycle permanent of `netMat N`.
-/

namespace Papers.lipics_ipec_2019_3

open MvPolynomial

public section

variable {K : Type*} [CommRing K] {p : ℕ}

/-- Key characterization of the external permutation sum after removing all coupler blocks. -/
theorem sum_external_net (N : ConstraintNet K p) (k : ℕ) (b : Fin N.M → Bool) :
    (∑ τ ∈ boundedCycleFinset
        {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b} 6 (7 + 3 * k),
      ∏ x : {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b},
        netMat N x.1 (τ x).1) =
    ∑ e ∈ weightKVectors N.q k,
      ∑ act : Fin N.W → Bool,
        if (∀ w, N.forcedZero w = true → act w = true) ∧
           (∀ pt ∈ absPorts N b, N.portTraversed e act pt = false) then
          (∏ j : Fin N.q, if e j then 1 else N.selLoopWeight j) *
          (∏ w : Fin N.W, if act w then N.wireWeight w else 1) *
          (∏ pt : PortId N.q N.W,
            if pt ∈ absPorts N b then 1
            else if N.portTraversed e act pt then N.portExitScale pt
            else N.portDiag pt)
        else 0 := by
  classical
  rw [boundedCycleFinset_eq_filter]
  let Ext := {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b}
  let ValidEA : Finset ((Fin N.q → Bool) × (Fin N.W → Bool)) :=
    (weightKVectors N.q k ×ˢ Finset.univ).filter fun ea =>
      (∀ w, N.forcedZero w = true → ea.2 w = true) ∧
      (∀ pt ∈ absPorts N b, N.portTraversed ea.1 ea.2 pt = false)
  let GoodPerm : Finset (Equiv.Perm Ext) :=
    (Finset.univ.filter (HasBoundedCycles 6 (7 + 3 * k))).filter fun τ =>
      ∀ x : Ext, netMat N x.1 (τ x).1 ≠ 0
  have hLHS_nz :
      (∑ τ ∈ Finset.univ.filter (HasBoundedCycles 6 (7 + 3 * k) : Equiv.Perm Ext → Prop),
        ∏ x : Ext, netMat N x.1 (τ x).1) =
      ∑ τ ∈ GoodPerm, ∏ x : Ext, netMat N x.1 (τ x).1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun τ hτ hnot => ?_
    have hex : ∃ x : Ext, netMat N x.1 (τ x).1 = 0 := by
      by_contra hall; push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨hτ, hall⟩)
    obtain ⟨x₀, hx₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) hx₀
  have hRHS_eq :
      (∑ e ∈ weightKVectors N.q k, ∑ act : Fin N.W → Bool,
        if (∀ w, N.forcedZero w = true → act w = true) ∧
           (∀ pt ∈ absPorts N b, N.portTraversed e act pt = false) then
          (∏ j : Fin N.q, if e j then 1 else N.selLoopWeight j) *
          (∏ w : Fin N.W, if act w then N.wireWeight w else 1) *
          (∏ pt : PortId N.q N.W,
            if pt ∈ absPorts N b then 1
            else if N.portTraversed e act pt then N.portExitScale pt
            else N.portDiag pt)
        else 0) =
      ∑ ea ∈ ValidEA,
        (∏ j : Fin N.q, if ea.1 j then 1 else N.selLoopWeight j) *
        (∏ w : Fin N.W, if ea.2 w then N.wireWeight w else 1) *
        (∏ pt : PortId N.q N.W,
          if pt ∈ absPorts N b then 1
          else if N.portTraversed ea.1 ea.2 pt then N.portExitScale pt
          else N.portDiag pt) := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hLHS_nz, hRHS_eq]
  have hanchor_mem : ∀ r : Fin 7, NetVert.anchor (q := N.q) (W := N.W) (M := N.M) r ∉
      absorbedSet (netBlocks N) b := fun r h => by
    rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hselIn_mem : ∀ j : Fin N.q, NetVert.selIn (W := N.W) (M := N.M) j ∉
      absorbedSet (netBlocks N) b := fun j h => by
    rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hselOut_mem : ∀ j : Fin N.q, NetVert.selOut (W := N.W) (M := N.M) j ∉
      absorbedSet (netBlocks N) b := fun j h => by
    rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hwire_mem : ∀ w s, NetVert.wireNode (q := N.q) (M := N.M) w s ∉
      absorbedSet (netBlocks N) b := fun w s h => by
    rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hGood_extract : ∀ τ ∈ GoodPerm,
      ∃ ea, ∃ hea : ea ∈ ValidEA,
        τ = extPermOf N b ea.1 ea.2 (Finset.mem_filter.mp hea).2.2 := by
    intro τ hτ
    obtain ⟨hτ_hbM, hnz⟩ := Finset.mem_filter.mp hτ
    have hτ_hb : HasBoundedCycles 6 (7 + 3 * k) τ := (Finset.mem_filter.mp hτ_hbM).2
    have hnot_block : ∀ x : Ext, (∀ i, x.1 ≠ .blockU i) ∧ (∀ i, x.1 ≠ .blockV i) := fun x =>
      ⟨fun i hi => x.2 ((mem_absorbedSet_iff N b x.1).mpr (Or.inl ⟨i, hi⟩)),
       fun i hi => x.2 ((mem_absorbedSet_iff N b x.1).mpr (Or.inr (Or.inl ⟨i, hi⟩)))⟩
    have hanchor_lt : ∀ (r : Fin 7) (hr : r.val < 6),
        (τ ⟨.anchor r, hanchor_mem r⟩).1 = .anchor ⟨r.val + 1, by omega⟩ := fun r hr =>
      netMat_anchor_lt_ne_zero N hr (hnz ⟨.anchor r, hanchor_mem r⟩)
    have hanchor6 : (τ ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩).1 = .anchor ⟨0, by omega⟩ ∨
        ∃ j : Fin N.q, (τ ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩).1 = .selIn j :=
      netMat_anchor6_ne_zero N (hnz ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩)
    have hselIn_edge : ∀ j : Fin N.q,
        (τ ⟨.selIn j, hselIn_mem j⟩).1 = .selIn j ∨
        (τ ⟨.selIn j, hselIn_mem j⟩).1 = .port (.sel j) := fun j =>
      netMat_selIn_ne_zero N j (hnz ⟨.selIn j, hselIn_mem j⟩)
    have hportSel_edge : ∀ j (hmem : NetVert.port (.sel j) ∉ absorbedSet (netBlocks N) b),
        (τ ⟨.port (.sel j), hmem⟩).1 = .port (.sel j) ∨
        (τ ⟨.port (.sel j), hmem⟩).1 = .selOut j := fun j hmem =>
      netMat_port_sel_ne_zero N j (hnz ⟨.port (.sel j), hmem⟩)
        (hnot_block (τ ⟨.port (.sel j), hmem⟩)).1 (hnot_block (τ ⟨.port (.sel j), hmem⟩)).2
    have hselOut_edge : ∀ j : Fin N.q,
        (τ ⟨.selOut j, hselOut_mem j⟩).1 = .selOut j ∨
        (τ ⟨.selOut j, hselOut_mem j⟩).1 = .anchor ⟨0, by omega⟩ ∨
        ∃ j' : Fin N.q, j.val < j'.val ∧ (τ ⟨.selOut j, hselOut_mem j⟩).1 = .selIn j' := fun j =>
      netMat_selOut_ne_zero N j (hnz ⟨.selOut j, hselOut_mem j⟩)
    have hwireNode_edge : ∀ w s,
        (τ ⟨.wireNode w s, hwire_mem w s⟩).1 = .wireNode w s ∨
        (N.forcedZero w = false ∧ (τ ⟨.wireNode w s, hwire_mem w s⟩).1 = .port (.wire w s)) :=
      fun w s => netMat_wireNode_ne_zero N w s (hnz ⟨.wireNode w s, hwire_mem w s⟩)
    have hportWire_edge : ∀ w s (hmem : NetVert.port (.wire w s) ∉ absorbedSet (netBlocks N) b),
        (τ ⟨.port (.wire w s), hmem⟩).1 = .port (.wire w s) ∨
        (N.forcedZero w = false ∧
          (τ ⟨.port (.wire w s), hmem⟩).1 = .wireNode w (nextFin3 s)) := fun w s hmem =>
      netMat_port_wire_ne_zero N w s (hnz ⟨.port (.wire w s), hmem⟩)
        (hnot_block (τ ⟨.port (.wire w s), hmem⟩)).1 (hnot_block (τ ⟨.port (.wire w s), hmem⟩)).2
    let e : Fin N.q → Bool := fun j => decide ((τ ⟨.selIn j, hselIn_mem j⟩).1 = .port (.sel j))
    let act : Fin N.W → Bool := fun w =>
      decide ((τ ⟨.wireNode w ⟨0, by omega⟩, hwire_mem w _⟩).1 = .wireNode w ⟨0, by omega⟩)
    have hwire_coh : ∀ w : Fin N.W,
        (act w = true →
          (∀ s, (τ ⟨.wireNode w s, hwire_mem w s⟩).1 = .wireNode w s) ∧
          (∀ s (hmem : NetVert.port (.wire w s) ∉ absorbedSet (netBlocks N) b),
            (τ ⟨.port (.wire w s), hmem⟩).1 = .port (.wire w s))) ∧
        (act w = false →
          N.forcedZero w = false ∧
          (∀ s, NetVert.port (.wire w s) ∉ absorbedSet (netBlocks N) b) ∧
          (∀ s, (τ ⟨.wireNode w s, hwire_mem w s⟩).1 = .port (.wire w s)) ∧
          (∀ s (hmem : NetVert.port (.wire w s) ∉ absorbedSet (netBlocks N) b),
            (τ ⟨.port (.wire w s), hmem⟩).1 = .wireNode w (nextFin3 s))) := by
      intro w
      have hstep : ∀ s : Fin 3,
          (τ ⟨.wireNode w s, hwire_mem w s⟩).1 = .port (.wire w s) →
          ∃ (hmem : NetVert.port (.wire w s) ∉ absorbedSet (netBlocks N) b),
            (τ ⟨.port (.wire w s), hmem⟩).1 = .wireNode w (nextFin3 s) ∧
            (τ ⟨.wireNode w (nextFin3 s), hwire_mem w _⟩).1 = .port (.wire w (nextFin3 s)) := by
        intro s hs
        have hmem : NetVert.port (.wire w s) ∉ absorbedSet (netBlocks N) b :=
          hs ▸ (τ ⟨.wireNode w s, hwire_mem w s⟩).2
        have hp_not_fix : (τ ⟨.port (.wire w s), hmem⟩).1 ≠ .port (.wire w s) := fun hfix => by
          have := congrArg Subtype.val (τ.injective (Subtype.ext (hfix.trans hs.symm))); cases this
        have hp_move := (hportWire_edge w s hmem).resolve_left hp_not_fix |>.2
        have hw_not_fix : (τ ⟨.wireNode w (nextFin3 s), hwire_mem w _⟩).1 ≠
            .wireNode w (nextFin3 s) := fun hfix => by
          cases congrArg Subtype.val (τ.injective (Subtype.ext (hfix.trans hp_move.symm)))
        exact ⟨hmem, hp_move, (hwireNode_edge w (nextFin3 s)).resolve_left hw_not_fix |>.2⟩
      constructor
      · intro hact
        have h0 : (τ ⟨.wireNode w ⟨0, by omega⟩, hwire_mem w _⟩).1 = .wireNode w ⟨0, by omega⟩ :=
          of_decide_eq_true hact
        have hw_fix : ∀ s : Fin 3, (τ ⟨.wireNode w s, hwire_mem w s⟩).1 = .wireNode w s := by
          intro s
          rcases hwireNode_edge w s with hfix | ⟨_, hmov⟩
          · exact hfix
          · exfalso
            obtain ⟨_, _, h1⟩ := hstep s hmov
            obtain ⟨_, _, h2⟩ := hstep (nextFin3 s) h1
            rcases s with ⟨v, hv⟩
            interval_cases v
            · rw [h0] at hmov; cases hmov
            · change (τ ⟨.wireNode w ⟨0, by omega⟩, hwire_mem w _⟩).1 = _ at h2
              rw [h0] at h2; cases h2
            · change (τ ⟨.wireNode w ⟨0, by omega⟩, hwire_mem w _⟩).1 = _ at h1
              rw [h0] at h1; cases h1
        refine ⟨hw_fix, fun s hmem => ?_⟩
        rcases hportWire_edge w s hmem with hfix | ⟨_, hmov⟩
        · exact hfix
        · exfalso
          have := congrArg Subtype.val
            (τ.injective (Subtype.ext (hmov.trans (hw_fix (nextFin3 s)).symm)))
          cases this
      · intro hact
        have h0ne : (τ ⟨.wireNode w ⟨0, by omega⟩, hwire_mem w _⟩).1 ≠
            .wireNode w ⟨0, by omega⟩ := of_decide_eq_false hact
        obtain ⟨hfz, h0⟩ := (hwireNode_edge w ⟨0, by omega⟩).resolve_left h0ne
        obtain ⟨hm0, hp0, h1⟩ := hstep ⟨0, by omega⟩ h0
        obtain ⟨hm1, hp1, h2⟩ := hstep ⟨1, by omega⟩ h1
        obtain ⟨hm2, hp2, _⟩ := hstep ⟨2, by omega⟩ h2
        refine ⟨hfz, ?_, ?_, ?_⟩
        · rintro ⟨v, hv⟩; interval_cases v <;> assumption
        · rintro ⟨v, hv⟩; interval_cases v <;> assumption
        · rintro ⟨v, hv⟩ hmem; interval_cases v <;> assumption
    have hsel_true : ∀ j : Fin N.q, e j = true →
        ∃ (hmem : NetVert.port (.sel j) ∉ absorbedSet (netBlocks N) b),
          (τ ⟨.selIn j, hselIn_mem j⟩).1 = .port (.sel j) ∧
          (τ ⟨.port (.sel j), hmem⟩).1 = .selOut j ∧
          (τ ⟨.selOut j, hselOut_mem j⟩).1 ≠ .selOut j := by
      intro j hej
      have hin : (τ ⟨.selIn j, hselIn_mem j⟩).1 = .port (.sel j) := of_decide_eq_true hej
      have hmem : NetVert.port (.sel j) ∉ absorbedSet (netBlocks N) b :=
        hin ▸ (τ ⟨.selIn j, hselIn_mem j⟩).2
      have hp_ne : (τ ⟨.port (.sel j), hmem⟩).1 ≠ .port (.sel j) := fun hfix => by
        have := congrArg Subtype.val (τ.injective (Subtype.ext (hfix.trans hin.symm))); cases this
      have hp_out := (hportSel_edge j hmem).resolve_left hp_ne
      have ho_ne : (τ ⟨.selOut j, hselOut_mem j⟩).1 ≠ .selOut j := fun hfix => by
        cases congrArg Subtype.val (τ.injective (Subtype.ext (hfix.trans hp_out.symm)))
      exact ⟨hmem, hin, hp_out, ho_ne⟩
    have hsel_false : ∀ j : Fin N.q, e j = false →
        (τ ⟨.selIn j, hselIn_mem j⟩).1 = .selIn j ∧
        (∀ hmem : NetVert.port (.sel j) ∉ absorbedSet (netBlocks N) b,
          (τ ⟨.port (.sel j), hmem⟩).1 = .port (.sel j)) ∧
        (τ ⟨.selOut j, hselOut_mem j⟩).1 = .selOut j := by
      intro j hej
      have hin := (hselIn_edge j).resolve_right (of_decide_eq_false hej)
      have hport : ∀ hmem : NetVert.port (.sel j) ∉ absorbedSet (netBlocks N) b,
          (τ ⟨.port (.sel j), hmem⟩).1 = .port (.sel j) := by
        intro hmem
        let x := τ.symm ⟨.port (.sel j), hmem⟩
        have hτx : (τ x).1 = .port (.sel j) := congrArg Subtype.val (τ.apply_symm_apply _)
        have hx0 := hnz x; rw [hτx] at hx0; have hnb := hnot_block x
        rcases netMat_to_port_sel_ne_zero N j hx0 hnb.1 hnb.2 with hx1 | hx1
        · have hxe : x = ⟨.selIn j, hselIn_mem j⟩ := Subtype.ext hx1
          rw [hxe, hin] at hτx; cases hτx
        · have hxe : x = ⟨.port (.sel j), hmem⟩ := Subtype.ext hx1
          rwa [← hxe]
      have hout : (τ ⟨.selOut j, hselOut_mem j⟩).1 = .selOut j := by
        let x := τ.symm ⟨.selOut j, hselOut_mem j⟩
        have hτx : (τ x).1 = .selOut j := congrArg Subtype.val (τ.apply_symm_apply _)
        have hx0 := hnz x; rw [hτx] at hx0
        rcases netMat_to_selOut_ne_zero N j hx0 with hx1 | hx1
        · have hxe : x = ⟨.selOut j, hselOut_mem j⟩ := Subtype.ext hx1
          rwa [← hxe]
        · have hmem : NetVert.port (.sel j) ∉ absorbedSet (netBlocks N) b := hx1 ▸ x.2
          have hxe : x = ⟨.port (.sel j), hmem⟩ := Subtype.ext hx1
          rw [hxe, hport hmem] at hτx; cases hτx
      exact ⟨hin, hport, hout⟩
    let m : ℕ := (selSet e).card
    have hselIn_pre : ∀ j : Fin N.q, e j = true →
        ∃ x : Ext, (τ x).1 = .selIn j ∧
          (x.1 = .anchor ⟨6, by omega⟩ ∨ ∃ j' : Fin N.q, e j' = true ∧ j'.val < j.val ∧
            x.1 = .selOut j') := by
      intro j hej
      let x := τ.symm ⟨.selIn j, hselIn_mem j⟩
      have hτx : (τ x).1 = .selIn j := congrArg Subtype.val (τ.apply_symm_apply _)
      have hx0 := hnz x; rw [hτx] at hx0
      refine ⟨x, hτx, ?_⟩
      rcases netMat_to_selIn_ne_zero N j hx0 with hx1 | hx1 | ⟨j', hlt, hx1⟩
      · exact Or.inl hx1
      · have hxe : x = ⟨.selIn j, hselIn_mem j⟩ := Subtype.ext hx1
        obtain ⟨_, hin, _, _⟩ := hsel_true j hej
        rw [hxe, hin] at hτx; cases hτx
      · have hej' : e j' = true := by
          cases h : e j'
          · exfalso; have hxe : x = ⟨.selOut j', hselOut_mem j'⟩ := Subtype.ext hx1
            rw [hxe, (hsel_false j' h).2.2] at hτx; cases hτx
          · rfl
        exact Or.inr ⟨j', hej', hlt, hx1⟩
    have hord :
        (∀ hm : 0 < m, (τ ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩).1 = .selIn (selEmb e ⟨0, hm⟩).1) ∧
        (∀ (t : ℕ) (ht : t + 1 < m),
          (τ ⟨.selOut (selEmb e ⟨t, by omega⟩).1, hselOut_mem _⟩).1 =
            .selIn (selEmb e ⟨t + 1, ht⟩).1) := by
      have h0 : ∀ hm : 0 < m,
          (τ ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩).1 = .selIn (selEmb e ⟨0, hm⟩).1 := by
        intro hm
        have he0 : e (selEmb e ⟨0, hm⟩).1 = true := (Finset.mem_filter.mp (selEmb e ⟨0, hm⟩).2).2
        obtain ⟨x, hτx, hx⟩ := hselIn_pre (selEmb e ⟨0, hm⟩).1 he0
        rcases hx with hx6 | ⟨j', hej', hlt, _⟩
        · have hxe : x = ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩ := Subtype.ext hx6
          rwa [← hxe]
        · exfalso
          have hj'S : j' ∈ selSet e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej'⟩
          have hle : (selEmb e ⟨0, hm⟩).1 ≤ j' := by
            have hle_fin : (⟨0, hm⟩ : Fin m) ≤ (selEmb e).symm ⟨j', hj'S⟩ := Nat.zero_le _
            have hle_sub := (selEmb e).monotone hle_fin
            rw [(selEmb e).apply_symm_apply ⟨j', hj'S⟩] at hle_sub
            exact hle_sub
          exact Nat.not_lt.mpr hle hlt
      refine ⟨h0, fun t ht => ?_⟩
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        have he_next : e (selEmb e ⟨t + 1, ht⟩).1 = true :=
          (Finset.mem_filter.mp (selEmb e ⟨t + 1, ht⟩).2).2
        obtain ⟨x, hτx, hx⟩ := hselIn_pre (selEmb e ⟨t + 1, ht⟩).1 he_next
        rcases hx with hx6 | ⟨j', hej', hlt, hxo⟩
        · exfalso
          have hm : 0 < m := by omega
          have hxe : x = ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩ := Subtype.ext hx6
          rw [hxe, h0 hm] at hτx
          have : (⟨0, hm⟩ : Fin m) = ⟨t + 1, ht⟩ :=
            (selEmb e).injective (Subtype.ext (NetVert.selIn.inj hτx))
          have := congrArg Fin.val this; dsimp at this; omega
        · have hj'S : j' ∈ selSet e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej'⟩
          set s := (selEmb e).symm ⟨j', hj'S⟩
          have hs_val : (selEmb e s).1 = j' :=
            congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j', hj'S⟩)
          have hs_lt : s.val < t + 1 := by
            by_contra hge
            have hle_fin : (⟨t + 1, ht⟩ : Fin m) ≤ s := by change t + 1 ≤ s.val; omega
            have hle : (selEmb e ⟨t + 1, ht⟩).1 ≤ (selEmb e s).1 := (selEmb e).monotone hle_fin
            rw [hs_val] at hle; exact Nat.not_lt.mpr hle hlt
          by_cases hst : s.val = t
          · have hse : s = ⟨t, by omega⟩ := Fin.ext hst
            have hxe : x = ⟨.selOut (selEmb e ⟨t, by omega⟩).1, hselOut_mem _⟩ :=
              Subtype.ext (hxo.trans (congrArg NetVert.selOut
                (hs_val.symm.trans (congrArg (fun z => (selEmb e z).1) hse))))
            rwa [← hxe]
          · exfalso
            have hs_next := ih s.val (by omega) (by omega)
            have hxe : x = ⟨.selOut (selEmb e ⟨s.val, by omega⟩).1, hselOut_mem _⟩ :=
              Subtype.ext (hxo.trans (congrArg NetVert.selOut hs_val.symm))
            rw [hxe, hs_next] at hτx
            have : (⟨s.val + 1, by omega⟩ : Fin m) = ⟨t + 1, ht⟩ :=
              (selEmb e).injective (Subtype.ext (NetVert.selIn.inj hτx))
            have := congrArg Fin.val this; dsimp at this; omega
    have hanchor6_zero : m = 0 →
        (τ ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩).1 = .anchor ⟨0, by omega⟩ := by
      intro hm0
      rcases hanchor6 with h0 | ⟨j, hj⟩
      · exact h0
      · exfalso
        have hej : e j = true := by
          cases h : e j
          · cases congrArg Subtype.val
              (τ.injective (Subtype.ext (hj.trans (hsel_false j h).1.symm)))
          · rfl
        have : 0 < m := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩⟩
        omega
    have hlast_out : ∀ hm : 0 < m,
        (τ ⟨.selOut (selEmb e ⟨m - 1, by omega⟩).1, hselOut_mem _⟩).1 = .anchor ⟨0, by omega⟩ := by
      intro hm
      have he_last : e (selEmb e ⟨m - 1, by omega⟩).1 = true :=
        (Finset.mem_filter.mp (selEmb e ⟨m - 1, by omega⟩).2).2
      obtain ⟨_, _, _, ho_ne⟩ := hsel_true _ he_last
      rcases (hselOut_edge _).resolve_left ho_ne with ha0 | ⟨j', hlt, hj'⟩
      · exact ha0
      · exfalso
        have hej' : e j' = true := by
          cases h : e j'
          · cases congrArg Subtype.val
              (τ.injective (Subtype.ext (hj'.trans (hsel_false j' h).1.symm)))
          · rfl
        have hj'S : j' ∈ selSet e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej'⟩
        have hle : j' ≤ (selEmb e ⟨m - 1, by omega⟩).1 := by
          have hle_fin : (selEmb e).symm ⟨j', hj'S⟩ ≤ (⟨m - 1, by omega⟩ : Fin m) := by
            change ((selEmb e).symm ⟨j', hj'S⟩).val ≤ m - 1
            have := ((selEmb e).symm ⟨j', hj'S⟩).isLt; omega
          have hle_sub := (selEmb e).monotone hle_fin
          rw [(selEmb e).apply_symm_apply ⟨j', hj'S⟩] at hle_sub
          exact hle_sub
        exact Nat.not_lt.mpr hle hlt
    have hfz : ∀ w, N.forcedZero w = true → act w = true := fun w hw => by
      cases h : act w
      · exfalso; have := (hwire_coh w).2 h |>.1; rw [hw] at this; cases this
      · rfl
    have habs : ∀ pt ∈ absPorts N b, N.portTraversed e act pt = false := by
      intro pt hpt
      have hnot : NetVert.port (M := N.M) pt ∈ absorbedSet (netBlocks N) b :=
        (mem_absorbedSet_iff N b _).mpr (Or.inr (Or.inr ⟨pt, hpt, rfl⟩))
      cases pt with
      | sel j =>
        rw [ConstraintNet.portTraversed_sel]
        cases h : e j
        · rfl
        · exfalso; obtain ⟨hmem, _, _, _⟩ := hsel_true j h; exact hmem hnot
      | wire w s =>
        rw [ConstraintNet.portTraversed_wire]
        cases h : act w
        · exfalso; exact ((hwire_coh w).2 h).2.1 s hnot
        · rfl
    have hτ_eq : τ = extPermOf N b e act habs := by
      ext ⟨v, hv⟩
      have hnb := hnot_block ⟨v, hv⟩
      rw [extPermOf_val]
      cases v with
      | anchor r =>
        rw [extPermFun_anchor]
        by_cases hr : r.val < 6
        · simp only [hr, ↓reduceDIte]; exact hanchor_lt r hr
        · simp only [hr, ↓reduceDIte]
          have hr6 : r = ⟨6, by omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
          have hxe : (⟨.anchor r, hv⟩ : Ext) = ⟨.anchor ⟨6, by omega⟩, hanchor_mem _⟩ :=
            Subtype.ext (congrArg NetVert.anchor hr6)
          rw [hxe]
          by_cases hm : 0 < (selSet e).card
          · simp only [hm, ↓reduceDIte]; exact hord.1 hm
          · simp only [hm, ↓reduceDIte]; exact hanchor6_zero (show m = 0 by dsimp [m]; omega)
      | selIn j =>
        rw [extPermFun_selIn]
        cases hej : e j
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hsel_false j hej).1
        · simp only [↓reduceIte]; exact (hsel_true j hej).choose_spec.1
      | selOut j =>
        rw [extPermFun_selOut]
        by_cases hj : j ∈ selSet e
        · simp only [hj, ↓reduceDIte]
          set idx := (selEmb e).symm ⟨j, hj⟩
          have hj_eq : (selEmb e idx).1 = j :=
            congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩)
          by_cases hlt : idx.val + 1 < (selSet e).card
          · simp only [hlt, ↓reduceDIte]; simpa [hj_eq] using hord.2 idx.val hlt
          · simp only [hlt, ↓reduceDIte]
            have hm : 0 < (selSet e).card := Nat.lt_of_le_of_lt (Nat.zero_le idx.val) idx.isLt
            have hidx : idx = ⟨(selSet e).card - 1, by omega⟩ :=
              Fin.ext (by dsimp only; have := idx.isLt; omega)
            have hxe : (⟨.selOut j, hv⟩ : Ext) =
                ⟨.selOut (selEmb e ⟨m - 1, by omega⟩).1, hselOut_mem _⟩ :=
              Subtype.ext (congrArg NetVert.selOut
                (hj_eq.symm.trans (congrArg (fun t : Fin (selSet e).card => (selEmb e t).1) hidx)))
            rw [hxe]; exact hlast_out hm
        · simp only [hj, ↓reduceDIte]
          have hej : e j = false := by
            cases h : e j
            · rfl
            · exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
          exact (hsel_false j hej).2.2
      | wireNode w s =>
        rw [extPermFun_wireNode]
        cases haw : act w
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ((hwire_coh w).2 haw).2.2.1 s
        · simp only [↓reduceIte]; exact (hwire_coh w).1 haw |>.1 s
      | port pt =>
        cases pt with
        | sel j =>
          rw [extPermFun_port_sel]
          cases hej : e j
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hsel_false j hej).2.1 hv
          · simp only [↓reduceIte]; exact (hsel_true j hej).choose_spec.2.1
        | wire w s =>
          rw [extPermFun_port_wire]
          cases haw : act w
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ((hwire_coh w).2 haw).2.2.2 s hv
          · simp only [↓reduceIte]; exact (hwire_coh w).1 haw |>.2 s hv
      | blockU i => exact absurd rfl (hnb.1 i)
      | blockV i => exact absurd rfl (hnb.2 i)
    -- Deduce `m = k` directly from `extPermOf_cycle_and_weight`!
    have hcyc_anchor : cycleLen τ ⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩ = 7 + 3 * m := by
      rw [hτ_eq]; exact (extPermOf_cycle_and_weight N b e act habs).1
    have hm_eq_k : m = k := by
      obtain ⟨x₀, hx₀_len, hx₀_rest⟩ := hτ_hb
      by_cases hsc : τ.SameCycle x₀ ⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩
      · have := (cycleLen_congr_sameCycle hsc).symm.trans hx₀_len
        rw [hcyc_anchor] at this; omega
      · have := hx₀_rest _ hsc
        rw [hcyc_anchor] at this; omega
    have he_mem : e ∈ weightKVectors N.q k := mem_weightKVectors_iff.mpr hm_eq_k
    have hea_mem : (e, act) ∈ ValidEA :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he_mem, Finset.mem_univ _⟩, hfz, habs⟩
    exact ⟨(e, act), hea_mem, hτ_eq⟩
  -- Filter `ValidEA` by `∀ x : Ext, netMat N x.1 (extPermOf ... x).1 ≠ 0` (no domain needed).
  let ValidEA_NZ : Finset ((Fin N.q → Bool) × (Fin N.W → Bool)) :=
    ValidEA.filter fun ea =>
      if h : ∀ pt ∈ absPorts N b, N.portTraversed ea.1 ea.2 pt = false then
        ∀ x : Ext, netMat N x.1 (extPermOf N b ea.1 ea.2 h x).1 ≠ 0
      else False
  have hRHS_nz :
      (∑ ea ∈ ValidEA,
        (∏ j : Fin N.q, if ea.1 j then 1 else N.selLoopWeight j) *
        (∏ w : Fin N.W, if ea.2 w then N.wireWeight w else 1) *
        (∏ pt : PortId N.q N.W,
          if pt ∈ absPorts N b then 1
          else if N.portTraversed ea.1 ea.2 pt then N.portExitScale pt
          else N.portDiag pt)) =
      ∑ ea ∈ ValidEA_NZ,
        (∏ j : Fin N.q, if ea.1 j then 1 else N.selLoopWeight j) *
        (∏ w : Fin N.W, if ea.2 w then N.wireWeight w else 1) *
        (∏ pt : PortId N.q N.W,
          if pt ∈ absPorts N b then 1
          else if N.portTraversed ea.1 ea.2 pt then N.portExitScale pt
          else N.portDiag pt) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ea hea hnot => ?_
    have habs := (Finset.mem_filter.mp hea).2.2
    have hfz := (Finset.mem_filter.mp hea).2.1
    have hex : ∃ x : Ext, netMat N x.1 (extPermOf N b ea.1 ea.2 habs x).1 = 0 := by
      by_contra hall; push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨hea, by rw [dite_eq_left habs]; exact hall⟩)
    obtain ⟨x₀, hx₀⟩ := hex
    rw [← (extPermOf_cycle_and_weight N b ea.1 ea.2 habs).2.2 hfz]
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) hx₀
  rw [hRHS_nz]
  symm
  refine Finset.sum_bij
    (fun ea hea =>
      let hea' := (Finset.mem_filter.mp hea).1
      extPermOf N b ea.1 ea.2 (Finset.mem_filter.mp hea').2.2) ?_ ?_ ?_ ?_
  · intro ea hea
    obtain ⟨hea', hnz_ea⟩ := Finset.mem_filter.mp hea
    have habs := (Finset.mem_filter.mp hea').2.2
    have hek := (Finset.mem_product.mp (Finset.mem_filter.mp hea').1).1
    have hcard : (Finset.univ.filter fun j : Fin N.q => ea.1 j = true).card = k :=
      mem_weightKVectors_iff.mp hek
    have hprops := extPermOf_cycle_and_weight N b ea.1 ea.2 habs
    have hhb : HasBoundedCycles 6 (7 + 3 * k) (extPermOf N b ea.1 ea.2 habs) :=
      ⟨⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩, by rw [hprops.1, hcard], hprops.2.1⟩
    rw [dite_eq_left habs] at hnz_ea
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhb⟩, hnz_ea⟩
  · intro ea₁ _ ea₂ _ hEq
    have he_eq : ea₁.1 = ea₂.1 := by
      funext j
      have h := congrArg Subtype.val (Equiv.congr_fun hEq ⟨.selIn j, hselIn_mem j⟩)
      rw [extPermOf_val, extPermOf_val, extPermFun_selIn, extPermFun_selIn] at h
      cases h1 : ea₁.1 j <;> cases h2 : ea₂.1 j <;> simp [h1, h2] at h ⊢
    have hact_eq : ea₁.2 = ea₂.2 := by
      funext w
      have h := congrArg Subtype.val
        (Equiv.congr_fun hEq ⟨.wireNode w ⟨0, by omega⟩, hwire_mem w _⟩)
      rw [extPermOf_val, extPermOf_val, extPermFun_wireNode, extPermFun_wireNode] at h
      cases h1 : ea₁.2 w <;> cases h2 : ea₂.2 w <;> simp [h1, h2] at h ⊢
    exact Prod.ext he_eq hact_eq
  · intro τ hτ
    obtain ⟨ea, hea, hτ_eq⟩ := hGood_extract τ hτ
    have hτ_nz : ∀ x : Ext, netMat N x.1 (τ x).1 ≠ 0 := (Finset.mem_filter.mp hτ).2
    have habs := (Finset.mem_filter.mp hea).2.2
    refine ⟨ea, Finset.mem_filter.mpr ⟨hea, by rw [dite_eq_left habs]; rwa [← hτ_eq]⟩,
      hτ_eq.symm⟩
  · intro ea hea
    have hea' := (Finset.mem_filter.mp hea).1
    exact ((extPermOf_cycle_and_weight N b ea.1 ea.2
      (Finset.mem_filter.mp hea').2.2).2.2 (Finset.mem_filter.mp hea').2.1).symm

/-! ### Gadget-Wise Factoring & Exact Network Evaluation -/

/-- Map a triple `(cI, cO, cA)` of per-gadget open/closed choices to a block bitvector
`Fin N.M → Bool`. -/
private def mkOpenBits (N : ConstraintNet K p)
    (c : (Fin N.I → Bool) × (Fin N.O → Bool) × (Fin N.A → Fin 3)) : Fin N.M → Bool :=
  fun i =>
    match N.blockEquiv i with
    | Sum.inl r => c.1 r
    | Sum.inr (Sum.inl r) => c.2.1 r
    | Sum.inr (Sum.inr (r, false)) => decide ((c.2.2 r).val = 1)
    | Sum.inr (Sum.inr (r, true)) => decide ((c.2.2 r).val = 2)

private lemma iffLocal_sum (x0 x1 : Bool) :
    (∑ d : Bool,
      if (d = true → x0 = false ∧ x1 = false) then
        (if d then C (4 : K) else C (-2 : K)) *
        (if d then 1 else if x0 then C (-2 : K) else 0) *
        (if d then 1 else if x1 then (1 : MvPolynomial (Fin p) K) else 0)
      else 0) =
    if x0 = x1 then C (4 : K) else 0 := by
  have h4 : C (σ := Fin p) (2 : K) * C (2 : K) = C (4 : K) := by rw [← map_mul]; norm_num
  rw [Fintype.sum_bool]
  cases x0 <;> cases x1 <;> simp [h4]

private lemma orLocal_sum (x0 x1 : Bool) :
    (∑ d : Bool,
      if (d = true → x0 = false ∧ x1 = false) then
        (if d then C (4 : K) else C (-2 : K)) *
        (if d then 1 else if x0 then (1 : MvPolynomial (Fin p) K) else 1) *
        (if d then 1 else if x1 then 1 else C (2 : K))
      else 0) =
    if (x0 || x1) = true then C (-2 : K) * (if x1 then 1 else C (2 : K)) else 0 := by
  have h4 : C (σ := Fin p) (2 : K) * C (2 : K) = C (4 : K) := by rw [← map_mul]; norm_num
  rw [Fintype.sum_bool]
  cases x0 <;> cases x1 <;> simp [h4]

private lemma addLocal_sum (x0 x1 x2 : Bool) :
    (∑ d : Fin 3,
      if (d.val = 1 → x0 = false ∧ x1 = false) ∧ (d.val = 2 → x1 = false ∧ x2 = false) then
        (if d.val = 1 then C (4 : K) else C (-2 : K)) *
        (if d.val = 2 then C (4 : K) else C (-2 : K)) *
        (if d.val = 1 then 1 else if x0 then (1 : MvPolynomial (Fin p) K) else 0) *
        (if d.val = 1 ∨ d.val = 2 then 1 else if x1 then C (-2 : K) else 0) *
        (if d.val = 2 then 1 else if x2 then 1 else 0)
      else 0) =
    if (x1 = true ∧ x0 = true ∧ x2 = true) ∨
       (x1 = false ∧ x0 = false ∧ x2 = true) ∨
       (x1 = false ∧ x0 = true ∧ x2 = false) then C (-8 : K) else 0 := by
  have h4 : C (σ := Fin p) (2 : K) * C (2 : K) = C (4 : K) := by rw [← map_mul]; norm_num
  have h8 : C (σ := Fin p) (4 : K) * C (2 : K) = C (8 : K) := by rw [← map_mul]; norm_num
  have h8' : C (σ := Fin p) (2 : K) * C (4 : K) = C (8 : K) := by rw [← map_mul]; norm_num
  rw [Fin.sum_univ_three]
  cases x0 <;> cases x1 <;> cases x2 <;> simp [h4, h8, h8']

/-- **Exact Bounded-Cycle Permanent of a Constraint Network**:
for any constraint network `N` and any `k : ℕ`, the bounded-cycle permanent of `netMat N` with
cycle bound `6` and target cycle length `7 + 3 * k` equals
`C 4 ^ N.I * C (-8) ^ N.A * C (-2) ^ N.O` times the weighted sum over all `(e, act)` satisfying
`N.Satisfies e act` with `e ∈ weightKVectors N.q k`. -/
theorem boundedCyclePerm_constraintNet (N : ConstraintNet K p) (k : ℕ) :
    (∑ σ ∈ boundedCycleFinset (NetVert N.q N.W N.M) 6 (7 + 3 * k),
      ∏ x : NetVert N.q N.W N.M, netMat N x (σ x)) =
    C (4 : K) ^ N.I * C (-8 : K) ^ N.A * C (-2 : K) ^ N.O *
    ∑ e ∈ weightKVectors N.q k,
      ∑ act : Fin N.W → Bool,
        if N.Satisfies e act then
          (∏ r : Fin N.O, if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K)) *
          (∏ j : Fin N.q, if e j then 1 else N.selLoopWeight j) *
          (∏ w : Fin N.W, if act w then N.wireWeight w else 1)
        else 0 := by
  classical
  have hd := portDisj N
  -- Step 1: Apply the Coupler-Block Decomposition Theorem (`c = 6`, `K' = 7 + 3 * k`).
  have hdisjUV : ∀ i j : Fin N.M, i ≠ j →
      (netBlocks N i).u ≠ (netBlocks N j).u ∧ (netBlocks N i).u ≠ (netBlocks N j).v ∧
      (netBlocks N i).v ≠ (netBlocks N j).u ∧ (netBlocks N i).v ≠ (netBlocks N j).v := by
    intro i j hij; simp only [netBlocks_u, netBlocks_v]
    exact ⟨fun h => hij (NetVert.blockU.inj h), (fun h => by cases h),
      (fun h => by cases h), fun h => hij (NetVert.blockV.inj h)⟩
  have hdisjEP : ∀ i j : Fin N.M,
      (netBlocks N i).p ≠ (netBlocks N j).u ∧ (netBlocks N i).p ≠ (netBlocks N j).v ∧
      (netBlocks N i).q ≠ (netBlocks N j).u ∧ (netBlocks N i).q ≠ (netBlocks N j).v := by
    intro i j; simp only [netBlocks_u, netBlocks_v, netBlocks_p, netBlocks_q]
    exact ⟨(fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩
  rw [sum_boundedCycles_couplerBlocks (netBlocks N) hdisjUV hdisjEP (by omega) (by omega)]
  -- Step 2: Substitute `sum_external_net` and commute `∑ b` inside `∑ e, ∑ act`.
  have hsub :
      (∑ b ∈ Finset.univ.filter (CompatibleOpen (netBlocks N)),
        (∏ i : Fin N.M, if b i then (4 : MvPolynomial (Fin p) K) else -2) *
        ∑ τ ∈ boundedCycleFinset
            {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b} 6 (7 + 3 * k),
          ∏ x : {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b},
            netMat N x.1 (τ x).1) =
      ∑ e ∈ weightKVectors N.q k,
        ∑ act : Fin N.W → Bool,
          if ∀ w, N.forcedZero w = true → act w = true then
            (∏ j : Fin N.q, if e j then 1 else N.selLoopWeight j) *
            (∏ w : Fin N.W, if act w then N.wireWeight w else 1) *
            ∑ b ∈ Finset.univ.filter (CompatibleOpen (netBlocks N)),
              if ∀ pt ∈ absPorts N b, N.portTraversed e act pt = false then
                (∏ i : Fin N.M, if b i then C (4 : K) else C (-2 : K)) *
                (∏ pt : PortId N.q N.W,
                  if pt ∈ absPorts N b then 1
                  else if N.portTraversed e act pt then N.portExitScale pt
                  else N.portDiag pt)
              else 0
          else 0 := by
    have h4 : (4 : MvPolynomial (Fin p) K) = C (4 : K) := (map_ofNat C 4).symm
    have hm2 : (-2 : MvPolynomial (Fin p) K) = C (-2 : K) := by rw [map_neg, map_ofNat]
    simp_rw [sum_external_net N k, h4, hm2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun act _ => ?_
    by_cases hfz : ∀ w, N.forcedZero w = true → act w = true
    · simp only [eq_true hfz, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    · simp only [eq_false hfz, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [hsub]
  -- Step 3: Evaluate the inner sum over `CompatibleOpen (netBlocks N)` for each `(e, act)`!
  -- First characterize `CompatibleOpen (netBlocks N)` via `mkOpenBits N`.
  have hcomp_iff : ∀ b : Fin N.M → Bool,
      CompatibleOpen (netBlocks N) b ↔ ∃ c, b = mkOpenBits N c := by
    intro b
    have hshare : ∀ i j : Fin N.M, i ≠ j →
        (¬ Disjoint ({(netBlocks N i).p, (netBlocks N i).q} : Finset _)
            {(netBlocks N j).p, (netBlocks N j).q}) →
        ∃ r : Fin N.A,
          (N.blockEquiv i = Sum.inr (Sum.inr (r, false)) ∧
            N.blockEquiv j = Sum.inr (Sum.inr (r, true))) ∨
          (N.blockEquiv i = Sum.inr (Sum.inr (r, true)) ∧
            N.blockEquiv j = Sum.inr (Sum.inr (r, false))) := by
      intro i j hij hnd
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨v, hvi, hvj⟩ := hnd
      simp only [netBlocks_p, netBlocks_q, Finset.mem_insert, Finset.mem_singleton] at hvi hvj
      have hport_eq : N.blockP i = N.blockP j ∨ N.blockP i = N.blockQ j ∨
          N.blockQ i = N.blockP j ∨ N.blockQ i = N.blockQ j := by
        rcases hvi with rfl | rfl <;> rcases hvj with h | h
        · exact Or.inl (NetVert.port.inj h)
        · exact Or.inr (Or.inl (NetVert.port.inj h))
        · exact Or.inr (Or.inr (Or.inl (NetVert.port.inj h)))
        · exact Or.inr (Or.inr (Or.inr (NetVert.port.inj h)))
      have hne_eq : N.blockEquiv i ≠ N.blockEquiv j := fun h => hij (N.blockEquiv.injective h)
      simp only [ConstraintNet.blockP_eq, ConstraintNet.blockQ_eq] at hport_eq
      rcases hi : N.blockEquiv i with r₁ | r₁ | ⟨r₁, b₁⟩ <;>
        rcases hj : N.blockEquiv j with r₂ | r₂ | ⟨r₂, b₂⟩ <;>
        simp only [hi, hj] at hport_eq hne_eq
      · rcases hport_eq with h | h | h | h
        · exact absurd (congrArg Sum.inl (hd.iff0_inj h)) hne_eq
        · exact absurd h (hd.iff0_iff1 r₁ r₂)
        · exact absurd h.symm (hd.iff0_iff1 r₂ r₁)
        · exact absurd (congrArg Sum.inl (hd.iff1_inj h)) hne_eq
      · rcases hport_eq with h | h | h | h <;>
          first | exact absurd h (hd.iff0_or0 r₁ r₂) | exact absurd h (hd.iff0_or1 r₁ r₂)
                | exact absurd h (hd.iff1_or0 r₁ r₂) | exact absurd h (hd.iff1_or1 r₁ r₂)
      · cases b₂ <;> rcases hport_eq with h | h | h | h <;>
          first | exact absurd h (hd.iff0_add0 r₁ r₂) | exact absurd h (hd.iff0_add1 r₁ r₂)
                | exact absurd h (hd.iff1_add0 r₁ r₂) | exact absurd h (hd.iff1_add1 r₁ r₂)
                | exact absurd h (hd.iff0_add2 r₁ r₂) | exact absurd h (hd.iff1_add2 r₁ r₂)
      · rcases hport_eq with h | h | h | h <;>
          first | exact absurd h.symm (hd.iff0_or0 r₂ r₁) | exact absurd h.symm (hd.iff1_or0 r₂ r₁)
                | exact absurd h.symm (hd.iff0_or1 r₂ r₁) | exact absurd h.symm (hd.iff1_or1 r₂ r₁)
      · rcases hport_eq with h | h | h | h
        · exact absurd (congrArg (fun x => Sum.inr (Sum.inl x)) (hd.or0_inj h)) hne_eq
        · exact absurd h (hd.or0_or1 r₁ r₂)
        · exact absurd h.symm (hd.or0_or1 r₂ r₁)
        · exact absurd (congrArg (fun x => Sum.inr (Sum.inl x)) (hd.or1_inj h)) hne_eq
      · cases b₂ <;> rcases hport_eq with h | h | h | h <;>
          first | exact absurd h (hd.or0_add0 r₁ r₂) | exact absurd h (hd.or0_add1 r₁ r₂)
                | exact absurd h (hd.or1_add0 r₁ r₂) | exact absurd h (hd.or1_add1 r₁ r₂)
                | exact absurd h (hd.or0_add2 r₁ r₂) | exact absurd h (hd.or1_add2 r₁ r₂)
      · cases b₁ <;> rcases hport_eq with h | h | h | h <;>
          first | exact absurd h.symm (hd.iff0_add0 r₂ r₁)
                | exact absurd h.symm (hd.iff1_add0 r₂ r₁)
                | exact absurd h.symm (hd.iff0_add1 r₂ r₁)
                | exact absurd h.symm (hd.iff1_add1 r₂ r₁)
                | exact absurd h.symm (hd.iff0_add2 r₂ r₁)
                | exact absurd h.symm (hd.iff1_add2 r₂ r₁)
      · cases b₁ <;> rcases hport_eq with h | h | h | h <;>
          first | exact absurd h.symm (hd.or0_add0 r₂ r₁) | exact absurd h.symm (hd.or1_add0 r₂ r₁)
                | exact absurd h.symm (hd.or0_add1 r₂ r₁) | exact absurd h.symm (hd.or1_add1 r₂ r₁)
                | exact absurd h.symm (hd.or0_add2 r₂ r₁) | exact absurd h.symm (hd.or1_add2 r₂ r₁)
      · cases b₁ <;> cases b₂ <;> rcases hport_eq with h | h | h | h
        · exact absurd (congrArg (fun x => Sum.inr (Sum.inr (x, false))) (hd.add0_inj h)) hne_eq
        · exact absurd h (hd.add0_add1 r₁ r₂)
        · exact absurd h.symm (hd.add0_add1 r₂ r₁)
        · exact absurd (congrArg (fun x => Sum.inr (Sum.inr (x, false))) (hd.add1_inj h)) hne_eq
        · exact absurd h (hd.add0_add1 r₁ r₂)
        · exact absurd h (hd.add0_add2 r₁ r₂)
        · have hr := hd.add1_inj h; subst hr; exact ⟨r₁, Or.inl ⟨rfl, rfl⟩⟩
        · exact absurd h (hd.add1_add2 r₁ r₂)
        · exact absurd h.symm (hd.add0_add1 r₂ r₁)
        · have hr := hd.add1_inj h; subst hr; exact ⟨r₁, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd h.symm (hd.add0_add2 r₂ r₁)
        · exact absurd h.symm (hd.add1_add2 r₂ r₁)
        · exact absurd (congrArg (fun x => Sum.inr (Sum.inr (x, true))) (hd.add1_inj h)) hne_eq
        · exact absurd h (hd.add1_add2 r₁ r₂)
        · exact absurd h.symm (hd.add1_add2 r₂ r₁)
        · exact absurd (congrArg (fun x => Sum.inr (Sum.inr (x, true))) (hd.add2_inj h)) hne_eq
    constructor
    · intro hcomp
      refine ⟨(fun r => b (N.blockEquiv.symm (Sum.inl r)),
        fun r => b (N.blockEquiv.symm (Sum.inr (Sum.inl r))),
        fun r =>
          if b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false)))) then ⟨1, by omega⟩
          else if b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, true)))) then ⟨2, by omega⟩
          else ⟨0, by omega⟩), ?_⟩
      funext i
      unfold mkOpenBits
      rcases hi : N.blockEquiv i with r | r | ⟨r, s⟩
      · have hsym : N.blockEquiv.symm (Sum.inl r) = i := by rw [← hi]; simp
        simp [hsym]
      · have hsym : N.blockEquiv.symm (Sum.inr (Sum.inl r)) = i := by rw [← hi]; simp
        simp [hsym]
      · have hnotboth : ¬ (b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false)))) = true ∧
            b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, true)))) = true) := by
          rintro ⟨h1, h2⟩
          have hne : N.blockEquiv.symm (Sum.inr (Sum.inr (r, false))) ≠
              N.blockEquiv.symm (Sum.inr (Sum.inr (r, true))) := fun h => by
            have := N.blockEquiv.symm.injective h; cases this
          have hdisj := hcomp _ _ hne h1 h2
          refine Finset.disjoint_left.mp hdisj
            (show (netBlocks N (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false))))).q ∈ _ by simp)
            ?_
          have hq : (netBlocks N (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false))))).q =
              .port (N.addP1 r) := by simp [netBlocks_q, ConstraintNet.blockQ_eq]
          have hp : (netBlocks N (N.blockEquiv.symm (Sum.inr (Sum.inr (r, true))))).p =
              .port (N.addP1 r) := by simp [netBlocks_p, ConstraintNet.blockP_eq]
          rw [hq, ← hp]; simp
        cases s
        · have hsym : N.blockEquiv.symm (Sum.inr (Sum.inr (r, false))) = i := by rw [← hi]; simp
          simp only [hsym]; cases b i
          · cases b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, true)))) <;> simp
          · simp
        · have hsym : N.blockEquiv.symm (Sum.inr (Sum.inr (r, true))) = i := by rw [← hi]; simp
          simp only [hsym]; cases hbi : b i
          · cases b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false)))) <;> simp
          · have h0 : b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false)))) = false := by
              cases h : b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false))))
              · rfl
              · exact absurd ⟨h, by rw [hsym]; exact hbi⟩ hnotboth
            simp [h0]
    · rintro ⟨c, rfl⟩ i j hij hbi hbj
      by_contra hnd
      obtain ⟨r, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ := hshare i j hij hnd <;>
        (simp only [mkOpenBits, hi, hj, decide_eq_true_eq] at hbi hbj; omega)
  have hmk_inj : Function.Injective (mkOpenBits N) := by
    intro ⟨cI₁, cO₁, cA₁⟩ ⟨cI₂, cO₂, cA₂⟩ hEq
    have hI : cI₁ = cI₂ := funext fun r => by
      simpa [mkOpenBits] using congrFun hEq (N.blockEquiv.symm (Sum.inl r))
    have hO : cO₁ = cO₂ := funext fun r => by
      simpa [mkOpenBits] using congrFun hEq (N.blockEquiv.symm (Sum.inr (Sum.inl r)))
    have hA : cA₁ = cA₂ := funext fun r => by
      have h1 := congrFun hEq (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false))))
      have h2 := congrFun hEq (N.blockEquiv.symm (Sum.inr (Sum.inr (r, true))))
      simp only [mkOpenBits, Equiv.apply_symm_apply] at h1 h2
      rcases h1' : cA₁ r with ⟨v₁, hv₁⟩; rcases h2' : cA₂ r with ⟨v₂, hv₂⟩
      simp only [h1', h2'] at h1 h2
      apply Fin.ext; dsimp only at h1 h2 ⊢
      interval_cases v₁ <;> interval_cases v₂ <;> simp at h1 h2 ⊢
    exact Prod.ext hI (Prod.ext hO hA)
  -- Helper: evaluate the inner sum over `b` for a fixed `(e, act)`.
  have hinner : ∀ (e : Fin N.q → Bool) (act : Fin N.W → Bool),
      (∑ b ∈ Finset.univ.filter (CompatibleOpen (netBlocks N)),
        if ∀ pt ∈ absPorts N b, N.portTraversed e act pt = false then
          (∏ i : Fin N.M, if b i then C (4 : K) else C (-2 : K)) *
          (∏ pt : PortId N.q N.W,
            if pt ∈ absPorts N b then 1
            else if N.portTraversed e act pt then N.portExitScale pt
            else N.portDiag pt)
        else 0) =
      (∏ r : Fin N.I, if N.portTraversed e act (N.iffP0 r) = N.portTraversed e act (N.iffP1 r)
        then C (4 : K) else 0) *
      (∏ r : Fin N.O,
        if (N.portTraversed e act (N.orP0 r) || N.portTraversed e act (N.orP1 r)) = true
        then C (-2 : K) * (if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K)) else 0) *
      (∏ r : Fin N.A,
        if (N.portTraversed e act (N.addP1 r) = true ∧ N.portTraversed e act (N.addP0 r) = true ∧
              N.portTraversed e act (N.addP2 r) = true) ∨
           (N.portTraversed e act (N.addP1 r) = false ∧ N.portTraversed e act (N.addP0 r) = false ∧
              N.portTraversed e act (N.addP2 r) = true) ∨
           (N.portTraversed e act (N.addP1 r) = false ∧ N.portTraversed e act (N.addP0 r) = true ∧
              N.portTraversed e act (N.addP2 r) = false)
        then C (-8 : K) else 0) := by
    intro e act
    -- Reindex the sum over `CompatibleOpen` via `mkOpenBits N`.
    let T := (Fin N.I → Bool) × (Fin N.O → Bool) × (Fin N.A → Fin 3)
    have hbij :
        (∑ b ∈ Finset.univ.filter (CompatibleOpen (netBlocks N)),
          if ∀ pt ∈ absPorts N b, N.portTraversed e act pt = false then
            (∏ i : Fin N.M, if b i then C (4 : K) else C (-2 : K)) *
            (∏ pt : PortId N.q N.W,
              if pt ∈ absPorts N b then 1
              else if N.portTraversed e act pt then N.portExitScale pt
              else N.portDiag pt)
          else 0) =
        ∑ c : T,
          (∏ r : Fin N.I,
            if (c.1 r = true → N.portTraversed e act (N.iffP0 r) = false ∧
                N.portTraversed e act (N.iffP1 r) = false) then
              (if c.1 r then C (4 : K) else C (-2 : K)) *
              (if c.1 r then 1 else if N.portTraversed e act (N.iffP0 r) then C (-2 : K) else 0) *
              (if c.1 r then 1 else if N.portTraversed e act (N.iffP1 r) then 1 else 0)
            else 0) *
          (∏ r : Fin N.O,
            if (c.2.1 r = true → N.portTraversed e act (N.orP0 r) = false ∧
                N.portTraversed e act (N.orP1 r) = false) then
              (if c.2.1 r then C (4 : K) else C (-2 : K)) *
              (if c.2.1 r then 1 else if N.portTraversed e act (N.orP0 r) then 1 else 1) *
              (if c.2.1 r then 1 else if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K))
            else 0) *
          (∏ r : Fin N.A,
            if ((c.2.2 r).val = 1 → N.portTraversed e act (N.addP0 r) = false ∧
                  N.portTraversed e act (N.addP1 r) = false) ∧
               ((c.2.2 r).val = 2 → N.portTraversed e act (N.addP1 r) = false ∧
                  N.portTraversed e act (N.addP2 r) = false) then
              (if (c.2.2 r).val = 1 then C (4 : K) else C (-2 : K)) *
              (if (c.2.2 r).val = 2 then C (4 : K) else C (-2 : K)) *
              (if (c.2.2 r).val = 1 then 1 else
                if N.portTraversed e act (N.addP0 r) then 1 else 0) *
              (if (c.2.2 r).val = 1 ∨ (c.2.2 r).val = 2 then 1 else
                if N.portTraversed e act (N.addP1 r) then C (-2 : K) else 0) *
              (if (c.2.2 r).val = 2 then 1 else
                if N.portTraversed e act (N.addP2 r) then 1 else 0)
            else 0) := by
      symm
      refine Finset.sum_bij (fun c _ => mkOpenBits N c)
        (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp_iff _).mpr ⟨c, rfl⟩⟩)
        (fun _ _ _ _ h => hmk_inj h)
        (fun b hb => by
          obtain ⟨c, rfl⟩ := (hcomp_iff b).mp (Finset.mem_filter.mp hb).2
          exact ⟨c, Finset.mem_univ _, rfl⟩)
        (fun ⟨cI, cO, cA⟩ _ => ?_)
      set b := mkOpenBits N (cI, cO, cA)
      -- Characterize membership in `absPorts N b` once, then specialize to each port role.
      have hmem_abs : ∀ pt : PortId N.q N.W, pt ∈ absPorts N b ↔
          (∃ r, cI r = true ∧ (pt = N.iffP0 r ∨ pt = N.iffP1 r)) ∨
          (∃ r, cO r = true ∧ (pt = N.orP0 r ∨ pt = N.orP1 r)) ∨
          (∃ r, (cA r).val = 1 ∧ (pt = N.addP0 r ∨ pt = N.addP1 r)) ∨
          (∃ r, (cA r).val = 2 ∧ (pt = N.addP1 r ∨ pt = N.addP2 r)) := fun pt => by
        rw [absPorts_eq]; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          cases hbi : b i
          · simp [hbi] at hi
          · simp only [hbi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hi
            dsimp only [b, mkOpenBits] at hbi
            simp only [ConstraintNet.blockP_eq, ConstraintNet.blockQ_eq] at hi
            rcases hEq : N.blockEquiv i with r | r | ⟨r, s⟩ <;> simp only [hEq] at hi hbi
            · exact Or.inl ⟨r, hbi, hi⟩
            · exact Or.inr (Or.inl ⟨r, hbi, hi⟩)
            · cases s
              · exact Or.inr (Or.inr (Or.inl ⟨r, of_decide_eq_true hbi, hi⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨r, of_decide_eq_true hbi, hi⟩))
        · rintro (⟨r, hr, hp⟩ | ⟨r, hr, hp⟩ | ⟨r, hr, hp⟩ | ⟨r, hr, hp⟩)
          · refine ⟨N.blockEquiv.symm (Sum.inl r), ?_⟩
            have hb1 : b (N.blockEquiv.symm (Sum.inl r)) = true := by simp [b, mkOpenBits, hr]
            simp only [hb1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
              ConstraintNet.blockP_eq, ConstraintNet.blockQ_eq, Equiv.apply_symm_apply]; exact hp
          · refine ⟨N.blockEquiv.symm (Sum.inr (Sum.inl r)), ?_⟩
            have hb1 : b (N.blockEquiv.symm (Sum.inr (Sum.inl r))) = true := by
              simp [b, mkOpenBits, hr]
            simp only [hb1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
              ConstraintNet.blockP_eq, ConstraintNet.blockQ_eq, Equiv.apply_symm_apply]; exact hp
          · refine ⟨N.blockEquiv.symm (Sum.inr (Sum.inr (r, false))), ?_⟩
            have hb1 : b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, false)))) = true := by
              simp [b, mkOpenBits, hr]
            simp only [hb1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
              ConstraintNet.blockP_eq, ConstraintNet.blockQ_eq, Equiv.apply_symm_apply]; exact hp
          · refine ⟨N.blockEquiv.symm (Sum.inr (Sum.inr (r, true))), ?_⟩
            have hb1 : b (N.blockEquiv.symm (Sum.inr (Sum.inr (r, true)))) = true := by
              simp [b, mkOpenBits, hr]
            simp only [hb1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
              ConstraintNet.blockP_eq, ConstraintNet.blockQ_eq, Equiv.apply_symm_apply]; exact hp
      have habs_iff0 : ∀ r, N.iffP0 r ∈ absPorts N b ↔ cI r = true := fun r => by
        rw [hmem_abs]; refine ⟨?_, fun hc => Or.inl ⟨r, hc, Or.inl rfl⟩⟩
        rintro (⟨r', hr', h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', _, h | h⟩) <;>
          first | (rw [hd.iff0_inj h]; exact hr') | exact absurd h (hd.iff0_iff1 r r')
                | exact absurd h (hd.iff0_or0 r r') | exact absurd h (hd.iff0_or1 r r')
                | exact absurd h (hd.iff0_add0 r r') | exact absurd h (hd.iff0_add1 r r')
                | exact absurd h (hd.iff0_add2 r r')
      have habs_iff1 : ∀ r, N.iffP1 r ∈ absPorts N b ↔ cI r = true := fun r => by
        rw [hmem_abs]; refine ⟨?_, fun hc => Or.inl ⟨r, hc, Or.inr rfl⟩⟩
        rintro (⟨r', hr', h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', _, h | h⟩) <;>
          first | (rw [hd.iff1_inj h]; exact hr') | exact absurd h.symm (hd.iff0_iff1 r' r)
                | exact absurd h (hd.iff1_or0 r r') | exact absurd h (hd.iff1_or1 r r')
                | exact absurd h (hd.iff1_add0 r r') | exact absurd h (hd.iff1_add1 r r')
                | exact absurd h (hd.iff1_add2 r r')
      have habs_or0 : ∀ r, N.orP0 r ∈ absPorts N b ↔ cO r = true := fun r => by
        rw [hmem_abs]; refine ⟨?_, fun hc => Or.inr (Or.inl ⟨r, hc, Or.inl rfl⟩)⟩
        rintro (⟨r', _, h | h⟩ | ⟨r', hr', h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', _, h | h⟩) <;>
          first | (rw [hd.or0_inj h]; exact hr') | exact absurd h.symm (hd.iff0_or0 r' r)
                | exact absurd h.symm (hd.iff1_or0 r' r) | exact absurd h (hd.or0_or1 r r')
                | exact absurd h (hd.or0_add0 r r') | exact absurd h (hd.or0_add1 r r')
                | exact absurd h (hd.or0_add2 r r')
      have habs_or1 : ∀ r, N.orP1 r ∈ absPorts N b ↔ cO r = true := fun r => by
        rw [hmem_abs]; refine ⟨?_, fun hc => Or.inr (Or.inl ⟨r, hc, Or.inr rfl⟩)⟩
        rintro (⟨r', _, h | h⟩ | ⟨r', hr', h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', _, h | h⟩) <;>
          first | (rw [hd.or1_inj h]; exact hr') | exact absurd h.symm (hd.iff0_or1 r' r)
                | exact absurd h.symm (hd.iff1_or1 r' r) | exact absurd h.symm (hd.or0_or1 r' r)
                | exact absurd h (hd.or1_add0 r r') | exact absurd h (hd.or1_add1 r r')
                | exact absurd h (hd.or1_add2 r r')
      have habs_add0 : ∀ r, N.addP0 r ∈ absPorts N b ↔ (cA r).val = 1 := fun r => by
        rw [hmem_abs]; refine ⟨?_, fun hc => Or.inr (Or.inr (Or.inl ⟨r, hc, Or.inl rfl⟩))⟩
        rintro (⟨r', _, h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', hr', h | h⟩ | ⟨r', _, h | h⟩) <;>
          first | (rw [hd.add0_inj h]; exact hr') | exact absurd h.symm (hd.iff0_add0 r' r)
                | exact absurd h.symm (hd.iff1_add0 r' r) | exact absurd h.symm (hd.or0_add0 r' r)
                | exact absurd h.symm (hd.or1_add0 r' r) | exact absurd h (hd.add0_add1 r r')
                | exact absurd h (hd.add0_add2 r r')
      have habs_add1 : ∀ r, N.addP1 r ∈ absPorts N b ↔ (cA r).val = 1 ∨ (cA r).val = 2 :=
        fun r => by
          rw [hmem_abs]
          refine ⟨?_, fun hc => hc.elim (fun h => Or.inr (Or.inr (Or.inl ⟨r, h, Or.inr rfl⟩)))
            (fun h => Or.inr (Or.inr (Or.inr ⟨r, h, Or.inl rfl⟩)))⟩
          rintro (⟨r', _, h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', hr', h | h⟩ | ⟨r', hr', h | h⟩) <;>
            first | (rw [hd.add1_inj h]; exact Or.inl hr')
                  | (rw [hd.add1_inj h]; exact Or.inr hr')
                  | exact absurd h.symm (hd.iff0_add1 r' r)
                  | exact absurd h.symm (hd.iff1_add1 r' r)
                  | exact absurd h.symm (hd.or0_add1 r' r)
                  | exact absurd h.symm (hd.or1_add1 r' r)
                  | exact absurd h.symm (hd.add0_add1 r' r) | exact absurd h (hd.add1_add2 r r')
      have habs_add2 : ∀ r, N.addP2 r ∈ absPorts N b ↔ (cA r).val = 2 := fun r => by
        rw [hmem_abs]; refine ⟨?_, fun hc => Or.inr (Or.inr (Or.inr ⟨r, hc, Or.inr rfl⟩))⟩
        rintro (⟨r', _, h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', _, h | h⟩ | ⟨r', hr', h | h⟩) <;>
          first | (rw [hd.add2_inj h]; exact hr') | exact absurd h.symm (hd.iff0_add2 r' r)
                | exact absurd h.symm (hd.iff1_add2 r' r) | exact absurd h.symm (hd.or0_add2 r' r)
                | exact absurd h.symm (hd.or1_add2 r' r) | exact absurd h.symm (hd.add0_add2 r' r)
                | exact absurd h.symm (hd.add1_add2 r' r)
      have hcond_iff :
          (∀ pt ∈ absPorts N b, N.portTraversed e act pt = false) ↔
          (∀ r : Fin N.I, cI r = true → N.portTraversed e act (N.iffP0 r) = false ∧
            N.portTraversed e act (N.iffP1 r) = false) ∧
          (∀ r : Fin N.O, cO r = true → N.portTraversed e act (N.orP0 r) = false ∧
            N.portTraversed e act (N.orP1 r) = false) ∧
          (∀ r : Fin N.A,
            ((cA r).val = 1 → N.portTraversed e act (N.addP0 r) = false ∧
              N.portTraversed e act (N.addP1 r) = false) ∧
            ((cA r).val = 2 → N.portTraversed e act (N.addP1 r) = false ∧
              N.portTraversed e act (N.addP2 r) = false)) := by
        constructor
        · intro h
          refine ⟨fun r hr => ⟨h _ ((habs_iff0 r).mpr hr), h _ ((habs_iff1 r).mpr hr)⟩,
            fun r hr => ⟨h _ ((habs_or0 r).mpr hr), h _ ((habs_or1 r).mpr hr)⟩,
            fun r => ⟨fun hr => ⟨h _ ((habs_add0 r).mpr hr), h _ ((habs_add1 r).mpr (Or.inl hr))⟩,
              fun hr => ⟨h _ ((habs_add1 r).mpr (Or.inr hr)), h _ ((habs_add2 r).mpr hr)⟩⟩⟩
        · rintro ⟨hI, hO, hA⟩ pt hpt
          rcases (hmem_abs pt).mp hpt with
            ⟨r, hr, rfl | rfl⟩ | ⟨r, hr, rfl | rfl⟩ | ⟨r, hr, rfl | rfl⟩ | ⟨r, hr, rfl | rfl⟩
          · exact (hI r hr).1
          · exact (hI r hr).2
          · exact (hO r hr).1
          · exact (hO r hr).2
          · exact ((hA r).1 hr).1
          · exact ((hA r).1 hr).2
          · exact ((hA r).2 hr).1
          · exact ((hA r).2 hr).2
      -- Now split on whether the global condition holds!
      by_cases hcond : ∀ pt ∈ absPorts N b, N.portTraversed e act pt = false
      · obtain ⟨hI, hO, hA⟩ := hcond_iff.mp hcond
        simp only [eq_true hcond, ↓reduceIte]
        have hLHS_clean :
            (∏ r : Fin N.I,
              if (cI r = true → N.portTraversed e act (N.iffP0 r) = false ∧
                  N.portTraversed e act (N.iffP1 r) = false) then
                (if cI r then C (σ := Fin p) (4 : K) else C (-2 : K)) *
                (if cI r then 1 else if N.portTraversed e act (N.iffP0 r) then C (-2 : K) else 0) *
                (if cI r then 1 else if N.portTraversed e act (N.iffP1 r) then 1 else 0)
              else 0) *
            (∏ r : Fin N.O,
              if (cO r = true → N.portTraversed e act (N.orP0 r) = false ∧
                  N.portTraversed e act (N.orP1 r) = false) then
                (if cO r then C (4 : K) else C (-2 : K)) *
                (if cO r then 1 else if N.portTraversed e act (N.orP0 r) then 1 else 1) *
                (if cO r then 1 else if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K))
              else 0) *
            (∏ r : Fin N.A,
              if ((cA r).val = 1 → N.portTraversed e act (N.addP0 r) = false ∧
                    N.portTraversed e act (N.addP1 r) = false) ∧
                 ((cA r).val = 2 → N.portTraversed e act (N.addP1 r) = false ∧
                    N.portTraversed e act (N.addP2 r) = false) then
                (if (cA r).val = 1 then C (4 : K) else C (-2 : K)) *
                (if (cA r).val = 2 then C (4 : K) else C (-2 : K)) *
                (if (cA r).val = 1 then 1 else
                  if N.portTraversed e act (N.addP0 r) then 1 else 0) *
                (if (cA r).val = 1 ∨ (cA r).val = 2 then 1 else
                  if N.portTraversed e act (N.addP1 r) then C (-2 : K) else 0) *
                (if (cA r).val = 2 then 1 else
                  if N.portTraversed e act (N.addP2 r) then 1 else 0)
              else 0) =
            (∏ r : Fin N.I, (if cI r then C (4 : K) else C (-2 : K)) *
              (if cI r then 1 else if N.portTraversed e act (N.iffP0 r) then C (-2 : K) else 0) *
              (if cI r then 1 else if N.portTraversed e act (N.iffP1 r) then 1 else 0)) *
            (∏ r : Fin N.O, (if cO r then C (4 : K) else C (-2 : K)) *
              (if cO r then 1 else if N.portTraversed e act (N.orP0 r) then 1 else 1) *
              (if cO r then 1 else if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K))) *
            (∏ r : Fin N.A,
              (if (cA r).val = 1 then C (4 : K) else C (-2 : K)) *
              (if (cA r).val = 2 then C (4 : K) else C (-2 : K)) *
              (if (cA r).val = 1 then 1 else
                if N.portTraversed e act (N.addP0 r) then 1 else 0) *
              (if (cA r).val = 1 ∨ (cA r).val = 2 then 1 else
                if N.portTraversed e act (N.addP1 r) then C (-2 : K) else 0) *
              (if (cA r).val = 2 then 1 else
                if N.portTraversed e act (N.addP2 r) then 1 else 0)) := by
          congr 1
          · congr 1
            · exact Finset.prod_congr rfl fun r _ => by simp only [eq_true (hI r), ↓reduceIte]
            · exact Finset.prod_congr rfl fun r _ => by simp only [eq_true (hO r), ↓reduceIte]
          · exact Finset.prod_congr rfl fun r _ => by simp only [eq_true (hA r), ↓reduceIte]
        rw [hLHS_clean]
        -- Factor `∏ i : Fin N.M` via `N.blockEquiv.symm`.
        have hblk : (∏ i : Fin N.M, if b i then C (σ := Fin p) (4 : K) else C (-2 : K)) =
            (∏ r : Fin N.I, if cI r then C (4 : K) else C (-2 : K)) *
            (∏ r : Fin N.O, if cO r then C (4 : K) else C (-2 : K)) *
            (∏ r : Fin N.A,
              (if (cA r).val = 1 then C (4 : K) else C (-2 : K)) *
              (if (cA r).val = 2 then C (4 : K) else C (-2 : K))) := by
          rw [← Equiv.prod_comp N.blockEquiv.symm]
          simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
            b, mkOpenBits, Equiv.apply_symm_apply, decide_eq_true_eq]
          rw [← mul_assoc]; congr 1; exact Finset.prod_congr rfl fun r _ => by ring
        -- Factor `∏ pt : PortId N.q N.W` over the 7 disjoint port images (others give 1).
        let PTerm (pt : PortId N.q N.W) : MvPolynomial (Fin p) K :=
          if pt ∈ absPorts N b then 1
          else if N.portTraversed e act pt then N.portExitScale pt
          else N.portDiag pt
        let RoleIdx := Fin N.I ⊕ Fin N.I ⊕ Fin N.O ⊕ Fin N.O ⊕ Fin N.A ⊕ Fin N.A ⊕ Fin N.A
        let rolePort : RoleIdx → PortId N.q N.W
          | Sum.inl r => N.iffP0 r
          | Sum.inr (Sum.inl r) => N.iffP1 r
          | Sum.inr (Sum.inr (Sum.inl r)) => N.orP0 r
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) => N.orP1 r
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))) => N.addP0 r
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))) => N.addP1 r
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))) => N.addP2 r
        have hrole_inj : Function.Injective rolePort := by
          intro x y hxy
          rcases x with r₁ | r₁ | r₁ | r₁ | r₁ | r₁ | r₁ <;>
            rcases y with r₂ | r₂ | r₂ | r₂ | r₂ | r₂ | r₂ <;>
            dsimp only [rolePort] at hxy <;>
            first | (rw [hd.iff0_inj hxy]) | (rw [hd.iff1_inj hxy]) | (rw [hd.or0_inj hxy])
                  | (rw [hd.or1_inj hxy]) | (rw [hd.add0_inj hxy]) | (rw [hd.add1_inj hxy])
                  | (rw [hd.add2_inj hxy]) | exact absurd hxy (hd.iff0_iff1 r₁ r₂)
                  | exact absurd hxy (hd.iff0_or0 r₁ r₂) | exact absurd hxy (hd.iff0_or1 r₁ r₂)
                  | exact absurd hxy (hd.iff0_add0 r₁ r₂) | exact absurd hxy (hd.iff0_add1 r₁ r₂)
                  | exact absurd hxy (hd.iff0_add2 r₁ r₂) | exact absurd hxy (hd.iff1_or0 r₁ r₂)
                  | exact absurd hxy (hd.iff1_or1 r₁ r₂) | exact absurd hxy (hd.iff1_add0 r₁ r₂)
                  | exact absurd hxy (hd.iff1_add1 r₁ r₂) | exact absurd hxy (hd.iff1_add2 r₁ r₂)
                  | exact absurd hxy (hd.or0_or1 r₁ r₂) | exact absurd hxy (hd.or0_add0 r₁ r₂)
                  | exact absurd hxy (hd.or0_add1 r₁ r₂) | exact absurd hxy (hd.or0_add2 r₁ r₂)
                  | exact absurd hxy (hd.or1_add0 r₁ r₂) | exact absurd hxy (hd.or1_add1 r₁ r₂)
                  | exact absurd hxy (hd.or1_add2 r₁ r₂) | exact absurd hxy (hd.add0_add1 r₁ r₂)
                  | exact absurd hxy (hd.add0_add2 r₁ r₂) | exact absurd hxy (hd.add1_add2 r₁ r₂)
                  | exact absurd hxy.symm (hd.iff0_iff1 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff0_or0 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff0_or1 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff0_add0 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff0_add1 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff0_add2 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff1_or0 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff1_or1 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff1_add0 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff1_add1 r₂ r₁)
                  | exact absurd hxy.symm (hd.iff1_add2 r₂ r₁)
                  | exact absurd hxy.symm (hd.or0_or1 r₂ r₁)
                  | exact absurd hxy.symm (hd.or0_add0 r₂ r₁)
                  | exact absurd hxy.symm (hd.or0_add1 r₂ r₁)
                  | exact absurd hxy.symm (hd.or0_add2 r₂ r₁)
                  | exact absurd hxy.symm (hd.or1_add0 r₂ r₁)
                  | exact absurd hxy.symm (hd.or1_add1 r₂ r₁)
                  | exact absurd hxy.symm (hd.or1_add2 r₂ r₁)
                  | exact absurd hxy.symm (hd.add0_add1 r₂ r₁)
                  | exact absurd hxy.symm (hd.add0_add2 r₂ r₁)
                  | exact absurd hxy.symm (hd.add1_add2 r₂ r₁)
        have hunused : ∀ pt : PortId N.q N.W, pt ∉ Finset.image rolePort Finset.univ →
            PTerm pt = 1 := by
          intro pt hnot
          have hni0 : ∀ r, N.iffP0 r ≠ pt := fun r h =>
            hnot (Finset.mem_image.mpr ⟨Sum.inl r, Finset.mem_univ _, h⟩)
          have hni1 : ∀ r, N.iffP1 r ≠ pt := fun r h =>
            hnot (Finset.mem_image.mpr ⟨Sum.inr (Sum.inl r), Finset.mem_univ _, h⟩)
          have hno1 : ∀ r, N.orP1 r ≠ pt := fun r h =>
            hnot (Finset.mem_image.mpr
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl r))), Finset.mem_univ _, h⟩)
          have hna0 : ∀ r, N.addP0 r ≠ pt := fun r h =>
            hnot (Finset.mem_image.mpr
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))), Finset.mem_univ _, h⟩)
          have hna1 : ∀ r, N.addP1 r ≠ pt := fun r h =>
            hnot (Finset.mem_image.mpr
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))), Finset.mem_univ _, h⟩)
          have hna2 : ∀ r, N.addP2 r ≠ pt := fun r h =>
            hnot (Finset.mem_image.mpr
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))), Finset.mem_univ _, h⟩)
          dsimp only [PTerm]; split_ifs
          · rfl
          · rw [ConstraintNet.portExitScale_eq]; simp [hni0, hna1]
          · rw [ConstraintNet.portDiag_eq]; simp [hni0, hni1, hno1, hna0, hna1, hna2]
        have hpts : (∏ pt : PortId N.q N.W, PTerm pt) =
            (∏ r : Fin N.I, PTerm (N.iffP0 r)) * (∏ r : Fin N.I, PTerm (N.iffP1 r)) *
            (∏ r : Fin N.O, PTerm (N.orP0 r)) * (∏ r : Fin N.O, PTerm (N.orP1 r)) *
            (∏ r : Fin N.A, PTerm (N.addP0 r)) * (∏ r : Fin N.A, PTerm (N.addP1 r)) *
            (∏ r : Fin N.A, PTerm (N.addP2 r)) := by
          have hsub_prod : (∏ pt : PortId N.q N.W, PTerm pt) =
              ∏ pt ∈ Finset.image rolePort Finset.univ, PTerm pt :=
            (Finset.prod_subset (Finset.subset_univ _) fun pt _ hnot => hunused pt hnot).symm
          rw [hsub_prod, Finset.prod_image (fun x _ y _ h => hrole_inj h)]
          simp only [RoleIdx, Fintype.prod_sum_type, rolePort]; ring
        -- Evaluate `PTerm` on each of the 7 port roles!
        have hp_i0 : ∀ r, PTerm (N.iffP0 r) =
            if cI r then 1 else if N.portTraversed e act (N.iffP0 r) then C (-2 : K) else 0 := by
          intro r; dsimp only [PTerm]; rw [if_congr (habs_iff0 r) rfl rfl]
          rw [ConstraintNet.portExitScale_eq, ConstraintNet.portDiag_eq]
          have h1 : (∃ r', N.iffP0 r' = N.iffP0 r) ∨ (∃ r', N.addP1 r' = N.iffP0 r) :=
            Or.inl ⟨r, rfl⟩
          have h2 : (∃ r', N.iffP0 r' = N.iffP0 r ∨ N.iffP1 r' = N.iffP0 r) ∨
              (∃ r', N.addP0 r' = N.iffP0 r ∨ N.addP1 r' = N.iffP0 r ∨
                N.addP2 r' = N.iffP0 r) := Or.inl ⟨r, Or.inl rfl⟩
          simp only [h1, h2, ↓reduceIte]
        have hp_i1 : ∀ r, PTerm (N.iffP1 r) =
            if cI r then 1 else if N.portTraversed e act (N.iffP1 r) then 1 else 0 := fun r => by
          dsimp only [PTerm]; rw [if_congr (habs_iff1 r) rfl rfl]
          rw [ConstraintNet.portExitScale_eq, ConstraintNet.portDiag_eq]
          simp [show ∀ r', N.iffP0 r' ≠ N.iffP1 r from fun r' => hd.iff0_iff1 r' r,
            show ∀ r', N.addP1 r' ≠ N.iffP1 r from fun r' h => hd.iff1_add1 r r' h.symm]
        have hp_o0 : ∀ r, PTerm (N.orP0 r) =
            if cO r then 1 else if N.portTraversed e act (N.orP0 r) then 1 else 1 := fun r => by
          dsimp only [PTerm]; rw [if_congr (habs_or0 r) rfl rfl]
          rw [ConstraintNet.portExitScale_eq, ConstraintNet.portDiag_eq]
          simp [show ∀ r', N.iffP0 r' ≠ N.orP0 r from fun r' => hd.iff0_or0 r' r,
            show ∀ r', N.iffP1 r' ≠ N.orP0 r from fun r' => hd.iff1_or0 r' r,
            show ∀ r', N.orP1 r' ≠ N.orP0 r from fun r' h => hd.or0_or1 r r' h.symm,
            show ∀ r', N.addP0 r' ≠ N.orP0 r from fun r' h => hd.or0_add0 r r' h.symm,
            show ∀ r', N.addP1 r' ≠ N.orP0 r from fun r' h => hd.or0_add1 r r' h.symm,
            show ∀ r', N.addP2 r' ≠ N.orP0 r from fun r' h => hd.or0_add2 r r' h.symm]
        have hp_o1 : ∀ r, PTerm (N.orP1 r) =
            if cO r then 1 else if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K) := by
          intro r; dsimp only [PTerm]; rw [if_congr (habs_or1 r) rfl rfl]
          rw [ConstraintNet.portExitScale_eq, ConstraintNet.portDiag_eq]
          simp [show ∀ r', N.iffP0 r' ≠ N.orP1 r from fun r' => hd.iff0_or1 r' r,
            show ∀ r', N.iffP1 r' ≠ N.orP1 r from fun r' => hd.iff1_or1 r' r,
            show ∃ r', N.orP1 r' = N.orP1 r from ⟨r, rfl⟩,
            show ∀ r', N.addP0 r' ≠ N.orP1 r from fun r' h => hd.or1_add0 r r' h.symm,
            show ∀ r', N.addP1 r' ≠ N.orP1 r from fun r' h => hd.or1_add1 r r' h.symm,
            show ∀ r', N.addP2 r' ≠ N.orP1 r from fun r' h => hd.or1_add2 r r' h.symm]
        have hp_a0 : ∀ r, PTerm (N.addP0 r) =
            if (cA r).val = 1 then 1 else
              if N.portTraversed e act (N.addP0 r) then 1 else 0 := by
          intro r; dsimp only [PTerm]; rw [if_congr (habs_add0 r) rfl rfl]
          rw [ConstraintNet.portExitScale_eq, ConstraintNet.portDiag_eq]
          have h1 : ¬ ((∃ r', N.iffP0 r' = N.addP0 r) ∨ (∃ r', N.addP1 r' = N.addP0 r)) := by
            rintro (⟨r', h⟩ | ⟨r', h⟩)
            · exact hd.iff0_add0 r' r h
            · exact hd.add0_add1 r r' h.symm
          have h2 : (∃ r', N.iffP0 r' = N.addP0 r ∨ N.iffP1 r' = N.addP0 r) ∨
              (∃ r', N.addP0 r' = N.addP0 r ∨ N.addP1 r' = N.addP0 r ∨
                N.addP2 r' = N.addP0 r) := Or.inr ⟨r, Or.inl rfl⟩
          simp only [h1, h2, ↓reduceIte]
        have hp_a1 : ∀ r, PTerm (N.addP1 r) =
            if (cA r).val = 1 ∨ (cA r).val = 2 then 1 else
              if N.portTraversed e act (N.addP1 r) then C (-2 : K) else 0 := by
          intro r; dsimp only [PTerm]; rw [if_congr (habs_add1 r) rfl rfl]
          rw [ConstraintNet.portExitScale_eq, ConstraintNet.portDiag_eq]
          have h1 : (∃ r', N.iffP0 r' = N.addP1 r) ∨ (∃ r', N.addP1 r' = N.addP1 r) :=
            Or.inr ⟨r, rfl⟩
          have h2 : (∃ r', N.iffP0 r' = N.addP1 r ∨ N.iffP1 r' = N.addP1 r) ∨
              (∃ r', N.addP0 r' = N.addP1 r ∨ N.addP1 r' = N.addP1 r ∨
                N.addP2 r' = N.addP1 r) := Or.inr ⟨r, Or.inr (Or.inl rfl)⟩
          simp only [h1, h2, ↓reduceIte]
        have hp_a2 : ∀ r, PTerm (N.addP2 r) =
            if (cA r).val = 2 then 1 else
              if N.portTraversed e act (N.addP2 r) then 1 else 0 := by
          intro r; dsimp only [PTerm]; rw [if_congr (habs_add2 r) rfl rfl]
          rw [ConstraintNet.portExitScale_eq, ConstraintNet.portDiag_eq]
          have h1 : ¬ ((∃ r', N.iffP0 r' = N.addP2 r) ∨ (∃ r', N.addP1 r' = N.addP2 r)) := by
            rintro (⟨r', h⟩ | ⟨r', h⟩)
            · exact hd.iff0_add2 r' r h
            · exact hd.add1_add2 r' r h
          have h2 : (∃ r', N.iffP0 r' = N.addP2 r ∨ N.iffP1 r' = N.addP2 r) ∨
              (∃ r', N.addP0 r' = N.addP2 r ∨ N.addP1 r' = N.addP2 r ∨
                N.addP2 r' = N.addP2 r) := Or.inr ⟨r, Or.inr (Or.inr rfl)⟩
          simp only [h1, h2, ↓reduceIte]
        rw [hblk, show (∏ pt : PortId N.q N.W, _) = ∏ pt : PortId N.q N.W, PTerm pt from rfl,
          hpts]
        simp_rw [hp_i0, hp_i1, hp_o0, hp_o1, hp_a0, hp_a1, hp_a2, Finset.prod_mul_distrib]
        ring
      · -- Global condition fails -> at least one gadget factor is 0!
        simp only [hcond, ↓reduceIte]
        have hnot : ¬ ((∀ r : Fin N.I, cI r = true → N.portTraversed e act (N.iffP0 r) = false ∧
            N.portTraversed e act (N.iffP1 r) = false) ∧
          (∀ r : Fin N.O, cO r = true → N.portTraversed e act (N.orP0 r) = false ∧
            N.portTraversed e act (N.orP1 r) = false) ∧
          (∀ r : Fin N.A,
            ((cA r).val = 1 → N.portTraversed e act (N.addP0 r) = false ∧
              N.portTraversed e act (N.addP1 r) = false) ∧
            ((cA r).val = 2 → N.portTraversed e act (N.addP1 r) = false ∧
              N.portTraversed e act (N.addP2 r) = false))) := fun h => hcond (hcond_iff.mpr h)
        by_cases hI : ∀ r : Fin N.I, cI r = true → N.portTraversed e act (N.iffP0 r) = false ∧
            N.portTraversed e act (N.iffP1 r) = false
        · by_cases hO : ∀ r : Fin N.O, cO r = true → N.portTraversed e act (N.orP0 r) = false ∧
              N.portTraversed e act (N.orP1 r) = false
          · obtain ⟨r₀, hr₀⟩ := Classical.not_forall.mp fun hall => hnot ⟨hI, hO, hall⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ r₀)]; · simp
            · simp only [eq_false hr₀, ↓reduceIte]
          · obtain ⟨r₀, hr₀⟩ := Classical.not_forall.mp hO
            rw [Finset.prod_eq_zero (Finset.mem_univ r₀)]; · simp
            · simp only [eq_false hr₀, ↓reduceIte]
        · obtain ⟨r₀, hr₀⟩ := Classical.not_forall.mp hI
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀)]; · simp
          · simp only [eq_false hr₀, ↓reduceIte]
    rw [hbij]
    have hfact : ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
        (f : α → MvPolynomial (Fin p) K) (g : β → MvPolynomial (Fin p) K)
        (h : γ → MvPolynomial (Fin p) K),
        (∑ x : α × β × γ, f x.1 * g x.2.1 * h x.2.2) =
        (∑ a, f a) * (∑ b, g b) * (∑ c, h c) := by
      intro α β γ _ _ _ f g h
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hI_eq : (∏ r : Fin N.I,
        if N.portTraversed e act (N.iffP0 r) = N.portTraversed e act (N.iffP1 r)
        then C (σ := Fin p) (4 : K) else 0) = _ :=
      (Finset.prod_congr rfl fun r _ => (iffLocal_sum _ _).symm).trans (Fintype.prod_sum _)
    have hO_eq : (∏ r : Fin N.O,
        if (N.portTraversed e act (N.orP0 r) || N.portTraversed e act (N.orP1 r)) = true
        then C (σ := Fin p) (-2 : K) * (if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K))
        else 0) = _ :=
      (Finset.prod_congr rfl fun r _ => (orLocal_sum _ _).symm).trans (Fintype.prod_sum _)
    have hA_eq : (∏ r : Fin N.A,
        if (N.portTraversed e act (N.addP1 r) = true ∧ N.portTraversed e act (N.addP0 r) = true ∧
              N.portTraversed e act (N.addP2 r) = true) ∨
           (N.portTraversed e act (N.addP1 r) = false ∧ N.portTraversed e act (N.addP0 r) = false ∧
              N.portTraversed e act (N.addP2 r) = true) ∨
           (N.portTraversed e act (N.addP1 r) = false ∧ N.portTraversed e act (N.addP0 r) = true ∧
              N.portTraversed e act (N.addP2 r) = false)
        then C (σ := Fin p) (-8 : K) else 0) = _ :=
      (Finset.prod_congr rfl fun r _ => (addLocal_sum _ _ _).symm).trans (Fintype.prod_sum _)
    rw [hI_eq, hO_eq, hA_eq, ← hfact]
  -- Step 4: Substitute `hinner` and pull out `C 4 ^ N.I * C (-8) ^ N.A * C (-2) ^ N.O`!
  simp_rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun act _ => ?_
  by_cases hsat : N.Satisfies e act
  · obtain ⟨hfz, hI, hO, hA⟩ := hsat
    have hsat' : N.Satisfies e act := ⟨hfz, hI, hO, hA⟩
    simp only [eq_true hfz, hsat', ↓reduceIte]
    have hPI : (∏ r : Fin N.I, if N.portTraversed e act (N.iffP0 r) =
        N.portTraversed e act (N.iffP1 r) then C (σ := Fin p) (4 : K) else 0) =
        C (4 : K) ^ N.I := by simp [hI]
    have hPO : (∏ r : Fin N.O, if (N.portTraversed e act (N.orP0 r) ||
        N.portTraversed e act (N.orP1 r)) = true then
        C (σ := Fin p) (-2 : K) * (if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K))
        else 0) =
        C (-2 : K) ^ N.O *
          ∏ r : Fin N.O, if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K) := by
      simp only [hO, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hPA : (∏ r : Fin N.A,
        if (N.portTraversed e act (N.addP1 r) = true ∧ N.portTraversed e act (N.addP0 r) = true ∧
              N.portTraversed e act (N.addP2 r) = true) ∨
           (N.portTraversed e act (N.addP1 r) = false ∧ N.portTraversed e act (N.addP0 r) = false ∧
              N.portTraversed e act (N.addP2 r) = true) ∨
           (N.portTraversed e act (N.addP1 r) = false ∧ N.portTraversed e act (N.addP0 r) = true ∧
              N.portTraversed e act (N.addP2 r) = false)
        then C (σ := Fin p) (-8 : K) else 0) = C (-8 : K) ^ N.A := by simp [hA]
    rw [hPI, hPO, hPA]; ring
  · simp only [hsat, ↓reduceIte, mul_zero]
    by_cases hfz : ∀ w, N.forcedZero w = true → act w = true
    · simp only [eq_true hfz, ↓reduceIte]
      by_cases hI : ∀ r : Fin N.I, N.portTraversed e act (N.iffP0 r) =
          N.portTraversed e act (N.iffP1 r)
      · by_cases hO : ∀ r : Fin N.O, (N.portTraversed e act (N.orP0 r) ||
            N.portTraversed e act (N.orP1 r)) = true
        · obtain ⟨r₀, hr₀⟩ := Classical.not_forall.mp fun hall => hsat ⟨hfz, hI, hO, hall⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀)]; · simp
          · simp only [eq_false hr₀, ↓reduceIte]
        · obtain ⟨r₀, hr₀⟩ := Classical.not_forall.mp hO
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀)]; · simp
          · simp only [eq_false hr₀, ↓reduceIte]
      · obtain ⟨r₀, hr₀⟩ := Classical.not_forall.mp hI
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀)]; · simp
        · simp only [eq_false hr₀, ↓reduceIte]
    · simp only [eq_false hfz, ↓reduceIte]

/-- Corollary: evaluating `boundedCyclePermPoly K 6 n (7 + 3 * k)` on the entries of `netMat N`
(transported along any vertex numbering `eVert : Fin n ≃ NetVert N.q N.W N.M`) recovers the exact
constraint-network sum. -/
theorem aeval_boundedCyclePermPoly_netMat (N : ConstraintNet K p) (k : ℕ)
    {n : ℕ} (eVert : Fin n ≃ NetVert N.q N.W N.M) :
    aeval (fun idx : Fin (n * n) =>
        let rc := finProdFinEquiv.symm idx
        netMat N (eVert rc.1) (eVert rc.2))
      (boundedCyclePermPoly K 6 n (7 + 3 * k)) =
    C (4 : K) ^ N.I * C (-8 : K) ^ N.A * C (-2 : K) ^ N.O *
    ∑ e ∈ weightKVectors N.q k,
      ∑ act : Fin N.W → Bool,
        if N.Satisfies e act then
          (∏ r : Fin N.O, if N.portTraversed e act (N.orP1 r) then 1 else C (2 : K)) *
          (∏ j : Fin N.q, if e j then 1 else N.selLoopWeight j) *
          (∏ w : Fin N.W, if act w then N.wireWeight w else 1)
        else 0 := by
  classical
  rw [← boundedCyclePerm_constraintNet N k, boundedCyclePermPoly_eq_sum,
    boundedCyclePermSet_eq_finset]
  simp_rw [boundedCycleFinset_eq_filter]
  rw [map_sum]
  refine Finset.sum_bij (fun σ _ => Equiv.permCongr eVert σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hasBoundedCycles_permCongr eVert 6 (7 + 3 * k) σ).mpr (Finset.mem_filter.mp hσ).2⟩
  · intro σ₁ _ σ₂ _ h; exact (Equiv.permCongr eVert).injective h
  · intro τ hτ
    refine ⟨Equiv.permCongr eVert.symm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hasBoundedCycles_permCongr eVert.symm 6 (7 + 3 * k) τ).mpr (Finset.mem_filter.mp hτ).2⟩, ?_⟩
    ext x; simp [Equiv.permCongr_apply]
  · intro σ _
    rw [map_prod]; simp only [aeval_X]; rw [← Equiv.prod_comp eVert]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hrc : finProdFinEquiv.symm (matIdx i (σ i)) = (i, σ i) :=
      finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp [matIdx_val, finProdFinEquiv]; ring))
    simp [hrc, Equiv.permCongr_apply]

end

end Papers.lipics_ipec_2019_3
