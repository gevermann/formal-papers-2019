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

public import Papers.arxiv_1903_09358.CostScalingBlockOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blocking-Flow 4-BCP DFS, Full `Refine` Iteration, and Lemma 3.8 (Section 3.3)

Implements the full `O(k * B)` 4-BCP blocking-flow DFS (`blockDfsLoop`, `refineBlockingFlow`),
composes it with `refineHungarianSearch` and `augmentOnePath` into one complete `Refine`
iteration (`refineIter`), and proves **Lemma 3.8** (`lemma_refine_iter_time`,
`main.tex:1118-1122`): after `O((r + n) * B)` preprocessing, each `Refine` iteration runs in
`O(k * (B + log n))` time and satisfies `RefineStepSpec`.
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Stack Splitting & Cycle-Cancel Prefix Preservation -/

/-- Split an active DFS stack `(r₀, stack)` at the first occurrence of vertex `w`, returning
`(pref, cyc)` with `pref ++ cyc = stack` and `pref` ending at `w`. -/
private def splitStackAtAux (w : NetVertex r n) :
    NetVertex r n → List (AliveStep r n) → List (AliveStep r n) × List (AliveStep r n)
  | _, [] => ([], [])
  | v, s :: rest =>
    if v = w then ([], s :: rest)
    else
      let p := splitStackAtAux w s.dst rest
      (s :: p.1, p.2)

private theorem splitStackAtAux_spec {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)} (w : NetVertex r n) :
    ∀ (r₀ u : NetVertex r n) (stack : List (AliveStep r n)),
      IsStepChain c k θ f₀ f π uA uB stack r₀ u →
      w ∈ stackVerts r₀ stack → w ≠ u →
      let p := splitStackAtAux w r₀ stack
      p.1 ++ p.2 = stack ∧ p.2 ≠ [] ∧
      IsStepChain c k θ f₀ f π uA uB p.1 r₀ w ∧
      IsStepChain c k θ f₀ f π uA uB p.2 w u ∧
      stackTip r₀ p.1 = w
  | r₀, u, [], hch, hw, hne => by
    rw [isStepChain_nil] at hch; subst hch
    simp only [stackVerts_eq, List.map_nil, List.mem_singleton] at hw
    exact absurd hw hne
  | r₀, u, s :: rest, ⟨hs, hv, hrest⟩, hw, hne => by
    unfold splitStackAtAux
    split_ifs with hrw
    · subst hrw
      exact ⟨rfl, List.cons_ne_nil s rest, rfl, ⟨hs, hv, hrest⟩, rfl⟩
    · simp only [stackVerts_eq, List.mem_cons] at hw
      have hw' : w ∈ stackVerts s.dst rest := by
        rcases hw with rfl | htl
        · exact absurd rfl hrw
        · exact htl
      obtain ⟨happ, hcy, hch1, hch2, htip1⟩ := splitStackAtAux_spec w s.dst u rest hrest hw' hne
      refine ⟨by simp [happ], hcy, ⟨hs, hv, hch1⟩, hch2, ?_⟩
      cases h1 : (splitStackAtAux w s.dst rest).1 with
      | nil =>
        simp only [h1, stackTip_eq, List.getLast?_nil] at htip1
        simp only [stackTip_eq, h1]
        simpa using htip1
      | cons x xs =>
        simp only [stackTip_eq] at htip1 ⊢
        rw [h1] at htip1 ⊢
        rw [List.getLast?_cons_cons]
        cases hl : (x :: xs).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hl) (List.cons_ne_nil x xs)
        | some z => simp only [hl] at htip1 ⊢; exact htip1

private theorem flatMap_arcs_length_ge :
    ∀ (steps : List (AliveStep r n)), steps.length ≤ (steps.flatMap AliveStep.arcs).length
  | [] => by simp
  | s :: rest => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := s.arcs_length_pos
    have h2 := flatMap_arcs_length_ge rest
    omega

private theorem flatMap_arcs_length_ge_deadB {cyc : List (AliveStep r n)} {step : AliveStep r n}
    (hb : step.deadBOpt.isSome) :
    cyc.length + 2 ≤ ((cyc ++ [step]).flatMap AliveStep.arcs).length := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append]
  have h1 := flatMap_arcs_length_ge cyc
  have h2 := AliveStep.arcs_length_ge_two_of_deadB hb
  omega

/-- Every `AliveStep` in `pref'` stays valid after canceling the simple cycle `cyc ++ [step]`
(where `pref' = pref.dropLast` when `step.deadBOpt.isSome`, else `pref`). -/
private theorem isStepChain_pref_after_cycle {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {g : ResPseudoflow r n}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)}
    (hθ : 0 < θ) (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (hu : DeadUnusedInv k θ f₀ (augmentFlow f₀ g) π uA uB)
    {r₀ w u : NetVertex r n} {pref cyc : List (AliveStep r n)} {step : AliveStep r n}
    (hch_p : IsStepChain c k θ f₀ (augmentFlow f₀ g) π uA uB pref r₀ w)
    (hch_c : IsStepChain c k θ f₀ (augmentFlow f₀ g) π uA uB cyc w u)
    (hstep_src : step.src = u)
    (hstep_dst : step.dst = w)
    (hstep_val : step.Valid c k θ f₀ (augmentFlow f₀ g) π uA uB)
    (hnd_sv : (stackVerts r₀ (pref ++ cyc)).Nodup) :
    let cycSteps := cyc ++ [step]
    let es := cycSteps.flatMap AliveStep.arcs
    let f' := flipArcs (augmentFlow f₀ g) es
    let pref' := if step.deadBOpt.isSome then pref.dropLast else pref
    IsStepChain c k θ f₀ f' π (uA \ usedDeadAOf cycSteps) (uB \ usedDeadBOf cycSteps)
      pref' r₀ (stackTip r₀ pref') := by
  dsimp only
  set f := augmentFlow f₀ g
  set cycSteps := cyc ++ [step]
  set es := cycSteps.flatMap AliveStep.arcs
  set f' := flipArcs f es
  set pref' := if step.deadBOpt.isSome then pref.dropLast else pref
  have hch_cs : IsStepChain c k θ f₀ f π uA uB cycSteps w w :=
    hch_c.append ⟨hstep_src, hstep_val, hstep_dst⟩
  have hsv_split : stackVerts r₀ (pref ++ cyc) =
      stackVerts r₀ pref ++ cyc.map AliveStep.dst := by
    simp [stackVerts_eq]
  rw [hsv_split] at hnd_sv
  have hnd_p : (stackVerts r₀ pref).Nodup := (List.nodup_append.mp hnd_sv).1
  have hnd_cd : (cyc.map AliveStep.dst).Nodup := (List.nodup_append.mp hnd_sv).2.1
  have hdisj_pc : ∀ x ∈ stackVerts r₀ pref, ∀ y ∈ cyc.map AliveStep.dst, x ≠ y :=
    (List.nodup_append.mp hnd_sv).2.2
  have hw_mem_p : w ∈ stackVerts r₀ pref := by
    have h1 := hch_p.map_src_eq
    rw [← h1]; simp
  have hcs_src_eq : cycSteps.map AliveStep.src = w :: cyc.map AliveStep.dst := by
    have h1 := hch_cs.map_src_eq
    have h2 : stackVerts w cycSteps = (w :: cyc.map AliveStep.dst) ++ [w] := by
      simp [stackVerts_eq, cycSteps, hstep_dst]
    rw [h2] at h1
    exact List.append_inj_left' h1 rfl
  have hcs_dst_eq : cycSteps.map AliveStep.dst = cyc.map AliveStep.dst ++ [w] := by
    simp [cycSteps, hstep_dst]
  have hsrc_nd : (cycSteps.map AliveStep.src).Nodup := by
    rw [hcs_src_eq]
    exact List.nodup_cons.mpr ⟨fun hw => hdisj_pc w hw_mem_p w hw rfl, hnd_cd⟩
  have hdst_nd : (cycSteps.map AliveStep.dst).Nodup := by
    rw [hcs_dst_eq]
    exact List.nodup_append.mpr ⟨hnd_cd, List.nodup_singleton w, fun x hx y hy hEq => by
      simp only [List.mem_singleton] at hy; rw [hy] at hEq
      exact hdisj_pc w hw_mem_p x hx hEq.symm⟩
  have htr : IsResTrail es w w := isStepChain_arcs_trail cycSteps w w hch_cs
  have hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c f π e :=
    isStepChain_arcs_strict hθ hu cycSteps w w hch_cs
  have hnd_e : es.Nodup := isStepChain_arcs_nodup hu hch_cs hsrc_nd hdst_nd
  have hnd_a : (es.map ResArc.arc).Nodup :=
    arc_nodup_of_strict_nodup hnd_e (fun e he => (hstr e he).2)
  obtain ⟨_, _, _, _, _, hoth, _⟩ := flipArcs_trail_props (k := k) es g w w hg hnd_a hstr htr
  -- Any `s ∈ pref` has `s.src ∉ cycSteps.map src`
  have hsrc_not_cs : ∀ s ∈ pref, s.src ∉ cycSteps.map AliveStep.src := by
    intro s hs hmem
    have h1 := hch_p.map_src_eq
    rw [← h1] at hnd_p
    have hmem_ps : s.src ∈ pref.map AliveStep.src := List.mem_map.mpr ⟨s, hs, rfl⟩
    have hne_w : s.src ≠ w := fun h =>
      (List.nodup_append.mp hnd_p).2.2 s.src hmem_ps w (List.mem_singleton_self w) h
    rw [hcs_src_eq, List.mem_cons] at hmem
    rcases hmem with hEq | hcd
    · exact hne_w hEq
    · have hm_sp : s.src ∈ stackVerts r₀ pref := by rw [← h1]; exact List.mem_append_left _ hmem_ps
      exact hdisj_pc s.src hm_sp s.src hcd rfl
  -- Any `s ∈ pref'` with `s.deadBOpt.isSome` has `usedDeadBOf cycSteps = ∅`
  have hdst_not_cs_of_deadB : ∀ s ∈ pref', s.deadBOpt.isSome →
      ∀ b, b ∉ usedDeadBOf cycSteps := by
    intro s hs hsb b hb
    obtain ⟨s', hs', hb'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hb)
    have hsd : s.dst = .sink := by cases s <;> simp at hsb ⊢
    have hs'd : s'.dst = .sink := by cases s' <;> simp at hb' ⊢
    by_cases hdb : step.deadBOpt.isSome
    · -- `s ∈ pref.dropLast`, so `s.dst ≠ w` and `s.dst ∉ cyc.map dst`
      have hsp' : s ∈ pref.dropLast := by simpa [pref', hdb] using hs
      have hne_nil : pref ≠ [] := fun h => by rw [h] at hsp'; cases hsp'
      have hne_w : s.dst ≠ w := by
        cases hrev : pref.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne_nil
        | cons last initRev =>
          have hEq : pref = initRev.reverse ++ [last] := by
            have := congrArg List.reverse hrev; simpa using this
          have htip_p : stackTip r₀ pref = w := by
            have h1 := hch_p.map_src_eq
            rw [hEq, stackVerts_append_singleton] at h1
            have hlast_eq : last.dst = w := by
              have h2 := congrArg List.getLast? h1
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []),
                List.getLast?_singleton, Option.some.injEq] at h2
              exact h2.symm
            rw [hEq, stackTip_append_singleton, hlast_eq]
          have hmem_dl : s.dst ∈ stackVerts r₀ pref.dropLast := by
            simp only [stackVerts_eq, List.mem_cons, List.mem_map]
            exact Or.inr ⟨s, hsp', rfl⟩
          intro hEqW
          rw [← htip_p] at hEqW
          exact stackTip_notMem_dropLast hne_nil hnd_p (hEqW ▸ hmem_dl)
      have hm_d : s.dst ∈ cycSteps.map AliveStep.dst :=
        List.mem_map.mpr ⟨s', hs', hs'd.trans hsd.symm⟩
      rw [hcs_dst_eq, List.mem_append, List.mem_singleton] at hm_d
      rcases hm_d with hcd | hw'
      · have hm_sp : s.dst ∈ stackVerts r₀ pref := by
          simp only [stackVerts_eq, List.mem_cons, List.mem_map]
          exact Or.inr ⟨s, List.dropLast_subset pref hsp', rfl⟩
        exact hdisj_pc s.dst hm_sp s.dst hcd rfl
      · exact hne_w hw'
    · -- `step.deadBOpt = none`, so `s' ∈ cyc`, hence `.sink ∈ cyc.map dst`, contradicting `Nodup`!
      have hsp : s ∈ pref := by simpa [pref', hdb] using hs
      have hs'_cyc : s' ∈ cyc := by
        simp only [cycSteps, List.mem_append, List.mem_singleton] at hs'
        rcases hs' with hc | rfl
        · exact hc
        · simp [hb'] at hdb
      have hcd : .sink ∈ cyc.map AliveStep.dst := List.mem_map.mpr ⟨s', hs'_cyc, hs'd⟩
      have hsp_v : .sink ∈ stackVerts r₀ pref := by
        simp only [stackVerts_eq, List.mem_cons, List.mem_map]
        exact Or.inr ⟨s, hsp, hsd⟩
      exact hdisj_pc .sink hsp_v .sink hcd rfl
  -- Prove validity transfer for every single `s ∈ pref'`
  have hval_transfer : ∀ s ∈ pref', s.Valid c k θ f₀ f π uA uB →
      s.Valid c k θ f₀ f' π (uA \ usedDeadAOf cycSteps) (uB \ usedDeadBOf cycSteps) := by
    intro s hs hvs
    have hs_pref : s ∈ pref := by
      dsimp only [pref'] at hs
      split_ifs at hs
      · exact List.dropLast_subset pref hs
      · exact hs
    cases s with
    | direct e =>
      refine ⟨⟨?_, hvs.1.2⟩, hvs.2.1, hvs.2.2⟩
      have hnot_in : e.arc ∉ es.map ResArc.arc := by
        intro hm
        obtain ⟨e', he', hae⟩ := List.mem_map.mp hm
        obtain ⟨s', hs', hes'⟩ := List.mem_flatMap.mp he'
        have hvs' := IsStepChain.valid_of_mem hch_cs s' hs'
        cases s' with
        | direct e₀ =>
          simp only [AliveStep.arcs_direct, List.mem_singleton] at hes'
          rw [hes'] at hae
          by_cases hfwd : e.forward = e₀.forward
          · have hEqE : e = e₀ := by
              rcases e with ⟨a1, f1⟩; rcases e₀ with ⟨a2, f2⟩
              dsimp only at hae hfwd; rw [hae, hfwd]
            exact hsrc_not_cs (.direct e) hs_pref
              (List.mem_map.mpr ⟨.direct e₀, hs', by rw [← hEqE]⟩)
          · have hsum : e.reducedCost c π + e₀.reducedCost c π = 0 := by
              rcases e with ⟨a1, f1⟩; rcases e₀ with ⟨a2, f2⟩
              dsimp only at hae hfwd; rw [hae]
              cases f1 <;> cases f2
              · exact absurd rfl hfwd
              · simp [ResArc.reducedCost_eq_ite]
              · simp [ResArc.reducedCost_eq_ite]
              · exact absurd rfl hfwd
            have h1 := hvs.1.2; have h2 := hvs'.1.2; linarith
        | deadLeft a b =>
          have hda : IsDead k f₀ (.left a) := (mem_deadA_iff k f₀ a).mp (hu.subA hvs'.1)
          simp only [AliveStep.arcs_deadLeft, List.mem_cons, List.not_mem_nil, or_false] at hes'
          rcases hes' with rfl | rfl
          · cases hfwd : e.forward
            · have : e.src = .left a := by simp [ResArc.src_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.1) hda
            · have : e.dst = .left a := by simp [ResArc.dst_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.2) hda
          · cases hfwd : e.forward
            · have : e.dst = .left a := by simp [ResArc.dst_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.2) hda
            · have : e.src = .left a := by simp [ResArc.src_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.1) hda
        | deadRight a b =>
          have hdb : IsDead k f₀ (.right b) := (mem_deadB_iff k f₀ b).mp (hu.subB hvs'.2.1)
          simp only [AliveStep.arcs_deadRight, List.mem_cons, List.not_mem_nil, or_false] at hes'
          rcases hes' with rfl | rfl
          · cases hfwd : e.forward
            · have : e.src = .right b := by simp [ResArc.src_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.1) hdb
            · have : e.dst = .right b := by simp [ResArc.dst_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.2) hdb
          · cases hfwd : e.forward
            · have : e.dst = .right b := by simp [ResArc.dst_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.2) hdb
            · have : e.src = .right b := by simp [ResArc.src_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.1) hdb
        | deadBoth a b =>
          have hda : IsDead k f₀ (.left a) := (mem_deadA_iff k f₀ a).mp (hu.subA hvs'.1)
          have hdb : IsDead k f₀ (.right b) := (mem_deadB_iff k f₀ b).mp (hu.subB hvs'.2.1)
          simp only [AliveStep.arcs_deadBoth, List.mem_cons, List.not_mem_nil, or_false] at hes'
          rcases hes' with rfl | rfl | rfl
          · cases hfwd : e.forward
            · have : e.src = .left a := by simp [ResArc.src_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.1) hda
            · have : e.dst = .left a := by simp [ResArc.dst_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.2) hda
          · cases hfwd : e.forward
            · have : e.dst = .left a := by simp [ResArc.dst_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.2) hda
            · have : e.src = .left a := by simp [ResArc.src_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.1) hda
          · cases hfwd : e.forward
            · have : e.dst = .right b := by simp [ResArc.dst_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.2) hdb
            · have : e.src = .right b := by simp [ResArc.src_eq_ite, hfwd, ← hae]
              exact (mem_aliveVerts_iff k f₀ _).mp (this ▸ hvs.2.1) hdb
      have hfeq : f' e.arc = f e.arc := hoth e.arc hnot_in
      cases hfwd : e.forward <;> simpa [ResArc.inResidual_eq_ite, hfwd, hfeq] using hvs.1.1
    | deadLeft a b =>
      refine ⟨Finset.mem_sdiff.mpr ⟨hvs.1, fun ha => ?_⟩, hvs.2.1, hvs.2.2⟩
      obtain ⟨s', hs', ha'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha)
      have hs'src : s'.src = .source := by
        cases s' <;> simp at ha' ⊢
      exact hsrc_not_cs (.deadLeft a b) hs_pref (List.mem_map.mpr ⟨s', hs', hs'src⟩)
    | deadRight a b =>
      exact ⟨hvs.1, Finset.mem_sdiff.mpr ⟨hvs.2.1,
        hdst_not_cs_of_deadB (.deadRight a b) hs (by simp) b⟩, hvs.2.2⟩
    | deadBoth a b =>
      refine ⟨Finset.mem_sdiff.mpr ⟨hvs.1, fun ha => ?_⟩,
        Finset.mem_sdiff.mpr ⟨hvs.2.1,
          hdst_not_cs_of_deadB (.deadBoth a b) hs (by simp) b⟩, hvs.2.2⟩
      obtain ⟨s', hs', ha'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha)
      have hs'src : s'.src = .source := by
        cases s' <;> simp at ha' ⊢
      exact hsrc_not_cs (.deadBoth a b) hs_pref (List.mem_map.mpr ⟨s', hs', hs'src⟩)
  -- Transfer the chain `pref'` from `(f, uA, uB)` to `(f', uA', uB')`
  have hch_p' : IsStepChain c k θ f₀ f π uA uB pref' r₀ (stackTip r₀ pref') := by
    dsimp only [pref']
    split_ifs
    · exact isStepChain_dropLast hch_p
    · have htip : stackTip r₀ pref = w := by
        cases hrev : pref.reverse with
        | nil =>
          have hnil : pref = [] := List.reverse_eq_nil_iff.mp hrev
          subst hnil; rw [isStepChain_nil] at hch_p; simp [stackTip_eq, hch_p]
        | cons last initRev =>
          have hEq : pref = initRev.reverse ++ [last] := by
            have := congrArg List.reverse hrev; simpa using this
          have h1 := hch_p.map_src_eq
          rw [hEq, stackVerts_append_singleton] at h1
          have h2 := congrArg List.getLast? h1
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []),
            List.getLast?_singleton, Option.some.injEq] at h2
          rw [hEq, stackTip_append_singleton, h2]
      rwa [htip]
  have hmap : ∀ (xs : List (AliveStep r n)) (x y : NetVertex r n),
      (∀ s ∈ xs, s ∈ pref') →
      IsStepChain c k θ f₀ f π uA uB xs x y →
      IsStepChain c k θ f₀ f' π (uA \ usedDeadAOf cycSteps) (uB \ usedDeadBOf cycSteps) xs x y := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h; exact h
    | cons s rest ih =>
      intro x y hsub ⟨hs1, hv1, hrest⟩
      exact ⟨hs1, hval_transfer s (hsub s List.mem_cons_self) hv1,
        ih s.dst y (fun s' hs' => hsub s' (List.mem_cons_of_mem s hs')) hrest⟩
  exact hmap pref' r₀ (stackTip r₀ pref') (fun _ h => h) hch_p'

/-! ### Phase 1: Full Blocking-Flow 4-BCP DFS (`O(k * B)`) -/

/-- Termination measure for the full blocking-flow DFS (`≤ 216 * k + 11` initially). -/
def blockMeasure (k : ℕ) (f₀ : IntPseudoflow r n) (st : BlockState r n) : ℕ :=
  3 * (aliveVerts k f₀ \ st.blocked).card +
  st.remExc.length + st.remSrc.length + st.remSnk.length +
  (∑ b : Fin n, (st.remBwdB b).length) +
  2 * (24 * k - (resSupp st.g).card) +
  (match st.cur with
   | none => (aliveVerts k f₀).card + 1
   | some (_, stack) => (aliveVerts k f₀).card - stack.length)

/-- Full invariant for the 4-BCP blocking-flow DFS. -/
structure BlockInvFull (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ) (f₀ : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (st : BlockState r n) : Prop where
  strict : IsStrictAdmissibleResFlow c f₀ π st.g
  unit : UnitDegreeInv (augmentFlow f₀ st.g)
  excSub : ∀ v, IsExcess k (augmentFlow f₀ st.g) v → IsExcess k f₀ v
  defSub : ∀ v, IsDeficit k (augmentFlow f₀ st.g) v → IsDeficit k f₀ v
  excLe : totalExcess k (augmentFlow f₀ st.g) ≤ totalExcess k f₀
  deadUnused : DeadUnusedInv k θ f₀ (augmentFlow f₀ st.g) π st.uA st.uB
  deadClosed : DeadClosedInv c k f₀ (augmentFlow f₀ st.g) π st.uA st.uB
  usedA : ∀ a ∈ deadA k f₀, a ∉ st.uA → .left a ∈ resIncident st.g
  usedB : ∀ b ∈ deadB k f₀, b ∉ st.uB → .right b ∈ resIncident st.g
  blkSub : st.blocked ⊆ aliveVerts k f₀
  blkInv : BlockInv c k (augmentFlow f₀ st.g) π st.blocked
  cursor : BlockCursorInv c k f₀ (augmentFlow f₀ st.g) π st
  stackInv : ∀ r₀ stack, st.cur = some (r₀, stack) →
    IsStepChain c k θ f₀ (augmentFlow f₀ st.g) π st.uA st.uB stack r₀ (stackTip r₀ stack) ∧
    (stackVerts r₀ stack).Nodup ∧
    IsExcess k (augmentFlow f₀ st.g) r₀ ∧
    (∀ v ∈ stackVerts r₀ stack,
      v ∈ aliveVerts k f₀ ∧ v ∉ st.blocked ∧ ¬IsDeficit k (augmentFlow f₀ st.g) v)

/-- Main 4-BCP blocking-flow DFS loop (`≤ fuel * (12 * B + 2)` cost). -/
noncomputable def blockDfsLoop (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ : IntPseudoflow r n) (π : NetVertex r n → ℝ) :
    ℕ → BlockState r n → (multiBcpSpec (Fin 4) c).Client (BlockState r n)
  | 0, st => pure st
  | fuel + 1, st =>
    let f := augmentFlow f₀ st.g
    match st.cur with
    | none =>
      match st.remExc with
      | [] => pure st
      | u :: rest => do
        tickSteps 1
        if decide (0 < imbalance k f u ∧ u ∉ st.blocked) then
          blockDfsLoop c k θ f₀ π fuel { st with cur := some (u, []) }
        else
          blockDfsLoop c k θ f₀ π fuel { st with remExc := rest }
    | some (r₀, stack) => do
      let u := stackTip r₀ stack
      let res ← findStepAt c k θ f₀ π st u
      match res with
      | .skipCursor st' => blockDfsLoop c k θ f₀ π fuel st'
      | .deadEnd => do
        let _ ← blockVertexBcp c u
        tickSteps 1
        let cur' := match stack with
          | [] => none
          | _ :: _ => some (r₀, stack.dropLast)
        blockDfsLoop c k θ f₀ π fuel
          { st with blocked := insert u st.blocked, cur := cur' }
      | .found step =>
        let w := step.dst
        if decide (imbalance k f w < 0) then do
          let pathSteps := stack ++ [step]
          let es := pathSteps.flatMap AliveStep.arcs
          let oa := pathSteps.findSome? AliveStep.deadAOpt
          let ob := pathSteps.findSome? AliveStep.deadBOpt
          let _ ← deleteOptDead c oa ob
          tickSteps 1
          blockDfsLoop c k θ f₀ π fuel { st with
            g := addResArcs st.g es
            uA := st.uA \ oa.toFinset
            uB := st.uB \ ob.toFinset
            cur := none }
        else if decide (w ∈ stackVerts r₀ stack) then do
          let (pref, cyc) := splitStackAtAux w r₀ stack
          let cycSteps := cyc ++ [step]
          let es := cycSteps.flatMap AliveStep.arcs
          let oa := cycSteps.findSome? AliveStep.deadAOpt
          let ob := cycSteps.findSome? AliveStep.deadBOpt
          let _ ← deleteOptDead c oa ob
          tickSteps 1
          let pref' := if step.deadBOpt.isSome then pref.dropLast else pref
          blockDfsLoop c k θ f₀ π fuel { st with
            g := addResArcs st.g es
            uA := st.uA \ oa.toFinset
            uB := st.uB \ ob.toFinset
            cur := some (r₀, pref') }
        else do
          tickSteps 1
          blockDfsLoop c k θ f₀ π fuel { st with cur := some (r₀, stack ++ [step]) }

private theorem blockCursorInv_after_flip {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f₀ f f' : IntPseudoflow r n} {π : NetVertex r n → ℝ} {st : BlockState r n}
    (hcur : BlockCursorInv c k f₀ f π st)
    (hexc : ∀ v, IsExcess k f' v → IsExcess k f v)
    (hshr : ∀ e, IsStrictAdmissibleResArc c f' π e → IsStrictAdmissibleResArc c f π e)
    (st' : BlockState r n)
    (hblk : st.blocked ⊆ st'.blocked)
    (hremExc : st'.remExc = st.remExc) (hremSrc : st'.remSrc = st.remSrc)
    (hremSnk : st'.remSnk = st.remSnk) (hremBwd : st'.remBwdB = st.remBwdB) :
    BlockCursorInv c k f₀ f' π st' := by
  refine ⟨fun v hv hnb => hremExc ▸ hcur.exc v (hexc v hv) (fun h => hnb (hblk h)),
    fun a ha hff hlt hnb => ?_, fun b hb hft hlt hnb => ?_, fun b a hft hlt hnb => ?_,
    fun a ha => hcur.srcSub a (hremSrc ▸ ha),
    fun b hb => hcur.snkSub b (hremSnk ▸ hb),
    fun b a ha => hcur.bwdSub b a (hremBwd ▸ ha)⟩
  · have h1 := hshr ⟨.srcToLeft a, true⟩ ⟨by simp [ResArc.inResidual_eq_ite, hff], hlt⟩
    exact hremSrc ▸ hcur.src a ha (by simpa [ResArc.inResidual_eq_ite] using h1.1) h1.2
      (fun h => hnb (hblk h))
  · have h1 := hshr ⟨.rightToSink b, false⟩ ⟨by simp [ResArc.inResidual_eq_ite, hft], hlt⟩
    exact hremSnk ▸ hcur.snk b hb (by simpa [ResArc.inResidual_eq_ite] using h1.1) h1.2
      (fun h => hnb (hblk h))
  · have h1 := hshr ⟨.bip a b, false⟩ ⟨by simp [ResArc.inResidual_eq_ite, hft], hlt⟩
    exact hremBwd ▸ hcur.bwd b a (by simpa [ResArc.inResidual_eq_ite] using h1.1) h1.2
      (fun h => hnb (hblk h))

private theorem not_isDeficit_of_deadUnusedA {k : ℕ} {θ : ℝ} {f₀ f : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {uA : Finset (Fin r)} {uB : Finset (Fin n)}
    (hu : DeadUnusedInv k θ f₀ f π uA uB) {a : Fin r} (ha : a ∈ uA) :
    ¬IsDeficit k f (.left a) := by
  have hl := imbalance_left k f a
  have hs0 := hu.idleSrcA a ha
  have hb0 : (Finset.univ.filter fun y => f (.bip a y) = true).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => by simp [hu.idleBipA a ha y])
  simp only [hs0, flowVal_eq_ite, Bool.false_eq_true, ↓reduceIte, hb0] at hl
  intro hdef
  have hlt : imbalance k f (.left a) < 0 := hdef
  omega

private theorem not_isDeficit_of_deadUnusedB {k : ℕ} {θ : ℝ} {f₀ f : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {uA : Finset (Fin r)} {uB : Finset (Fin n)}
    (hu : DeadUnusedInv k θ f₀ f π uA uB) {b : Fin n} (hb : b ∈ uB) :
    ¬IsDeficit k f (.right b) := by
  have hr := imbalance_right k f b
  have hs0 := hu.idleSnkB b hb
  have hb0 : (Finset.univ.filter fun x => f (.bip x b) = true).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => by simp [hu.idleBipB b hb x])
  simp only [hs0, flowVal_eq_ite, Bool.false_eq_true, ↓reduceIte, hb0] at hr
  intro hdef
  have hlt : imbalance k f (.right b) < 0 := hdef
  omega

theorem costHoare_blockDfsLoop {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) {f₀ : IntPseudoflow r n} (hexc₀ : totalExcess k f₀ ≤ 3 * k)
    {π : NetVertex r n → ℝ}
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (fuel : ℕ) (st : BlockState r n),
      BlockInvFull c k θ f₀ π st →
      blockMeasure k f₀ st ≤ fuel →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (BlockBcpAligned k f₀ π st)
        (blockDfsLoop c k θ f₀ π fuel st)
        (fun st' s =>
          BlockBcpAligned k f₀ π st' s ∧
          BlockInvFull c k θ f₀ π st' ∧
          ¬HasStrictAdmissibleAugPath c k (augmentFlow f₀ st'.g) π)
        (fun _ => fuel * (12 * B + 2))
  | 0, st, hinv, hmeas => by
    exfalso
    have hpos : 0 < blockMeasure k f₀ st := by
      unfold blockMeasure
      cases hcur : st.cur with
      | none => dsimp only; omega
      | some p =>
        rcases p with ⟨r₀, stack⟩
        dsimp only
        obtain ⟨_, hnd, _, hmem⟩ := hinv.stackInv r₀ stack hcur
        have hcard : stack.length + 1 ≤ (aliveVerts k f₀).card := by
          have h1 : (stackVerts r₀ stack).toFinset ⊆ aliveVerts k f₀ := fun v hv =>
            (hmem v (List.mem_toFinset.mp hv)).1
          have h2 := Finset.card_le_card h1
          rw [List.toFinset_card_of_nodup hnd] at h2
          simpa [stackVerts_eq] using h2
        omega
    omega
  | fuel + 1, st, hinv, hmeas => by
    unfold blockDfsLoop
    dsimp only
    set f := augmentFlow f₀ st.g
    cases hcur : st.cur with
    | none =>
      cases hrem : st.remExc with
      | nil =>
        have hno : ¬HasStrictAdmissibleAugPath c k f π := by
          refine no_strict_augPath_of_all_exc_blocked hinv.blkInv fun u hu => ?_
          by_contra hnb
          have hm := hinv.cursor.exc u hu hnb
          rw [hrem] at hm; cases hm
        exact (StateTransitionSpec.CostHoare.pure st fun s hal =>
          ⟨hal, hinv, hno⟩).consequence (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
      | cons u rest =>
        dsimp only
        have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
        refine htick.bind (next := fun _ _ => fuel * (12 * B + 2)) (fun _ => ?_)
          (fun _ _ _ _ _ => by ring_nf; omega)
        split_ifs with hcond
        · obtain ⟨hu_exc, hu_nb⟩ := of_decide_eq_true hcond
          have hu_al : u ∈ aliveVerts k f₀ :=
            (mem_aliveVerts_iff k f₀ u).mpr (isAlive_of_isExcess (hinv.excSub u hu_exc))
          have hu_nd : ¬IsDeficit k f u := fun hd => by
            have h1 : 0 < imbalance k f u := hu_exc
            have h2 : imbalance k f u < 0 := hd; omega
          let st' : BlockState r n := { st with cur := some (u, []), remExc := u :: rest }
          have hinv' : BlockInvFull c k θ f₀ π st' :=
            ⟨hinv.strict, hinv.unit, hinv.excSub, hinv.defSub, hinv.excLe,
              hinv.deadUnused, hinv.deadClosed, hinv.usedA, hinv.usedB, hinv.blkSub, hinv.blkInv,
              blockCursorInv_after_flip hinv.cursor (fun _ h => h) (fun _ h => h) st'
                Finset.Subset.rfl hrem.symm rfl rfl rfl, fun r' sk' hst' => by
                cases hst'
                exact ⟨by simp [stackTip_eq], by simp [stackVerts_eq], hu_exc,
                  fun v hv => by
                    simp only [stackVerts_eq, List.map_nil, List.mem_singleton] at hv
                    rw [hv]; exact ⟨hu_al, hu_nb, hu_nd⟩⟩⟩
          have hmeas' : blockMeasure k f₀ st' ≤ fuel := by
            simp only [blockMeasure, st', hcur, hrem, List.length_nil, Nat.sub_zero] at hmeas ⊢
            omega
          exact (costHoare_blockDfsLoop hθ hexc₀ bcpCharge hB fuel st' hinv' hmeas').consequence
            (fun s (hal : BlockBcpAligned k f₀ π st s) =>
              ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A, hal.wt1B,
                hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)
        · have hnot : ¬(0 < imbalance k f u ∧ u ∉ st.blocked) :=
            of_decide_eq_false (by simpa using hcond)
          let st' : BlockState r n := { st with cur := none, remExc := rest }
          have hinv' : BlockInvFull c k θ f₀ π st' := by
            refine ⟨hinv.strict, hinv.unit, hinv.excSub, hinv.defSub, hinv.excLe,
              hinv.deadUnused, hinv.deadClosed, hinv.usedA, hinv.usedB, hinv.blkSub, hinv.blkInv,
              ⟨fun v hv hnb => ?_, hinv.cursor.src, hinv.cursor.snk, hinv.cursor.bwd,
                hinv.cursor.srcSub, hinv.cursor.snkSub, hinv.cursor.bwdSub⟩,
              fun _ _ h => by cases h⟩
            have hm := hinv.cursor.exc v hv hnb
            rw [hrem, List.mem_cons] at hm
            rcases hm with rfl | hrest
            · exact absurd ⟨hv, hnb⟩ hnot
            · exact hrest
          have hmeas' : blockMeasure k f₀ st' ≤ fuel := by
            simp only [blockMeasure, st', hcur, hrem, List.length_cons] at hmeas ⊢
            omega
          exact (costHoare_blockDfsLoop hθ hexc₀ bcpCharge hB fuel st' hinv' hmeas').consequence
            (fun s (hal : BlockBcpAligned k f₀ π st s) =>
              ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A, hal.wt1B,
                hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)
    | some p =>
      rcases p with ⟨r₀, stack⟩
      dsimp only
      obtain ⟨hch, hnd_sv, hroot_exc, hsv_all⟩ := hinv.stackInv r₀ stack hcur
      have hu_mem_sv : stackTip r₀ stack ∈ stackVerts r₀ stack := stackTip_mem_stackVerts r₀ stack
      obtain ⟨hu_al, hu_nb, hu_nd⟩ := hsv_all _ hu_mem_sv
      have hstack_card : stack.length + 1 ≤ (aliveVerts k f₀).card := by
        have h1 : (stackVerts r₀ stack).toFinset ⊆ aliveVerts k f₀ := fun v hv =>
          (hsv_all v (List.mem_toFinset.mp hv)).1
        have h2 := Finset.card_le_card h1
        rw [List.toFinset_card_of_nodup hnd_sv] at h2
        simpa [stackVerts_eq] using h2
      have hfind := costHoare_findStepAt (c := c) (k := k) (θ := θ) (f₀ := f₀) (π := π) (st := st)
        hu_al hinv.unit hinv.cursor bcpCharge hB
      refine hfind.bind (next := fun _ _ => 4 * B + 1 + fuel * (12 * B + 2)) (fun res => ?_)
        (fun _ _ _ _ _ => by ring_nf; omega)
      cases res with
      | skipCursor st' =>
        dsimp only
        let Q := st'.g = st.g ∧ st'.uA = st.uA ∧ st'.uB = st.uB ∧ st'.blocked = st.blocked ∧
          st'.cur = st.cur ∧ st'.remExc = st.remExc ∧
          BlockCursorInv c k f₀ (augmentFlow f₀ st.g) π st' ∧
          st'.remSrc.length + st'.remSnk.length + ∑ b, (st'.remBwdB b).length + 1 =
            st.remSrc.length + st.remSnk.length + ∑ b, (st.remBwdB b).length
        refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
          (budget := fun _ => 4 * B + 1 + fuel * (12 * B + 2))
          fun ⟨hg_eq, huA_eq, huB_eq, hblk_eq, hcur_eq, hrem_eq, hcur', hlen'⟩ => ?_).consequence
          (fun s ⟨hal, hq⟩ => ⟨hq, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
        have hinv' : BlockInvFull c k θ f₀ π st' :=
          ⟨hg_eq ▸ hinv.strict, hg_eq ▸ hinv.unit, hg_eq ▸ hinv.excSub, hg_eq ▸ hinv.defSub,
            hg_eq ▸ hinv.excLe, hg_eq ▸ huA_eq ▸ huB_eq ▸ hinv.deadUnused,
            hg_eq ▸ huA_eq ▸ huB_eq ▸ hinv.deadClosed,
            hg_eq ▸ huA_eq ▸ hinv.usedA, hg_eq ▸ huB_eq ▸ hinv.usedB,
            hblk_eq ▸ hinv.blkSub, hg_eq ▸ hblk_eq ▸ hinv.blkInv, hg_eq ▸ hcur',
            hg_eq ▸ huA_eq ▸ huB_eq ▸ hblk_eq ▸ hcur_eq ▸ hinv.stackInv⟩
        have hmeas' : blockMeasure k f₀ st' ≤ fuel := by
          simp only [blockMeasure, hg_eq, hblk_eq, hrem_eq, hcur_eq] at hmeas ⊢
          omega
        exact (costHoare_blockDfsLoop hθ hexc₀ bcpCharge hB fuel st' hinv' hmeas').consequence
          (budget' := fun _ => 4 * B + 1 + fuel * (12 * B + 2))
          (fun s hal => ⟨hal.act0A, by rw [hblk_eq]; exact hal.act0B,
            by rw [hblk_eq]; exact hal.wt0B, by rw [huA_eq]; exact hal.act1A,
            by rw [hblk_eq]; exact hal.act1B, by rw [huA_eq]; exact hal.wt1A,
            by rw [hblk_eq]; exact hal.wt1B, hal.act2A, by rw [huB_eq]; exact hal.act2B,
            by rw [huB_eq]; exact hal.wt2B, by rw [huA_eq]; exact hal.act3A,
            by rw [huB_eq]; exact hal.act3B, by rw [huA_eq]; exact hal.wt3A,
            by rw [huB_eq]; exact hal.wt3B⟩)
          (fun _ _ h => h) (fun _ _ => by omega)
      | deadEnd =>
        dsimp only
        let Q := ∀ step : AliveStep r n, step.src = stackTip r₀ stack →
          step.Valid c k θ f₀ f π st.uA st.uB → step.dst ∈ st.blocked
        refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
          (budget := fun _ => 4 * B + 1 + fuel * (12 * B + 2)) fun hdeadend => ?_).consequence
          (fun s ⟨hal, hq⟩ => ⟨hq, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
        have hbv := costHoare_blockVertexBcp (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
          (stackTip r₀ stack) bcpCharge hB
        refine hbv.bind (next := fun _ _ => 1 + fuel * (12 * B + 2)) (fun _ => ?_)
          (fun _ _ _ _ _ => by omega)
        have htick := costHoare_tickSteps (c := c) bcpCharge
          (BlockBcpAligned k f₀ π { st with blocked := insert (stackTip r₀ stack) st.blocked }) 1
        refine htick.bind (next := fun _ _ => fuel * (12 * B + 2)) (fun _ => ?_)
          (fun _ _ _ _ _ => by omega)
        have hblk' : BlockInv c k f π (insert (stackTip r₀ stack) st.blocked) :=
          blockInv_insert hinv.deadUnused hinv.deadClosed hinv.defSub hinv.blkInv
            hu_al hu_nd hdeadend
        have hcard_blk : (aliveVerts k f₀ \ insert (stackTip r₀ stack) st.blocked).card + 1 =
            (aliveVerts k f₀ \ st.blocked).card := by
          have hmem : stackTip r₀ stack ∈ aliveVerts k f₀ \ st.blocked :=
            Finset.mem_sdiff.mpr ⟨hu_al, hu_nb⟩
          have heq : aliveVerts k f₀ \ insert (stackTip r₀ stack) st.blocked =
              (aliveVerts k f₀ \ st.blocked).erase (stackTip r₀ stack) := by
            ext x; simp [Finset.mem_erase]; tauto
          rw [heq]; exact Finset.card_erase_add_one hmem
        cases stack with
        | nil =>
          dsimp only
          let st' : BlockState r n :=
            { st with blocked := insert r₀ st.blocked, cur := none }
          have hinv' : BlockInvFull c k θ f₀ π st' :=
            ⟨hinv.strict, hinv.unit, hinv.excSub, hinv.defSub, hinv.excLe,
              hinv.deadUnused, hinv.deadClosed, hinv.usedA, hinv.usedB,
              Finset.insert_subset_iff.mpr ⟨hu_al, hinv.blkSub⟩, hblk',
              blockCursorInv_after_flip hinv.cursor (fun _ h => h) (fun _ h => h) st'
                (Finset.subset_insert _ _) rfl rfl rfl rfl,
              fun _ _ h => by cases h⟩
          have hmeas' : blockMeasure k f₀ st' ≤ fuel := by
            simp only [blockMeasure, st', hcur, List.length_nil, Nat.sub_zero] at hmeas ⊢
            simp only [stackTip_eq, List.getLast?_nil] at hcard_blk
            omega
          exact (costHoare_blockDfsLoop hθ hexc₀ bcpCharge hB fuel st' hinv' hmeas').consequence
            (fun s (hal : BlockBcpAligned k f₀ π { st with blocked := insert r₀ st.blocked } s) =>
              ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A, hal.wt1B,
                hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)
        | cons s rest =>
          dsimp only
          let st' : BlockState r n :=
            { st with
              blocked := insert (stackTip r₀ (s :: rest)) st.blocked
              cur := some (r₀, (s :: rest).dropLast) }
          have hinv' : BlockInvFull c k θ f₀ π st' :=
            ⟨hinv.strict, hinv.unit, hinv.excSub, hinv.defSub, hinv.excLe,
              hinv.deadUnused, hinv.deadClosed, hinv.usedA, hinv.usedB,
              Finset.insert_subset_iff.mpr ⟨hu_al, hinv.blkSub⟩, hblk',
              blockCursorInv_after_flip hinv.cursor (fun _ h => h) (fun _ h => h) st'
                (Finset.subset_insert _ _) rfl rfl rfl rfl,
              fun r' sk' hst' => by
                cases hst'
                refine ⟨isStepChain_dropLast hch, stackVerts_dropLast_nodup hnd_sv,
                  hroot_exc, fun v hv => ?_⟩
                obtain ⟨h1, h2, h3⟩ := hsv_all v (stackVerts_dropLast_subset r₀ (s :: rest) v hv)
                have hne : v ≠ stackTip r₀ (s :: rest) := fun hEq =>
                  stackTip_notMem_dropLast (List.cons_ne_nil s rest) hnd_sv (hEq ▸ hv)
                exact ⟨h1, fun hm => (Finset.mem_insert.mp hm).elim hne h2, h3⟩⟩
          have hmeas' : blockMeasure k f₀ st' ≤ fuel := by
            simp only [blockMeasure, st', hcur, List.length_dropLast, List.length_cons] at hmeas ⊢
            omega
          exact (costHoare_blockDfsLoop hθ hexc₀ bcpCharge hB fuel st' hinv' hmeas').consequence
            (fun bs (hal : BlockBcpAligned k f₀ π
                { st with blocked := insert (stackTip r₀ (s :: rest)) st.blocked } bs) =>
              ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A, hal.wt1B,
                hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)
      | found step =>
        dsimp only
        let Q := step.src = stackTip r₀ stack ∧
          step.Valid c k θ f₀ f π st.uA st.uB ∧ step.dst ∉ st.blocked
        refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
          (budget := fun _ => 4 * B + 1 + fuel * (12 * B + 2))
          fun ⟨hstep_src, hstep_val, hw_nb⟩ => ?_).consequence
          (fun s ⟨hal, hq⟩ => ⟨hq, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
        have hw_al : step.dst ∈ aliveVerts k f₀ := hstep_val.src_dst_alive.2
        by_cases hdef : imbalance k f step.dst < 0
        · -- Subcase 1: `step.dst` is a deficit vertex → augment path `stack ++ [step]`!
          simp only [hdef, decide_true, ↓reduceIte]
          have hw_def : IsDeficit k f step.dst := hdef
          have hw_not_sv : step.dst ∉ stackVerts r₀ stack := fun hm =>
            (hsv_all step.dst hm).2.2 hw_def
          set pathSteps := stack ++ [step]
          set es := pathSteps.flatMap AliveStep.arcs
          set oa := pathSteps.findSome? AliveStep.deadAOpt
          set ob := pathSteps.findSome? AliveStep.deadBOpt
          have hch_all : IsStepChain c k θ f₀ f π st.uA st.uB pathSteps r₀ step.dst :=
            hch.append ⟨hstep_src, hstep_val, rfl⟩
          have hnd_all : (stackVerts r₀ stack ++ [step.dst]).Nodup :=
            List.nodup_append.mpr ⟨hnd_sv, List.nodup_singleton _, fun x hx y hy hEq => by
              simp only [List.mem_singleton] at hy; subst hy; subst hEq; exact hw_not_sv hx⟩
          have hsrc_nd : (pathSteps.map AliveStep.src).Nodup := by
            have h1 := hch_all.map_src_eq
            rw [stackVerts_append_singleton] at h1
            have h2 := congrArg List.dropLast h1
            simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil step.dst []),
              List.dropLast_singleton, List.append_nil] at h2
            rw [h2]; exact hnd_sv
          have hdst_nd : (pathSteps.map AliveStep.dst).Nodup := by
            have h1 : pathSteps.map AliveStep.dst = stack.map AliveStep.dst ++ [step.dst] := by
              simp [pathSteps]
            rw [h1]
            exact (List.nodup_cons.mp (by simpa [stackVerts_eq] using hnd_all)).2
          have htr : IsResTrail es r₀ step.dst :=
            isStepChain_arcs_trail pathSteps r₀ step.dst hch_all
          have hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c f π e :=
            isStepChain_arcs_strict hθ hinv.deadUnused pathSteps r₀ step.dst hch_all
          have hnd_e : es.Nodup :=
            isStepChain_arcs_nodup hinv.deadUnused hch_all hsrc_nd hdst_nd
          have hnd_a : (es.map ResArc.arc).Nodup :=
            arc_nodup_of_strict_nodup hnd_e (fun e he => (hstr e he).2)
          have hoa_eq : usedDeadAOf pathSteps = oa.toFinset :=
            usedDeadAOf_eq_findSome pathSteps hsrc_nd
          have hob_eq : usedDeadBOf pathSteps = ob.toFinset :=
            usedDeadBOf_eq_findSome pathSteps hdst_nd
          obtain ⟨haug_eq, hg', hcard_g', hshr, _, _, _⟩ :=
            flipArcs_trail_props (k := k) es st.g r₀ step.dst hinv.strict hnd_a hstr htr
          obtain ⟨hdu', hdcl'⟩ := dead_invs_flipArcs_chain hθ hinv.strict hinv.deadUnused
            hinv.deadClosed hch_all hsrc_nd hdst_nd
          have hno_def : ∀ e ∈ es, IsDeficit k f e.dst → e.dst = step.dst ∧ r₀ ≠ step.dst := by
            intro e he hedef
            have hrw : r₀ ≠ step.dst := fun h => by
              have h1 : 0 < imbalance k f r₀ := hroot_exc
              have h2 : imbalance k f r₀ < 0 := h ▸ hw_def; omega
            obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
            have hvs := IsStepChain.valid_of_mem hch_all s hs
            have hdst_eq : e.dst = s.dst := by
              cases s with
              | direct e₀ =>
                simp only [AliveStep.arcs_direct, List.mem_singleton] at hes; subst hes; rfl
              | deadLeft a b =>
                simp only [AliveStep.arcs_deadLeft, List.mem_cons, List.not_mem_nil,
                  or_false] at hes
                rcases hes with rfl | rfl
                · exact absurd hedef (not_isDeficit_of_deadUnusedA hinv.deadUnused hvs.1)
                · rfl
              | deadRight a b =>
                simp only [AliveStep.arcs_deadRight, List.mem_cons, List.not_mem_nil,
                  or_false] at hes
                rcases hes with rfl | rfl
                · exact absurd hedef (not_isDeficit_of_deadUnusedB hinv.deadUnused hvs.2.1)
                · rfl
              | deadBoth a b =>
                simp only [AliveStep.arcs_deadBoth, List.mem_cons, List.not_mem_nil,
                  or_false] at hes
                rcases hes with rfl | rfl | rfl
                · exact absurd hedef (not_isDeficit_of_deadUnusedA hinv.deadUnused hvs.1)
                · exact absurd hedef (not_isDeficit_of_deadUnusedB hinv.deadUnused hvs.2.1)
                · rfl
            rw [hdst_eq]
            simp only [pathSteps, List.mem_append, List.mem_singleton] at hs
            rcases hs with hs_st | rfl
            · exfalso
              have hmem : s.dst ∈ stackVerts r₀ stack := by
                simp only [stackVerts_eq, List.mem_cons, List.mem_map]
                exact Or.inr ⟨s, hs_st, rfl⟩
              exact (hsv_all s.dst hmem).2.2 (hdst_eq ▸ hedef)
            · exact ⟨rfl, hrw⟩
          have hunit' : UnitDegreeInv (augmentFlow f₀ (addResArcs st.g es)) := by
            rw [← haug_eq]
            exact unitDegreeInv_flipArcs (k := k) hinv.strict hinv.unit hnd_a hstr htr
              (Or.inr ⟨hroot_exc, hw_def⟩) hno_def
          obtain ⟨hdrop, hexc_sub', hdef_sub'⟩ :=
            totalExcess_flipArcs_path (k := k) hinv.strict hnd_a hstr htr hroot_exc hw_def
          let st' : BlockState r n :=
            { st with
              g := addResArcs st.g es
              uA := st.uA \ oa.toFinset
              uB := st.uB \ ob.toFinset
              cur := none }
          have hinv' : BlockInvFull c k θ f₀ π st' := by
            refine ⟨hg', hunit', fun v hv => hinv.excSub v (hexc_sub' v (haug_eq ▸ hv)),
              fun v hv => hinv.defSub v (hdef_sub' v (haug_eq ▸ hv)),
              by dsimp only [st']; rw [← haug_eq]; have := hinv.excLe; omega,
              by dsimp only [st']; rw [← haug_eq, ← hoa_eq, ← hob_eq]; exact hdu',
              by dsimp only [st']; rw [← haug_eq, ← hoa_eq, ← hob_eq]; exact hdcl',
              fun a ha hna => ?_, fun b hb hnb => ?_, hinv.blkSub,
              blockInv_monotone (fun e he => hshr e (haug_eq ▸ he))
                (fun d hd => hdef_sub' d (haug_eq ▸ hd)) hinv.blkInv,
              blockCursorInv_after_flip hinv.cursor (fun v hv => hexc_sub' v (haug_eq ▸ hv))
                (fun e he => hshr e (haug_eq ▸ he)) st' Finset.Subset.rfl rfl rfl rfl rfl,
              fun _ _ h => by cases h⟩
            · by_cases hau : a ∈ st.uA
              · have hm : a ∈ usedDeadAOf pathSteps := by
                  rw [hoa_eq]; by_contra hno
                  exact hna (Finset.mem_sdiff.mpr ⟨hau, hno⟩)
                exact usedDeadA_mem_resIncident hinv.strict hnd_a hstr hm
              · exact resIncident_subset_addResArcs hinv.strict hnd_a hstr (hinv.usedA a ha hau)
            · by_cases hbu : b ∈ st.uB
              · have hm : b ∈ usedDeadBOf pathSteps := by
                  rw [hob_eq]; by_contra hno
                  exact hnb (Finset.mem_sdiff.mpr ⟨hbu, hno⟩)
                exact usedDeadB_mem_resIncident hinv.strict hnd_a hstr hm
              · exact resIncident_subset_addResArcs hinv.strict hnd_a hstr (hinv.usedB b hb hbu)
          have hmeas' : blockMeasure k f₀ st' ≤ fuel := by
            have hle24 : (resSupp (addResArcs st.g es)).card ≤ 24 * k :=
              (lemma_cost_scale_count hexc₀ hg'.isAdmissible
                (hinv'.excLe.trans hexc₀)).2.1
            have hes_len : stack.length + 1 ≤ es.length := by
              have hlen := flatMap_arcs_length_ge pathSteps
              simp only [pathSteps, List.length_append, List.length_singleton] at hlen
              exact hlen
            simp only [blockMeasure, st', hcur, hcard_g'] at hmeas hle24 ⊢
            omega
          have hdel := costHoare_deleteOptDead (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
            oa ob bcpCharge hB
          refine hdel.bind (next := fun _ _ => 1 + fuel * (12 * B + 2)) (fun _ => ?_)
            (fun _ _ _ _ _ => by omega)
          have htick := costHoare_tickSteps (c := c) bcpCharge
            (BlockBcpAligned k f₀ π
              { st with uA := st.uA \ oa.toFinset, uB := st.uB \ ob.toFinset }) 1
          refine htick.bind (next := fun _ _ => fuel * (12 * B + 2)) (fun _ => ?_)
            (fun _ _ _ _ _ => by omega)
          exact (costHoare_blockDfsLoop hθ hexc₀ bcpCharge hB fuel st' hinv' hmeas').consequence
            (fun s (hal : BlockBcpAligned k f₀ π
                { st with uA := st.uA \ oa.toFinset, uB := st.uB \ ob.toFinset } s) =>
              ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A, hal.wt1B,
                hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)
        · simp only [hdef, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hcyc : step.dst ∈ stackVerts r₀ stack
          · -- Subcase 2: `step.dst ∈ stackVerts r₀ stack` → cancel simple cycle `cyc ++ [step]`!
            simp only [hcyc, decide_true, ↓reduceIte]
            have hw_mem_sv : step.dst ∈ stackVerts r₀ stack := hcyc
            have hw_ne_u : step.dst ≠ stackTip r₀ stack :=
              fun h => step.src_ne_dst (hstep_src.trans h.symm)
            obtain ⟨happ, hcy_ne, hch_p, hch_c, _⟩ :=
              splitStackAtAux_spec step.dst r₀ (stackTip r₀ stack) stack hch hw_mem_sv hw_ne_u
            set p := splitStackAtAux step.dst r₀ stack
            set pref := p.1
            set cyc := p.2
            set cycSteps := cyc ++ [step]
            set es := cycSteps.flatMap AliveStep.arcs
            set oa := cycSteps.findSome? AliveStep.deadAOpt
            set ob := cycSteps.findSome? AliveStep.deadBOpt
            set pref' := if step.deadBOpt.isSome then pref.dropLast else pref
            have hch_cs : IsStepChain c k θ f₀ f π st.uA st.uB cycSteps step.dst step.dst :=
              hch_c.append ⟨hstep_src, hstep_val, rfl⟩
            have hnd_pc : (stackVerts r₀ (pref ++ cyc)).Nodup := happ.symm ▸ hnd_sv
            have hsv_split : stackVerts r₀ (pref ++ cyc) =
                stackVerts r₀ pref ++ cyc.map AliveStep.dst := by simp [stackVerts_eq]
            rw [hsv_split] at hnd_pc
            have hnd_p : (stackVerts r₀ pref).Nodup := (List.nodup_append.mp hnd_pc).1
            have hnd_cd : (cyc.map AliveStep.dst).Nodup := (List.nodup_append.mp hnd_pc).2.1
            have hdisj_pc : ∀ x ∈ stackVerts r₀ pref, ∀ y ∈ cyc.map AliveStep.dst, x ≠ y :=
              (List.nodup_append.mp hnd_pc).2.2
            have hw_mem_p : step.dst ∈ stackVerts r₀ pref := by
              rw [← hch_p.map_src_eq]; simp
            have hcs_src_eq : cycSteps.map AliveStep.src = step.dst :: cyc.map AliveStep.dst := by
              have h1 := hch_cs.map_src_eq
              have h2 : stackVerts step.dst cycSteps =
                  (step.dst :: cyc.map AliveStep.dst) ++ [step.dst] := by
                simp [stackVerts_eq, cycSteps]
              rw [h2] at h1
              exact List.append_inj_left' h1 rfl
            have hcs_dst_eq : cycSteps.map AliveStep.dst = cyc.map AliveStep.dst ++ [step.dst] := by
              simp [cycSteps]
            have hsrc_nd : (cycSteps.map AliveStep.src).Nodup := by
              rw [hcs_src_eq]
              exact List.nodup_cons.mpr ⟨fun hw => hdisj_pc _ hw_mem_p _ hw rfl, hnd_cd⟩
            have hdst_nd : (cycSteps.map AliveStep.dst).Nodup := by
              rw [hcs_dst_eq]
              exact List.nodup_append.mpr ⟨hnd_cd, List.nodup_singleton _, fun x hx y hy hEq => by
                simp only [List.mem_singleton] at hy; subst hy; subst hEq
                exact hdisj_pc _ hw_mem_p _ hx rfl⟩
            have htr : IsResTrail es step.dst step.dst :=
              isStepChain_arcs_trail cycSteps step.dst step.dst hch_cs
            have hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c f π e :=
              isStepChain_arcs_strict hθ hinv.deadUnused cycSteps step.dst step.dst hch_cs
            have hnd_e : es.Nodup :=
              isStepChain_arcs_nodup hinv.deadUnused hch_cs hsrc_nd hdst_nd
            have hnd_a : (es.map ResArc.arc).Nodup :=
              arc_nodup_of_strict_nodup hnd_e (fun e he => (hstr e he).2)
            have hoa_eq : usedDeadAOf cycSteps = oa.toFinset :=
              usedDeadAOf_eq_findSome cycSteps hsrc_nd
            have hob_eq : usedDeadBOf cycSteps = ob.toFinset :=
              usedDeadBOf_eq_findSome cycSteps hdst_nd
            obtain ⟨haug_eq, hg', hcard_g', hshr, _, _, _⟩ :=
              flipArcs_trail_props (k := k) es st.g step.dst step.dst hinv.strict hnd_a hstr htr
            obtain ⟨hdu', hdcl'⟩ := dead_invs_flipArcs_chain hθ hinv.strict hinv.deadUnused
              hinv.deadClosed hch_cs hsrc_nd hdst_nd
            have hno_def :
                ∀ e ∈ es, IsDeficit k f e.dst → e.dst = step.dst ∧ step.dst ≠ step.dst := by
              intro e he hedef
              exfalso
              obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
              have hvs := IsStepChain.valid_of_mem hch_cs s hs
              have hdst_eq : e.dst = s.dst := by
                cases s with
                | direct e₀ =>
                  simp only [AliveStep.arcs_direct, List.mem_singleton] at hes; subst hes; rfl
                | deadLeft a b =>
                  simp only [AliveStep.arcs_deadLeft, List.mem_cons, List.not_mem_nil,
                    or_false] at hes
                  rcases hes with rfl | rfl
                  · exact absurd hedef (not_isDeficit_of_deadUnusedA hinv.deadUnused hvs.1)
                  · rfl
                | deadRight a b =>
                  simp only [AliveStep.arcs_deadRight, List.mem_cons, List.not_mem_nil,
                    or_false] at hes
                  rcases hes with rfl | rfl
                  · exact absurd hedef (not_isDeficit_of_deadUnusedB hinv.deadUnused hvs.2.1)
                  · rfl
                | deadBoth a b =>
                  simp only [AliveStep.arcs_deadBoth, List.mem_cons, List.not_mem_nil,
                    or_false] at hes
                  rcases hes with rfl | rfl | rfl
                  · exact absurd hedef (not_isDeficit_of_deadUnusedA hinv.deadUnused hvs.1)
                  · exact absurd hedef (not_isDeficit_of_deadUnusedB hinv.deadUnused hvs.2.1)
                  · rfl
              have hm_sv : s.dst ∈ stackVerts r₀ stack := by
                have hm_cs : s.dst ∈ cycSteps.map AliveStep.dst := List.mem_map.mpr ⟨s, hs, rfl⟩
                rw [hcs_dst_eq, List.mem_append, List.mem_singleton] at hm_cs
                rcases hm_cs with hcd | heq
                · rw [← happ, hsv_split]; exact List.mem_append_right _ hcd
                · rw [heq]; exact hw_mem_sv
              exact (hsv_all s.dst hm_sv).2.2 (hdst_eq ▸ hedef)
            have hunit' : UnitDegreeInv (augmentFlow f₀ (addResArcs st.g es)) := by
              rw [← haug_eq]
              exact unitDegreeInv_flipArcs (k := k) hinv.strict hinv.unit hnd_a hstr htr
                (Or.inl rfl) hno_def
            obtain ⟨himb_eq, hexc_eq⟩ :=
              totalExcess_flipArcs_cycle (k := k) hinv.strict hnd_a hstr htr
            have hch_pref' := isStepChain_pref_after_cycle hθ hinv.strict hinv.deadUnused
              hch_p hch_c hstep_src rfl hstep_val (happ.symm ▸ hnd_sv)
            have hsub_sv : ∀ v ∈ stackVerts r₀ pref', v ∈ stackVerts r₀ stack := by
              intro v hv
              have hmp : v ∈ stackVerts r₀ pref := by
                dsimp only [pref'] at hv
                split_ifs at hv
                · exact stackVerts_dropLast_subset r₀ pref v hv
                · exact hv
              rw [← happ, hsv_split]; exact List.mem_append_left _ hmp
            have hnd_pref' : (stackVerts r₀ pref').Nodup := by
              dsimp only [pref']
              split_ifs
              · exact stackVerts_dropLast_nodup hnd_p
              · exact hnd_p
            let st' : BlockState r n :=
              { st with
                g := addResArcs st.g es
                uA := st.uA \ oa.toFinset
                uB := st.uB \ ob.toFinset
                cur := some (r₀, pref') }
            have hinv' : BlockInvFull c k θ f₀ π st' := by
              refine ⟨hg', hunit',
                fun v hv => hinv.excSub v (by
                  simp only [isExcess_iff] at hv ⊢; rw [← haug_eq, himb_eq v] at hv; exact hv),
                fun v hv => hinv.defSub v (by
                  simp only [isDeficit_iff] at hv ⊢; rw [← haug_eq, himb_eq v] at hv; exact hv),
                by dsimp only [st']; rw [← haug_eq, hexc_eq]; exact hinv.excLe,
                by dsimp only [st']; rw [← haug_eq, ← hoa_eq, ← hob_eq]; exact hdu',
                by dsimp only [st']; rw [← haug_eq, ← hoa_eq, ← hob_eq]; exact hdcl',
                fun a ha hna => ?_, fun b hb hnb => ?_, hinv.blkSub,
                blockInv_monotone (fun e he => hshr e (haug_eq ▸ he))
                  (fun d hd => by
                    simp only [isDeficit_iff] at hd ⊢; rw [← haug_eq, himb_eq d] at hd; exact hd)
                  hinv.blkInv,
                blockCursorInv_after_flip hinv.cursor
                  (fun v hv => by
                    simp only [isExcess_iff] at hv ⊢; rw [← haug_eq, himb_eq v] at hv; exact hv)
                  (fun e he => hshr e (haug_eq ▸ he)) st' Finset.Subset.rfl rfl rfl rfl rfl,
                fun r' sk' hst' => ?_⟩
              · by_cases hau : a ∈ st.uA
                · have hm : a ∈ usedDeadAOf cycSteps := by
                    rw [hoa_eq]; by_contra hno
                    exact hna (Finset.mem_sdiff.mpr ⟨hau, hno⟩)
                  exact usedDeadA_mem_resIncident hinv.strict hnd_a hstr hm
                · exact resIncident_subset_addResArcs hinv.strict hnd_a hstr (hinv.usedA a ha hau)
              · by_cases hbu : b ∈ st.uB
                · have hm : b ∈ usedDeadBOf cycSteps := by
                    rw [hob_eq]; by_contra hno
                    exact hnb (Finset.mem_sdiff.mpr ⟨hbu, hno⟩)
                  exact usedDeadB_mem_resIncident hinv.strict hnd_a hstr hm
                · exact resIncident_subset_addResArcs hinv.strict hnd_a hstr (hinv.usedB b hb hbu)
              · cases hst'
                refine ⟨by dsimp only [st']; rw [← haug_eq, ← hoa_eq, ← hob_eq]; exact hch_pref',
                  hnd_pref', by rw [isExcess_iff, ← haug_eq, himb_eq r₀]; exact hroot_exc,
                  fun v hv => ?_⟩
                obtain ⟨h1, h2, h3⟩ := hsv_all v (hsub_sv v hv)
                exact ⟨h1, h2, fun hd => h3 (by
                  simp only [isDeficit_iff] at hd ⊢; rw [← haug_eq, himb_eq v] at hd; exact hd)⟩
            have hmeas' : blockMeasure k f₀ st' ≤ fuel := by
              have hle24 : (resSupp (addResArcs st.g es)).card ≤ 24 * k :=
                (lemma_cost_scale_count hexc₀ hg'.isAdmissible
                  (hinv'.excLe.trans hexc₀)).2.1
              have hstack_len : stack.length = pref.length + cyc.length := by
                rw [← happ, List.length_append]
              by_cases hdb : step.deadBOpt.isSome
              · have hes_len : cyc.length + 2 ≤ es.length := flatMap_arcs_length_ge_deadB hdb
                have hpref'_len : pref'.length = pref.length - 1 := by
                  simp [pref', hdb, List.length_dropLast]
                simp only [blockMeasure, st', hcur, hcard_g'] at hmeas hle24 ⊢
                omega
              · have hes_len : cyc.length + 1 ≤ es.length := by
                  have hlen := flatMap_arcs_length_ge cycSteps
                  simp only [cycSteps, List.length_append, List.length_singleton] at hlen
                  exact hlen
                have hpref'_len : pref'.length = pref.length := by simp [pref', hdb]
                simp only [blockMeasure, st', hcur, hcard_g'] at hmeas hle24 ⊢
                omega
            have hdel := costHoare_deleteOptDead (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
              oa ob bcpCharge hB
            refine hdel.bind (next := fun _ _ => 1 + fuel * (12 * B + 2)) (fun _ => ?_)
              (fun _ _ _ _ _ => by omega)
            have htick := costHoare_tickSteps (c := c) bcpCharge
              (BlockBcpAligned k f₀ π
                { st with uA := st.uA \ oa.toFinset, uB := st.uB \ ob.toFinset }) 1
            refine htick.bind (next := fun _ _ => fuel * (12 * B + 2)) (fun _ => ?_)
              (fun _ _ _ _ _ => by omega)
            exact (costHoare_blockDfsLoop hθ hexc₀ bcpCharge hB fuel st' hinv' hmeas').consequence
              (fun s (hal : BlockBcpAligned k f₀ π
                  { st with uA := st.uA \ oa.toFinset, uB := st.uB \ ob.toFinset } s) =>
                ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A, hal.wt1B,
                  hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
              (fun _ _ h => h) (fun _ _ => le_rfl)
          · -- Subcase 3: non-deficit, not on stack → push `step` onto stack!
            simp only [hcyc, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hw_nd : ¬IsDeficit k f step.dst := hdef
            have hw_not_sv : step.dst ∉ stackVerts r₀ stack := hcyc
            let st' : BlockState r n := { st with cur := some (r₀, stack ++ [step]) }
            have hnd_sv' : (stackVerts r₀ (stack ++ [step])).Nodup := by
              rw [stackVerts_append_singleton]
              exact List.nodup_append.mpr ⟨hnd_sv, List.nodup_singleton _, fun x hx y hy hEq => by
                simp only [List.mem_singleton] at hy; subst hy; subst hEq; exact hw_not_sv hx⟩
            have hinv' : BlockInvFull c k θ f₀ π st' :=
              ⟨hinv.strict, hinv.unit, hinv.excSub, hinv.defSub, hinv.excLe,
                hinv.deadUnused, hinv.deadClosed, hinv.usedA, hinv.usedB, hinv.blkSub, hinv.blkInv,
                blockCursorInv_after_flip hinv.cursor (fun _ h => h) (fun _ h => h) st'
                  Finset.Subset.rfl rfl rfl rfl rfl,
                fun r' sk' hst' => by
                  cases hst'
                  refine ⟨by
                      rw [stackTip_append_singleton]; exact hch.append ⟨hstep_src, hstep_val, rfl⟩,
                    hnd_sv', hroot_exc, fun v hv => ?_⟩
                  rw [stackVerts_append_singleton, List.mem_append, List.mem_singleton] at hv
                  rcases hv with hm | rfl
                  · exact hsv_all v hm
                  · exact ⟨hw_al, hw_nb, hw_nd⟩⟩
            have hmeas' : blockMeasure k f₀ st' ≤ fuel := by
              have hcard' : stack.length + 2 ≤ (aliveVerts k f₀).card := by
                have h1 : (stackVerts r₀ (stack ++ [step])).toFinset ⊆ aliveVerts k f₀ :=
                  fun v hv => by
                    have hm := List.mem_toFinset.mp hv
                    rw [stackVerts_append_singleton, List.mem_append, List.mem_singleton] at hm
                    rcases hm with h0 | rfl
                    · exact (hsv_all v h0).1
                    · exact hw_al
                have h2 := Finset.card_le_card h1
                rw [List.toFinset_card_of_nodup hnd_sv'] at h2
                simp only [stackVerts_eq, List.length_cons, List.length_map,
                  List.length_append] at h2
                omega
              simp only [blockMeasure, st', hcur,
                List.length_append, List.length_singleton] at hmeas ⊢
              omega
            have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
            refine htick.bind (next := fun _ _ => fuel * (12 * B + 2)) (fun _ => ?_)
              (fun _ _ _ _ _ => by omega)
            exact (costHoare_blockDfsLoop hθ hexc₀ bcpCharge hB fuel st' hinv' hmeas').consequence
              (fun s (hal : BlockBcpAligned k f₀ π st s) =>
                ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A, hal.wt1B,
                  hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
              (fun _ _ h => h) (fun _ _ => le_rfl)

/-- Full blocking-flow augmentation phase (`O(k * B)` cost): sets up the 4 BCPs, runs
`blockDfsLoop`, and syncs back to `RefineBcpAligned` with recovered dead potentials. -/
noncomputable def refineBlockingFlow (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ : IntPseudoflow r n) (π : NetVertex r n → ℝ) :
    (multiBcpSpec (Fin 4) c).Client (IntPseudoflow r n × (NetVertex r n → ℝ)) := do
  let _ ← setupBlockBcp c k f₀ π
  let stFin ← blockDfsLoop c k θ f₀ π (216 * k + 11) (initBlockState k f₀)
  let _ ← syncBlockBcp c k θ f₀ π stFin
  let f' := augmentFlow f₀ stFin.g
  pure (f', recoverDeadPotStrict k θ f' π)

theorem costHoare_refineBlockingFlow {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) {f₀ : IntPseudoflow r n} (hunit : UnitDegreeInv f₀)
    (hexc_le : totalExcess k f₀ ≤ 3 * k)
    {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f₀ π)
    (hdead : DeadPotStrictInv k θ f₀ π)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (RefineBcpAligned k f₀ π)
      (refineBlockingFlow c k θ f₀ π)
      (fun res s =>
        IsThetaOptimal c θ res.1 res.2 ∧
        DeadPotStrictInv k θ res.1 res.2 ∧
        UnitDegreeInv res.1 ∧
        totalExcess k res.1 ≤ totalExcess k f₀ ∧
        (∀ v, IsExcess k res.1 v → IsExcess k f₀ v) ∧
        (∀ v, IsDeficit k res.1 v → IsDeficit k f₀ v) ∧
        (∀ v, IsAlive k res.1 v → res.2 v = π v) ∧
        ¬HasStrictAdmissibleAugPath c k res.1 res.2 ∧
        RefineBcpAligned k res.1 res.2 s)
      (fun _ => 12 * k * B + (216 * k + 11) * (12 * B + 2) + 510 * k * B) := by
  unfold refineBlockingFlow
  have haug0 : augmentFlow f₀ (initBlockState k f₀).g = f₀ := by
    ext a; simp [augmentFlow_eq_ite]
  have hinit_inv : BlockInvFull c k θ f₀ π (initBlockState k f₀) :=
    ⟨isStrictAdmissibleResFlow_zero c f₀ π, haug0 ▸ hunit, fun _ h => haug0 ▸ h,
      fun _ h => haug0 ▸ h, by rw [haug0], haug0 ▸ deadUnusedInv_init hdead,
      haug0 ▸ deadClosedInv_init c k f₀ π, fun _ ha hna => absurd ha hna,
      fun _ hb hnb => absurd hb hnb, Finset.empty_subset _,
      fun _ hv => absurd hv (Finset.notMem_empty _), haug0 ▸ initBlockState_cursorInv k f₀ π,
      fun _ _ h => by cases h⟩
  have hinit_meas : blockMeasure k f₀ (initBlockState k f₀) ≤ 216 * k + 11 := by
    obtain ⟨h1, h2, h3⟩ := initBlockState_lengths hexc_le
    have h4 := card_aliveVerts_le hexc_le
    simp only [blockMeasure, initBlockState_blocked, initBlockState_cur, Finset.sdiff_empty]
    omega
  have h1 := costHoare_setupBlockBcp (c := c) (k := k) (f₀ := f₀) hexc_le π bcpCharge hB
  refine h1.bind (next := fun _ _ => (216 * k + 11) * (12 * B + 2) + 510 * k * B) (fun _ => ?_)
    (fun _ _ _ _ _ => by omega)
  have h2 := costHoare_blockDfsLoop hθ hexc_le bcpCharge hB
    (216 * k + 11) (initBlockState k f₀) hinit_inv hinit_meas
  refine h2.bind (next := fun _ _ => 510 * k * B) (fun stFin => ?_)
    (fun _ _ _ _ _ => by omega)
  let Q := BlockInvFull c k θ f₀ π stFin ∧
    ¬HasStrictAdmissibleAugPath c k (augmentFlow f₀ stFin.g) π
  refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
    (budget := fun _ => 510 * k * B) fun ⟨hfin, hno⟩ => ?_).consequence
    (fun s ⟨hal, hq⟩ => ⟨hq, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
  have h3 := costHoare_syncBlockBcp (c := c) (k := k) (θ := θ) (f₀ := f₀) hexc_le (π := π)
    (st := stFin) hfin.strict (hfin.excLe.trans hexc_le) hfin.deadUnused.subA
    hfin.deadUnused.subB hfin.usedA hfin.usedB bcpCharge hB
  refine h3.bind (next := fun _ _ => 0)
    (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
    (fun _ _ _ _ _ => by omega)
  have hopt_mid : IsThetaOptimal c θ (augmentFlow f₀ stFin.g) π :=
    lemma_eps_opt_preserve (le_of_lt hθ) hopt hfin.strict.isAdmissible
  refine ⟨recoverDeadPotStrict_thetaOptimal hopt_mid,
    deadPotStrictInv_recoverDeadPotStrict k θ (augmentFlow f₀ stFin.g) π,
    hfin.unit, hfin.excLe, hfin.excSub, hfin.defSub, fun v hv => ?_,
    recoverDeadPotStrict_no_strict_augPath hopt_mid hno, hal⟩
  cases v with
  | source => rfl
  | sink => rfl
  | left a =>
    have hnda : a ∉ deadA k (augmentFlow f₀ stFin.g) := fun hm =>
      hv ((mem_deadA_iff k _ a).mp hm)
    simp [recoverDeadPotStrict_left_eq, hnda]
  | right b =>
    have hndb : b ∉ deadB k (augmentFlow f₀ stFin.g) := fun hm =>
      hv ((mem_deadB_iff k _ b).mp hm)
    simp [recoverDeadPotStrict_right_eq, hndb]

/-! ### Full `Refine` Iteration & Lemma 3.8 (`main.tex:1118-1122`) -/

/-- One complete iteration of `Refine`: 4-BCP Hungarian search (`refineHungarianSearch`),
guaranteed 1-unit simple-path augmentation (`augmentOnePath`), and full blocking-flow
augmentation (`refineBlockingFlow`). -/
noncomputable def refineIter (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f : IntPseudoflow r n) (π : NetVertex r n → ℝ) :
    (multiBcpSpec (Fin 4) c).Client (IntPseudoflow r n × (NetVertex r n → ℝ)) := do
  let π₁ ← refineHungarianSearch c k θ f π
  let (f₁, π₁') ← augmentOnePath c k θ f π₁
  refineBlockingFlow c k θ f₁ π₁'

/-- Full correctness and `O(k * (B + log n))` cost specification for one iteration of `Refine`. -/
theorem costHoare_refineIter {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hkr : k ≤ r) (hkn : k ≤ n) {f : IntPseudoflow r n} (hunit : UnitDegreeInv f)
    (hexc_pos : 0 < totalExcess k f) (hexc_le : totalExcess k f ≤ 3 * k)
    {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f π)
    (hdead : DeadPotStrictInv k θ f π)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (RefineBcpAligned k f π)
      (refineIter c k θ f π)
      (fun res s =>
        RefineStepSpec c k θ f π res.1 res.2 ∧
        UnitDegreeInv res.1 ∧
        DeadPotStrictInv k θ res.1 res.2 ∧
        RefineBcpAligned k res.1 res.2 s)
      (fun _ => 6000 * k * (B + Nat.log 2 (r + n + 2) + 1)) := by
  unfold refineIter
  have hk_pos : 1 ≤ k := by omega
  let cH := (30 * k + 2) * (8 * B + (Nat.log 2 (r + n + 2) + 1)) + 6 * k * B
  let c1 := 12 * k * B + (108 * k + 6) * (12 * B + 2) + 510 * k * B
  let c2 := 12 * k * B + (216 * k + 11) * (12 * B + 2) + 510 * k * B
  have hcost : cH + (c1 + c2) ≤ 6000 * k * (B + Nat.log 2 (r + n + 2) + 1) := by
    dsimp only [cH, c1, c2]
    have hL : 1 ≤ Nat.log 2 (r + n + 2) + 1 := by omega
    set L := Nat.log 2 (r + n + 2) + 1
    have h1 : 30 * k + 2 ≤ 32 * k := by omega
    have h2 : 108 * k + 6 ≤ 114 * k := by omega
    have h3 : 216 * k + 11 ≤ 227 * k := by omega
    have hm1 : (30 * k + 2) * (8 * B + L) ≤ (32 * k) * (8 * B + L) :=
      Nat.mul_le_mul_right _ h1
    have hm2 : (108 * k + 6) * (12 * B + 2) ≤ (114 * k) * (12 * B + 2) :=
      Nat.mul_le_mul_right _ h2
    have hm3 : (216 * k + 11) * (12 * B + 2) ≤ (227 * k) * (12 * B + 2) :=
      Nat.mul_le_mul_right _ h3
    have h4 : k ≤ k * L := Nat.le_mul_of_pos_right k hL
    have hsum : (32 * k) * (8 * B + L) + 6 * k * B +
        (12 * k * B + (114 * k) * (12 * B + 2) + 510 * k * B +
          (12 * k * B + (227 * k) * (12 * B + 2) + 510 * k * B)) =
        5398 * (k * B) + 32 * (k * L) + 682 * k := by ring
    have hrhs : 6000 * k * (B + L) = 6000 * (k * B) + 6000 * (k * L) := by ring
    have hadd : B + Nat.log 2 (r + n + 2) + 1 = B + L := by omega
    rw [hadd]
    omega
  have hH := costHoare_refineHungarianSearch hθ hkr hkn hunit hexc_pos hexc_le hopt hdead
    bcpCharge hB
  refine hH.bind (next := fun _ _ => c1 + c2) (fun π₁ => ?_) (fun _ _ _ _ _ => hcost)
  let QH :=
    IsThetaOptimal c θ f π₁ ∧ DeadPotStrictInv k θ f π₁ ∧
    (∀ v, IsAlive k f v → π v ≤ π₁ v) ∧ (∀ v, IsDeficit k f v → π₁ v = π v) ∧
    HasStrictAdmissibleAugPath c k f π₁ ∧
    (¬HasStrictAdmissibleAugPath c k f π → ∀ v, IsExcess k f v → π v + θ ≤ π₁ v)
  refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := QH)
    (budget := fun _ => c1 + c2)
    fun ⟨hopt1, hdead1, hmono1, hdef1, haug1, hjump1⟩ => ?_).consequence
    (fun s ⟨h1, h2, h3, h4, h5, h6, hal⟩ => ⟨⟨h1, h2, h3, h4, h5, h6⟩, hal⟩)
    (fun _ _ h => h.2) (fun _ _ => le_rfl)
  have hA := costHoare_augmentOnePath hθ hunit hexc_le hopt1 hdead1 haug1 bcpCharge hB
  refine hA.bind (next := fun _ _ => c2) (fun p₁ => ?_) (fun _ _ _ _ _ => le_rfl)
  rcases p₁ with ⟨f₁, π₁'⟩
  dsimp only
  let QA :=
    IsThetaOptimal c θ f₁ π₁' ∧ DeadPotStrictInv k θ f₁ π₁' ∧ UnitDegreeInv f₁ ∧
    totalExcess k f₁ + 1 = totalExcess k f ∧
    (∀ v, IsExcess k f₁ v → IsExcess k f v) ∧
    (∀ v, IsDeficit k f₁ v → IsDeficit k f v) ∧
    (∀ v, IsAlive k f₁ v → π₁' v = π₁ v)
  refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := QA)
    (budget := fun _ => c2)
    fun ⟨hoptA, hdeadA, hunitA, hdropA, hexcA, hdefA, halA⟩ => ?_).consequence
    (fun s ⟨h1, h2, h3, h4, h5, h6, h7, hal⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hal⟩)
    (fun _ _ h => h.2) (fun _ _ => le_rfl)
  have hexcA_le : totalExcess k f₁ ≤ 3 * k := by omega
  have hB' := costHoare_refineBlockingFlow hθ hunitA hexcA_le hoptA hdeadA bcpCharge hB
  refine hB'.consequence (fun _ h => h) (fun res s ⟨hopt2, hdead2, hunit2, hle2,
      hexc2, hdef2, hal2, hno2, halB2⟩ => ?_) (fun _ _ => le_rfl)
  refine ⟨⟨hopt2, ?_, ?_, fun v hv => hexcA v (hexc2 v hv), fun v hv => hdefA v (hdef2 v hv),
      fun _ => by omega, hno2, ?_⟩, hunit2, hdead2, halB2⟩
  · intro v hv
    have hv1 : IsExcess k f₁ v := hexc2 v hv
    have hv0 : IsExcess k f v := hexcA v hv1
    rw [hal2 v (isAlive_of_isExcess hv), halA v (isAlive_of_isExcess hv1)]
    exact hmono1 v (isAlive_of_isExcess hv0)
  · intro v hv
    have hv1 : IsDeficit k f₁ v := hdef2 v hv
    have hv0 : IsDeficit k f v := hdefA v hv1
    rw [hal2 v (isAlive_of_isDeficit hv), halA v (isAlive_of_isDeficit hv1)]
    exact hdef1 v hv0
  · intro hno0 v hv
    have hv1 : IsExcess k f₁ v := hexc2 v hv
    have hv0 : IsExcess k f v := hexcA v hv1
    rw [hal2 v (isAlive_of_isExcess hv), halA v (isAlive_of_isExcess hv1)]
    exact hjump1 hno0 v hv0

/-- **Lemma 3.8** (`lemma:refine_iter_time`, `main.tex:1118-1122`): after `O((r + n) * B)`
preprocessing (`initRefineBcp`, cost `≤ 4 * B * (r + n)`), each iteration of `Refine`
(`refineIter`) runs in `O(k * (B + log(r + n + 2)))` time (`≤ 6000 * k * (B + log₂(r+n+2) + 1)`),
preserving `UnitDegreeInv`, `DeadPotStrictInv`, and `RefineBcpAligned`, and satisfying
`RefineStepSpec`. -/
theorem lemma_refine_iter_time {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hkr : k ≤ r) (hkn : k ≤ n)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (∀ (f₀ : IntPseudoflow r n) (π₀ : NetVertex r n → ℝ),
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
        (initRefineBcp c k f₀ π₀)
        (fun _ s => RefineBcpAligned k f₀ π₀ s)
        (fun _ => 4 * B * (r + n))) ∧
    (∀ (f : IntPseudoflow r n) (π : NetVertex r n → ℝ),
      UnitDegreeInv f → 0 < totalExcess k f → totalExcess k f ≤ 3 * k →
      IsThetaOptimal c θ f π → DeadPotStrictInv k θ f π →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (RefineBcpAligned k f π)
        (refineIter c k θ f π)
        (fun res s =>
          RefineStepSpec c k θ f π res.1 res.2 ∧
          UnitDegreeInv res.1 ∧
          DeadPotStrictInv k θ res.1 res.2 ∧
          RefineBcpAligned k res.1 res.2 s)
        (fun _ => 6000 * k * (B + Nat.log 2 (r + n + 2) + 1))) :=
  ⟨fun f₀ π₀ => costHoare_initRefineBcp k f₀ π₀ bcpCharge hB,
   fun _ _ hunit hpos hle hopt hdead =>
     costHoare_refineIter hθ hkr hkn hunit hpos hle hopt hdead bcpCharge hB⟩

end

end Papers.arxiv_1903_09358
