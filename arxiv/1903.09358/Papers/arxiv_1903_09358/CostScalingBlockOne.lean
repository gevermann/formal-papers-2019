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

public import Papers.arxiv_1903_09358.CostScalingBlockSync
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Blocking-Flow Helpers & Single-Path 4-BCP Augmentation (Section 3.3)

Provides shared residual-support, dead-vertex BCP update, and cursor-initialization lemmas for
Section 3.3 blocking flows, together with `augmentOnePath`: a `O(k * B)` 4-BCP DFS that, whenever
a strictly admissible augmenting path exists, finds and augments a simple strictly admissible
augmenting path, guaranteeing a strict decrease in `totalExcess`.
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Shared Residual Support, Dead-Vertex, and BCP Update Lemmas -/

theorem addResArcs_eq_true_iff {c : Fin r × Fin n → ℝ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} :
    ∀ (es : List (ResArc r n)) (g : ResPseudoflow r n),
      IsStrictAdmissibleResFlow c f₀ π g →
      (es.map ResArc.arc).Nodup →
      (∀ e ∈ es, IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e) →
      ∀ e : ResArc r n, addResArcs g es e = true ↔ g e = true ∨ e ∈ es
  | [], g, _, _, _, e => by simp [addResArcs_eq_foldl]
  | e₀ :: rest, g, hg, hnd, hstr, e => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have he₀ := hstr e₀ List.mem_cons_self
    obtain ⟨_, _, _, haug1, hg1, _⟩ := flipArc_augmentFlow hg he₀
    have hrest_str :
        ∀ e' ∈ rest, IsStrictAdmissibleResArc c (augmentFlow f₀ (addResArc g e₀)) π e' := by
      intro e' he'
      have hne : e'.arc ≠ e₀.arc := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
      have hs' := hstr e' (List.mem_cons_of_mem e₀ he')
      rw [← haug1]
      refine ⟨?_, hs'.2⟩
      cases hf : e'.forward <;>
        simpa [ResArc.inResidual_eq_ite, hf, flipArc_of_ne _ e₀ hne] using hs'.1
    have ih := addResArcs_eq_true_iff rest (addResArc g e₀) hg1 hnd.2 hrest_str e
    simp only [addResArcs_eq_foldl, List.foldl_cons] at ih ⊢
    rw [ih]
    have h1 : addResArc g e₀ e = true ↔ g e = true ∨ e = e₀ := by
      simp only [addResArc_eq_update]
      by_cases hEq : e = e₀
      · subst hEq; simp
      · rw [Function.update_of_ne hEq]
        exact ⟨Or.inl, fun h => h.resolve_right hEq⟩
    rw [h1, List.mem_cons]
    tauto

theorem resIncident_subset_addResArcs {c : Fin r × Fin n → ℝ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {es : List (ResArc r n)} {g : ResPseudoflow r n}
    (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (hnd : (es.map ResArc.arc).Nodup)
    (hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e) :
    resIncident g ⊆ resIncident (addResArcs g es) := by
  intro v hv
  obtain ⟨e, he, huv⟩ := mem_resIncident.mp hv
  exact mem_resIncident.mpr
    ⟨e, (addResArcs_eq_true_iff es g hg hnd hstr e).mpr (Or.inl he), huv⟩

theorem usedDeadA_mem_resIncident {c : Fin r × Fin n → ℝ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {steps : List (AliveStep r n)} {g : ResPseudoflow r n}
    (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (hnd : ((steps.flatMap AliveStep.arcs).map ResArc.arc).Nodup)
    (hstr : ∀ e ∈ steps.flatMap AliveStep.arcs, IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e)
    {a : Fin r} (ha : a ∈ usedDeadAOf steps) :
    .left a ∈ resIncident (addResArcs g (steps.flatMap AliveStep.arcs)) := by
  obtain ⟨s, hs, hopt⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha)
  have harc : ResArc.mk (.srcToLeft a) true ∈ steps.flatMap AliveStep.arcs := by
    refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
    cases s with
    | direct _ => simp only [AliveStep.deadAOpt_direct, reduceCtorEq] at hopt
    | deadLeft a' _ =>
      simp only [AliveStep.deadAOpt_deadLeft, Option.some.injEq] at hopt; subst hopt; simp
    | deadRight _ _ => simp only [AliveStep.deadAOpt_deadRight, reduceCtorEq] at hopt
    | deadBoth a' _ =>
      simp only [AliveStep.deadAOpt_deadBoth, Option.some.injEq] at hopt; subst hopt; simp
  exact mem_resIncident.mpr
    ⟨⟨.srcToLeft a, true⟩, (addResArcs_eq_true_iff _ g hg hnd hstr _).mpr (Or.inr harc),
      Or.inr rfl⟩

theorem usedDeadB_mem_resIncident {c : Fin r × Fin n → ℝ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {steps : List (AliveStep r n)} {g : ResPseudoflow r n}
    (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (hnd : ((steps.flatMap AliveStep.arcs).map ResArc.arc).Nodup)
    (hstr : ∀ e ∈ steps.flatMap AliveStep.arcs, IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e)
    {b : Fin n} (hb : b ∈ usedDeadBOf steps) :
    .right b ∈ resIncident (addResArcs g (steps.flatMap AliveStep.arcs)) := by
  obtain ⟨s, hs, hopt⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hb)
  have harc : ResArc.mk (.rightToSink b) true ∈ steps.flatMap AliveStep.arcs := by
    refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
    cases s with
    | direct _ => simp only [AliveStep.deadBOpt_direct, reduceCtorEq] at hopt
    | deadLeft _ _ => simp only [AliveStep.deadBOpt_deadLeft, reduceCtorEq] at hopt
    | deadRight _ b' =>
      simp only [AliveStep.deadBOpt_deadRight, Option.some.injEq] at hopt; subst hopt; simp
    | deadBoth _ b' =>
      simp only [AliveStep.deadBOpt_deadBoth, Option.some.injEq] at hopt; subst hopt; simp
  exact mem_resIncident.mpr
    ⟨⟨.rightToSink b, true⟩, (addResArcs_eq_true_iff _ g hg hnd hstr _).mpr (Or.inr harc),
      Or.inl rfl⟩

theorem usedDeadAOf_eq_findSome :
    ∀ (steps : List (AliveStep r n)), (steps.map AliveStep.src).Nodup →
      usedDeadAOf steps = (steps.findSome? AliveStep.deadAOpt).toFinset
  | [], _ => by simp [usedDeadAOf_eq]
  | s :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases hs : s.deadAOpt with
    | none =>
      have ih := usedDeadAOf_eq_findSome rest hnd.2
      simp only [usedDeadAOf_eq, List.filterMap_cons, hs, List.findSome?_cons] at ih ⊢
      exact ih
    | some a =>
      have hsrc : s.src = .source := by
        cases s <;> simp at hs ⊢
      have hrest : rest.filterMap AliveStep.deadAOpt = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro s' hs'
        cases hd' : s'.deadAOpt with
        | none => rfl
        | some a' =>
          have hsrc' : s'.src = .source := by
            cases s' <;> simp at hd' ⊢
          exact absurd (hsrc ▸ hsrc' ▸ List.mem_map.mpr ⟨s', hs', rfl⟩) hnd.1
      simp only [usedDeadAOf_eq, List.filterMap_cons, hs, hrest, List.findSome?_cons]
      ext x; simp

theorem usedDeadBOf_eq_findSome :
    ∀ (steps : List (AliveStep r n)), (steps.map AliveStep.dst).Nodup →
      usedDeadBOf steps = (steps.findSome? AliveStep.deadBOpt).toFinset
  | [], _ => by simp [usedDeadBOf_eq]
  | s :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases hs : s.deadBOpt with
    | none =>
      have ih := usedDeadBOf_eq_findSome rest hnd.2
      simp only [usedDeadBOf_eq, List.filterMap_cons, hs, List.findSome?_cons] at ih ⊢
      exact ih
    | some b =>
      have hdst : s.dst = .sink := by
        cases s <;> simp at hs ⊢
      have hrest : rest.filterMap AliveStep.deadBOpt = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro s' hs'
        cases hd' : s'.deadBOpt with
        | none => rfl
        | some b' =>
          have hdst' : s'.dst = .sink := by
            cases s' <;> simp at hd' ⊢
          exact absurd (hdst ▸ hdst' ▸ List.mem_map.mpr ⟨s', hs', rfl⟩) hnd.1
      simp only [usedDeadBOf_eq, List.filterMap_cons, hs, hrest, List.findSome?_cons]
      ext x; simp

theorem IsStepChain.append {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)} :
    ∀ {s₁ s₂ : List (AliveStep r n)} {u v w : NetVertex r n},
      IsStepChain c k θ f₀ f π uA uB s₁ u v →
      IsStepChain c k θ f₀ f π uA uB s₂ v w →
      IsStepChain c k θ f₀ f π uA uB (s₁ ++ s₂) u w
  | [], _, _, _, _, h1, h2 => by simpa [IsStepChain] using h1.symm ▸ h2
  | s :: rest, s₂, u, v, w, ⟨hs, hv, h1⟩, h2 => ⟨hs, hv, h1.append h2⟩

theorem IsStepChain.map_src_eq {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)} :
    ∀ {steps : List (AliveStep r n)} {u w : NetVertex r n},
      IsStepChain c k θ f₀ f π uA uB steps u w →
      steps.map AliveStep.src ++ [w] = stackVerts u steps
  | [], u, w, h => by simp only [IsStepChain] at h; subst h; simp [stackVerts_eq]
  | s :: rest, u, w, ⟨hs, _, hrest⟩ => by
    simp only [List.map_cons, List.cons_append, stackVerts_eq, hs]
    exact congrArg (u :: ·) (hrest.map_src_eq)

theorem stackVerts_append_singleton (r₀ : NetVertex r n) (stack : List (AliveStep r n))
    (step : AliveStep r n) :
    stackVerts r₀ (stack ++ [step]) = stackVerts r₀ stack ++ [step.dst] := by
  simp [stackVerts_eq]

theorem stackTip_mem_stackVerts (r₀ : NetVertex r n) (stack : List (AliveStep r n)) :
    stackTip r₀ stack ∈ stackVerts r₀ stack := by
  cases h : stack.getLast? with
  | none => simp [stackTip_eq, h, stackVerts_eq]
  | some s =>
    simp only [stackTip_eq, h, stackVerts_eq, List.mem_cons, List.mem_map]
    exact Or.inr ⟨s, List.mem_of_getLast? h, rfl⟩

theorem isStepChain_dropLast {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)} :
    ∀ {stack : List (AliveStep r n)} {r₀ w : NetVertex r n},
      IsStepChain c k θ f₀ f π uA uB stack r₀ w →
      IsStepChain c k θ f₀ f π uA uB stack.dropLast r₀ (stackTip r₀ stack.dropLast)
  | [], r₀, _, _ => by simp [stackTip_eq]
  | [_], r₀, _, _ => by simp [stackTip_eq]
  | s₁ :: s₂ :: rest, r₀, w, ⟨hs1, hv1, hrest⟩ => by
    have ih := isStepChain_dropLast hrest
    have htip :
        stackTip r₀ (s₁ :: (s₂ :: rest).dropLast) = stackTip s₁.dst (s₂ :: rest).dropLast := by
      cases h : (s₂ :: rest).dropLast with
      | nil => simp [stackTip_eq]
      | cons x xs =>
        simp only [stackTip_eq, List.getLast?_cons_cons]
        cases hlast : (x :: xs).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) (List.cons_ne_nil x xs)
        | some _ => rfl
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil s₂ rest)]
    rw [htip]
    exact ⟨hs1, hv1, ih⟩

theorem stackVerts_dropLast_subset (r₀ : NetVertex r n) (stack : List (AliveStep r n)) :
    ∀ v ∈ stackVerts r₀ stack.dropLast, v ∈ stackVerts r₀ stack := by
  intro v hv
  simp only [stackVerts_eq, List.mem_cons, List.mem_map] at hv ⊢
  rcases hv with rfl | ⟨s, hs, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, List.dropLast_subset stack hs, rfl⟩

theorem stackVerts_dropLast_nodup {r₀ : NetVertex r n} {stack : List (AliveStep r n)}
    (hnd : (stackVerts r₀ stack).Nodup) :
    (stackVerts r₀ stack.dropLast).Nodup := by
  cases h : stack.reverse with
  | nil =>
    have hnil : stack = [] := List.reverse_eq_nil_iff.mp h
    subst hnil; simp
  | cons last initRev =>
    have hEq : stack = initRev.reverse ++ [last] := by
      have := congrArg List.reverse h
      simpa using this
    rw [hEq, List.dropLast_append_of_ne_nil (List.cons_ne_nil last [])]
    simp only [List.dropLast_singleton, List.append_nil]
    rw [hEq, stackVerts_append_singleton] at hnd
    exact (List.nodup_append.mp hnd).1

theorem stackTip_notMem_dropLast {r₀ : NetVertex r n} {stack : List (AliveStep r n)}
    (hne : stack ≠ []) (hnd : (stackVerts r₀ stack).Nodup) :
    stackTip r₀ stack ∉ stackVerts r₀ stack.dropLast := by
  cases h : stack.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hne
  | cons last initRev =>
    have hEq : stack = initRev.reverse ++ [last] := by
      have := congrArg List.reverse h; simpa using this
    rw [hEq, stackTip_append_singleton,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil last []),
      List.dropLast_singleton, List.append_nil]
    rw [hEq, stackVerts_append_singleton] at hnd
    have hdisj := (List.nodup_append.mp hnd).2.2
    intro hm
    exact hdisj last.dst hm last.dst (List.mem_singleton_self last.dst) rfl

theorem initBlockState_cursorInv {c : Fin r × Fin n → ℝ} (k : ℕ) (f₀ : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) :
    BlockCursorInv c k f₀ f₀ π (initBlockState k f₀) := by
  refine ⟨fun v hv _ => ?_, fun a ha _ _ _ => ?_, fun b hb _ _ _ => ?_,
    fun b a hft _ _ => ?_, fun a ha => ?_, fun b hb => ?_, fun b a ha => ?_⟩
  · cases v with
    | source =>
      have hp : 0 < imbalance k f₀ .source := hv
      simp [initBlockState_remExc, hp]
    | sink =>
      have hp : 0 < imbalance k f₀ .sink := hv
      simp [initBlockState_remExc, hp]
    | left a =>
      have ha : a ∈ excA k f₀ := (mem_excA_iff k f₀ a).mpr hv
      simp [initBlockState_remExc, ha]
    | right b =>
      have hb : b ∈ excB k f₀ := (mem_excB_iff k f₀ b).mpr hv
      simp [initBlockState_remExc, hb]
  · simp [initBlockState_remSrc, ha]
  · simp [initBlockState_remSnk, hb]
  · simp [initBlockState_remBwdB, hft]
  · simpa [initBlockState_remSrc] using ha
  · simpa [initBlockState_remSnk] using hb
  · simp only [initBlockState_remBwdB, List.mem_filter, List.mem_finRange, true_and] at ha
    refine (mem_aliveA_iff k f₀ a).mpr fun hd => ?_
    exact (hd.2.2.2 (.bip a b) (mem_supp.mpr ha)).1 rfl

theorem initBlockState_lengths {k : ℕ} {f₀ : IntPseudoflow r n}
    (hexc : totalExcess k f₀ ≤ 3 * k) :
    (initBlockState k f₀).remExc.length ≤ 6 * k + 2 ∧
    (initBlockState k f₀).remSrc.length + (initBlockState k f₀).remSnk.length ≤ 30 * k ∧
    (∑ b : Fin n, ((initBlockState k f₀).remBwdB b).length) ≤ 12 * k := by
  have hsupp : (supp f₀).card ≤ 12 * k := by
    have := lemma_supp_size_pseudoflow k f₀; omega
  have hal : (aliveA k f₀).card + (aliveB k f₀).card ≤ 30 * k := by
    have := card_alive_le k f₀; omega
  have hexcB : (excB k f₀).card ≤ 3 * k := by
    have hsub : (excB k f₀).image (NetVertex.right (r := r)) ⊆
        Finset.univ.filter (fun v : NetVertex r n => 0 < (imbalance k f₀ v).toNat) := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have hp : 0 < imbalance k f₀ (.right b) := (mem_excB_iff k f₀ b).mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have h1 : (excB k f₀).card = ((excB k f₀).image (NetVertex.right (r := r))).card :=
      (Finset.card_image_of_injective _ fun _ _ h => NetVertex.right.inj h).symm
    have hle : (excB k f₀).card ≤ totalExcess k f₀ := by
      rw [h1]
      calc ((excB k f₀).image (NetVertex.right (r := r))).card
          ≤ (Finset.univ.filter fun v : NetVertex r n => 0 < (imbalance k f₀ v).toNat).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ v : NetVertex r n, (imbalance k f₀ v).toNat := by
            rw [Finset.card_filter]
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases h : 0 < (imbalance k f₀ v).toNat
            · simp [h]; omega
            · simp [h]
    exact hle.trans hexc
  refine ⟨?_, ?_, ?_⟩
  · simp only [initBlockState_remExc, List.length_append, List.length_map]
    have h1 : (if decide (0 < imbalance k f₀ .source) then ([.source] : List (NetVertex r n))
        else []).length ≤ 1 := by split_ifs <;> simp
    have h2 : (if decide (0 < imbalance k f₀ .sink) then ([.sink] : List (NetVertex r n))
        else []).length ≤ 1 := by split_ifs <;> simp
    have h3 : ((List.finRange r).filter fun a => decide (a ∈ excA k f₀)).length ≤ 3 * k := by
      have hnd := (List.nodup_finRange r).filter (fun a => decide (a ∈ excA k f₀))
      rw [← List.toFinset_card_of_nodup hnd]
      have hs :
          ((List.finRange r).filter fun a => decide (a ∈ excA k f₀)).toFinset = excA k f₀ := by
        ext a; simp
      rw [hs]; exact (card_excA_le k f₀).trans hexc
    have h4 : ((List.finRange n).filter fun b => decide (b ∈ excB k f₀)).length ≤ 3 * k := by
      have hnd := (List.nodup_finRange n).filter (fun b => decide (b ∈ excB k f₀))
      rw [← List.toFinset_card_of_nodup hnd]
      have hs :
          ((List.finRange n).filter fun b => decide (b ∈ excB k f₀)).toFinset = excB k f₀ := by
        ext b; simp
      rw [hs]; exact hexcB
    omega
  · simp only [initBlockState_remSrc, initBlockState_remSnk]
    have h1 : ((List.finRange r).filter fun a => decide (a ∈ aliveA k f₀)).length =
        (aliveA k f₀).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
      congr 1; ext a; simp
    have h2 : ((List.finRange n).filter fun b => decide (b ∈ aliveB k f₀)).length =
        (aliveB k f₀).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      congr 1; ext b; simp
    omega
  · simp only [initBlockState_remBwdB]
    have hper : ∀ b : Fin n,
        ((List.finRange r).filter fun a => f₀ (.bip a b)).length =
        (Finset.univ.filter fun a : Fin r => f₀ (.bip a b) = true).card := fun b => by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
      congr 1; ext a; simp
    simp_rw [hper, Finset.card_filter]
    have hbi : (∑ b : Fin n, ∑ a : Fin r, if f₀ (.bip a b) = true then 1 else 0) =
        (Finset.univ.filter fun p : Fin r × Fin n => f₀ (.bip p.1 p.2) = true).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
    rw [hbi]
    have hinj : Function.Injective (fun p : Fin r × Fin n => NetArc.bip p.1 p.2) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      cases h; rfl
    rw [← Finset.card_image_of_injective _ hinj]
    refine (Finset.card_le_card fun e he => ?_).trans hsupp
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact mem_supp.mpr (Finset.mem_filter.mp hp).2

private noncomputable def deleteOptDeadA (c : Fin r × Fin n → ℝ) (oa : Option (Fin r)) :
    (multiBcpSpec (Fin 4) c).Client Unit :=
  match oa with
  | some a => do
    let _ ← bcpCall (1 : Fin 4) (BcpOp.deleteA a)
    let _ ← bcpCall (3 : Fin 4) (BcpOp.deleteA a)
    pure ()
  | none => pure ()

private noncomputable def deleteOptDeadB (c : Fin r × Fin n → ℝ) (ob : Option (Fin n)) :
    (multiBcpSpec (Fin 4) c).Client Unit :=
  match ob with
  | some b => do
    let _ ← bcpCall (2 : Fin 4) (BcpOp.deleteB b)
    let _ ← bcpCall (3 : Fin 4) (BcpOp.deleteB b)
    pure ()
  | none => pure ()

/-- Delete at most one newly used dead left vertex from BCP 1 & 3 and at most one newly used dead
right vertex from BCP 2 & 3 (`≤ 4 * B` cost). -/
noncomputable def deleteOptDead (c : Fin r × Fin n → ℝ)
    (oa : Option (Fin r)) (ob : Option (Fin n)) : (multiBcpSpec (Fin 4) c).Client Unit := do
  let _ ← deleteOptDeadA c oa
  deleteOptDeadB c ob

theorem costHoare_deleteOptDead {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {st : BlockState r n}
    (oa : Option (Fin r)) (ob : Option (Fin n))
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (BlockBcpAligned k f₀ π st)
      (deleteOptDead c oa ob)
      (fun _ s => BlockBcpAligned k f₀ π
        { st with uA := st.uA \ oa.toFinset, uB := st.uB \ ob.toFinset } s)
      (fun _ => 4 * B) := by
  unfold deleteOptDead
  have hpartA :
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (BlockBcpAligned k f₀ π st)
        (deleteOptDeadA c oa)
        (fun _ s => BlockBcpAligned k f₀ π { st with uA := st.uA \ oa.toFinset } s)
        (fun _ => 2 * B) := by
    unfold deleteOptDeadA
    cases oa with
    | none =>
      exact (StateTransitionSpec.CostHoare.pure () fun s hal => by
        simpa [Option.toFinset] using hal).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
    | some a =>
      have hset : st.uA \ (some a).toFinset = st.uA.erase a := by
        ext x; simp [Finset.mem_erase, and_comm]
      let P1 (s : Fin 4 → BcpState r n) : Prop :=
        (s 0).activeA = ∅ ∧
        (s 0).activeB = (aliveB k f₀).filter (fun b => .right b ∉ st.blocked) ∧
        (∀ b ∈ (aliveB k f₀).filter (fun b => .right b ∉ st.blocked),
          (s 0).weightB b = π (.right b)) ∧
        (s 1).activeA = st.uA.erase a ∧
        (s 1).activeB = (aliveB k f₀).filter (fun b => .right b ∉ st.blocked) ∧
        (∀ x ∈ st.uA.erase a, (s 1).weightA x = 0) ∧
        (∀ b ∈ (aliveB k f₀).filter (fun b => .right b ∉ st.blocked),
          (s 1).weightB b = π (.right b)) ∧
        (s 2).activeA = ∅ ∧ (s 2).activeB = st.uB ∧ (∀ b ∈ st.uB, (s 2).weightB b = 0) ∧
        (s 3).activeA = st.uA ∧ (s 3).activeB = st.uB ∧
        (∀ x ∈ st.uA, (s 3).weightA x = 0) ∧ (∀ b ∈ st.uB, (s 3).weightB b = 0)
      have h1 := costHoare_bcpCall (c := c) bcpCharge hB 1 (BcpOp.deleteA a)
        (pre := BlockBcpAligned k f₀ π st) (post := fun _ s => P1 s) fun s hal =>
          ⟨by simp [hal.act0A], by simp [hal.act0B], fun b hb => by simp [hal.wt0B b hb],
            by simp [hal.act1A], by simp [hal.act1B],
            fun x hx => by simp [hal.wt1A x (Finset.mem_of_mem_erase hx)],
            fun b hb => by simp [hal.wt1B b hb], by simp [hal.act2A], by simp [hal.act2B],
            fun b hb => by simp [hal.wt2B b hb], by simp [hal.act3A], by simp [hal.act3B],
            fun x hx => by simp [hal.wt3A x hx], fun b hb => by simp [hal.wt3B b hb]⟩
      refine h1.bind (next := fun _ _ => B) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
      have h2 := costHoare_bcpCall (c := c) bcpCharge hB 3 (BcpOp.deleteA a)
        (pre := P1)
        (post := fun _ s => BlockBcpAligned k f₀ π { st with uA := st.uA \ (some a).toFinset } s)
        fun s ⟨h0A, h0B, hw0B, h1A, h1B, hw1A, hw1B, h2A, h2B, hw2B, h3A, h3B, hw3A, hw3B⟩ =>
          ⟨by simp [h0A], by simp [h0B], fun b hb => by simp [hw0B b hb],
            by rw [hset]; simp [h1A], by simp [h1B],
            fun x hx => by simp [hw1A x (hset ▸ hx)], fun b hb => by simp [hw1B b hb],
            by simp [h2A], by simp [h2B], fun b hb => by simp [hw2B b hb],
            by rw [hset]; simp [h3A], by simp [h3B],
            fun x hx => by simp [hw3A x (Finset.mem_of_mem_erase (hset ▸ hx))],
            fun b hb => by simp [hw3B b hb]⟩
      exact h2.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure () fun _ h => h) (fun _ _ _ _ _ => by omega)
  refine hpartA.bind (next := fun _ _ => 2 * B) (budget := fun _ => 4 * B)
    (fun _ => ?_) (fun _ _ _ _ _ => by omega)
  unfold deleteOptDeadB
  set st₁ : BlockState r n := { st with uA := st.uA \ oa.toFinset }
  cases ob with
  | none =>
    exact (StateTransitionSpec.CostHoare.pure () fun s hal => by
      simpa [st₁, Option.toFinset] using hal).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  | some b =>
    have hset : st.uB \ (some b).toFinset = st.uB.erase b := by
      ext x; simp [Finset.mem_erase, and_comm]
    let P2 (s : Fin 4 → BcpState r n) : Prop :=
      (s 0).activeA = ∅ ∧
      (s 0).activeB = (aliveB k f₀).filter (fun y => .right y ∉ st.blocked) ∧
      (∀ y ∈ (aliveB k f₀).filter (fun y => .right y ∉ st.blocked),
        (s 0).weightB y = π (.right y)) ∧
      (s 1).activeA = st₁.uA ∧
      (s 1).activeB = (aliveB k f₀).filter (fun y => .right y ∉ st.blocked) ∧
      (∀ x ∈ st₁.uA, (s 1).weightA x = 0) ∧
      (∀ y ∈ (aliveB k f₀).filter (fun y => .right y ∉ st.blocked),
        (s 1).weightB y = π (.right y)) ∧
      (s 2).activeA = ∅ ∧ (s 2).activeB = st.uB.erase b ∧
      (∀ y ∈ st.uB.erase b, (s 2).weightB y = 0) ∧
      (s 3).activeA = st₁.uA ∧ (s 3).activeB = st.uB ∧
      (∀ x ∈ st₁.uA, (s 3).weightA x = 0) ∧ (∀ y ∈ st.uB, (s 3).weightB y = 0)
    have h1 := costHoare_bcpCall (c := c) bcpCharge hB 2 (BcpOp.deleteB b)
      (pre := BlockBcpAligned k f₀ π st₁) (post := fun _ s => P2 s) fun s hal =>
        ⟨by simp [hal.act0A], by simp [hal.act0B, st₁], fun y hy => by simp [hal.wt0B y hy],
          by simp [hal.act1A], by simp [hal.act1B, st₁], fun x hx => by simp [hal.wt1A x hx],
          fun y hy => by simp [hal.wt1B y hy], by simp [hal.act2A], by simp [hal.act2B, st₁],
          fun y hy => by simp [hal.wt2B y (Finset.mem_of_mem_erase hy)],
          by simp [hal.act3A], by simp [hal.act3B, st₁], fun x hx => by simp [hal.wt3A x hx],
          fun y hy => by simp [hal.wt3B y hy]⟩
    refine h1.bind (next := fun _ _ => B) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
    have h2 := costHoare_bcpCall (c := c) bcpCharge hB 3 (BcpOp.deleteB b)
      (pre := P2)
      (post := fun _ s => BlockBcpAligned k f₀ π
        { st with uA := st.uA \ oa.toFinset, uB := st.uB \ (some b).toFinset } s)
      fun s ⟨h0A, h0B, hw0B, h1A, h1B, hw1A, hw1B, h2A, h2B, hw2B, h3A, h3B, hw3A, hw3B⟩ =>
        ⟨by simp [h0A], by simp [h0B], fun y hy => by simp [hw0B y hy],
          by simp [h1A, st₁], by simp [h1B], fun x hx => by simp [hw1A x hx],
          fun y hy => by simp [hw1B y hy], by simp [h2A], by rw [hset]; simp [h2B],
          fun y hy => by simp [hw2B y (hset ▸ hy)], by simp [h3A, st₁], by rw [hset]; simp [h3B],
          fun x hx => by simp [hw3A x hx],
          fun y hy => by simp [hw3B y (Finset.mem_of_mem_erase (hset ▸ hy))]⟩
    exact h2.bind (next := fun _ _ => 0)
      (fun _ => StateTransitionSpec.CostHoare.pure () fun _ h => h) (fun _ _ _ _ _ => by omega)

/-- Remove a newly blocked vertex `u` from BCP 0 and BCP 1 if `u = .right b` (`≤ 2 * B` cost). -/
noncomputable def blockVertexBcp (c : Fin r × Fin n → ℝ) (u : NetVertex r n) :
    (multiBcpSpec (Fin 4) c).Client Unit :=
  match u with
  | .right b => do
    let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteB b)
    let _ ← bcpCall (1 : Fin 4) (BcpOp.deleteB b)
    pure ()
  | _ => pure ()

theorem costHoare_blockVertexBcp {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {st : BlockState r n}
    (u : NetVertex r n)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (BlockBcpAligned k f₀ π st)
      (blockVertexBcp c u)
      (fun _ s => BlockBcpAligned k f₀ π { st with blocked := insert u st.blocked } s)
      (fun _ => 2 * B) := by
  unfold blockVertexBcp
  cases u with
  | right b =>
    have hfilt : (aliveB k f₀).filter (fun y => .right y ∉ insert (.right b) st.blocked) =
        ((aliveB k f₀).filter (fun y => .right y ∉ st.blocked)).erase b := by
      ext y; simp [and_left_comm]
    let P1 (s : Fin 4 → BcpState r n) : Prop :=
      (s 0).activeA = ∅ ∧
      (s 0).activeB = ((aliveB k f₀).filter (fun y => .right y ∉ st.blocked)).erase b ∧
      (∀ y ∈ ((aliveB k f₀).filter (fun y => .right y ∉ st.blocked)).erase b,
        (s 0).weightB y = π (.right y)) ∧
      (s 1).activeA = st.uA ∧
      (s 1).activeB = (aliveB k f₀).filter (fun y => .right y ∉ st.blocked) ∧
      (∀ x ∈ st.uA, (s 1).weightA x = 0) ∧
      (∀ y ∈ (aliveB k f₀).filter (fun y => .right y ∉ st.blocked),
        (s 1).weightB y = π (.right y)) ∧
      (s 2).activeA = ∅ ∧ (s 2).activeB = st.uB ∧ (∀ y ∈ st.uB, (s 2).weightB y = 0) ∧
      (s 3).activeA = st.uA ∧ (s 3).activeB = st.uB ∧
      (∀ x ∈ st.uA, (s 3).weightA x = 0) ∧ (∀ y ∈ st.uB, (s 3).weightB y = 0)
    have h1 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.deleteB b)
      (pre := BlockBcpAligned k f₀ π st) (post := fun _ s => P1 s) fun s hal =>
        ⟨by simp [hal.act0A], by simp [hal.act0B],
          fun y hy => by simp [hal.wt0B y (Finset.mem_of_mem_erase hy)],
          by simp [hal.act1A], by simp [hal.act1B], fun x hx => by simp [hal.wt1A x hx],
          fun y hy => by simp [hal.wt1B y hy], by simp [hal.act2A], by simp [hal.act2B],
          fun y hy => by simp [hal.wt2B y hy], by simp [hal.act3A], by simp [hal.act3B],
          fun x hx => by simp [hal.wt3A x hx], fun y hy => by simp [hal.wt3B y hy]⟩
    refine h1.bind (next := fun _ _ => B) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
    have h2 := costHoare_bcpCall (c := c) bcpCharge hB 1 (BcpOp.deleteB b)
      (pre := P1)
      (post := fun _ s =>
        BlockBcpAligned k f₀ π { st with blocked := insert (.right b) st.blocked } s)
      fun s ⟨h0A, h0B, hw0B, h1A, h1B, hw1A, hw1B, h2A, h2B, hw2B, h3A, h3B, hw3A, hw3B⟩ =>
        ⟨by simp [h0A], by dsimp only; rw [hfilt]; simp [h0B],
          fun y hy => by simp [hw0B y (hfilt ▸ hy)],
          by simp [h1A], by dsimp only; rw [hfilt]; simp [h1B], fun x hx => by simp [hw1A x hx],
          fun y hy => by simp [hw1B y (Finset.mem_of_mem_erase (hfilt ▸ hy))],
          by simp [h2A], by simp [h2B], fun y hy => by simp [hw2B y hy],
          by simp [h3A], by simp [h3B], fun x hx => by simp [hw3A x hx],
          fun y hy => by simp [hw3B y hy]⟩
    exact h2.bind (next := fun _ _ => 0)
      (fun _ => StateTransitionSpec.CostHoare.pure () fun _ h => h) (fun _ _ _ _ _ => by omega)
  | source =>
    have hfilt : (aliveB k f₀).filter (fun y => .right y ∉ insert .source st.blocked) =
        (aliveB k f₀).filter (fun y => .right y ∉ st.blocked) := by ext y; simp
    exact (StateTransitionSpec.CostHoare.pure () fun s hal =>
      ⟨hal.act0A, by simpa [hfilt] using hal.act0B, by simpa [hfilt] using hal.wt0B,
        hal.act1A, by simpa [hfilt] using hal.act1B, hal.wt1A, by simpa [hfilt] using hal.wt1B,
        hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  | sink =>
    have hfilt : (aliveB k f₀).filter (fun y => .right y ∉ insert .sink st.blocked) =
        (aliveB k f₀).filter (fun y => .right y ∉ st.blocked) := by ext y; simp
    exact (StateTransitionSpec.CostHoare.pure () fun s hal =>
      ⟨hal.act0A, by simpa [hfilt] using hal.act0B, by simpa [hfilt] using hal.wt0B,
        hal.act1A, by simpa [hfilt] using hal.act1B, hal.wt1A, by simpa [hfilt] using hal.wt1B,
        hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  | left a =>
    have hfilt : (aliveB k f₀).filter (fun y => .right y ∉ insert (.left a) st.blocked) =
        (aliveB k f₀).filter (fun y => .right y ∉ st.blocked) := by ext y; simp
    exact (StateTransitionSpec.CostHoare.pure () fun s hal =>
      ⟨hal.act0A, by simpa [hfilt] using hal.act0B, by simpa [hfilt] using hal.wt0B,
        hal.act1A, by simpa [hfilt] using hal.act1B, hal.wt1A, by simpa [hfilt] using hal.wt1B,
        hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)

/-! ### Phase 0: Single Simple Strictly Admissible Augmenting Path (`O(k * B)`) -/

/-- Termination measure for the single-path DFS (`≤ 108 * k + 6` initially). -/
def onePathMeasure (k : ℕ) (f₀ : IntPseudoflow r n) (st : BlockState r n) : ℕ :=
  2 * (aliveVerts k f₀ \ st.blocked).card +
  st.remExc.length + st.remSrc.length + st.remSnk.length +
  (∑ b : Fin n, (st.remBwdB b).length) +
  (match st.cur with
   | none => 0
   | some (_, stack) => stack.length + 1)

/-- Invariant for single-path DFS: `st.blocked` plays the role of the `visited` set (never
containing any deficit vertex), every popped visited vertex is closed under valid `AliveStep`s,
and the flow `f₀` is untouched until a deficit vertex is reached. -/
structure OnePathInv (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ) (f₀ : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (st : BlockState r n) : Prop where
  g_zero : st.g = fun _ => false
  uA_eq : st.uA = deadA k f₀
  uB_eq : st.uB = deadB k f₀
  blkSub : st.blocked ⊆ aliveVerts k f₀
  noDefBlk : ∀ v ∈ st.blocked, ¬IsDeficit k f₀ v
  closed : ∀ v ∈ st.blocked,
    (∀ r₀ stack, st.cur = some (r₀, stack) → v ∉ stackVerts r₀ stack) →
    ∀ step : AliveStep r n, step.src = v →
      step.Valid c k θ f₀ f₀ π (deadA k f₀) (deadB k f₀) → step.dst ∈ st.blocked
  cursor : BlockCursorInv c k f₀ f₀ π st
  stackInv : ∀ r₀ stack, st.cur = some (r₀, stack) →
    IsStepChain c k θ f₀ f₀ π (deadA k f₀) (deadB k f₀) stack r₀ (stackTip r₀ stack) ∧
    (stackVerts r₀ stack).Nodup ∧
    IsExcess k f₀ r₀ ∧
    (∀ v ∈ stackVerts r₀ stack, v ∈ st.blocked)

/-- Single-path DFS loop searching for a simple strictly admissible augmenting path in `(f₀, π)`.
On hitting a deficit vertex, augments that path immediately and returns the resulting `BlockState`.
Costs `≤ fuel * (12 * B + 2)`. -/
noncomputable def onePathDfsLoop (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ : IntPseudoflow r n) (π : NetVertex r n → ℝ) :
    ℕ → BlockState r n → (multiBcpSpec (Fin 4) c).Client (BlockState r n)
  | 0, st => pure st
  | fuel + 1, st =>
    match st.cur with
    | none =>
      match st.remExc with
      | [] => pure st
      | u :: rest => do
        tickSteps 1
        if decide (0 < imbalance k f₀ u ∧ u ∉ st.blocked) then
          let _ ← blockVertexBcp c u
          onePathDfsLoop c k θ f₀ π fuel
            { st with blocked := insert u st.blocked, cur := some (u, []), remExc := rest }
        else
          onePathDfsLoop c k θ f₀ π fuel { st with remExc := rest }
    | some (r₀, stack) => do
      let u := stackTip r₀ stack
      let res ← findStepAt c k θ f₀ π st u
      match res with
      | .skipCursor st' => onePathDfsLoop c k θ f₀ π fuel st'
      | .deadEnd => do
        tickSteps 1
        let cur' := match stack with
          | [] => none
          | _ :: _ => some (r₀, stack.dropLast)
        onePathDfsLoop c k θ f₀ π fuel { st with cur := cur' }
      | .found step =>
        let w := step.dst
        if decide (imbalance k f₀ w < 0) then do
          let pathSteps := stack ++ [step]
          let es := pathSteps.flatMap AliveStep.arcs
          let oa := pathSteps.findSome? AliveStep.deadAOpt
          let ob := pathSteps.findSome? AliveStep.deadBOpt
          let _ ← deleteOptDead c oa ob
          tickSteps 1
          pure { st with
            g := addResArcs st.g es
            uA := st.uA \ oa.toFinset
            uB := st.uB \ ob.toFinset
            cur := none }
        else do
          let _ ← blockVertexBcp c w
          tickSteps 1
          onePathDfsLoop c k θ f₀ π fuel
            { st with blocked := insert w st.blocked, cur := some (r₀, stack ++ [step]) }

private theorem no_augPath_of_onePath_done {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {st : BlockState r n}
    (hdead : DeadPotStrictInv k θ f₀ π)
    (hinv : OnePathInv c k θ f₀ π st) (hcur : st.cur = none) (hrem : st.remExc = []) :
    ¬HasStrictAdmissibleAugPath c k f₀ π := by
  have hblk : BlockInv c k f₀ π st.blocked := by
    intro v hv d hd hreach
    have hclosed : ∀ x ∈ st.blocked, ∀ y, StrictAdmissibleReach c f₀ π x y →
        IsDeficit k f₀ y → False := by
      intro x hx y hxy hy
      have hsub : ∀ z ∈ st.blocked, ∀ step : AliveStep r n, step.src = z →
          step.Valid c k θ f₀ f₀ π (deadA k f₀) (deadB k f₀) → step.dst ∈ st.blocked :=
        fun z hz => hinv.closed z hz (fun _ _ h => by rw [hcur] at h; cases h)
      let P (w : NetVertex r n) : Prop :=
        w ∈ st.blocked ∨
        (∃ a ∈ deadA k f₀, w = .left a ∧ .source ∈ st.blocked) ∨
        (∃ b ∈ deadB k f₀, w = .right b ∧
          ((∃ a ∈ aliveA k f₀, .left a ∈ st.blocked ∧
              c (a, b) - π (.left a) + (π .sink + θ) < 0) ∨
            (∃ a ∈ deadA k f₀, .source ∈ st.blocked ∧
              c (a, b) - (π .source - θ) + (π .sink + θ) < 0)))
      have hP : P y := by
        have hxP : P x := Or.inl hx
        clear hx hy
        induction hxy with
        | refl => exact hxP
        | @tail z w _ hzw ih =>
          rcases hzw with ⟨e, he, rfl, rfl⟩
          have hrc := he.2
          rcases ih with hz_blk | ⟨a, ha, hz_eq, hsrc_blk⟩ | ⟨b, hb, hz_eq, hprev⟩
          · cases e with
            | mk arc fwd =>
              cases fwd
              · have hdst_al : IsAlive k f₀ arc.src := fun hd_src =>
                  (hd_src.2.2.2 arc (mem_supp.mpr
                    (by simpa [ResArc.inResidual_eq_ite] using he.1))).1 rfl
                exact Or.inl (hsub _ hz_blk (.direct ⟨arc, false⟩) rfl
                  ⟨he, hinv.blkSub hz_blk, (mem_aliveVerts_iff k f₀ _).mpr hdst_al⟩)
              · cases arc with
                | srcToLeft a =>
                  by_cases ha_al : a ∈ aliveA k f₀
                  · exact Or.inl (hsub _ hz_blk (.direct ⟨.srcToLeft a, true⟩) rfl
                      ⟨he, hinv.blkSub hz_blk,
                        (mem_aliveVerts_iff k f₀ _).mpr ((mem_aliveA_iff k f₀ a).mp ha_al)⟩)
                  · have ha_d : a ∈ deadA k f₀ := (mem_deadA_iff k f₀ a).mpr (by
                      by_contra hnd; exact ha_al ((mem_aliveA_iff k f₀ a).mpr hnd))
                    exact Or.inr (Or.inl ⟨a, ha_d, rfl, hz_blk⟩)
                | bip a b =>
                  have ha_al : a ∈ aliveA k f₀ :=
                    (mem_aliveA_iff k f₀ a).mpr
                      ((mem_aliveVerts_iff k f₀ _).mp (hinv.blkSub hz_blk))
                  by_cases hb_al : b ∈ aliveB k f₀
                  · exact Or.inl (hsub _ hz_blk (.direct ⟨.bip a b, true⟩) rfl
                      ⟨he, hinv.blkSub hz_blk,
                        (mem_aliveVerts_iff k f₀ _).mpr ((mem_aliveB_iff k f₀ b).mp hb_al)⟩)
                  · have hb_d : b ∈ deadB k f₀ := (mem_deadB_iff k f₀ b).mpr (by
                      by_contra hnd; exact hb_al ((mem_aliveB_iff k f₀ b).mpr hnd))
                    have hpb : π (.right b) = π .sink + θ := hdead.2 b hb_d
                    have hlt : c (a, b) - π (.left a) + (π .sink + θ) < 0 := by
                      simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq, hpb] using hrc
                    exact Or.inr (Or.inr ⟨b, hb_d, rfl, Or.inl ⟨a, ha_al, hz_blk, hlt⟩⟩)
                | rightToSink b =>
                  exact Or.inl (hsub _ hz_blk (.direct ⟨.rightToSink b, true⟩) rfl
                    ⟨he, hinv.blkSub hz_blk, (mem_aliveVerts_iff k f₀ _).mpr (isAlive_sink k f₀)⟩)
          · have ha_dead : IsDead k f₀ (.left a) := (mem_deadA_iff k f₀ a).mp ha
            have hpa : π (.left a) = π .source - θ := hdead.1 a ha
            rcases e with ⟨arc, fwd⟩
            cases fwd
            · exfalso
              simp only [ResArc.src_eq_ite, Bool.false_eq_true, ↓reduceIte] at hz_eq
              exact (ha_dead.2.2.2 arc (mem_supp.mpr
                (by simpa [ResArc.inResidual_eq_ite] using he.1))).2 hz_eq
            · cases arc with
              | srcToLeft _ => cases hz_eq
              | rightToSink _ => cases hz_eq
              | bip a' b =>
                cases hz_eq
                by_cases hb_al : b ∈ aliveB k f₀
                · have hlt : c (a, b) - (π .source - θ) + π (.right b) < 0 := by
                    simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq, hpa] using hrc
                  exact Or.inl (hsub .source hsrc_blk (.deadLeft a b) rfl ⟨ha, hb_al, hlt⟩)
                · have hb_d : b ∈ deadB k f₀ := (mem_deadB_iff k f₀ b).mpr (by
                    by_contra hnd; exact hb_al ((mem_aliveB_iff k f₀ b).mpr hnd))
                  have hpb : π (.right b) = π .sink + θ := hdead.2 b hb_d
                  have hlt : c (a, b) - (π .source - θ) + (π .sink + θ) < 0 := by
                    simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq, hpa, hpb] using hrc
                  exact Or.inr (Or.inr ⟨b, hb_d, rfl, Or.inr ⟨a, ha, hsrc_blk, hlt⟩⟩)
          · have hb_dead : IsDead k f₀ (.right b) := (mem_deadB_iff k f₀ b).mp hb
            rcases e with ⟨arc, fwd⟩
            cases fwd
            · exfalso
              simp only [ResArc.src_eq_ite, Bool.false_eq_true, ↓reduceIte] at hz_eq
              exact (hb_dead.2.2.2 arc (mem_supp.mpr
                (by simpa [ResArc.inResidual_eq_ite] using he.1))).2 hz_eq
            · cases arc with
              | srcToLeft _ => cases hz_eq
              | bip _ _ => cases hz_eq
              | rightToSink b' =>
                cases hz_eq
                rcases hprev with ⟨a, ha_al, ha_blk, hlt⟩ | ⟨a, ha_d, hsrc_blk, hlt⟩
                · exact Or.inl (hsub (.left a) ha_blk (.deadRight a b) rfl ⟨ha_al, hb, hlt⟩)
                · exact Or.inl (hsub .source hsrc_blk (.deadBoth a b) rfl ⟨ha_d, hb, hlt⟩)
      rcases hP with hy_blk | ⟨a, ha, rfl, _⟩ | ⟨b, hb, rfl, _⟩
      · exact hinv.noDefBlk y hy_blk hy
      · have hd0 := ((mem_deadA_iff k f₀ a).mp ha).2.2.1
        have hlt : imbalance k f₀ (.left a) < 0 := hy; omega
      · have hd0 := ((mem_deadB_iff k f₀ b).mp hb).2.2.1
        have hlt : imbalance k f₀ (.right b) < 0 := hy; omega
    exact hclosed v hv d hreach hd
  refine no_strict_augPath_of_all_exc_blocked hblk fun u hu => ?_
  by_contra hnb
  have hm := hinv.cursor.exc u hu hnb
  rw [hrem] at hm; cases hm

theorem costHoare_onePathDfsLoop {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) {f₀ : IntPseudoflow r n} (hunit : UnitDegreeInv f₀)
    (hexc_le : totalExcess k f₀ ≤ 3 * k)
    {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f₀ π)
    (hdead : DeadPotStrictInv k θ f₀ π)
    (haug : HasStrictAdmissibleAugPath c k f₀ π)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (fuel : ℕ) (st : BlockState r n),
      OnePathInv c k θ f₀ π st →
      onePathMeasure k f₀ st ≤ fuel →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (BlockBcpAligned k f₀ π st)
        (onePathDfsLoop c k θ f₀ π fuel st)
        (fun st' s =>
          let f' := augmentFlow f₀ st'.g
          BlockBcpAligned k f₀ π st' s ∧
          IsStrictAdmissibleResFlow c f₀ π st'.g ∧
          UnitDegreeInv f' ∧
          totalExcess k f' + 1 = totalExcess k f₀ ∧
          (∀ v, IsExcess k f' v → IsExcess k f₀ v) ∧
          (∀ v, IsDeficit k f' v → IsDeficit k f₀ v) ∧
          st'.uA ⊆ deadA k f₀ ∧ st'.uB ⊆ deadB k f₀ ∧
          (∀ a ∈ deadA k f₀, a ∉ st'.uA → .left a ∈ resIncident st'.g) ∧
          (∀ b ∈ deadB k f₀, b ∉ st'.uB → .right b ∈ resIncident st'.g))
        (fun _ => fuel * (12 * B + 2))
  | 0, st, hinv, hmeas => by
    exfalso
    have hcur : st.cur = none := by
      cases hc : st.cur with
      | none => rfl
      | some p => simp [onePathMeasure, hc] at hmeas
    have hrem : st.remExc = [] := by
      cases hr : st.remExc with
      | nil => rfl
      | cons _ _ => simp [onePathMeasure, hr] at hmeas
    exact no_augPath_of_onePath_done hdead hinv hcur hrem haug
  | fuel + 1, st, hinv, hmeas => by
    unfold onePathDfsLoop
    have hf0 : augmentFlow f₀ st.g = f₀ := by
      rw [hinv.g_zero]; ext a; simp [augmentFlow_eq_ite]
    have hg0 : IsStrictAdmissibleResFlow c f₀ π st.g := by
      rw [hinv.g_zero]; exact isStrictAdmissibleResFlow_zero c f₀ π
    cases hcur : st.cur with
    | none =>
      cases hrem : st.remExc with
      | nil =>
        exfalso
        exact no_augPath_of_onePath_done hdead hinv hcur hrem haug
      | cons u rest =>
        dsimp only
        have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
        refine htick.bind (next := fun _ _ => 2 * B + fuel * (12 * B + 2)) (fun _ => ?_)
          (fun _ _ _ _ _ => by ring_nf; omega)
        split_ifs with hcond
        · obtain ⟨hu_exc, hu_nb⟩ := of_decide_eq_true hcond
          have hu_al : u ∈ aliveVerts k f₀ :=
            (mem_aliveVerts_iff k f₀ u).mpr (isAlive_of_isExcess hu_exc)
          have hu_nd : ¬IsDeficit k f₀ u := fun hd => by
            have h1 : 0 < imbalance k f₀ u := hu_exc
            have h2 : imbalance k f₀ u < 0 := hd; omega
          let st' : BlockState r n :=
            { st with blocked := insert u st.blocked, cur := some (u, []), remExc := rest }
          have hinv' : OnePathInv c k θ f₀ π st' := by
            refine ⟨hinv.g_zero, hinv.uA_eq, hinv.uB_eq,
              Finset.insert_subset_iff.mpr ⟨hu_al, hinv.blkSub⟩,
              fun v hv => by
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact hu_nd
                · exact hinv.noDefBlk v hv',
              fun v hv hnot => ?_,
              ⟨fun v hv hnb' => ?_, fun a ha hff hlt hnb' =>
                  hinv.cursor.src a ha hff hlt (fun hm => hnb' (Finset.mem_insert_of_mem hm)),
                fun b hb hft hlt hnb' =>
                  hinv.cursor.snk b hb hft hlt (fun hm => hnb' (Finset.mem_insert_of_mem hm)),
                fun b a hft hlt hnb' =>
                  hinv.cursor.bwd b a hft hlt (fun hm => hnb' (Finset.mem_insert_of_mem hm)),
                hinv.cursor.srcSub, hinv.cursor.snkSub, hinv.cursor.bwdSub⟩,
              fun r₀ stack hst => ?_⟩
            · have hv_ne : v ≠ u := fun h => hnot u [] rfl (by simp [stackVerts_eq, h])
              have hv_old : v ∈ st.blocked := (Finset.mem_insert.mp hv).resolve_left hv_ne
              intro step hsrc hval
              exact Finset.mem_insert_of_mem
                (hinv.closed v hv_old (fun _ _ h => by rw [hcur] at h; cases h) step hsrc hval)
            · have hv_ne : v ≠ u := fun h => hnb' (h ▸ Finset.mem_insert_self u _)
              have hv_nb : v ∉ st.blocked := fun h => hnb' (Finset.mem_insert_of_mem h)
              have hm := hinv.cursor.exc v hv hv_nb
              rw [hrem, List.mem_cons] at hm
              exact hm.resolve_left hv_ne
            · cases hst
              exact ⟨by simp [stackTip_eq], by simp [stackVerts_eq], hu_exc,
                fun v hv => by
                  simp only [stackVerts_eq, List.map_nil, List.mem_singleton] at hv
                  rw [hv]; exact Finset.mem_insert_self u _⟩
          have hmeas' : onePathMeasure k f₀ st' ≤ fuel := by
            have hcard : (aliveVerts k f₀ \ insert u st.blocked).card + 1 =
                (aliveVerts k f₀ \ st.blocked).card := by
              have hmem : u ∈ aliveVerts k f₀ \ st.blocked := Finset.mem_sdiff.mpr ⟨hu_al, hu_nb⟩
              have heq : aliveVerts k f₀ \ insert u st.blocked =
                  (aliveVerts k f₀ \ st.blocked).erase u := by
                ext x; simp [Finset.mem_erase]; tauto
              rw [heq]; exact Finset.card_erase_add_one hmem
            simp only [onePathMeasure, st', hcur, hrem,
              List.length_cons, List.length_nil] at hmeas ⊢
            omega
          have hbv := costHoare_blockVertexBcp (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
            u bcpCharge hB
          refine hbv.bind (next := fun _ _ => fuel * (12 * B + 2)) (fun _ => ?_)
            (fun _ _ _ _ _ => le_rfl)
          exact (costHoare_onePathDfsLoop hθ hunit hexc_le hopt hdead haug bcpCharge hB
            fuel st' hinv' hmeas').consequence
            (fun s hal => ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A,
              hal.wt1B, hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)
        · have hnot : ¬(0 < imbalance k f₀ u ∧ u ∉ st.blocked) :=
            of_decide_eq_false (by simpa using hcond)
          let st' : BlockState r n := { st with cur := none, remExc := rest }
          have hinv' : OnePathInv c k θ f₀ π st' := by
            refine ⟨hinv.g_zero, hinv.uA_eq, hinv.uB_eq, hinv.blkSub, hinv.noDefBlk,
              fun v hv _ => hinv.closed v hv (fun _ _ h => by rw [hcur] at h; cases h),
              ⟨fun v hv hnb => ?_, hinv.cursor.src, hinv.cursor.snk, hinv.cursor.bwd,
                hinv.cursor.srcSub, hinv.cursor.snkSub, hinv.cursor.bwdSub⟩,
              fun _ _ h => by cases h⟩
            have hm := hinv.cursor.exc v hv hnb
            rw [hrem, List.mem_cons] at hm
            rcases hm with rfl | hrest
            · exact absurd ⟨hv, hnb⟩ hnot
            · exact hrest
          have hmeas' : onePathMeasure k f₀ st' ≤ fuel := by
            simp only [onePathMeasure, st', hcur, hrem, List.length_cons] at hmeas ⊢
            omega
          exact (costHoare_onePathDfsLoop hθ hunit hexc_le hopt hdead haug bcpCharge hB
            fuel st' hinv' hmeas').consequence
            (budget' := fun _ => 2 * B + fuel * (12 * B + 2))
            (fun s (hal : BlockBcpAligned k f₀ π st s) =>
              ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A,
                hal.wt1B, hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => by omega)
    | some p =>
      rcases p with ⟨r₀, stack⟩
      dsimp only
      obtain ⟨hch, hnd_sv, hroot_exc, hsv_blk⟩ := hinv.stackInv r₀ stack hcur
      have hu_mem_sv : stackTip r₀ stack ∈ stackVerts r₀ stack := stackTip_mem_stackVerts r₀ stack
      have hu_al : stackTip r₀ stack ∈ aliveVerts k f₀ := hinv.blkSub (hsv_blk _ hu_mem_sv)
      have hfind := costHoare_findStepAt (c := c) (k := k) (θ := θ) (f₀ := f₀) (π := π) (st := st)
        hu_al (by rw [hf0]; exact hunit) (by rw [hf0]; exact hinv.cursor) bcpCharge hB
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
        have hinv' : OnePathInv c k θ f₀ π st' :=
          ⟨hg_eq.trans hinv.g_zero, huA_eq.trans hinv.uA_eq, huB_eq.trans hinv.uB_eq,
            hblk_eq ▸ hinv.blkSub, hblk_eq ▸ hinv.noDefBlk,
            hblk_eq ▸ hcur_eq ▸ hinv.closed, by rwa [hf0] at hcur',
            hcur_eq ▸ hblk_eq ▸ hinv.stackInv⟩
        have hmeas' : onePathMeasure k f₀ st' ≤ fuel := by
          simp only [onePathMeasure, hblk_eq, hrem_eq, hcur_eq] at hmeas ⊢
          omega
        exact (costHoare_onePathDfsLoop hθ hunit hexc_le hopt hdead haug bcpCharge hB
          fuel st' hinv' hmeas').consequence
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
          step.Valid c k θ f₀ (augmentFlow f₀ st.g) π st.uA st.uB → step.dst ∈ st.blocked
        refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
          (budget := fun _ => 4 * B + 1 + fuel * (12 * B + 2)) fun hdeadend => ?_).consequence
          (fun s ⟨hal, hq⟩ => ⟨hq, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
        have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
        refine htick.bind (next := fun _ _ => fuel * (12 * B + 2)) (fun _ => ?_)
          (fun _ _ _ _ _ => by omega)
        cases stack with
        | nil =>
          dsimp only
          let st' : BlockState r n := { st with cur := none }
          have hinv' : OnePathInv c k θ f₀ π st' := by
            refine ⟨hinv.g_zero, hinv.uA_eq, hinv.uB_eq, hinv.blkSub, hinv.noDefBlk,
              fun v hv _ => ?_,
              ⟨hinv.cursor.exc, hinv.cursor.src, hinv.cursor.snk, hinv.cursor.bwd,
                hinv.cursor.srcSub, hinv.cursor.snkSub, hinv.cursor.bwdSub⟩,
              fun _ _ h => by cases h⟩
            by_cases hvu : v = r₀
            · subst hvu
              intro step hsrc hval
              exact hdeadend step hsrc (by rw [hf0, hinv.uA_eq, hinv.uB_eq]; exact hval)
            · refine hinv.closed v hv fun r' sk' hst' hv_mem => ?_
              rw [hcur] at hst'; cases hst'
              simp only [stackVerts_eq, List.map_nil, List.mem_singleton] at hv_mem
              exact hvu hv_mem
          have hmeas' : onePathMeasure k f₀ st' ≤ fuel := by
            simp only [onePathMeasure, st', hcur, List.length_nil] at hmeas ⊢
            omega
          exact (costHoare_onePathDfsLoop hθ hunit hexc_le hopt hdead haug bcpCharge hB
            fuel st' hinv' hmeas').consequence
            (fun s (hal : BlockBcpAligned k f₀ π st s) =>
              ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A,
                hal.wt1B, hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)
        | cons s rest =>
          dsimp only
          let st' : BlockState r n := { st with cur := some (r₀, (s :: rest).dropLast) }
          have hinv' : OnePathInv c k θ f₀ π st' := by
            refine ⟨hinv.g_zero, hinv.uA_eq, hinv.uB_eq, hinv.blkSub, hinv.noDefBlk,
              fun v hv hnot => ?_,
              ⟨hinv.cursor.exc, hinv.cursor.src, hinv.cursor.snk, hinv.cursor.bwd,
                hinv.cursor.srcSub, hinv.cursor.snkSub, hinv.cursor.bwdSub⟩,
              fun r' sk' hst' => ?_⟩
            · by_cases hvu : v = stackTip r₀ (s :: rest)
              · subst hvu
                intro step hsrc hval
                exact hdeadend step hsrc (by rw [hf0, hinv.uA_eq, hinv.uB_eq]; exact hval)
              · refine hinv.closed v hv fun r' sk' hst' hv_mem => ?_
                rw [hcur] at hst'; cases hst'
                have hne : s :: rest ≠ [] := List.cons_ne_nil s rest
                have hmem_dl : v ∈ stackVerts r₀ (s :: rest).dropLast := by
                  cases hrev : (s :: rest).reverse with
                  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
                  | cons last initRev =>
                    have hEq : s :: rest = initRev.reverse ++ [last] := by
                      have := congrArg List.reverse hrev; simpa using this
                    rw [hEq, stackVerts_append_singleton, List.mem_append,
                      List.mem_singleton] at hv_mem
                    rw [hEq, stackTip_append_singleton] at hvu
                    rw [hEq, List.dropLast_append_of_ne_nil (List.cons_ne_nil last []),
                      List.dropLast_singleton, List.append_nil]
                    exact hv_mem.resolve_right hvu
                exact hnot r₀ (s :: rest).dropLast rfl hmem_dl
            · cases hst'
              exact ⟨isStepChain_dropLast hch, stackVerts_dropLast_nodup hnd_sv,
                hroot_exc, fun v hv => hsv_blk v (stackVerts_dropLast_subset r₀ (s :: rest) v hv)⟩
          have hmeas' : onePathMeasure k f₀ st' ≤ fuel := by
            simp only [onePathMeasure, st', hcur, List.length_dropLast, List.length_cons] at hmeas ⊢
            omega
          exact (costHoare_onePathDfsLoop hθ hunit hexc_le hopt hdead haug bcpCharge hB
            fuel st' hinv' hmeas').consequence
            (fun s (hal : BlockBcpAligned k f₀ π st s) =>
              ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A,
                hal.wt1B, hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)
      | found step =>
        dsimp only
        let Q := step.src = stackTip r₀ stack ∧
          step.Valid c k θ f₀ (augmentFlow f₀ st.g) π st.uA st.uB ∧ step.dst ∉ st.blocked
        refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
          (budget := fun _ => 4 * B + 1 + fuel * (12 * B + 2))
          fun ⟨hstep_src, hstep_val, hw_nb⟩ => ?_).consequence
          (fun s ⟨hal, hq⟩ => ⟨hq, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
        rw [hf0, hinv.uA_eq, hinv.uB_eq] at hstep_val
        have hw_al : step.dst ∈ aliveVerts k f₀ := hstep_val.src_dst_alive.2
        have hw_not_sv : step.dst ∉ stackVerts r₀ stack := fun hm => hw_nb (hsv_blk _ hm)
        split_ifs with hdef
        · -- Found a deficit vertex! Augment the simple path `stack ++ [step]` and terminate!
          have hw_def : IsDeficit k f₀ step.dst :=
            of_decide_eq_true (p := imbalance k f₀ step.dst < 0) hdef
          set pathSteps := stack ++ [step]
          set es := pathSteps.flatMap AliveStep.arcs
          set oa := pathSteps.findSome? AliveStep.deadAOpt
          set ob := pathSteps.findSome? AliveStep.deadBOpt
          have hch_all : IsStepChain c k θ f₀ f₀ π (deadA k f₀) (deadB k f₀)
              pathSteps r₀ step.dst :=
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
            have hnd' : (r₀ :: (stack.map AliveStep.dst ++ [step.dst])).Nodup := by
              simpa [stackVerts_eq] using hnd_all
            exact (List.nodup_cons.mp hnd').2
          have hu_init : DeadUnusedInv k θ f₀ f₀ π (deadA k f₀) (deadB k f₀) :=
            deadUnusedInv_init hdead
          have htr : IsResTrail es r₀ step.dst :=
            isStepChain_arcs_trail pathSteps r₀ step.dst hch_all
          have hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c f₀ π e :=
            isStepChain_arcs_strict hθ hu_init pathSteps r₀ step.dst hch_all
          have hnd_e : es.Nodup := isStepChain_arcs_nodup hu_init hch_all hsrc_nd hdst_nd
          have hnd_a : (es.map ResArc.arc).Nodup :=
            arc_nodup_of_strict_nodup hnd_e (fun e he => (hstr e he).2)
          have hoa_eq : usedDeadAOf pathSteps = oa.toFinset :=
            usedDeadAOf_eq_findSome pathSteps hsrc_nd
          have hob_eq : usedDeadBOf pathSteps = ob.toFinset :=
            usedDeadBOf_eq_findSome pathSteps hdst_nd
          have hprops := flipArcs_trail_props (k := k) es st.g r₀ step.dst hg0 hnd_a
            (by rw [hf0]; exact hstr) htr
          have hno_def : ∀ e ∈ es, IsDeficit k f₀ e.dst → e.dst = step.dst ∧ r₀ ≠ step.dst := by
            intro e he hedef
            have hrw : r₀ ≠ step.dst := fun h => by
              have h1 : 0 < imbalance k f₀ r₀ := hroot_exc
              have h2 : imbalance k f₀ r₀ < 0 := h ▸ hw_def; omega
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
                · exfalso
                  have h0 := ((mem_deadA_iff k f₀ a).mp hvs.1).2.2.1
                  have hlt : imbalance k f₀ (.left a) < 0 := hedef; omega
                · rfl
              | deadRight a b =>
                simp only [AliveStep.arcs_deadRight, List.mem_cons, List.not_mem_nil,
                  or_false] at hes
                rcases hes with rfl | rfl
                · exfalso
                  have h0 := ((mem_deadB_iff k f₀ b).mp hvs.2.1).2.2.1
                  have hlt : imbalance k f₀ (.right b) < 0 := hedef; omega
                · rfl
              | deadBoth a b =>
                simp only [AliveStep.arcs_deadBoth, List.mem_cons, List.not_mem_nil,
                  or_false] at hes
                rcases hes with rfl | rfl | rfl
                · exfalso
                  have h0 := ((mem_deadA_iff k f₀ a).mp hvs.1).2.2.1
                  have hlt : imbalance k f₀ (.left a) < 0 := hedef; omega
                · exfalso
                  have h0 := ((mem_deadB_iff k f₀ b).mp hvs.2.1).2.2.1
                  have hlt : imbalance k f₀ (.right b) < 0 := hedef; omega
                · rfl
            rw [hdst_eq]
            simp only [pathSteps, List.mem_append, List.mem_singleton] at hs
            rcases hs with hs_st | rfl
            · exfalso
              have hmem : s.dst ∈ stackVerts r₀ stack := by
                simp only [stackVerts_eq, List.mem_cons, List.mem_map]
                exact Or.inr ⟨s, hs_st, rfl⟩
              exact hinv.noDefBlk s.dst (hsv_blk s.dst hmem) (hdst_eq ▸ hedef)
            · exact ⟨rfl, hrw⟩
          have hunit' : UnitDegreeInv (augmentFlow f₀ (addResArcs st.g es)) := by
            rw [← hprops.1]
            exact unitDegreeInv_flipArcs (k := k) hg0 (by rw [hf0]; exact hunit) hnd_a
              (by rw [hf0]; exact hstr) htr (Or.inr ⟨by rw [hf0]; exact hroot_exc,
                by rw [hf0]; exact hw_def⟩) (by rw [hf0]; exact hno_def)
          have hexc' := totalExcess_flipArcs_path (k := k) hg0 hnd_a
            (by rw [hf0]; exact hstr) htr (by rw [hf0]; exact hroot_exc) (by rw [hf0]; exact hw_def)
          rw [hf0] at hexc'
          have hdel := costHoare_deleteOptDead (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
            oa ob bcpCharge hB
          refine hdel.bind (next := fun _ _ => 1) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
          have htick := costHoare_tickSteps (c := c) bcpCharge
            (BlockBcpAligned k f₀ π
              { st with uA := st.uA \ oa.toFinset, uB := st.uB \ ob.toFinset }) 1
          refine htick.bind (next := fun _ _ => 0)
            (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
            (fun _ _ _ _ _ => by omega)
          refine ⟨⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A, hal.wt1B,
              hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩,
            hprops.2.1, hunit', by rw [← hprops.1, hf0]; exact hexc'.1,
            by rw [← hprops.1, hf0]; exact hexc'.2.1,
            by rw [← hprops.1, hf0]; exact hexc'.2.2,
            by rw [hinv.uA_eq]; exact Finset.sdiff_subset,
            by rw [hinv.uB_eq]; exact Finset.sdiff_subset,
            fun a ha hna => ?_, fun b hb hnb => ?_⟩
          · have hm : a ∈ oa.toFinset := by
              by_contra hno; exact hna (Finset.mem_sdiff.mpr ⟨hinv.uA_eq.symm ▸ ha, hno⟩)
            exact usedDeadA_mem_resIncident hg0 hnd_a (by rw [hf0]; exact hstr) (hoa_eq.symm ▸ hm)
          · have hm : b ∈ ob.toFinset := by
              by_contra hno; exact hnb (Finset.mem_sdiff.mpr ⟨hinv.uB_eq.symm ▸ hb, hno⟩)
            exact usedDeadB_mem_resIncident hg0 hnd_a (by rw [hf0]; exact hstr) (hob_eq.symm ▸ hm)
        · -- Non-deficit unvisited vertex: mark visited and push onto DFS stack
          have hw_nd : ¬IsDeficit k f₀ step.dst :=
            of_decide_eq_false (p := imbalance k f₀ step.dst < 0) (by simpa using hdef)
          let st' : BlockState r n :=
            { st with blocked := insert step.dst st.blocked, cur := some (r₀, stack ++ [step]) }
          have hinv' : OnePathInv c k θ f₀ π st' := by
            refine ⟨hinv.g_zero, hinv.uA_eq, hinv.uB_eq,
              Finset.insert_subset_iff.mpr ⟨hw_al, hinv.blkSub⟩,
              fun v hv => by
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact hw_nd
                · exact hinv.noDefBlk v hv',
              fun v hv hnot => ?_,
              ⟨fun v hv hnb' => hinv.cursor.exc v hv (fun hm => hnb' (Finset.mem_insert_of_mem hm)),
                fun a ha hff hlt hnb' =>
                  hinv.cursor.src a ha hff hlt (fun hm => hnb' (Finset.mem_insert_of_mem hm)),
                fun b hb hft hlt hnb' =>
                  hinv.cursor.snk b hb hft hlt (fun hm => hnb' (Finset.mem_insert_of_mem hm)),
                fun b a hft hlt hnb' =>
                  hinv.cursor.bwd b a hft hlt (fun hm => hnb' (Finset.mem_insert_of_mem hm)),
                hinv.cursor.srcSub, hinv.cursor.snkSub, hinv.cursor.bwdSub⟩,
              fun r' sk' hst' => ?_⟩
            · have hv_ne : v ≠ step.dst := fun h =>
                hnot r₀ (stack ++ [step]) rfl (by rw [stackVerts_append_singleton, h]; simp)
              have hv_old : v ∈ st.blocked := (Finset.mem_insert.mp hv).resolve_left hv_ne
              intro step' hsrc' hval'
              refine Finset.mem_insert_of_mem (hinv.closed v hv_old (fun r' sk' hst' hm => ?_)
                step' hsrc' hval')
              rw [hcur] at hst'; cases hst'
              exact hnot r₀ (stack ++ [step]) rfl
                (by rw [stackVerts_append_singleton]; exact List.mem_append_left _ hm)
            · cases hst'
              refine ⟨by
                  rw [stackTip_append_singleton]; exact hch.append ⟨hstep_src, hstep_val, rfl⟩,
                ?_, hroot_exc, fun v hv => ?_⟩
              · rw [stackVerts_append_singleton]
                exact List.nodup_append.mpr ⟨hnd_sv, List.nodup_singleton _, fun x hx y hy hEq => by
                  simp only [List.mem_singleton] at hy; subst hy; subst hEq; exact hw_not_sv hx⟩
              · rw [stackVerts_append_singleton, List.mem_append, List.mem_singleton] at hv
                rcases hv with hm | rfl
                · exact Finset.mem_insert_of_mem (hsv_blk v hm)
                · exact Finset.mem_insert_self step.dst _
          have hmeas' : onePathMeasure k f₀ st' ≤ fuel := by
            have hcard : (aliveVerts k f₀ \ insert step.dst st.blocked).card + 1 =
                (aliveVerts k f₀ \ st.blocked).card := by
              have hmem : step.dst ∈ aliveVerts k f₀ \ st.blocked :=
                Finset.mem_sdiff.mpr ⟨hw_al, hw_nb⟩
              have heq : aliveVerts k f₀ \ insert step.dst st.blocked =
                  (aliveVerts k f₀ \ st.blocked).erase step.dst := by
                ext x; simp [Finset.mem_erase]; tauto
              rw [heq]; exact Finset.card_erase_add_one hmem
            simp only [onePathMeasure, st', hcur,
              List.length_append, List.length_singleton] at hmeas ⊢
            omega
          have hbv := costHoare_blockVertexBcp (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
            step.dst bcpCharge hB
          refine hbv.bind (next := fun _ _ => 1 + fuel * (12 * B + 2)) (fun _ => ?_)
            (fun _ _ _ _ _ => by omega)
          have htick := costHoare_tickSteps (c := c) bcpCharge
            (BlockBcpAligned k f₀ π { st with blocked := insert step.dst st.blocked }) 1
          refine htick.bind (next := fun _ _ => fuel * (12 * B + 2)) (fun _ => ?_)
            (fun _ _ _ _ _ => by omega)
          exact (costHoare_onePathDfsLoop hθ hunit hexc_le hopt hdead haug bcpCharge hB
            fuel st' hinv' hmeas').consequence
            (fun s hal => ⟨hal.act0A, hal.act0B, hal.wt0B, hal.act1A, hal.act1B, hal.wt1A,
              hal.wt1B, hal.act2A, hal.act2B, hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩)
            (fun _ _ h => h) (fun _ _ => le_rfl)

/-- Full single-path augmentation phase: sets up the 4-BCP blocking state, augments one simple
strictly admissible augmenting path via `onePathDfsLoop`, and syncs back to `RefineBcpAligned`
with recovered dead potentials (`O(k * B)` total cost). -/
noncomputable def augmentOnePath (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ : IntPseudoflow r n) (π : NetVertex r n → ℝ) :
    (multiBcpSpec (Fin 4) c).Client (IntPseudoflow r n × (NetVertex r n → ℝ)) := do
  let _ ← setupBlockBcp c k f₀ π
  let stFin ← onePathDfsLoop c k θ f₀ π (108 * k + 6) (initBlockState k f₀)
  let _ ← syncBlockBcp c k θ f₀ π stFin
  let f' := augmentFlow f₀ stFin.g
  pure (f', recoverDeadPotStrict k θ f' π)

theorem costHoare_augmentOnePath {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) {f₀ : IntPseudoflow r n} (hunit : UnitDegreeInv f₀)
    (hexc_le : totalExcess k f₀ ≤ 3 * k)
    {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f₀ π)
    (hdead : DeadPotStrictInv k θ f₀ π)
    (haug : HasStrictAdmissibleAugPath c k f₀ π)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (RefineBcpAligned k f₀ π)
      (augmentOnePath c k θ f₀ π)
      (fun res s =>
        IsThetaOptimal c θ res.1 res.2 ∧
        DeadPotStrictInv k θ res.1 res.2 ∧
        UnitDegreeInv res.1 ∧
        totalExcess k res.1 + 1 = totalExcess k f₀ ∧
        (∀ v, IsExcess k res.1 v → IsExcess k f₀ v) ∧
        (∀ v, IsDeficit k res.1 v → IsDeficit k f₀ v) ∧
        (∀ v, IsAlive k res.1 v → res.2 v = π v) ∧
        RefineBcpAligned k res.1 res.2 s)
      (fun _ => 12 * k * B + (108 * k + 6) * (12 * B + 2) + 510 * k * B) := by
  unfold augmentOnePath
  have hinit_inv : OnePathInv c k θ f₀ π (initBlockState k f₀) :=
    ⟨rfl, rfl, rfl, Finset.empty_subset _, fun _ hv => absurd hv (Finset.notMem_empty _),
      fun _ hv => absurd hv (Finset.notMem_empty _), initBlockState_cursorInv k f₀ π,
      fun _ _ h => by cases h⟩
  have hinit_meas : onePathMeasure k f₀ (initBlockState k f₀) ≤ 108 * k + 6 := by
    obtain ⟨h1, h2, h3⟩ := initBlockState_lengths hexc_le
    have h4 := card_aliveVerts_le hexc_le
    simp only [onePathMeasure, initBlockState_blocked, initBlockState_cur, Finset.sdiff_empty]
    omega
  have h1 := costHoare_setupBlockBcp (c := c) (k := k) (f₀ := f₀) hexc_le π bcpCharge hB
  refine h1.bind (next := fun _ _ => (108 * k + 6) * (12 * B + 2) + 510 * k * B) (fun _ => ?_)
    (fun _ _ _ _ _ => by omega)
  have h2 := costHoare_onePathDfsLoop hθ hunit hexc_le hopt hdead haug bcpCharge hB
    (108 * k + 6) (initBlockState k f₀) hinit_inv hinit_meas
  refine h2.bind (next := fun _ _ => 510 * k * B) (fun stFin => ?_)
    (fun _ _ _ _ _ => by omega)
  let Q :=
    IsStrictAdmissibleResFlow c f₀ π stFin.g ∧
    UnitDegreeInv (augmentFlow f₀ stFin.g) ∧
    totalExcess k (augmentFlow f₀ stFin.g) + 1 = totalExcess k f₀ ∧
    (∀ v, IsExcess k (augmentFlow f₀ stFin.g) v → IsExcess k f₀ v) ∧
    (∀ v, IsDeficit k (augmentFlow f₀ stFin.g) v → IsDeficit k f₀ v) ∧
    stFin.uA ⊆ deadA k f₀ ∧ stFin.uB ⊆ deadB k f₀ ∧
    (∀ a ∈ deadA k f₀, a ∉ stFin.uA → .left a ∈ resIncident stFin.g) ∧
    (∀ b ∈ deadB k f₀, b ∉ stFin.uB → .right b ∈ resIncident stFin.g)
  refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
    (budget := fun _ => 510 * k * B)
    fun ⟨hg, hunit', hdrop, hexc_sub, hdef_sub, huA_sub, huB_sub, husedA, husedB⟩ => ?_).consequence
    (fun s ⟨hal, hq⟩ => ⟨hq, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
  have hexc'_le : totalExcess k (augmentFlow f₀ stFin.g) ≤ 3 * k := by omega
  have h3 := costHoare_syncBlockBcp (c := c) (k := k) (θ := θ) (f₀ := f₀) hexc_le (π := π)
    (st := stFin) hg hexc'_le huA_sub huB_sub husedA husedB bcpCharge hB
  refine h3.bind (next := fun _ _ => 0)
    (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
    (fun _ _ _ _ _ => by omega)
  have hopt_mid : IsThetaOptimal c θ (augmentFlow f₀ stFin.g) π :=
    lemma_eps_opt_preserve (le_of_lt hθ) hopt hg.isAdmissible
  have hopt' : IsThetaOptimal c θ (augmentFlow f₀ stFin.g)
      (recoverDeadPotStrict k θ (augmentFlow f₀ stFin.g) π) :=
    recoverDeadPotStrict_thetaOptimal hopt_mid
  have hdead' : DeadPotStrictInv k θ (augmentFlow f₀ stFin.g)
      (recoverDeadPotStrict k θ (augmentFlow f₀ stFin.g) π) :=
    deadPotStrictInv_recoverDeadPotStrict k θ (augmentFlow f₀ stFin.g) π
  refine ⟨hopt', hdead', hunit', hdrop, hexc_sub, hdef_sub, fun v hv => ?_, hal⟩
  cases v with
  | source => rfl
  | sink => rfl
  | left a =>
    have hnd : ¬IsDead k (augmentFlow f₀ stFin.g) (.left a) := hv
    have hnda : a ∉ deadA k (augmentFlow f₀ stFin.g) := fun hm =>
      hnd ((mem_deadA_iff k _ a).mp hm)
    simp [recoverDeadPotStrict_left_eq, hnda]
  | right b =>
    have hnd : ¬IsDead k (augmentFlow f₀ stFin.g) (.right b) := hv
    have hndb : b ∉ deadB k (augmentFlow f₀ stFin.g) := fun hm =>
      hnd ((mem_deadB_iff k _ b).mp hm)
    simp [recoverDeadPotStrict_right_eq, hndb]

end

end Papers.arxiv_1903_09358
