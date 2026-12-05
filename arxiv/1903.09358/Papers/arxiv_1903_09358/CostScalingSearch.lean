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

public import Papers.arxiv_1903_09358.CostScalingQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# 4-BCP Hungarian Search Loop for `Refine` (Section 3.3)

Implements `refineSearchLoop` and `refineHungarianSearch` on `multiBcpSpec (Fin 4) c` and proves
`costHoare_refineHungarianSearch` (`O(k * (B + log(r + n + 2)))`, `main.tex:955-1122`).
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

public section

variable {r n : ℕ}

private def pushVisA (v : NetVertex r n) (xs : List (Fin r)) : List (Fin r) :=
  match v with | .left a => a :: xs | _ => xs

private def pushVisB (v : NetVertex r n) (ys : List (Fin n)) : List (Fin n) :=
  match v with | .right b => b :: ys | _ => ys

/-- Main loop of 4-BCP Hungarian search with fuel `fuel`. -/
noncomputable def refineSearchLoop (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f : IntPseudoflow r n) : ℕ → RefineSearchState r n →
    (multiBcpSpec (Fin 4) c).Client (NetVertex r n → ℝ)
  | 0, st => do
    rewindRefineBcp c k f st (st.truePot k θ f)
    pure (st.truePot k θ f)
  | fuel + 1, st => do
    let oc ← queryCrossing c k θ f st
    match oc with
    | none => do
      rewindRefineBcp c k f st (st.truePot k θ f)
      pure (st.truePot k θ f)
    | some cand => do
      let Δ := shiftDelta θ (cand.rc c θ (st.truePot k θ f))
      let st₁ := { st with δ := st.δ + Δ }
      let w := cand.dst
      if decide (imbalance k f w < 0) then
        rewindRefineBcp c k f st (st₁.truePot k θ f)
        pure (st₁.truePot k θ f)
      else
        let newStored := st₁.stored w - st₁.δ
        let st₂ : RefineSearchState r n :=
          { X := insert w st₁.X
            stored := Function.update st₁.stored w newStored
            δ := st₁.δ
            visitedA := pushVisA w st₁.visitedA
            visitedB := pushVisB w st₁.visitedB }
        match w with
        | .left a =>
          let _ ← bcpCall (0 : Fin 4) (BcpOp.insertA a newStored)
          let _ ← bcpCall (2 : Fin 4) (BcpOp.insertA a newStored)
          refineSearchLoop c k θ f fuel st₂
        | .right b =>
          let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteB b)
          let _ ← bcpCall (1 : Fin 4) (BcpOp.deleteB b)
          refineSearchLoop c k θ f fuel st₂
        | .source => refineSearchLoop c k θ f fuel st₂
        | .sink => refineSearchLoop c k θ f fuel st₂

private theorem costHoare_refineSearchLoop {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hkr : k ≤ r) (hkn : k ≤ n) {f : IntPseudoflow r n} (hunit : UnitDegreeInv f)
    (hexc_pos : 0 < totalExcess k f) {π₀ : NetVertex r n → ℝ}
    (hdead₀ : DeadPotStrictInv k θ f π₀)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (fuel : ℕ) (st : RefineSearchState r n),
      RefineSearchInv c k θ f π₀ st →
      (aliveVerts k f \ st.X).card ≤ fuel →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (RefineSearchBcpAligned k f st)
        (refineSearchLoop c k θ f fuel st)
        (fun π₁ s =>
          IsThetaOptimal c θ f π₁ ∧
          DeadPotStrictInv k θ f π₁ ∧
          (∀ v, IsAlive k f v → π₀ v ≤ π₁ v) ∧
          (∀ v, IsDeficit k f v → π₁ v = π₀ v) ∧
          HasStrictAdmissibleAugPath c k f π₁ ∧
          (¬HasStrictAdmissibleAugPath c k f π₀ → ∀ v, IsExcess k f v → π₀ v + θ ≤ π₁ v) ∧
          RefineBcpAligned k f π₁ s)
        (fun _ =>
          fuel * (6 * B + (Nat.log 2 (r + n + 2) + 1)) +
            2 * B * ((aliveVerts k f).card + (excA k f).card))
  | 0, st, hinv, hfuel => by
    -- Contradiction: since `0 < totalExcess k f`, there is a deficit vertex in `aliveVerts \ st.X`
    exfalso
    have htd : 0 < totalDeficit k f := by rw [← totalExcess_eq_totalDeficit]; exact hexc_pos
    obtain ⟨v, _, hv⟩ : ∃ v ∈ (Finset.univ : Finset (NetVertex r n)),
        0 < (-imbalance k f v).toNat := by
      by_contra hnone; push Not at hnone
      have h0 : totalDeficit k f = 0 :=
        Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hnone v hv)
      omega
    have hdef : IsDeficit k f v := by rw [isDeficit_iff]; omega
    have hmem : v ∈ aliveVerts k f \ st.X :=
      Finset.mem_sdiff.mpr ⟨(mem_aliveVerts_iff k f v).mpr (isAlive_of_isDeficit hdef),
        hinv.def_out v hdef⟩
    have hpos : 0 < (aliveVerts k f \ st.X).card := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  | fuel + 1, st, hinv, hfuel => by
    unfold refineSearchLoop
    have hq := costHoare_queryCrossing hinv bcpCharge hB
    -- Helper: there is ALWAYS a valid crossing candidate, so `oc = none` is impossible!
    have hex_cand : ∃ cand' : CrossingCand r n, cand'.Valid k f st.X := by
      obtain ⟨e, hres, hs, hd⟩ := exists_crossingArc_of_cut hkr hkn hexc_pos
        (fun v hv => (hinv.exc_in v hv).1) hinv.def_out
      obtain ⟨cand', hval', _⟩ :=
        crossingCand_of_crossingArc (c := c) (st.deadPotStrictInv k θ f) hres hs hd
      exact ⟨cand', hval'⟩
    refine hq.bind
      (next := fun _ _ => 2 * B + fuel * (6 * B + (Nat.log 2 (r + n + 2) + 1)) +
        2 * B * ((aliveVerts k f).card + (excA k f).card))
      (fun oc => ?_) (fun _ _ _ _ _ => by ring_nf; omega)
    cases oc with
    | none =>
      refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c)
        (Q := ∀ cand' : CrossingCand r n, ¬cand'.Valid k f st.X) fun hno => ?_).consequence
        (fun s ⟨hal, _, hnone⟩ => ⟨hnone rfl, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
      exfalso
      obtain ⟨cand', hval'⟩ := hex_cand
      exact hno cand' hval'
    | some cand =>
      dsimp only
      set Δ := shiftDelta θ (cand.rc c θ (st.truePot k θ f))
      set st₁ : RefineSearchState r n := { st with δ := st.δ + Δ }
      set w := cand.dst with hw_def
      let Q : Prop := cand.Valid k f st.X ∧
        ∀ cand' : CrossingCand r n, cand'.Valid k f st.X →
          cand.rc c θ (st.truePot k θ f) ≤ cand'.rc c θ (st.truePot k θ f)
      refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
        (budget := fun _ => 2 * B + fuel * (6 * B + (Nat.log 2 (r + n + 2) + 1)) +
          2 * B * ((aliveVerts k f).card + (excA k f).card))
        fun ⟨hval, hmin⟩ => ?_).consequence
        (fun s ⟨hal, hsome, _⟩ => ⟨hsome cand rfl, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
      have hΔ_nn : 0 ≤ Δ := shiftDelta_nonneg hθ
      obtain ⟨hopt₁, hreach₁, hdst_reach⟩ := shift_preserves_opt_and_reaches hθ hinv hval hmin
      obtain ⟨hw_alive_mem, hw_notX⟩ := CrossingCand.dst_mem_aliveVerts hval
      rw [← hw_def] at hw_alive_mem hw_notX hdst_reach
      have hw_alive : IsAlive k f w := (mem_aliveVerts_iff k f w).mp hw_alive_mem
      have hδ₁_nn : 0 ≤ st₁.δ := add_nonneg hinv.δ_nonneg hΔ_nn
      have hδ₁_or : st₁.δ = 0 ∨ θ ≤ st₁.δ := by
        rcases hinv.δ_zero_or_ge with h0 | hge
        · rcases shiftDelta_eq_zero_or_ge (rc := cand.rc c θ (st.truePot k θ f)) hθ with hd0 | hdge
          · exact Or.inl (by simp [st₁, h0, Δ, hd0])
          · exact Or.inr (by simpa [st₁, h0] using hdge)
        · exact Or.inr (by simp [st₁]; linarith)
      have hpot₁_ge : ∀ v, IsAlive k f v → π₀ v ≤ st₁.truePot k θ f v := by
        intro v hv
        simp only [st₁, st.truePot_shift k θ f Δ v, mem_fullCut_of_alive hv]
        split_ifs
        · linarith [hinv.pot_ge v hv]
        · exact hinv.pot_ge v hv
      have hpot₁_le : ∀ v, IsAlive k f v → st₁.truePot k θ f v ≤ π₀ v + st₁.δ := by
        intro v hv
        simp only [st₁, st.truePot_shift k θ f Δ v, mem_fullCut_of_alive hv]
        split_ifs
        · linarith [hinv.pot_le v hv]
        · linarith [hinv.pot_le v hv]
      have hpot₁_out : ∀ v, IsAlive k f v → v ∉ st.X → st₁.truePot k θ f v = π₀ v := by
        intro v hv hvX
        simp only [st₁, st.truePot_shift k θ f Δ v, mem_fullCut_of_alive hv, hvX, ↓reduceIte]
        exact hinv.pot_out_eq v hv hvX
      have hexc₁_in : ∀ v, IsExcess k f v → v ∈ st.X ∧ st₁.truePot k θ f v = π₀ v + st₁.δ := by
        intro v hv
        obtain ⟨hvX, hveq⟩ := hinv.exc_in v hv
        refine ⟨hvX, ?_⟩
        simp only [st₁, st.truePot_shift k θ f Δ v,
          mem_fullCut_of_alive (isAlive_of_isExcess hv), hvX, ↓reduceIte, hveq]
        ring
      by_cases hdef : imbalance k f w < 0
      · -- Terminal branch: `w` is a deficit vertex; rewind BCPs and finish!
        have hdec : decide (imbalance k f w < 0) = true := decide_eq_true hdef
        simp only [hdec, ↓reduceIte]
        have hrew := costHoare_rewindRefineBcp hinv Δ bcpCharge hB
        have hvis_card : st.visitedA.length + st.visitedB.length ≤ (aliveVerts k f).card := by
          have hA_sub : st.visitedA.toFinset.image (NetVertex.left (n := n)) ⊆ aliveVerts k f := by
            intro v hv
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
            exact (mem_aliveVerts_iff k f _).mpr
              ((mem_aliveA_iff k f a).mp ((hinv.visA_iff a).mp (List.mem_toFinset.mp ha)).1)
          have hB_sub : st.visitedB.toFinset.image (NetVertex.right (r := r)) ⊆ aliveVerts k f := by
            intro v hv
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
            exact (mem_aliveVerts_iff k f _).mpr
              ((mem_aliveB_iff k f b).mp ((hinv.visB_iff b).mp (List.mem_toFinset.mp hb)).1)
          have hdisj :
              Disjoint (st.visitedA.toFinset.image (NetVertex.left (n := n)))
                (st.visitedB.toFinset.image (NetVertex.right (r := r))) := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
            cases hEq
          have hcA : st.visitedA.length =
              (st.visitedA.toFinset.image (NetVertex.left (n := n))).card := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => NetVertex.left.inj h),
              List.toFinset_card_of_nodup hinv.visA_nodup]
          have hcB : st.visitedB.length =
              (st.visitedB.toFinset.image (NetVertex.right (r := r))).card := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => NetVertex.right.inj h),
              List.toFinset_card_of_nodup hinv.visB_nodup]
          rw [hcA, hcB, ← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
        refine (hrew.bind (fun _ => StateTransitionSpec.CostHoare.pure (st₁.truePot k θ f)
            fun s hal₁ => ?_) (fun _ _ _ _ _ => le_rfl)).consequence (fun _ h => h)
          (fun _ _ h => h) (fun _ _ => by
            have hle : 2 * B * (st.visitedA.length + st.visitedB.length + (excA k f).card) ≤
                2 * B * ((aliveVerts k f).card + (excA k f).card) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right hvis_card _)
            omega)
        have haug : HasStrictAdmissibleAugPath c k f (st₁.truePot k θ f) := by
          obtain ⟨u, hu, hru⟩ := hdst_reach
          exact ⟨u, w, hu, hdef, hru⟩
        refine ⟨hopt₁, st₁.deadPotStrictInv k θ f, hpot₁_ge,
          fun v hv => hpot₁_out v (isAlive_of_isDeficit hv) (hinv.def_out v hv),
          haug, fun hno v hv => ?_, hal₁⟩
        -- If `¬HasStrictAdmissibleAugPath c k f π₀`, then `st₁.δ` cannot be `0`, so `θ ≤ st₁.δ`!
        rcases hδ₁_or with hδ0 | hδge
        · exfalso
          have hpot_alive_eq : ∀ x, IsAlive k f x → st₁.truePot k θ f x = π₀ x := fun x hx => by
            have h1 := hpot₁_ge x hx
            have h2 := hpot₁_le x hx
            linarith
          have hpot_eq : st₁.truePot k θ f = π₀ := by
            ext x
            by_cases hx : IsAlive k f x
            · exact hpot_alive_eq x hx
            · have hxd : IsDead k f x := by simpa [isAlive_iff] using hx
              cases x with
              | source => exact absurd hxd (isAlive_source k f)
              | sink => exact absurd hxd (isAlive_sink k f)
              | left a =>
                have ha := (mem_deadA_iff k f a).mpr hxd
                rw [(st₁.deadPotStrictInv k θ f).1 a ha, hdead₀.1 a ha,
                  hpot_alive_eq .source (isAlive_source k f)]
              | right b =>
                have hb := (mem_deadB_iff k f b).mpr hxd
                rw [(st₁.deadPotStrictInv k θ f).2 b hb, hdead₀.2 b hb,
                  hpot_alive_eq .sink (isAlive_sink k f)]
          exact hno (hpot_eq ▸ haug)
        · rw [(hexc₁_in v hv).2]; linarith
      · -- Recursive branch: add `w` to `st₁.X`, update BCPs, and recurse!
        have hdec : decide (imbalance k f w < 0) = false := decide_eq_false hdef
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        set newStored := st₁.stored w - st₁.δ
        set st₂ : RefineSearchState r n :=
          { X := insert w st₁.X
            stored := Function.update st₁.stored w newStored
            δ := st₁.δ
            visitedA := pushVisA w st₁.visitedA
            visitedB := pushVisB w st₁.visitedB }
        have hpot₂_eq : st₂.truePot k θ f = st₁.truePot k θ f := by
          ext v
          by_cases hv : IsAlive k f v
          · rw [st₂.truePot_alive hv, st₁.truePot_alive hv]
            by_cases hvw : v = w
            · subst hvw
              simp only [st₂, Finset.mem_insert_self, ↓reduceIte, Function.update_self, newStored,
                st₁, hw_notX]
              ring
            · simp only [st₂, Finset.mem_insert, hvw, false_or, Function.update_of_ne hvw, st₁]
          · have hvd : IsDead k f v := by simpa [isAlive_iff] using hv
            have hsrc_eq : st₂.truePot k θ f .source = st₁.truePot k θ f .source := by
              rw [st₂.truePot_alive (isAlive_source k f), st₁.truePot_alive (isAlive_source k f)]
              by_cases hsw : NetVertex.source = w
              · simp only [st₂, st₁, newStored, ← hsw, Finset.mem_insert_self, ↓reduceIte,
                  Function.update_self, hsw ▸ hw_notX]
                ring
              · simp only [st₂, st₁, Finset.mem_insert, hsw, false_or, Function.update_of_ne hsw]
            have hsnk_eq : st₂.truePot k θ f .sink = st₁.truePot k θ f .sink := by
              rw [st₂.truePot_alive (isAlive_sink k f), st₁.truePot_alive (isAlive_sink k f)]
              by_cases htw : NetVertex.sink = w
              · simp only [st₂, st₁, newStored, ← htw, Finset.mem_insert_self, ↓reduceIte,
                  Function.update_self, htw ▸ hw_notX]
                ring
              · simp only [st₂, st₁, Finset.mem_insert, htw, false_or, Function.update_of_ne htw]
            cases v with
            | source => exact absurd hvd (isAlive_source k f)
            | sink => exact absurd hvd (isAlive_sink k f)
            | left a =>
              have ha := (mem_deadA_iff k f a).mpr hvd
              rw [(st₂.deadPotStrictInv k θ f).1 a ha, (st₁.deadPotStrictInv k θ f).1 a ha, hsrc_eq]
            | right b =>
              have hb := (mem_deadB_iff k f b).mpr hvd
              rw [(st₂.deadPotStrictInv k θ f).2 b hb, (st₁.deadPotStrictInv k θ f).2 b hb, hsnk_eq]
        have hnot_exc_w : ¬IsExcess k f w := fun h => hw_notX (hinv.exc_in w h).1
        have hbip₂ : ∀ a b, f (.bip a b) = true → .left a ∈ st₂.X → .right b ∈ st₂.X := by
          intro a b hfab haX
          simp only [st₂, st₁, Finset.mem_insert] at haX ⊢
          rcases haX with hEq | haOld
          · -- `w = .left a`, not deficit, `f (.bip a b) = true`, so by `UnitDegreeInv` the only
            -- incoming residual arc to `.left a` is backward `b → a`, hence `.right b ∈ st.X`!
            have hbal_ge : 0 ≤ imbalance k f (.left a) := by
              rw [hEq]; exact not_lt.mp hdef
            have hsrc_true : f (.srcToLeft a) = true := by
              rw [imbalance_left] at hbal_ge
              have hpos : 1 ≤ (Finset.univ.filter fun y : Fin n => f (.bip a y) = true).card :=
                Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab⟩⟩
              cases hfa : f (.srcToLeft a)
              · simp only [hfa, flowVal_eq_ite, Bool.false_eq_true, ↓reduceIte] at hbal_ge; omega
              · rfl
            -- `cand` has `cand.dst = w = .left a`; check all 4 constructors of `cand`!
            have hEq' : NetVertex.left a = cand.dst := hEq.trans hw_def
            cases cand with
            | deadLeft _ _ => simp at hEq'
            | deadRight _ _ => simp at hEq'
            | deadBoth _ _ => simp at hEq'
            | direct e =>
              rcases e with ⟨arc, fwd⟩
              cases fwd
              · cases arc with
                | srcToLeft _ => simp [ResArc.dst_eq_ite] at hEq'
                | rightToSink _ => simp [ResArc.dst_eq_ite] at hEq'
                | bip a' b' =>
                  have ha' : a' = a := by
                    simpa [ResArc.dst_eq_ite] using hEq'.symm
                  rcases ha' with rfl
                  have hfab' : f (.bip a' b') = true := by
                    simpa [ResArc.inResidual_eq_ite] using hval.1
                  have hbb' : b' = b := Finset.card_le_one.mp (hunit a') b'
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ b', hfab'⟩) b
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hfab⟩)
                  exact Or.inr (hbb' ▸ hval.2.2.2.1)
              · cases arc with
                | srcToLeft a' =>
                  have ha' : a' = a := by
                    simpa [ResArc.dst_eq_ite] using hEq'.symm
                  rcases ha' with rfl
                  have hfa : f (.srcToLeft a') = false := by
                    simpa [ResArc.inResidual_eq_ite] using hval.1
                  rw [hsrc_true] at hfa; cases hfa
                | bip _ _ => simp [ResArc.dst_eq_ite] at hEq'
                | rightToSink _ => simp [ResArc.dst_eq_ite] at hEq'
          · exact Or.inr (hinv.bipClosed a b hfab haOld)
        have hvisA_iff : ∀ a, a ∈ st₂.visitedA ↔
            a ∈ aliveA k f ∧ .left a ∈ st₂.X ∧ ¬IsExcess k f (.left a) := by
          intro a
          have hcore : ∀ (v : NetVertex r n), IsAlive k f v → ¬IsExcess k f v →
              (a ∈ pushVisA v st.visitedA ↔
                a ∈ aliveA k f ∧ .left a ∈ insert v st.X ∧ ¬IsExcess k f (.left a)) := by
            intro v hv_al hv_ne
            cases v with
            | left a0 =>
              simp only [pushVisA, List.mem_cons, Finset.mem_insert, NetVertex.left.injEq,
                hinv.visA_iff]
              constructor
              · rintro (rfl | h)
                · exact ⟨(mem_aliveA_iff k f a).mpr hv_al, Or.inl rfl, hv_ne⟩
                · exact ⟨h.1, Or.inr h.2.1, h.2.2⟩
              · rintro ⟨haA, rfl | haX, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨haA, haX, hne⟩
            | right _ => simp [pushVisA, hinv.visA_iff]
            | source => simp [pushVisA, hinv.visA_iff]
            | sink => simp [pushVisA, hinv.visA_iff]
          exact hcore w hw_alive hnot_exc_w
        have hvisA_nd : st₂.visitedA.Nodup := by
          have hcore : ∀ (v : NetVertex r n), v ∉ st.X → (pushVisA v st.visitedA).Nodup := by
            intro v hvX
            cases v with
            | left a0 =>
              simp only [pushVisA, List.nodup_cons]
              exact ⟨fun h => hvX ((hinv.visA_iff a0).mp h).2.1, hinv.visA_nodup⟩
            | right _ => exact hinv.visA_nodup
            | source => exact hinv.visA_nodup
            | sink => exact hinv.visA_nodup
          exact hcore w hw_notX
        have hvisB_iff : ∀ b, b ∈ st₂.visitedB ↔
            b ∈ aliveB k f ∧ .right b ∈ st₂.X ∧ ¬IsExcess k f (.right b) := by
          intro b
          have hcore : ∀ (v : NetVertex r n), IsAlive k f v → ¬IsExcess k f v →
              (b ∈ pushVisB v st.visitedB ↔
                b ∈ aliveB k f ∧ .right b ∈ insert v st.X ∧ ¬IsExcess k f (.right b)) := by
            intro v hv_al hv_ne
            cases v with
            | right b0 =>
              simp only [pushVisB, List.mem_cons, Finset.mem_insert, NetVertex.right.injEq,
                hinv.visB_iff]
              constructor
              · rintro (rfl | h)
                · exact ⟨(mem_aliveB_iff k f b).mpr hv_al, Or.inl rfl, hv_ne⟩
                · exact ⟨h.1, Or.inr h.2.1, h.2.2⟩
              · rintro ⟨hbA, rfl | hbX, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hbA, hbX, hne⟩
            | left _ => simp [pushVisB, hinv.visB_iff]
            | source => simp [pushVisB, hinv.visB_iff]
            | sink => simp [pushVisB, hinv.visB_iff]
          exact hcore w hw_alive hnot_exc_w
        have hvisB_nd : st₂.visitedB.Nodup := by
          have hcore : ∀ (v : NetVertex r n), v ∉ st.X → (pushVisB v st.visitedB).Nodup := by
            intro v hvX
            cases v with
            | right b0 =>
              simp only [pushVisB, List.nodup_cons]
              exact ⟨fun h => hvX ((hinv.visB_iff b0).mp h).2.1, hinv.visB_nodup⟩
            | left _ => exact hinv.visB_nodup
            | source => exact hinv.visB_nodup
            | sink => exact hinv.visB_nodup
          exact hcore w hw_notX
        have hinv₂ : RefineSearchInv c k θ f π₀ st₂ :=
          ⟨hpot₂_eq ▸ hopt₁, hδ₁_nn, hδ₁_or, fun v hv => hpot₂_eq ▸ hpot₁_ge v hv,
            fun v hv => hpot₂_eq ▸ hpot₁_le v hv,
            fun v hv hvX => hpot₂_eq ▸ hpot₁_out v hv (fun hm => hvX (Finset.mem_insert_of_mem hm)),
            fun v hv => ⟨Finset.mem_insert_of_mem (hexc₁_in v hv).1, hpot₂_eq ▸ (hexc₁_in v hv).2⟩,
            fun v hv hm => by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact hdef hv
              · exact hinv.def_out v hv hm',
            Finset.insert_subset hw_alive_mem hinv.X_sub, hbip₂,
            fun v hv => by
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact hpot₂_eq ▸ hdst_reach
              · exact hpot₂_eq ▸ hreach₁ v hv',
            hvisA_iff, hvisA_nd, hvisB_iff, hvisB_nd⟩
        have hfuel₂ : (aliveVerts k f \ st₂.X).card ≤ fuel := by
          have hss : aliveVerts k f \ st₂.X = (aliveVerts k f \ st.X).erase w := by
            ext v; simp [st₂, st₁, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
          rw [hss, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hw_alive_mem, hw_notX⟩)]
          omega
        have hrec := costHoare_refineSearchLoop hθ hkr hkn hunit hexc_pos hdead₀ bcpCharge hB fuel
          st₂ hinv₂ hfuel₂
        cases hw_eq : w with
        | left a =>
          have haA : a ∈ aliveA k f := (mem_aliveA_iff k f a).mpr (hw_eq ▸ hw_alive)
          have hupd0 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.insertA a newStored)
            (pre := RefineSearchBcpAligned k f st)
            (post := fun _ s =>
              (s 0).activeA = (aliveA k f).filter (fun x => .left x ∈ st₂.X) ∧
              (s 0).activeB = (aliveB k f).filter (fun y => .right y ∉ st₂.X) ∧
              (∀ x ∈ (aliveA k f).filter (fun x => .left x ∈ st₂.X),
                (s 0).weightA x = st₂.stored (.left x)) ∧
              (∀ y ∈ (aliveB k f).filter (fun y => .right y ∉ st₂.X),
                (s 0).weightB y = st₂.stored (.right y)) ∧
              (s 1).activeA = deadA k f ∧
              (s 1).activeB = (aliveB k f).filter (fun y => .right y ∉ st₂.X) ∧
              (∀ x ∈ deadA k f, (s 1).weightA x = 0) ∧
              (∀ y ∈ (aliveB k f).filter (fun y => .right y ∉ st₂.X),
                (s 1).weightB y = st₂.stored (.right y)) ∧
              (s 2).activeA = (aliveA k f).filter (fun x => .left x ∈ st.X) ∧
              (s 2).activeB = deadB k f ∧
              (∀ x ∈ (aliveA k f).filter (fun x => .left x ∈ st.X),
                (s 2).weightA x = st.stored (.left x)) ∧
              (∀ y ∈ deadB k f, (s 2).weightB y = 0) ∧
              (s 3).activeA = deadA k f ∧ (s 3).activeB = deadB k f ∧
              (∀ x ∈ deadA k f, (s 3).weightA x = 0) ∧ (∀ y ∈ deadB k f, (s 3).weightB y = 0))
            fun s hal => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [Function.update_self, bcpStep_insertA, hal.act0A, st₂, hw_eq, st₁]
                ext x; simp only [Finset.mem_insert, Finset.mem_filter, NetVertex.left.injEq]
                constructor
                · rintro (rfl | ⟨hxA, hxX⟩)
                  · exact ⟨haA, Or.inl rfl⟩
                  · exact ⟨hxA, Or.inr hxX⟩
                · rintro ⟨hxA, rfl | hxX⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxA, hxX⟩
              · simp only [Function.update_self, bcpStep_insertA, hal.act0B, st₂, hw_eq, st₁]
                ext y; simp
              · intro x hx
                simp only [Function.update_self, bcpStep_insertA, st₂, hw_eq, st₁] at hx ⊢
                by_cases hxa : x = a
                · subst hxa; simp
                · have hne : NetVertex.left (n := n) x ≠ .left a :=
                    fun h => hxa (NetVertex.left.inj h)
                  simp only [Function.update_of_ne hxa, Function.update_of_ne hne]
                  have hxOld : x ∈ (aliveA k f).filter (fun x => .left x ∈ st.X) := by
                    obtain ⟨hxA, hxX⟩ := Finset.mem_filter.mp hx
                    refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
                    rcases Finset.mem_insert.mp hxX with hEq | hOld
                    · exact absurd (NetVertex.left.inj hEq) hxa
                    · exact hOld
                  exact hal.wt0A x hxOld
              · intro y hy
                simp only [Function.update_self, bcpStep_insertA, st₂, hw_eq, st₁] at hy ⊢
                have hyOld : y ∈ (aliveB k f).filter (fun y => .right y ∉ st.X) := by
                  simpa using hy
                rw [Function.update_of_ne (by simp)]
                exact hal.wt0B y hyOld
              · simp [hal.act1A]
              · simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0), hal.act1B, st₂,
                  hw_eq, st₁]; ext y; simp
              · intro x hx; simp [hal.wt1A x hx]
              · intro y hy
                simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0), st₂, hw_eq,
                  st₁] at hy ⊢
                rw [Function.update_of_ne (by simp)]
                exact hal.wt1B y (by simpa using hy)
              · simp [hal.act2A]
              · simp [hal.act2B]
              · intro x hx; simp [hal.wt2A x hx]
              · intro y hy; simp [hal.wt2B y hy]
              · simp [hal.act3A]
              · simp [hal.act3B]
              · intro x hx; simp [hal.wt3A x hx]
              · intro y hy; simp [hal.wt3B y hy]
          have hupd2 := costHoare_bcpCall (c := c) bcpCharge hB 2 (BcpOp.insertA a newStored)
            (pre := fun s =>
              (s 0).activeA = (aliveA k f).filter (fun x => .left x ∈ st₂.X) ∧
              (s 0).activeB = (aliveB k f).filter (fun y => .right y ∉ st₂.X) ∧
              (∀ x ∈ (aliveA k f).filter (fun x => .left x ∈ st₂.X),
                (s 0).weightA x = st₂.stored (.left x)) ∧
              (∀ y ∈ (aliveB k f).filter (fun y => .right y ∉ st₂.X),
                (s 0).weightB y = st₂.stored (.right y)) ∧
              (s 1).activeA = deadA k f ∧
              (s 1).activeB = (aliveB k f).filter (fun y => .right y ∉ st₂.X) ∧
              (∀ x ∈ deadA k f, (s 1).weightA x = 0) ∧
              (∀ y ∈ (aliveB k f).filter (fun y => .right y ∉ st₂.X),
                (s 1).weightB y = st₂.stored (.right y)) ∧
              (s 2).activeA = (aliveA k f).filter (fun x => .left x ∈ st.X) ∧
              (s 2).activeB = deadB k f ∧
              (∀ x ∈ (aliveA k f).filter (fun x => .left x ∈ st.X),
                (s 2).weightA x = st.stored (.left x)) ∧
              (∀ y ∈ deadB k f, (s 2).weightB y = 0) ∧
              (s 3).activeA = deadA k f ∧ (s 3).activeB = deadB k f ∧
              (∀ x ∈ deadA k f, (s 3).weightA x = 0) ∧ (∀ y ∈ deadB k f, (s 3).weightB y = 0))
            (post := fun _ s => RefineSearchBcpAligned k f st₂ s)
            fun s hs => by
              rcases hs with ⟨h0A, h0B, hw0A, hw0B, h1A, h1B, hw1A, hw1B,
                h2A, h2B, hw2A, hw2B, h3A, h3B, hw3A, hw3B⟩
              refine ⟨by simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)] using h0A,
                by simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)] using h0B,
                fun x hx => by
                  simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)] using hw0A x hx,
                fun y hy => by
                  simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)] using hw0B y hy,
                by simpa [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] using h1A,
                by simpa [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] using h1B,
                fun x hx => by
                  simpa [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] using hw1A x hx,
                fun y hy => by
                  simpa [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] using hw1B y hy,
                ?_, by simpa [Function.update_self, bcpStep_insertA] using h2B, ?_,
                fun y hy => by simpa [Function.update_self, bcpStep_insertA] using hw2B y hy,
                by simpa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] using h3A,
                by simpa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] using h3B,
                fun x hx => by
                  simpa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] using hw3A x hx,
                fun y hy => by
                  simpa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] using hw3B y hy⟩
              · simp only [Function.update_self, bcpStep_insertA, h2A, st₂, hw_eq, st₁]
                ext x; simp only [Finset.mem_insert, Finset.mem_filter, NetVertex.left.injEq]
                constructor
                · rintro (rfl | ⟨hxA, hxX⟩)
                  · exact ⟨haA, Or.inl rfl⟩
                  · exact ⟨hxA, Or.inr hxX⟩
                · rintro ⟨hxA, rfl | hxX⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxA, hxX⟩
              · intro x hx
                simp only [Function.update_self, bcpStep_insertA, st₂, hw_eq, st₁] at hx ⊢
                by_cases hxa : x = a
                · subst hxa; simp
                · have hne : NetVertex.left (n := n) x ≠ .left a :=
                    fun h => hxa (NetVertex.left.inj h)
                  simp only [Function.update_of_ne hxa, Function.update_of_ne hne]
                  have hxOld : x ∈ (aliveA k f).filter (fun x => .left x ∈ st.X) := by
                    obtain ⟨hxA, hxX⟩ := Finset.mem_filter.mp hx
                    refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
                    rcases Finset.mem_insert.mp hxX with hEq | hOld
                    · exact absurd (NetVertex.left.inj hEq) hxa
                    · exact hOld
                  exact hw2A x hxOld
          dsimp only
          exact hupd0.bind (fun _ => hupd2.bind (fun _ => hrec) (fun _ _ _ _ _ => le_rfl))
            (fun _ _ _ _ _ => by omega)
        | right b =>
          have hupd0 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.deleteB b)
            (pre := RefineSearchBcpAligned k f st)
            (post := fun _ s =>
              (s 0).activeA = (aliveA k f).filter (fun x => .left x ∈ st₂.X) ∧
              (s 0).activeB = (aliveB k f).filter (fun y => .right y ∉ st₂.X) ∧
              (∀ x ∈ (aliveA k f).filter (fun x => .left x ∈ st₂.X),
                (s 0).weightA x = st₂.stored (.left x)) ∧
              (∀ y ∈ (aliveB k f).filter (fun y => .right y ∉ st₂.X),
                (s 0).weightB y = st₂.stored (.right y)) ∧
              (s 1).activeA = deadA k f ∧
              (s 1).activeB = (aliveB k f).filter (fun y => .right y ∉ st.X) ∧
              (∀ x ∈ deadA k f, (s 1).weightA x = 0) ∧
              (∀ y ∈ (aliveB k f).filter (fun y => .right y ∉ st.X),
                (s 1).weightB y = st.stored (.right y)) ∧
              (s 2).activeA = (aliveA k f).filter (fun x => .left x ∈ st₂.X) ∧
              (s 2).activeB = deadB k f ∧
              (∀ x ∈ (aliveA k f).filter (fun x => .left x ∈ st₂.X),
                (s 2).weightA x = st₂.stored (.left x)) ∧
              (∀ y ∈ deadB k f, (s 2).weightB y = 0) ∧
              (s 3).activeA = deadA k f ∧ (s 3).activeB = deadB k f ∧
              (∀ x ∈ deadA k f, (s 3).weightA x = 0) ∧ (∀ y ∈ deadB k f, (s 3).weightB y = 0))
            fun s hal => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [Function.update_self, bcpStep_deleteB, hal.act0A, st₂, hw_eq, st₁]
                ext x; simp
              · simp only [Function.update_self, bcpStep_deleteB, hal.act0B, st₂, hw_eq, st₁]
                ext y; simp [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert]; tauto
              · intro x hx
                simp only [Function.update_self, bcpStep_deleteB, st₂, hw_eq, st₁] at hx ⊢
                rw [Function.update_of_ne (by simp)]
                exact hal.wt0A x (by simpa using hx)
              · intro y hy
                simp only [Function.update_self, bcpStep_deleteB, st₂, hw_eq, st₁] at hy ⊢
                obtain ⟨hyA, hyX⟩ := Finset.mem_filter.mp hy
                have hyb : y ≠ b := fun h => hyX (Finset.mem_insert.mpr (Or.inl (by rw [h])))
                have hne : NetVertex.right (r := r) y ≠ .right b :=
                  fun h => hyb (NetVertex.right.inj h)
                rw [Function.update_of_ne hne]
                exact hal.wt0B y
                  (Finset.mem_filter.mpr ⟨hyA, fun hm => hyX (Finset.mem_insert_of_mem hm)⟩)
              · simp [hal.act1A]
              · simp [hal.act1B]
              · intro x hx; simp [hal.wt1A x hx]
              · intro y hy; simp [hal.wt1B y hy]
              · simp only [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0), hal.act2A, st₂,
                  hw_eq, st₁]; ext x; simp
              · simp [hal.act2B]
              · intro x hx
                simp only [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0), st₂, hw_eq,
                  st₁] at hx ⊢
                rw [Function.update_of_ne (by simp)]
                exact hal.wt2A x (by simpa using hx)
              · intro y hy; simp [hal.wt2B y hy]
              · simp [hal.act3A]
              · simp [hal.act3B]
              · intro x hx; simp [hal.wt3A x hx]
              · intro y hy; simp [hal.wt3B y hy]
          have hupd1 := costHoare_bcpCall (c := c) bcpCharge hB 1 (BcpOp.deleteB b)
            (pre := fun s =>
              (s 0).activeA = (aliveA k f).filter (fun x => .left x ∈ st₂.X) ∧
              (s 0).activeB = (aliveB k f).filter (fun y => .right y ∉ st₂.X) ∧
              (∀ x ∈ (aliveA k f).filter (fun x => .left x ∈ st₂.X),
                (s 0).weightA x = st₂.stored (.left x)) ∧
              (∀ y ∈ (aliveB k f).filter (fun y => .right y ∉ st₂.X),
                (s 0).weightB y = st₂.stored (.right y)) ∧
              (s 1).activeA = deadA k f ∧
              (s 1).activeB = (aliveB k f).filter (fun y => .right y ∉ st.X) ∧
              (∀ x ∈ deadA k f, (s 1).weightA x = 0) ∧
              (∀ y ∈ (aliveB k f).filter (fun y => .right y ∉ st.X),
                (s 1).weightB y = st.stored (.right y)) ∧
              (s 2).activeA = (aliveA k f).filter (fun x => .left x ∈ st₂.X) ∧
              (s 2).activeB = deadB k f ∧
              (∀ x ∈ (aliveA k f).filter (fun x => .left x ∈ st₂.X),
                (s 2).weightA x = st₂.stored (.left x)) ∧
              (∀ y ∈ deadB k f, (s 2).weightB y = 0) ∧
              (s 3).activeA = deadA k f ∧ (s 3).activeB = deadB k f ∧
              (∀ x ∈ deadA k f, (s 3).weightA x = 0) ∧ (∀ y ∈ deadB k f, (s 3).weightB y = 0))
            (post := fun _ s => RefineSearchBcpAligned k f st₂ s)
            fun s hs => by
              rcases hs with ⟨h0A, h0B, hw0A, hw0B, h1A, h1B, hw1A, hw1B,
                h2A, h2B, hw2A, hw2B, h3A, h3B, hw3A, hw3B⟩
              refine ⟨by simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)] using h0A,
                by simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)] using h0B,
                fun x hx => by
                  simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)] using hw0A x hx,
                fun y hy => by
                  simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)] using hw0B y hy,
                by simpa [Function.update_self, bcpStep_deleteB] using h1A, ?_,
                fun x hx => by simpa [Function.update_self, bcpStep_deleteB] using hw1A x hx, ?_,
                by simpa [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] using h2A,
                by simpa [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] using h2B,
                fun x hx => by
                  simpa [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] using hw2A x hx,
                fun y hy => by
                  simpa [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] using hw2B y hy,
                by simpa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] using h3A,
                by simpa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] using h3B,
                fun x hx => by
                  simpa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] using hw3A x hx,
                fun y hy => by
                  simpa [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] using hw3B y hy⟩
              · simp only [Function.update_self, bcpStep_deleteB, h1B, st₂, hw_eq, st₁]
                ext y; simp [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert]; tauto
              · intro y hy
                simp only [Function.update_self, bcpStep_deleteB, st₂, hw_eq, st₁] at hy ⊢
                obtain ⟨hyA, hyX⟩ := Finset.mem_filter.mp hy
                have hyb : y ≠ b := fun h => hyX (Finset.mem_insert.mpr (Or.inl (by rw [h])))
                have hne : NetVertex.right (r := r) y ≠ .right b :=
                  fun h => hyb (NetVertex.right.inj h)
                rw [Function.update_of_ne hne]
                exact hw1B y
                  (Finset.mem_filter.mpr ⟨hyA, fun hm => hyX (Finset.mem_insert_of_mem hm)⟩)
          dsimp only
          exact hupd0.bind (fun _ => hupd1.bind (fun _ => hrec) (fun _ _ _ _ _ => le_rfl))
            (fun _ _ _ _ _ => by omega)
        | source =>
          dsimp only
          refine hrec.consequence (fun s hal => ?_) (fun _ _ h => h) (fun _ _ => by omega)
          refine ⟨by simpa [st₂, hw_eq, st₁] using hal.act0A,
            by simpa [st₂, hw_eq, st₁] using hal.act0B,
            fun x hx => by
              simp only [st₂, hw_eq, st₁] at hx ⊢
              rw [Function.update_of_ne (by simp)]; exact hal.wt0A x (by simpa using hx),
            fun y hy => by
              simp only [st₂, hw_eq, st₁] at hy ⊢
              rw [Function.update_of_ne (by simp)]; exact hal.wt0B y (by simpa using hy),
            hal.act1A, by simpa [st₂, hw_eq, st₁] using hal.act1B, hal.wt1A,
            fun y hy => by
              simp only [st₂, hw_eq, st₁] at hy ⊢
              rw [Function.update_of_ne (by simp)]; exact hal.wt1B y (by simpa using hy),
            by simpa [st₂, hw_eq, st₁] using hal.act2A, hal.act2B,
            fun x hx => by
              simp only [st₂, hw_eq, st₁] at hx ⊢
              rw [Function.update_of_ne (by simp)]; exact hal.wt2A x (by simpa using hx),
            hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩
        | sink =>
          dsimp only
          refine hrec.consequence (fun s hal => ?_) (fun _ _ h => h) (fun _ _ => by omega)
          refine ⟨by simpa [st₂, hw_eq, st₁] using hal.act0A,
            by simpa [st₂, hw_eq, st₁] using hal.act0B,
            fun x hx => by
              simp only [st₂, hw_eq, st₁] at hx ⊢
              rw [Function.update_of_ne (by simp)]; exact hal.wt0A x (by simpa using hx),
            fun y hy => by
              simp only [st₂, hw_eq, st₁] at hy ⊢
              rw [Function.update_of_ne (by simp)]; exact hal.wt0B y (by simpa using hy),
            hal.act1A, by simpa [st₂, hw_eq, st₁] using hal.act1B, hal.wt1A,
            fun y hy => by
              simp only [st₂, hw_eq, st₁] at hy ⊢
              rw [Function.update_of_ne (by simp)]; exact hal.wt1B y (by simpa using hy),
            by simpa [st₂, hw_eq, st₁] using hal.act2A, hal.act2B,
            fun x hx => by
              simp only [st₂, hw_eq, st₁] at hx ⊢
              rw [Function.update_of_ne (by simp)]; exact hal.wt2A x (by simpa using hx),
            hal.wt2B, hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩

/-- Full 4-BCP Hungarian search entry point: starts from `X = {v | IsExcess k f v}`, runs
`refineSearchLoop`, and rewinds all 4 BCPs back to `RefineBcpAligned`. -/
noncomputable def refineHungarianSearch (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f : IntPseudoflow r n) (π₀ : NetVertex r n → ℝ) :
    (multiBcpSpec (Fin 4) c).Client (NetVertex r n → ℝ) :=
  let X₀ := Finset.univ.filter fun v : NetVertex r n => decide (0 < imbalance k f v)
  let st₀ : RefineSearchState r n :=
    { X := X₀, stored := π₀, δ := 0, visitedA := [], visitedB := [] }
  refineSearchLoop c k θ f (aliveVerts k f \ X₀).card st₀

/-- **Correctness and `O(k * (B + log n))` Cost Bound for 4-BCP Hungarian Search**
(`main.tex:964-1122`). -/
theorem costHoare_refineHungarianSearch {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hkr : k ≤ r) (hkn : k ≤ n) {f : IntPseudoflow r n} (hunit : UnitDegreeInv f)
    (hexc_pos : 0 < totalExcess k f) (hexc_le : totalExcess k f ≤ 3 * k)
    {π₀ : NetVertex r n → ℝ} (hopt₀ : IsThetaOptimal c θ f π₀)
    (hdead₀ : DeadPotStrictInv k θ f π₀)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (RefineBcpAligned k f π₀)
      (refineHungarianSearch c k θ f π₀)
      (fun π₁ s =>
        IsThetaOptimal c θ f π₁ ∧
        DeadPotStrictInv k θ f π₁ ∧
        (∀ v, IsAlive k f v → π₀ v ≤ π₁ v) ∧
        (∀ v, IsDeficit k f v → π₁ v = π₀ v) ∧
        HasStrictAdmissibleAugPath c k f π₁ ∧
        (¬HasStrictAdmissibleAugPath c k f π₀ → ∀ v, IsExcess k f v → π₀ v + θ ≤ π₁ v) ∧
        RefineBcpAligned k f π₁ s)
      (fun _ =>
        (30 * k + 2) * (8 * B + (Nat.log 2 (r + n + 2) + 1)) + 6 * k * B) := by
  unfold refineHungarianSearch
  let X₀ := Finset.univ.filter fun v : NetVertex r n => decide (0 < imbalance k f v)
  let st₀ : RefineSearchState r n :=
    { X := X₀, stored := π₀, δ := 0, visitedA := [], visitedB := [] }
  have hpot₀ : st₀.truePot k θ f = π₀ := by
    ext v
    cases v with
    | source => simp [st₀, RefineSearchState.truePot_source]
    | sink => simp [st₀, RefineSearchState.truePot_sink]
    | left a =>
      by_cases ha : a ∈ deadA k f
      · simp [st₀, RefineSearchState.truePot_left_eq, RefineSearchState.truePot_source, ha,
          hdead₀.1 a ha]
      · simp [st₀, RefineSearchState.truePot_left_eq, ha]
    | right b =>
      by_cases hb : b ∈ deadB k f
      · simp [st₀, RefineSearchState.truePot_right_eq, RefineSearchState.truePot_sink, hb,
          hdead₀.2 b hb]
      · simp [st₀, RefineSearchState.truePot_right_eq, hb]
  have hinv₀ : RefineSearchInv c k θ f π₀ st₀ := by
    refine ⟨hpot₀ ▸ hopt₀, le_rfl, Or.inl rfl, fun v _ => by rw [hpot₀],
      fun v _ => by rw [hpot₀]; simp [st₀],
      fun v _ _ => by rw [hpot₀],
      fun v hv => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hv⟩,
        by rw [hpot₀]; simp [st₀]⟩,
      fun v hv hm => by
        have hpos : 0 < imbalance k f v := by simpa [st₀, X₀] using hm
        exact absurd hpos (not_lt.mpr (le_of_lt hv)),
      fun v hv => (mem_aliveVerts_iff k f v).mpr
        (isAlive_of_isExcess (by simpa [st₀, X₀, isExcess_iff] using hv)),
      fun a b hfab haX => by
        exfalso
        have hpos : 0 < imbalance k f (.left a) := by simpa [st₀, X₀] using haX
        rw [imbalance_left] at hpos
        have hcard : 1 ≤ (Finset.univ.filter fun y : Fin n => f (.bip a y) = true).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab⟩⟩
        cases f (.srcToLeft a) <;> simp [flowVal_eq_ite] at hpos <;> omega,
      fun v hv => ⟨v, by simpa [st₀, X₀, isExcess_iff] using hv, .refl⟩,
      fun a => by simp [st₀, X₀, isExcess_iff], List.nodup_nil,
      fun b => by simp [st₀, X₀, isExcess_iff], List.nodup_nil⟩
  have hal_imp : ∀ s, RefineBcpAligned k f π₀ s → RefineSearchBcpAligned k f st₀ s := by
    intro s hal
    have hA : (aliveA k f).filter (fun a => .left a ∈ st₀.X) = excA k f := by
      ext a
      simp only [Finset.mem_filter, st₀, X₀, Finset.mem_univ, true_and, decide_eq_true_eq,
        mem_excA_iff, isExcess_iff]
      exact ⟨fun h => h.2, fun h => ⟨(mem_aliveA_iff k f a).mpr (isAlive_of_isExcess h), h⟩⟩
    have hB' : (aliveB k f).filter (fun b => .right b ∉ st₀.X) = aliveB k f \ excB k f := by
      ext b
      simp [Finset.mem_filter, Finset.mem_sdiff, st₀, X₀, mem_excB_iff, isExcess_iff]
    exact ⟨hal.act0A.trans hA.symm, hal.act0B.trans hB'.symm,
      fun a ha => hal.wt0A a (hA ▸ ha), fun b hb => hal.wt0B b (hB' ▸ hb),
      hal.act1A, hal.act1B.trans hB'.symm, hal.wt1A, fun b hb => hal.wt1B b (hB' ▸ hb),
      hal.act2A.trans hA.symm, hal.act2B, fun a ha => hal.wt2A a (hA ▸ ha), hal.wt2B,
      hal.act3A, hal.act3B, hal.wt3A, hal.wt3B⟩
  have hloop := costHoare_refineSearchLoop hθ hkr hkn hunit hexc_pos hdead₀ bcpCharge hB
    (aliveVerts k f \ X₀).card st₀ hinv₀ le_rfl
  refine hloop.consequence hal_imp (fun _ _ h => h) fun _ _ => ?_
  have hal_card : (aliveVerts k f).card ≤ 30 * k + 2 := card_aliveVerts_le hexc_le
  have hsdiff_le : (aliveVerts k f \ X₀).card ≤ 30 * k + 2 :=
    (Finset.card_le_card Finset.sdiff_subset).trans hal_card
  have hexcA_le : (excA k f).card ≤ 3 * k := (card_excA_le k f).trans hexc_le
  have h1 : (aliveVerts k f \ X₀).card * (6 * B + (Nat.log 2 (r + n + 2) + 1)) ≤
      (30 * k + 2) * (6 * B + (Nat.log 2 (r + n + 2) + 1)) :=
    Nat.mul_le_mul_right _ hsdiff_le
  have h2 : 2 * B * ((aliveVerts k f).card + (excA k f).card) ≤
      2 * B * ((30 * k + 2) + 3 * k) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add hal_card hexcA_le)
  have h3 : (30 * k + 2) * (6 * B + (Nat.log 2 (r + n + 2) + 1)) +
      2 * B * ((30 * k + 2) + 3 * k) =
      (30 * k + 2) * (8 * B + (Nat.log 2 (r + n + 2) + 1)) + 6 * k * B := by ring
  omega

end

end Papers.arxiv_1903_09358
