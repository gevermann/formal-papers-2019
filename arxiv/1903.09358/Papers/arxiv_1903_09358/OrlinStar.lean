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

public import Papers.arxiv_1903_09358.OrlinStarBcp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Star-BCP Hungarian Search Driver and Lemma 4.2 (Section 4.2)

Implements the `≤ r + 1`-step star-BCP Hungarian search `starSearch` with priority relaxation of
`F = F_C ∪ orlinSupp f` and rewinding (`main.tex:1260-1288`), proving **Lemma 4.2**.

## Main definitions

* `starSearchBcpBudget`: exact BCP-operation budget for one search + rewind.
* `StarSearchOut`, `starSearchLoop`, `starSearch`: star-BCP Hungarian search driver.

## Main results

* `costHoare_starSearch`: exact `CostHoare` specification of `starSearch`.
* `lemma_orlin_search_time` (**Lemma 4.2**, `main.tex:1285-1288`): when `r ≤ √n`, `starSearch`
  terminates within `r + 1 = O(r)` steps and runs in `O(r √n polylog n)` time.
-/

namespace Papers.arxiv_1903_09358

open Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Star-BCP Hungarian Search Driver and Lemma 4.2 -/

/-- Exact BCP-operation budget of one `starSearch` (including setup, `≤ r + 1` query steps, and
rewind) for any `r, n : ℕ`. -/
@[expose] def starSearchBcpBudget (r n : ℕ) : ℕ :=
  (r + 1) * (r + 3) + 2 * (r * (r + 3 + 2 * starThresh n) + r)

theorem starSearchBcpBudget_le_of_le_sqrt {r n : ℕ} (hr : r ≤ Nat.sqrt n) :
    starSearchBcpBudget r n ≤ 17 * (r + 1) * (Nat.sqrt n + 1) := by
  unfold starSearchBcpBudget; rw [starThresh_eq]
  nlinarith

/-- Output record of `starSearch`. -/
structure StarSearchOut (r n : ℕ) where
  /-- Final visited set `X_bcp` loaded in the BCPs (rewound before returning). -/
  X_bcp : Finset (Fin r ⊕ Fin n)
  /-- Final reached set `X_res` containing an active deficit supernode. -/
  X_res : Finset (Fin r ⊕ Fin n)
  /-- Newly added forward admissible tree edges. -/
  E_new : Finset (Fin r × Fin n)
  /-- Updated dual potentials on `A`. -/
  πA : Fin r → ℝ
  /-- Updated dual potentials on `B`. -/
  πB : Fin n → ℝ
  /-- Updated global shift for dead demand vertices. -/
  globalShift : ℝ
  /-- Updated lazy per-heavy-star potential offsets. -/
  heavyShift : Fin r → ℝ
  /-- Number of query/augmentation steps taken (`≤ r + 1`). -/
  steps : ℕ

/-- Inner loop of the star-BCP Hungarian search with fuel `fuel`. Returns `(X_bcp, X_res, E_new,
πA, πB, globalShift, shift, entryShift, steps)` with BCPs still loaded at `X_bcp`. -/
noncomputable def starSearchLoop (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
    (πA₀ : Fin r → ℝ) (isHeavy : Fin r → Bool) :
    ℕ →
    (Finset (Fin r ⊕ Fin n) × Finset (Fin r × Fin n) ×
      (Fin r → ℝ) × (Fin n → ℝ) × ℝ × ℝ × (Fin r ⊕ Fin n → ℝ) × ℕ) →
    (multiBcpSpec (Fin (r + 3)) c).Client
      (Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r × Fin n) ×
        (Fin r → ℝ) × (Fin n → ℝ) × ℝ × ℝ × (Fin r ⊕ Fin n → ℝ) × ℕ)
  | 0, (X, E_new, πA, πB, gShift, shift, entryShift, steps) =>
    pure (X, X, E_new, πA, πB, gShift, shift, entryShift, steps)
  | fuel + 1, (X, E_new, πA, πB, gShift, shift, entryShift, steps) =>
    if ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X then
      pure (X, X, E_new, πA, πB, gShift, shift, entryShift, steps)
    else do
      let res ← queryMultiIdxs c πA πB (queryStarIdxs isHeavy (searchXA X))
      match res with
      | none => pure (X, X, E_new, πA, πB, gShift, shift, entryShift, steps)
      | some (a₀, b₀) =>
        let δ := c (a₀, b₀) - πA a₀ + πB b₀
        let πA' := fun a => if a ∈ searchXA X then πA a + δ else πA a
        let πB' := fun b => if b ∈ searchXB X ∨ b ∉ orlinAliveB sd Δ then πB b + δ else πB b
        let shift' := shift + δ
        let F := F_C ∪ orlinSupp f
        let C := bipComp F (.inr b₀)
        let X' := X ∪ C
        let E_new' := insert (a₀, b₀) E_new
        let entryShift' := fun v => if v ∈ C then shift' else entryShift v
        if ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X' then
          pure (X, X', E_new', πA', πB', gShift + δ, shift', entryShift', steps + 1)
        else do
          runMultiOps (addCompOps F isHeavy πA₀ shift' C)
          starSearchLoop c sd F_C f Δ πA₀ isHeavy fuel
            (X', E_new', πA', πB', gShift + δ, shift', entryShift', steps + 1)

/-- Loop invariant for `starSearchLoop`. -/
private structure LoopInv (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
    (πA₀ : Fin r → ℝ) (πB₀ : Fin n → ℝ)
    (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ)
    (X : Finset (Fin r ⊕ Fin n)) (E_new : Finset (Fin r × Fin n))
    (πA : Fin r → ℝ) (πB : Fin n → ℝ) (gShift shift : ℝ) (entryShift : Fin r ⊕ Fin n → ℝ)
    (st : Fin (r + 3) → BcpState r n) : Prop where
  search : OrlinSearchInv c sd F_C f Δ X E_new πA πB gShift
  bcp : StarSearchBcpAligned sd (F_C ∪ orlinSupp f) X πA₀ πB₀ Δ isHeavy heavyShift
    shift entryShift st
  potA_eq : ∀ a, πA a = if a ∈ searchXA X then πA₀ a + (shift - entryShift (.inl a)) else πA₀ a
  potB_eq : ∀ b, πB b =
    if b ∈ searchXB X then πB₀ b + (shift - entryShift (.inr b))
    else if b ∉ orlinAliveB sd Δ then πB₀ b + shift else πB₀ b
  iso_disj : ∀ b ∈ orlinAliveB sd Δ, bipDegB (F_C ∪ orlinSupp f) b = 0 → b ∉ searchXB X

private theorem costHoare_starSearchLoop {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ}
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    (hex : (activeExcessSuper sd F_C f Δ).Nonempty)
    (hdef : (activeDeficitSuper sd F_C f Δ).Nonempty)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (fuel : ℕ) (X : Finset (Fin r ⊕ Fin n)) (E_new : Finset (Fin r × Fin n))
      (πA : Fin r → ℝ) (πB : Fin n → ℝ) (gShift shift : ℝ)
      (entryShift : Fin r ⊕ Fin n → ℝ) (steps : ℕ),
      r - (searchXA X).card < fuel →
      (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
        (LoopInv c sd F_C f Δ πA₀ πB₀ isHeavy heavyShift X E_new πA πB gShift shift entryShift)
        (starSearchLoop c sd F_C f Δ πA₀ isHeavy fuel
          (X, E_new, πA, πB, gShift, shift, entryShift, steps))
        (fun out st' =>
          let (X_bcp, X_res, E_res, πA', πB', gShift', shift', entryShift', steps') := out
          OrlinSearchInv c sd F_C f Δ X_res E_res πA' πB' gShift' ∧
          (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X_res) ∧
          StarSearchBcpAligned sd (F_C ∪ orlinSupp f) X_bcp πA₀ πB₀ Δ isHeavy heavyShift
            shift' entryShift' st' ∧
          (∀ u ∈ X_bcp, ∀ v, (bipGraph (F_C ∪ orlinSupp f)).Adj u v → v ∈ X_bcp) ∧
          (∀ b ∈ orlinAliveB sd Δ, bipDegB (F_C ∪ orlinSupp f) b = 0 → b ∉ searchXB X_bcp) ∧
          (∀ b, πB' b =
            if b ∈ searchXB X_bcp then πB₀ b + (shift' - entryShift' (.inr b))
            else if b ∉ orlinAliveB sd Δ then πB₀ b + shift' else πB₀ b) ∧
          steps' ≤ steps + (r - (searchXA X).card) + 1)
        (fun _ => B * (((r - (searchXA X).card) + 1) * (r + 3) +
          (r - (searchXA X).card) * (r + 3 + 2 * starThresh n) +
          (bipMulti (F_C ∪ orlinSupp f) \ searchXB X).card)) := by
  classical
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro X E_new πA πB gShift shift entryShift steps hfuel
    unfold starSearchLoop
    split_ifs with hhit
    · refine StateTransitionSpec.CostHoare.consequence (budget := fun _ => 0) ?_
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      exact StateTransitionSpec.CostHoare.pure _ fun st hinv =>
        ⟨hinv.search, hhit, hinv.bcp, hinv.search.X_closed_F, hinv.iso_disj, hinv.potB_eq,
          by omega⟩
    · set F := F_C ∪ orlinSupp f
      -- Establish the query invariant for `s₀` satisfying `LoopInv`.
      refine (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mpr ?_
      -- Use `StateTransitionSpec.CostHoare` via `costHoare_and_left` by fixing `s₀`.
      rw [← StateTransitionSpec.costHoare_iff_ofFn]
      suffices hfix : ∀ s₀ : Fin (r + 3) → BcpState r n,
          LoopInv c sd F_C f Δ πA₀ πB₀ isHeavy heavyShift X E_new πA πB gShift shift entryShift s₀ →
          (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
            (do
              let res ← queryMultiIdxs c πA πB (queryStarIdxs isHeavy (searchXA X))
              match res with
              | none => pure (X, X, E_new, πA, πB, gShift, shift, entryShift, steps)
              | some (a₀, b₀) =>
                let δ := c (a₀, b₀) - πA a₀ + πB b₀
                let πA' := fun a => if a ∈ searchXA X then πA a + δ else πA a
                let πB' := fun b => if b ∈ searchXB X ∨ b ∉ orlinAliveB sd Δ then πB b + δ else πB b
                let shift' := shift + δ
                let C := bipComp F (.inr b₀)
                let X' := X ∪ C
                let E_new' := insert (a₀, b₀) E_new
                let entryShift' := fun v => if v ∈ C then shift' else entryShift v
                if ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X' then
                  pure (X, X', E_new', πA', πB', gShift + δ, shift', entryShift', steps + 1)
                else do
                  runMultiOps (addCompOps F isHeavy πA₀ shift' C)
                  starSearchLoop c sd F_C f Δ πA₀ isHeavy fuel
                    (X', E_new', πA', πB', gShift + δ, shift', entryShift', steps + 1))
            (fun out st' =>
              let (X_bcp, X_res, E_res, πA', πB', gShift', shift', entryShift', steps') := out
              OrlinSearchInv c sd F_C f Δ X_res E_res πA' πB' gShift' ∧
              (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X_res) ∧
              StarSearchBcpAligned sd F X_bcp πA₀ πB₀ Δ isHeavy heavyShift
                shift' entryShift' st' ∧
              (∀ u ∈ X_bcp, ∀ v, (bipGraph F).Adj u v → v ∈ X_bcp) ∧
              (∀ b ∈ orlinAliveB sd Δ, bipDegB F b = 0 → b ∉ searchXB X_bcp) ∧
              (∀ b, πB' b =
                if b ∈ searchXB X_bcp then πB₀ b + (shift' - entryShift' (.inr b))
                else if b ∉ orlinAliveB sd Δ then πB₀ b + shift' else πB₀ b) ∧
              steps' ≤ steps + (r - (searchXA X).card) + 1)
            (fun _ => B * (((r - (searchXA X).card) + 1) * (r + 3) +
              (r - (searchXA X).card) * (r + 3 + 2 * starThresh n) +
              (bipMulti F \ searchXB X).card)) by
        rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
        refine ⟨fun s₀ hs₀ => ?_, fun s₀ hs₀ => ?_⟩
        · have hh := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hfix s₀ hs₀)
          exact (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hh.1 s₀ rfl
        · exact ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hfix s₀ hs₀)).2 s₀ rfl
      intro s₀ hinv
      have hstar_edge : ∀ a : Fin r, ∀ b ∈ bipStarOf F a, (a, b) ∈ F := fun a b hb =>
        (mem_bipStarOf.mp hb).2
      have hstar_iff_X : ∀ a : Fin r, ∀ b ∈ bipStarOf F a, a ∈ searchXA X ↔ b ∈ searchXB X :=
        fun a b hb =>
          ⟨fun ha => mem_searchXB.mpr (hinv.search.X_closed_F _ (mem_searchXA.mp ha) _
              (bipGraph_adj_inl_inr.mpr (hstar_edge a b hb))),
           fun hbX => mem_searchXA.mpr (hinv.search.X_closed_F _ (mem_searchXB.mp hbX) _
              (bipGraph_adj_inr_inl.mpr (hstar_edge a b hb)))⟩
      have hF_alive_deg : ∀ b : Fin n, 1 ≤ bipDegB F b → b ∈ orlinAliveB sd Δ := fun b hdeg => by
        rw [bipDegB_eq_card] at hdeg
        have hpos : (Finset.univ.filter fun a : Fin r => (a, b) ∈ F).Nonempty :=
          Finset.card_pos.mp hdeg
        obtain ⟨a, ha⟩ := hpos
        exact hinv.search.state.alive_supp (a, b) (Finset.mem_filter.mp ha).2
      -- Every queried index has `activeA = searchXA X`, `activeB ⊆ orlinAliveB sd Δ \ searchXB X`,
      -- and agrees with `(πA, πB)` up to an additive offset!
      have hq_activeA : ∀ idx ∈ queryStarIdxs isHeavy (searchXA X),
          (s₀ idx).activeA = searchXA X := by
        intro idx hidx
        rw [hinv.bcp.active_A idx]
        rcases mem_queryStarIdxs.mp hidx with rfl | rfl | rfl | ⟨a, ha, _, rfl⟩
        · simp
        · simp
        · simp
        · have hc : idxHeavy a = idxIso r ∨ idxHeavy a = idxMulti r ∨ idxHeavy a = idxLight r ∨
              ∃ x : Fin r, isHeavy x = true ∧ idxHeavy a = idxHeavy x :=
            Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
          simp only [hc, ↓reduceIte]
      have hq_subB : ∀ idx ∈ queryStarIdxs isHeavy (searchXA X),
          (s₀ idx).activeB ⊆ orlinAliveB sd Δ \ searchXB X := by
        intro idx hidx b hb
        rcases mem_queryStarIdxs.mp hidx with rfl | rfl | rfl | ⟨a, ha, hna, rfl⟩
        · rw [hinv.bcp.iso_B] at hb
          have ⟨hbal, hdeg0⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_sdiff.mpr ⟨hbal, hinv.iso_disj b hbal hdeg0⟩
        · rw [hinv.bcp.multi_B] at hb
          have ⟨hbM, hbN⟩ := Finset.mem_sdiff.mp hb
          have hbal : b ∈ orlinAliveB sd Δ :=
            hF_alive_deg b (le_trans (by decide) (mem_bipMulti.mp hbM))
          exact Finset.mem_sdiff.mpr ⟨hbal, hbN⟩
        · rw [hinv.bcp.light_B] at hb
          obtain ⟨_, a, _, hna, hba⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_sdiff.mpr ⟨hinv.search.state.alive_supp (a, b) (hstar_edge a b hba),
            fun hbX => hna ((hstar_iff_X a b hba).mpr hbX)⟩
        · rw [hinv.bcp.heavy_B a] at hb
          simp only [ha, ↓reduceIte] at hb
          exact Finset.mem_sdiff.mpr ⟨hinv.search.state.alive_supp (a, b) (hstar_edge a b hb),
            fun hbX => hna ((hstar_iff_X a b hb).mpr hbX)⟩
      have hq_cover : ∀ b ∈ orlinAliveB sd Δ \ searchXB X,
          ∃ idx ∈ queryStarIdxs isHeavy (searchXA X), b ∈ (s₀ idx).activeB := by
        intro b hb
        have ⟨hbal, hbN⟩ := Finset.mem_sdiff.mp hb
        by_cases h0 : bipDegB F b = 0
        · refine ⟨idxIso r, mem_queryStarIdxs.mpr (Or.inl rfl), ?_⟩
          rw [hinv.bcp.iso_B]; exact Finset.mem_filter.mpr ⟨hbal, h0⟩
        · by_cases h2 : 2 ≤ bipDegB F b
          · refine ⟨idxMulti r, mem_queryStarIdxs.mpr (Or.inr (Or.inl rfl)), ?_⟩
            rw [hinv.bcp.multi_B]
            exact Finset.mem_sdiff.mpr ⟨mem_bipMulti.mpr h2, hbN⟩
          · have h1 : bipDegB F b = 1 := by omega
            have hbS : b ∈ bipStarAll F := mem_bipStarAll.mpr h1
            obtain ⟨a, hba, _⟩ := existsUnique_mem_bipStarOf hbS
            have hna : a ∉ searchXA X := fun haX => hbN ((hstar_iff_X a b hba).mp haX)
            cases hH : isHeavy a
            · refine ⟨idxLight r, mem_queryStarIdxs.mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
              rw [hinv.bcp.light_B]
              exact Finset.mem_filter.mpr ⟨hbS, a, hH, hna, hba⟩
            · refine ⟨idxHeavy a,
                mem_queryStarIdxs.mpr (Or.inr (Or.inr (Or.inr ⟨a, hH, hna, rfl⟩))), ?_⟩
              rw [hinv.bcp.heavy_B a]; simp only [hH, ↓reduceIte]; exact hba
      have hoff : ∀ idx ∈ queryStarIdxs isHeavy (searchXA X),
          ∃ off : ℝ, ∀ a ∈ (s₀ idx).activeA, ∀ b ∈ (s₀ idx).activeB,
            c (a, b) - πA a + πB b = bcpPairCost c (s₀ idx).weightA (s₀ idx).weightB a b + off := by
        intro idx hidx
        have hA_eq := hq_activeA idx hidx
        have hsub := hq_subB idx hidx
        rcases mem_queryStarIdxs.mp hidx with rfl | rfl | rfl | ⟨a', ha', _, rfl⟩
        · refine ⟨-shift, fun a ha b hb => ?_⟩
          have haX : a ∈ searchXA X := hA_eq ▸ ha
          have ⟨hbal, hbN⟩ := Finset.mem_sdiff.mp (hsub hb)
          rw [hinv.potA_eq a, hinv.potB_eq b, bcpPairCost_eq, hinv.bcp.active_wA _ a ha,
            hinv.bcp.iso_wB b hb]
          simp only [haX, hbN, hbal, not_true_eq_false, ↓reduceIte]; ring
        · refine ⟨-shift, fun a ha b hb => ?_⟩
          have haX : a ∈ searchXA X := hA_eq ▸ ha
          have ⟨hbal, hbN⟩ := Finset.mem_sdiff.mp (hsub hb)
          rw [hinv.potA_eq a, hinv.potB_eq b, bcpPairCost_eq, hinv.bcp.active_wA _ a ha,
            hinv.bcp.multi_wB b hb]
          simp only [haX, hbN, hbal, not_true_eq_false, ↓reduceIte]; ring
        · refine ⟨-shift, fun a ha b hb => ?_⟩
          have haX : a ∈ searchXA X := hA_eq ▸ ha
          have ⟨hbal, hbN⟩ := Finset.mem_sdiff.mp (hsub hb)
          rw [hinv.potA_eq a, hinv.potB_eq b, bcpPairCost_eq, hinv.bcp.active_wA _ a ha,
            hinv.bcp.light_wB b hb]
          simp only [haX, hbN, hbal, not_true_eq_false, ↓reduceIte]; ring
        · refine ⟨heavyShift a' - shift, fun a ha b hb => ?_⟩
          have haX : a ∈ searchXA X := hA_eq ▸ ha
          have ⟨hbal, hbN⟩ := Finset.mem_sdiff.mp (hsub hb)
          rw [hinv.potA_eq a, hinv.potB_eq b, bcpPairCost_eq, hinv.bcp.active_wA _ a ha,
            ← hinv.bcp.heavy_wB a' b hb]
          simp only [haX, hbN, hbal, not_true_eq_false, ↓reduceIte]; ring
      have hq := costHoare_queryMultiIdxs (c := c) πA πB bcpCharge hB
        (queryStarIdxs isHeavy (searchXA X)) s₀ hoff
      have hq_len : (queryStarIdxs isHeavy (searchXA X)).length ≤ r + 3 :=
        length_queryStarIdxs_le isHeavy (searchXA X)
      -- Both `searchXA X` and `orlinAliveB sd Δ \ searchXB X` are nonempty, so `res ≠ none`.
      have hXA_ne : (searchXA X).Nonempty := searchXA_nonempty_of_excess hinv.search hex
      have hdef_disj : ∃ zT ∈ activeDeficitSuper sd F_C f Δ, Disjoint zT X := by
        obtain ⟨zT, hzT⟩ := hdef
        refine ⟨zT, hzT, Finset.disjoint_left.mpr fun v hvz hvX => hhit ⟨zT, hzT, v, hvz, hvX⟩⟩
      have hB_ne : (orlinAliveB sd Δ \ searchXB X).Nonempty :=
        aliveB_sdiff_searchXB_nonempty_of_deficit hinv.search hdef_disj
      refine hq.bind (next := fun _ _ =>
        B * ((r - (searchXA X).card) * (r + 3) +
          (r - (searchXA X).card) * (r + 3 + 2 * starThresh n) +
          (bipMulti F \ searchXB X).card)) (fun res => ?_) ?_
      · cases res with
        | none =>
          -- Impossible branch: prove vacuously from precondition!
          refine StateTransitionSpec.CostHoare.consequence (budget := fun _ => 0) ?_
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
          exact StateTransitionSpec.CostHoare.pure _ fun st ⟨_, hnone⟩ => by
            obtain ⟨b, hb⟩ := hB_ne
            obtain ⟨idx, hidx, hb_in⟩ := hq_cover b hb
            rcases hnone idx hidx with hA0 | hB0
            · rw [hq_activeA idx hidx] at hA0
              obtain ⟨a, ha⟩ := hXA_ne; simp [hA0] at ha
            · simp [hB0] at hb_in
        | some ab =>
          rcases ab with ⟨a₀, b₀⟩
          refine (costHoare_and_left (Q :=
            (∃ idx ∈ queryStarIdxs isHeavy (searchXA X),
              a₀ ∈ (s₀ idx).activeA ∧ b₀ ∈ (s₀ idx).activeB) ∧
            ∀ idx ∈ queryStarIdxs isHeavy (searchXA X),
              ∀ a ∈ (s₀ idx).activeA, ∀ b ∈ (s₀ idx).activeB,
                c (a₀, b₀) - πA a₀ + πB b₀ ≤ c (a, b) - πA a + πB b) fun hspec => ?_).consequence
            (fun st ⟨hst, hsp⟩ => ⟨hsp, hst⟩) (fun _ _ ⟨_, h⟩ => h) (fun _ _ => le_rfl)
          obtain ⟨⟨idx₀, hidx₀, ha₀_in, hb₀_in⟩, hmin_idx⟩ := hspec
          have ha₀ : a₀ ∈ searchXA X := hq_activeA idx₀ hidx₀ ▸ ha₀_in
          have hb₀ : b₀ ∈ orlinAliveB sd Δ \ searchXB X := hq_subB idx₀ hidx₀ hb₀_in
          have hmin : ∀ a ∈ searchXA X, ∀ b ∈ orlinAliveB sd Δ \ searchXB X,
              c (a₀, b₀) - πA a₀ + πB b₀ ≤ c (a, b) - πA a + πB b := by
            intro a ha b hb
            obtain ⟨idx, hidx, hb_in⟩ := hq_cover b hb
            exact hmin_idx idx hidx a (hq_activeA idx hidx ▸ ha) b hb_in
          obtain ⟨hδ, hsearch'⟩ := orlinSearchInv_step hinv.search ha₀ hb₀ hmin
          set δ := c (a₀, b₀) - πA a₀ + πB b₀
          set πA' : Fin r → ℝ := fun a => if a ∈ searchXA X then πA a + δ else πA a
          set πB' : Fin n → ℝ :=
            fun b => if b ∈ searchXB X ∨ b ∉ orlinAliveB sd Δ then πB b + δ else πB b
          set shift' := shift + δ
          set C := bipComp F (.inr b₀)
          set X' := X ∪ C
          set E_new' := insert (a₀, b₀) E_new
          set entryShift' : Fin r ⊕ Fin n → ℝ := fun v => if v ∈ C then shift' else entryShift v
          have hdisj_XC : Disjoint X C := by
            refine Finset.disjoint_left.mpr fun v hvX hvC => ?_
            have hb₀X : (.inr b₀ : Fin r ⊕ Fin n) ∈ X := by
              rcases (mem_bipComp.mp hvC).symm with ⟨w⟩
              suffices hstay : ∀ {u₁ u₂}, (bipGraph F).Walk u₁ u₂ → u₁ ∈ X → u₂ ∈ X from hstay w hvX
              intro u₁ u₂ p
              induction p with
              | nil => intro h; exact h
              | @cons x y _ hxy _ ihw => intro hx; exact ihw (hinv.search.X_closed_F x hx y hxy)
            exact (Finset.mem_sdiff.mp hb₀).2 (mem_searchXB.mpr hb₀X)
          have hpotB'_X : ∀ b, πB' b =
              if b ∈ searchXB X then πB₀ b + (shift' - entryShift' (.inr b))
              else if b ∉ orlinAliveB sd Δ then πB₀ b + shift' else πB₀ b := by
            intro b
            dsimp only [πB', shift', entryShift']
            rw [hinv.potB_eq b]
            by_cases hbX : b ∈ searchXB X
            · have hbnotC : (.inr b : Fin r ⊕ Fin n) ∉ C :=
                Finset.disjoint_left.mp hdisj_XC (mem_searchXB.mp hbX)
              simp only [hbX, true_or, hbnotC, ↓reduceIte]; ring
            · by_cases hbal : b ∈ orlinAliveB sd Δ
              · simp only [hbX, hbal, not_true_eq_false, or_self, ↓reduceIte]
              · simp only [hbX, hbal, not_false_eq_true, or_true, ↓reduceIte]; ring
          have hbcp_shift' : StarSearchBcpAligned sd F X πA₀ πB₀ Δ isHeavy heavyShift shift'
              entryShift' s₀ := by
            refine ⟨fun u hu v huv => ?_, hinv.bcp.active_A, fun idx a ha => ?_,
              hinv.bcp.iso_B, hinv.bcp.iso_wB, hinv.bcp.multi_B, hinv.bcp.multi_wB,
              hinv.bcp.light_B, hinv.bcp.light_wB, hinv.bcp.heavy_B, hinv.bcp.heavy_wB,
              hinv.bcp.heavy_lb, hinv.bcp.light_ub⟩
            · have huN : u ∉ C := Finset.disjoint_left.mp hdisj_XC hu
              have hvN : v ∉ C :=
                Finset.disjoint_left.mp hdisj_XC (hinv.search.X_closed_F u hu v huv)
              simp only [entryShift', huN, hvN, ↓reduceIte]
              exact hinv.bcp.entry_comp u hu v huv
            · have haX : a ∈ searchXA X := by
                rw [hinv.bcp.active_A idx] at ha
                split_ifs at ha
                · exact ha
                · simp at ha
              have haN : (.inl a : Fin r ⊕ Fin n) ∉ C :=
                Finset.disjoint_left.mp hdisj_XC (mem_searchXA.mp haX)
              simp only [entryShift', haN, ↓reduceIte]
              exact hinv.bcp.active_wA idx a ha
          dsimp only
          split_ifs with hhit'
          · refine StateTransitionSpec.CostHoare.consequence (budget := fun _ => 0) ?_
              (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
            exact StateTransitionSpec.CostHoare.pure _ fun st hst => by
              subst hst
              dsimp only
              exact ⟨hsearch', hhit', hbcp_shift', hinv.search.X_closed_F, hinv.iso_disj,
                hpotB'_X, by omega⟩
          · -- Did not hit an active deficit supernode: hence `bipDegB F b₀ ≥ 1`, so `searchXA C` is
            -- nonempty and disjoint from `searchXA X`!
            have hdeg_pos : 1 ≤ bipDegB F b₀ := by
              by_contra h0
              have hdeg0 : bipDegB F b₀ = 0 := by omega
              -- Then `{.inr b₀}` is an active deficit supernode in `X'`, contradicting `hhit'`!
              have hnoF : ∀ a : Fin r, (a, b₀) ∉ F := fun a hm => by
                have hpos : 0 < bipDegB F b₀ := by
                  rw [bipDegB_eq_card]
                  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
                omega
              have hsingC : bipComp F_C (.inr b₀) = {.inr b₀} := by
                ext w; simp only [Finset.mem_singleton]
                constructor
                · intro hw; rcases mem_bipComp.mp hw with ⟨p⟩
                  cases p with
                  | nil => rfl
                  | @cons _ y _ hby _ =>
                    rw [bipGraph_adj_iff_mem] at hby
                    rcases hby with ⟨_, _, h1, _, _⟩ | ⟨a, b', h1, rfl, hC⟩
                    · cases h1
                    · cases h1; exact absurd (Finset.mem_union_left _ hC) (hnoF a)
                · rintro rfl; exact mem_bipComp_self F_C (.inr b₀)
              have hdef_b0 : bipComp F_C (.inr b₀) ∈ activeDeficitSuper sd F_C f Δ := by
                rw [mem_activeDeficitSuper]
                refine ⟨bipComp_mem_bipComps F_C (.inr b₀), ?_⟩
                rw [hsingC, orlinSetImb_eq_sum, Finset.sum_singleton, orlinVertImb_inr]
                have hf0 : ∀ a : Fin r, f a b₀ = 0 := fun a => by
                  by_contra hne
                  have hpos : 0 < f a b₀ :=
                    lt_of_le_of_ne (hinv.search.state.nn_f a b₀) (Ne.symm hne)
                  exact hnoF a (Finset.mem_union_right _ (mem_orlinSupp.mpr hpos))
                simp only [hf0, Finset.sum_const_zero, add_zero]
                exact mem_aliveB.mp (Finset.mem_sdiff.mp hb₀).1
              exact hhit' ⟨bipComp F_C (.inr b₀), hdef_b0, .inr b₀, mem_bipComp_self _ _,
                Finset.mem_union_right _ (mem_bipComp_self F (.inr b₀))⟩
            have hC_cl : ∀ u ∈ C, ∀ v, (bipGraph F).Adj u v → v ∈ C := fun u hu v huv =>
              mem_bipComp.mpr ((mem_bipComp.mp hu).trans (SimpleGraph.Adj.reachable huv))
            have hXA_C_pos : 1 ≤ (searchXA C).card := by
              have hne : (Finset.univ.filter fun a : Fin r => (a, b₀) ∈ F).Nonempty := by
                rw [bipDegB_eq_card] at hdeg_pos; exact Finset.card_pos.mp hdeg_pos
              obtain ⟨a₁, ha₁⟩ := hne
              have ha₁_in : a₁ ∈ searchXA C := mem_searchXA.mpr
                (mem_bipComp.mpr (SimpleGraph.Adj.reachable
                  (bipGraph_adj_inr_inl.mpr (Finset.mem_filter.mp ha₁).2)))
              exact Finset.card_pos.mpr ⟨a₁, ha₁_in⟩
            have hdisj_XA : Disjoint (searchXA X) (searchXA C) :=
              Finset.disjoint_left.mpr fun a h1 h2 =>
                Finset.disjoint_left.mp hdisj_XC (mem_searchXA.mp h1) (mem_searchXA.mp h2)
            have hXA_union : searchXA X' = searchXA X ∪ searchXA C := by
              ext a; simp [X']
            have hXA_card : (searchXA X').card = (searchXA X).card + (searchXA C).card := by
              rw [hXA_union, Finset.card_union_of_disjoint hdisj_XA]
            have hXA'_le : (searchXA X').card ≤ r := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (searchXA X')
            have hfuel' : r - (searchXA X').card < fuel := by omega
            have hdisj_XB : Disjoint (searchXB X) (searchXB C) :=
              Finset.disjoint_left.mpr fun b h1 h2 =>
                Finset.disjoint_left.mp hdisj_XC (mem_searchXB.mp h1) (mem_searchXB.mp h2)
            have hXB_union : searchXB X' = searchXB X ∪ searchXB C := by
              ext b; simp [X']
            have hM_card : (bipMulti F \ searchXB X).card =
                (bipMulti F ∩ searchXB C).card + (bipMulti F \ searchXB X').card := by
              have hdisj_M : Disjoint (bipMulti F ∩ searchXB C) (bipMulti F \ searchXB X') :=
                Finset.disjoint_left.mpr fun b h1 h2 =>
                  (Finset.mem_sdiff.mp h2).2 (hXB_union ▸ Finset.mem_union_right _
                    (Finset.mem_inter.mp h1).2)
              have hunion_M : (bipMulti F ∩ searchXB C) ∪ (bipMulti F \ searchXB X') =
                  bipMulti F \ searchXB X := by
                ext b
                simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, hXB_union]
                constructor
                · rintro (⟨hM, hC⟩ | ⟨hM, hN⟩)
                  · exact ⟨hM, fun hX => Finset.disjoint_left.mp hdisj_XB hX hC⟩
                  · exact ⟨hM, fun hX => hN (Or.inl hX)⟩
                · rintro ⟨hM, hNX⟩
                  by_cases hC : b ∈ searchXB C
                  · exact Or.inl ⟨hM, hC⟩
                  · exact Or.inr ⟨hM, by tauto⟩
              rw [← hunion_M, Finset.card_union_of_disjoint hdisj_M]
            have hadd_len := length_addCompOps_le F isHeavy hinv.bcp.light_ub πA₀ shift' C
            have hadd := costHoare_runMultiOps (c := c) bcpCharge hB
              (addCompOps F isHeavy πA₀ shift' C) s₀
            have hrec := ih X' E_new' πA' πB' (gShift + δ) shift' entryShift' (steps + 1) hfuel'
            have hloop_inv' : LoopInv c sd F_C f Δ πA₀ πB₀ isHeavy heavyShift X' E_new' πA' πB'
                (gShift + δ) shift' entryShift'
                (applyMultiOps c (addCompOps F isHeavy πA₀ shift' C) s₀) := by
              refine ⟨hsearch', ?_, ?_, ?_, ?_⟩
              · change StarSearchBcpAligned sd F X' πA₀ πB₀ Δ isHeavy heavyShift shift'
                  (fun v => if v ∈ C then shift' else entryShift v)
                  (applyMultiOps c (addCompOps F isHeavy πA₀ shift' C) s₀)
                have hbase : StarSearchBcpAligned sd F X πA₀ πB₀ Δ isHeavy heavyShift shift'
                    entryShift s₀ :=
                  ⟨hinv.bcp.entry_comp, hinv.bcp.active_A, hinv.bcp.active_wA,
                    hinv.bcp.iso_B, hinv.bcp.iso_wB, hinv.bcp.multi_B, hinv.bcp.multi_wB,
                    hinv.bcp.light_B, hinv.bcp.light_wB, hinv.bcp.heavy_B, hinv.bcp.heavy_wB,
                    hinv.bcp.heavy_lb, hinv.bcp.light_ub⟩
                exact starSearchBcpAligned_addComp hbase hdisj_XC
                  hinv.search.X_closed_F hC_cl
              · intro a
                dsimp only [πA', shift', entryShift']
                rw [hinv.potA_eq a]
                by_cases haX : a ∈ searchXA X
                · have haC : (.inl a : Fin r ⊕ Fin n) ∉ C :=
                    Finset.disjoint_left.mp hdisj_XC (mem_searchXA.mp haX)
                  have haX' : a ∈ searchXA X' := hXA_union ▸ Finset.mem_union_left _ haX
                  simp only [haX, haX', haC, ↓reduceIte]; ring
                · by_cases haC : (.inl a : Fin r ⊕ Fin n) ∈ C
                  · have haX' : a ∈ searchXA X' :=
                      hXA_union ▸ Finset.mem_union_right _ (mem_searchXA.mpr haC)
                    simp only [haX, haX', haC, ↓reduceIte]; ring
                  · have haX' : a ∉ searchXA X' := by
                      rw [hXA_union]; simp [haX, mem_searchXA, haC]
                    simp only [haX, haX', ↓reduceIte]
              · intro b
                rw [hpotB'_X b]
                by_cases hbX : b ∈ searchXB X
                · have hbX' : b ∈ searchXB X' := hXB_union ▸ Finset.mem_union_left _ hbX
                  simp only [hbX, hbX', ↓reduceIte]
                · by_cases hbC : (.inr b : Fin r ⊕ Fin n) ∈ C
                  · have hbX' : b ∈ searchXB X' :=
                      hXB_union ▸ Finset.mem_union_right _ (mem_searchXB.mpr hbC)
                    have hbal : b ∈ orlinAliveB sd Δ := by
                      rcases mem_bipComp.mp hbC with ⟨w⟩
                      cases w with
                      | nil => exact (Finset.mem_sdiff.mp hb₀).1
                      | @cons _ y _ hby w' =>
                        -- Every vertex in `C` is incident to `F` since `bipDegB F b₀ ≥ 1`.
                        have hpos_b : ∃ a' : Fin r, (a', b) ∈ F := by
                          rcases (mem_bipComp.mp hbC).symm with ⟨w2⟩
                          cases w2 with
                          | nil =>
                            have hne :
                                (Finset.univ.filter fun a : Fin r => (a, b₀) ∈ F).Nonempty := by
                              rw [bipDegB_eq_card] at hdeg_pos; exact Finset.card_pos.mp hdeg_pos
                            obtain ⟨a', ha'⟩ := hne; exact ⟨a', (Finset.mem_filter.mp ha').2⟩
                          | @cons _ z _ hbz _ =>
                            rw [bipGraph_adj_iff_mem] at hbz
                            rcases hbz with ⟨_, _, h1, _, _⟩ | ⟨a', b', h1, _, hm⟩
                            · cases h1
                            · cases h1; exact ⟨a', hm⟩
                        obtain ⟨a', ha'⟩ := hpos_b
                        exact hinv.search.state.alive_supp (a', b) ha'
                    simp only [hbX, hbX', hbal, not_true_eq_false, entryShift', hbC, ↓reduceIte]
                    ring
                  · have hbX' : b ∉ searchXB X' := by
                      rw [hXB_union]; simp [hbX, mem_searchXB, hbC]
                    simp only [hbX, hbX', ↓reduceIte]
              · intro b hbal hdeg0 hbX'
                rw [hXB_union] at hbX'
                rcases Finset.mem_union.mp hbX' with hbX | hbC
                · exact hinv.iso_disj b hbal hdeg0 hbX
                · rcases (mem_bipComp.mp (mem_searchXB.mp hbC)).symm with ⟨w⟩
                  cases w with
                  | nil =>
                    change bipDegB F b₀ = 0 at hdeg0
                    omega
                  | @cons _ z _ hbz _ =>
                    rw [bipGraph_adj_iff_mem] at hbz
                    rcases hbz with ⟨_, _, h1, _, _⟩ | ⟨a', b', h1, _, hm⟩
                    · cases h1
                    · cases h1
                      have hpos : 0 < bipDegB F b := by
                        rw [bipDegB_eq_card]
                        exact Finset.card_pos.mpr
                          ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
                      change bipDegB F b = 0 at hdeg0
                      omega
            refine (hadd.bind (fun _ => hrec.consequence (fun st hst => hst ▸ hloop_inv')
              (fun out st' hout => ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2.1, hout.2.2.2.2.1,
                hout.2.2.2.2.2.1, by omega⟩)
              (fun _ _ => le_rfl)) fun _ _ _ _ _ => le_rfl).consequence
              (fun _ h => h) (fun _ _ h => h) fun _ _ => ?_
            -- Budget bound for `addCompOps + rec`:
            calc B * (addCompOps F isHeavy πA₀ shift' C).length +
                B * (((r - (searchXA X').card) + 1) * (r + 3) +
                  (r - (searchXA X').card) * (r + 3 + 2 * starThresh n) +
                  (bipMulti F \ searchXB X').card)
              _ ≤ B * ((searchXA C).card * (r + 3 + 2 * starThresh n) +
                    (bipMulti F ∩ searchXB C).card) +
                  B * (((r - (searchXA X').card) + 1) * (r + 3) +
                    (r - (searchXA X').card) * (r + 3 + 2 * starThresh n) +
                    (bipMulti F \ searchXB X').card) :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left B hadd_len) _
              _ = B * (((r - (searchXA X').card) + 1) * (r + 3) +
                    ((searchXA C).card + (r - (searchXA X').card)) * (r + 3 + 2 * starThresh n) +
                    ((bipMulti F ∩ searchXB C).card + (bipMulti F \ searchXB X').card)) := by ring
              _ ≤ B * ((r - (searchXA X).card) * (r + 3) +
                    (r - (searchXA X).card) * (r + 3 + 2 * starThresh n) +
                    (bipMulti F \ searchXB X).card) := by
                  refine Nat.mul_le_mul_left B ?_
                  rw [← hM_card]
                  have hsub1 : (r - (searchXA X').card) + 1 ≤ r - (searchXA X).card := by omega
                  have hsub2 : (searchXA C).card + (r - (searchXA X').card) =
                      r - (searchXA X).card := by omega
                  rw [hsub2]
                  exact Nat.add_le_add_right
                    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsub1) _) _
      · -- Outer bind budget combiner (`query + continuation`).
        intro _ _ _ _ _
        have h1 : B * (queryStarIdxs isHeavy (searchXA X)).length ≤ B * (r + 3) :=
          Nat.mul_le_mul_left B hq_len
        have halg : B * (r + 3) +
            B * ((r - (searchXA X).card) * (r + 3) +
              (r - (searchXA X).card) * (r + 3 + 2 * starThresh n) +
              (bipMulti F \ searchXB X).card) =
            B * (((r - (searchXA X).card) + 1) * (r + 3) +
              (r - (searchXA X).card) * (r + 3 + 2 * starThresh n) +
              (bipMulti F \ searchXB X).card) := by ring
        omega

/-- Full Star-BCP Hungarian search + rewind (`main.tex:1260-1288`). -/
noncomputable def starSearch (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
    (πA₀ : Fin r → ℝ) (πB₀ : Fin n → ℝ) (gShift₀ : ℝ)
    (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ) :
    (multiBcpSpec (Fin (r + 3)) c).Client (StarSearchOut r n) := do
  let F := F_C ∪ orlinSupp f
  let X₀ := initSearchX sd F_C f Δ
  if ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X₀ then
    pure ⟨∅, X₀, ∅, πA₀, πB₀, gShift₀, heavyShift, 0⟩
  else do
    runMultiOps (addCompOps F isHeavy πA₀ 0 X₀)
    let entryShift₀ : Fin r ⊕ Fin n → ℝ := fun _ => 0
    let (X_bcp, X_res, E_res, πA', πB', gShift', shift', entryShift', steps') ←
      starSearchLoop c sd F_C f Δ πA₀ isHeavy (r + 1)
        (X₀, ∅, πA₀, πB₀, gShift₀, 0, entryShift₀, 0)
    runMultiOps (rewindSearchOps F isHeavy πB' X_bcp)
    let heavyShift' := fun a =>
      if a ∈ searchXA X_bcp then heavyShift a + (shift' - entryShift' (.inl a)) else heavyShift a
    pure ⟨X_bcp, X_res, E_res, πA', πB', gShift', heavyShift', steps'⟩

/-- Exact `CostHoare` specification of `starSearch` for arbitrary `r, n : ℕ`: terminates within
`r + 1` steps, rewinds all `r + 3` BCP structures to `StarBcpAligned`, yields an acyclic
augmenting path `(P, zS, zT)` preserving `OrlinStateInv`, and costs at most
`B * starSearchBcpBudget r n`. -/
theorem costHoare_starSearch {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {gShift₀ : ℝ}
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    (hst : OrlinStateInv c sd F_C f πA₀ πB₀ Δ gShift₀)
    (hex : (activeExcessSuper sd F_C f Δ).Nonempty)
    (hdef : (activeDeficitSuper sd F_C f Δ).Nonempty)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
      (StarBcpAligned sd (F_C ∪ orlinSupp f) πB₀ Δ isHeavy heavyShift)
      (starSearch c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift)
      (fun out st' =>
        out.steps ≤ r + 1 ∧
        OrlinSearchInv c sd F_C f Δ out.X_res out.E_new out.πA out.πB out.globalShift ∧
        (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
        StarBcpAligned sd (F_C ∪ orlinSupp f) out.πB Δ isHeavy out.heavyShift st')
      (fun _ => B * starSearchBcpBudget r n) := by
  classical
  unfold starSearch
  set F := F_C ∪ orlinSupp f
  set X₀ := initSearchX sd F_C f Δ
  have hinit := orlinSearchInv_init hst
  dsimp only
  split_ifs with hhit0
  · refine StateTransitionSpec.CostHoare.consequence (budget := fun _ => 0) ?_
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    exact StateTransitionSpec.CostHoare.pure _ fun st hal =>
      ⟨Nat.zero_le _, hinit, hhit0, hal⟩
  · -- Fix initial BCP state `s₀` satisfying `StarBcpAligned`.
    suffices hfix : ∀ s₀ : Fin (r + 3) → BcpState r n,
        StarBcpAligned sd F πB₀ Δ isHeavy heavyShift s₀ →
        (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
          (do
            runMultiOps (addCompOps F isHeavy πA₀ 0 X₀)
            let entryShift₀ : Fin r ⊕ Fin n → ℝ := fun _ => 0
            let (X_bcp, X_res, E_res, πA', πB', gShift', shift', entryShift', steps') ←
              starSearchLoop c sd F_C f Δ πA₀ isHeavy (r + 1)
                (X₀, ∅, πA₀, πB₀, gShift₀, 0, entryShift₀, 0)
            runMultiOps (rewindSearchOps F isHeavy πB' X_bcp)
            let heavyShift' := fun a =>
              if a ∈ searchXA X_bcp then heavyShift a + (shift' - entryShift' (.inl a))
              else heavyShift a
            pure (⟨X_bcp, X_res, E_res, πA', πB', gShift', heavyShift', steps'⟩ :
              StarSearchOut r n))
          (fun out st' =>
            out.steps ≤ r + 1 ∧
            OrlinSearchInv c sd F_C f Δ out.X_res out.E_new out.πA out.πB out.globalShift ∧
            (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
            StarBcpAligned sd F out.πB Δ isHeavy out.heavyShift st')
          (fun _ => B * starSearchBcpBudget r n) by
      rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
      refine ⟨fun s₀ hs₀ => ?_, fun s₀ hs₀ => ?_⟩
      · have hh := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hfix s₀ hs₀)
        exact (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hh.1 s₀ rfl
      · exact ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hfix s₀ hs₀)).2 s₀ rfl
    intro s₀ hal
    have hadd_len := length_addCompOps_le F isHeavy hal.light_ub πA₀ 0 X₀
    have hadd := costHoare_runMultiOps (c := c) bcpCharge hB
      (addCompOps F isHeavy πA₀ 0 X₀) s₀
    have hiso0 : ∀ b ∈ orlinAliveB sd Δ, bipDegB F b = 0 → b ∉ searchXB X₀ := by
      intro b _ hdeg0 hbX
      obtain ⟨u₀, hu₀, ⟨w⟩⟩ := mem_initSearchX.mp (mem_searchXB.mp hbX)
      have hnoF : ∀ a : Fin r, (a, b) ∉ F := fun a hm => by
        have hpos : 0 < bipDegB F b := by
          rw [bipDegB_eq_card]
          exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
        omega
      have hu₀_eq : u₀ = .inr b := by
        cases w.reverse with
        | nil => rfl
        | @cons _ y _ hby _ =>
          rw [bipGraph_adj_iff_mem] at hby
          rcases hby with ⟨_, _, h1, _, _⟩ | ⟨a, b', h1, _, hm⟩
          · cases h1
          · cases h1; exact absurd hm (hnoF a)
      subst hu₀_eq
      have hsing : bipComp F_C (.inr b) = {.inr b} := by
        ext v; simp only [Finset.mem_singleton]
        constructor
        · intro hv; rcases mem_bipComp.mp hv with ⟨p⟩
          cases p with
          | nil => rfl
          | @cons _ y _ hby _ =>
            rw [bipGraph_adj_iff_mem] at hby
            rcases hby with ⟨_, _, h1, _, _⟩ | ⟨a, b', h1, _, hC⟩
            · cases h1
            · cases h1; exact absurd (Finset.mem_union_left _ hC) (hnoF a)
        · rintro rfl; exact mem_bipComp_self F_C (.inr b)
      have hact := (mem_activeExcessSuper.mp hu₀).2
      rw [hsing, orlinSetImb_eq_sum, Finset.sum_singleton, orlinVertImb_inr] at hact
      have hf0 : ∀ a : Fin r, f a b = 0 := fun a => by
        by_contra hne
        have hpos : 0 < f a b := lt_of_le_of_ne (hst.nn_f a b) (Ne.symm hne)
        exact hnoF a (Finset.mem_union_right _ (mem_orlinSupp.mpr hpos))
      simp only [hf0, Finset.sum_const_zero, add_zero] at hact
      have hneg : (sd.demandB b : ℝ) < 0 := by exact_mod_cast sd.demandB_neg b
      linarith [hst.pos_Δ]
    have hloop_inv0 : LoopInv c sd F_C f Δ πA₀ πB₀ isHeavy heavyShift X₀ ∅ πA₀ πB₀ gShift₀ 0
        (fun _ => 0) (applyMultiOps c (addCompOps F isHeavy πA₀ 0 X₀) s₀) := by
      have hbcp0 := starSearchBcpAligned_addComp (c := c)
        (starSearchBcpAligned_empty (πA₀ := πA₀) hal)
        (Finset.disjoint_empty_left X₀) (fun _ h => by simp at h) hinit.X_closed_F
      have hunion0 : (∅ : Finset (Fin r ⊕ Fin n)) ∪ X₀ = X₀ := Finset.empty_union X₀
      have hent0 : (fun v : Fin r ⊕ Fin n => if v ∈ X₀ then (0 : ℝ) else 0) = fun _ => 0 := by
        funext v; simp
      rw [hunion0, hent0] at hbcp0
      refine ⟨hinit, hbcp0, fun a => by simp, fun b => by simp, hiso0⟩
    have hloop := costHoare_starSearchLoop (c := c) (πA₀ := πA₀) (πB₀ := πB₀)
      (isHeavy := isHeavy) (heavyShift := heavyShift) hex hdef bcpCharge hB
      (r + 1) X₀ ∅ πA₀ πB₀ gShift₀ 0 (fun _ => 0) 0 (by omega)
    have hloop' := hloop.consequence
      (pre' := fun st => st = applyMultiOps c (addCompOps F isHeavy πA₀ 0 X₀) s₀)
      (fun st hst' => hst' ▸ hloop_inv0)
      (fun _ _ h => h) (fun _ _ => le_rfl)
    let loopBud : ℕ :=
      B * (((r - (searchXA X₀).card) + 1) * (r + 3) +
        (r - (searchXA X₀).card) * (r + 3 + 2 * starThresh n) +
        (bipMulti F \ searchXB X₀).card)
    let rewBud : ℕ := B * (r * (r + 3 + 2 * starThresh n) + r)
    refine (hadd.bind (budget := fun _ => B * (addCompOps F isHeavy πA₀ 0 X₀).length +
      (loopBud + rewBud)) (next := fun _ _ => loopBud + rewBud)
      (fun _ => hloop'.bind (budget := fun _ => loopBud + rewBud)
        (next := fun _ _ => rewBud) (fun out => ?_) ?_) ?_).consequence
      (fun _ h => h) (fun _ _ h => h) fun _ _ => ?_
    · rcases out with ⟨X_bcp, X_res, E_res, πA', πB', gShift', shift', entryShift', steps'⟩
      -- Fix `st₁` after `starSearchLoop`, run `rewindSearchOps`, return `StarSearchOut`.
      refine (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mpr ?_
      rw [← StateTransitionSpec.costHoare_iff_ofFn]
      suffices hrew_fix : ∀ st₁ : Fin (r + 3) → BcpState r n,
          (OrlinSearchInv c sd F_C f Δ X_res E_res πA' πB' gShift' ∧
            (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X_res) ∧
            StarSearchBcpAligned sd F X_bcp πA₀ πB₀ Δ isHeavy heavyShift
              shift' entryShift' st₁ ∧
            (∀ u ∈ X_bcp, ∀ v, (bipGraph F).Adj u v → v ∈ X_bcp) ∧
            (∀ b ∈ orlinAliveB sd Δ, bipDegB F b = 0 → b ∉ searchXB X_bcp) ∧
            (∀ b, πB' b =
              if b ∈ searchXB X_bcp then πB₀ b + (shift' - entryShift' (.inr b))
              else if b ∉ orlinAliveB sd Δ then πB₀ b + shift' else πB₀ b) ∧
            steps' ≤ 0 + (r - (searchXA X₀).card) + 1) →
          (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = st₁)
            (do
              runMultiOps (rewindSearchOps F isHeavy πB' X_bcp)
              let heavyShift' := fun a =>
                if a ∈ searchXA X_bcp then heavyShift a + (shift' - entryShift' (.inl a))
                else heavyShift a
              pure (⟨X_bcp, X_res, E_res, πA', πB', gShift', heavyShift', steps'⟩ :
                StarSearchOut r n))
            (fun out st' =>
              out.steps ≤ r + 1 ∧
              OrlinSearchInv c sd F_C f Δ out.X_res out.E_new out.πA out.πB out.globalShift ∧
              (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
              StarBcpAligned sd F out.πB Δ isHeavy out.heavyShift st')
            (fun _ => B * (r * (r + 3 + 2 * starThresh n) + r)) by
        rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
        refine ⟨fun st₁ hst₁ => ?_, fun st₁ hst₁ => ?_⟩
        · have hh := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hrew_fix st₁ hst₁)
          exact (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hh.1 st₁ rfl
        · exact
            ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hrew_fix st₁ hst₁)).2 st₁ rfl
      intro st₁ ⟨hS_res, hHit_res, hBcp_res, hCl_res, hIso_res, hPotB_res, hSteps_res⟩
      have hrew := costHoare_runMultiOps (c := c) bcpCharge hB
        (rewindSearchOps F isHeavy πB' X_bcp) st₁
      have hrew_len : (rewindSearchOps F isHeavy πB' X_bcp).length ≤
          r * (r + 3 + 2 * starThresh n) + r := by
        have h1 := length_rewindSearchOps_le F isHeavy hBcp_res.light_ub πB' X_bcp
        have hA_le : (searchXA X_bcp).card ≤ r := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (searchXA X_bcp)
        have hM_le : (bipMulti F ∩ searchXB X_bcp).card ≤ r :=
          (Finset.card_le_card Finset.inter_subset_left).trans (card_bipMulti_le hst.acyc).1
        exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hA_le) hM_le)
      have hrew_al := starBcpAligned_rewind (c := c) hBcp_res hst.alive_supp hCl_res hIso_res
      have hπB_fun : (fun b =>
          if b ∈ searchXB X_bcp then πB₀ b + (shift' - entryShift' (.inr b))
          else if b ∉ orlinAliveB sd Δ then πB₀ b + shift' else πB₀ b) = πB' :=
        funext fun b => (hPotB_res b).symm
      rw [hπB_fun] at hrew_al
      refine (hrew.bind (fun _ => StateTransitionSpec.CostHoare.pure _ fun st' hst' =>
        ⟨by dsimp only; omega, hS_res, hHit_res, hst' ▸ hrew_al⟩)
        fun _ _ _ _ _ => le_rfl).consequence
        (fun _ h => h) (fun _ _ h => h) fun _ _ => Nat.mul_le_mul_left B hrew_len
    · intro _ _ _ _ _; exact le_rfl
    · intro _ _ _ _ _; exact le_rfl
    · -- Combine setup + loop + rewind budgets!
      have hXA0_le : (searchXA X₀).card ≤ r := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (searchXA X₀)
      have hM0_sum : (bipMulti F ∩ searchXB X₀).card + (bipMulti F \ searchXB X₀).card ≤ r := by
        have hdisj : Disjoint (bipMulti F ∩ searchXB X₀) (bipMulti F \ searchXB X₀) :=
          Finset.disjoint_left.mpr fun b h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hunion : (bipMulti F ∩ searchXB X₀) ∪ (bipMulti F \ searchXB X₀) = bipMulti F := by
          ext b; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases h : b ∈ searchXB X₀ <;> simp [h]
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
        exact (card_bipMulti_le hst.acyc).1
      unfold starSearchBcpBudget
      have h1 : B * (addCompOps F isHeavy πA₀ 0 X₀).length ≤
          B * ((searchXA X₀).card * (r + 3 + 2 * starThresh n) + (bipMulti F ∩ searchXB X₀).card) :=
        Nat.mul_le_mul_left B hadd_len
      have h2 : (r - (searchXA X₀).card) + 1 ≤ r + 1 := by omega
      have h3 : (searchXA X₀).card + (r - (searchXA X₀).card) = r := by omega
      calc B * (addCompOps F isHeavy πA₀ 0 X₀).length +
          (B * (((r - (searchXA X₀).card) + 1) * (r + 3) +
              (r - (searchXA X₀).card) * (r + 3 + 2 * starThresh n) +
              (bipMulti F \ searchXB X₀).card) +
            B * (r * (r + 3 + 2 * starThresh n) + r))
        _ ≤ B * ((searchXA X₀).card * (r + 3 + 2 * starThresh n) +
              (bipMulti F ∩ searchXB X₀).card) +
            (B * (((r - (searchXA X₀).card) + 1) * (r + 3) +
                (r - (searchXA X₀).card) * (r + 3 + 2 * starThresh n) +
                (bipMulti F \ searchXB X₀).card) +
              B * (r * (r + 3 + 2 * starThresh n) + r)) :=
            Nat.add_le_add_right h1 _
        _ = B * ((((r - (searchXA X₀).card) + 1) * (r + 3) +
              ((searchXA X₀).card + (r - (searchXA X₀).card)) * (r + 3 + 2 * starThresh n) +
              ((bipMulti F ∩ searchXB X₀).card + (bipMulti F \ searchXB X₀).card)) +
              (r * (r + 3 + 2 * starThresh n) + r)) := by ring
        _ ≤ B * (((r + 1) * (r + 3) + r * (r + 3 + 2 * starThresh n) + r) +
              (r * (r + 3 + 2 * starThresh n) + r)) := by
            refine Nat.mul_le_mul_left B ?_
            rw [h3]
            exact Nat.add_le_add_right
              (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) _) hM0_sum) _
        _ = B * ((r + 1) * (r + 3) + 2 * (r * (r + 3 + 2 * starThresh n) + r)) := by ring

/-- **Lemma 4.2** (`main.tex:1285-1288`):
Assuming `r ≤ √n` and all `r + 3` star-BCP data structures are initialized correctly
(`StarBcpAligned`), the star-BCP Hungarian search terminates within `r + 1 = O(r)` steps, extracts
a simple admissible augmenting path `(P, zS, zT)` preserving `OrlinStateInv` (and acyclicity),
rewinds all BCP structures, and runs in `≤ 17 * B * (r + 1) * (√n + 1) = O(r √n polylog n)` time. -/
theorem lemma_orlin_search_time {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {gShift₀ : ℝ}
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    (hr : r ≤ Nat.sqrt n)
    (hst : OrlinStateInv c sd F_C f πA₀ πB₀ Δ gShift₀)
    (hex : (activeExcessSuper sd F_C f Δ).Nonempty)
    (hdef : (activeDeficitSuper sd F_C f Δ).Nonempty)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
      (StarBcpAligned sd (F_C ∪ orlinSupp f) πB₀ Δ isHeavy heavyShift)
      (starSearch c sd F_C f Δ πA₀ πB₀ gShift₀ isHeavy heavyShift)
      (fun out st' =>
        out.steps ≤ r + 1 ∧
        (∃ P zS zT, IsContractedAugPath c sd F_C f out.πA out.πB Δ P zS zT ∧
          OrlinStateInv c sd F_C (pushPath Δ f P) out.πA out.πB Δ out.globalShift) ∧
        StarBcpAligned sd (F_C ∪ orlinSupp f) out.πB Δ isHeavy out.heavyShift st')
      (fun _ => 17 * B * (r + 1) * (Nat.sqrt n + 1)) := by
  refine (costHoare_starSearch hst hex hdef bcpCharge hB).consequence
    (fun _ h => h)
    (fun out st' ⟨hsteps, hS, hHit, hAl⟩ =>
      ⟨hsteps, orlinSearchInv_extract_path hS hHit, hAl⟩)
    fun _ _ => by
      have hle := starSearchBcpBudget_le_of_le_sqrt hr
      calc B * starSearchBcpBudget r n
        _ ≤ B * (17 * (r + 1) * (Nat.sqrt n + 1)) := Nat.mul_le_mul_left B hle
        _ = 17 * B * (r + 1) * (Nat.sqrt n + 1) := by ring

end

end Papers.arxiv_1903_09358

