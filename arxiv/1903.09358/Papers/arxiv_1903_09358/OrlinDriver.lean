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

public import Papers.arxiv_1903_09358.OrlinTrace
public import Papers.arxiv_1903_09358.OrlinAugBound
public import Papers.arxiv_1903_09358.OrlinSearchCore
public import Papers.arxiv_1903_09358.OrlinStarBcp
import Mathlib.Tactic

/-!
# Generic Excess-Scaling Driver for Orlin's Transportation Algorithm

This module implements the shared outer excess-scaling and edge-contraction driver for Section 4
of Agarwal–Chang–Xiao (`arXiv:1903.09358`), parameterized over an abstract `OrlinEngine` on
`multiBcpSpec (Fin (r + 3)) c`. Both the star-BCP engine (for `r ≤ √n`, via Lemmas 4.2–4.3) and
the single-BCP engine (for `r > √n`) instantiate this single driver, avoiding any duplication of
the `IsOrlinTrace` construction, strongly polynomial scale bound (`orlin_scales_bound`), total
augmentation bound (`orlin_augs_bound`), and optimal transport extraction
(`orlin_trace_optimal_transport`).
-/

namespace Papers.arxiv_1903_09358

open Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Deterministic Client Cost Helpers & Fallback Transport Map -/

private theorem totalCost_clientHistory_bind {c : Fin r × Fin n → ℝ}
    (ch : (Fin (r + 3) → BcpState r n) → MultiBcpOp (Fin (r + 3)) r n → ℕ)
    {α β : Type} (s : Fin (r + 3) → BcpState r n)
    (p : (multiBcpSpec (Fin (r + 3)) c).Client α)
    (k : α → (multiBcpSpec (Fin (r + 3)) c).Client β) :
    let D := multiBcpSpec (Fin (r + 3)) c
    D.totalCost ch s (D.clientHistory s (p >>= k)) =
      D.totalCost ch s (D.clientHistory s p) +
      D.totalCost ch (D.clientState s p)
        (D.clientHistory (D.clientState s p) (k (D.clientResult s p))) := by
  intro D
  rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.totalCost_append,
    StateTransitionSpec.run_runClient]

private theorem totalCost_clientHistory_pure {c : Fin r × Fin n → ℝ}
    (ch : (Fin (r + 3) → BcpState r n) → MultiBcpOp (Fin (r + 3)) r n → ℕ)
    {α : Type} (s : Fin (r + 3) → BcpState r n) (a : α) :
    let D := multiBcpSpec (Fin (r + 3)) c
    D.totalCost ch s (D.clientHistory s (pure a)) = 0 := by
  intro D
  rw [StateTransitionSpec.clientHistory_pure]
  rfl

private theorem validHistory_multiBcp {c : Fin r × Fin n → ℝ}
    (s : Fin (r + 3) → BcpState r n) (os : List (MultiBcpOp (Fin (r + 3)) r n)) :
    (multiBcpSpec (Fin (r + 3)) c).ValidHistory s os := by
  induction os generalizing s with
  | nil => exact trivial
  | cons o rest ih => exact ⟨trivial, ih _⟩

/-- Total supply `∑ a, supplyA a` is strictly positive whenever `0 < r`. -/
theorem totalSupply_pos (sd : SupplyDemand (Fin r) (Fin n)) (hr : 0 < r) :
    0 < ∑ a : Fin r, (sd.supplyA a : ℝ) := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun a _ => by exact_mod_cast sd.supplyA_pos a) hne

/-- Constructive fallback `TransportMap sd` (proportional allocation) for unreachable branches when
`0 < r`. -/
noncomputable def fallbackTransportMap (sd : SupplyDemand (Fin r) (Fin n)) (hr : 0 < r) :
    TransportMap sd where
  val a b := (sd.supplyA a : ℝ) * (-(sd.demandB b : ℝ)) / ∑ a' : Fin r, (sd.supplyA a' : ℝ)
  nonneg a b := by
    have hA : (0 : ℝ) < sd.supplyA a := by exact_mod_cast sd.supplyA_pos a
    have hB : (0 : ℝ) < -(sd.demandB b : ℝ) := by
      have : (sd.demandB b : ℝ) < 0 := by exact_mod_cast sd.demandB_neg b
      linarith
    have hS : 0 < ∑ a' : Fin r, (sd.supplyA a' : ℝ) := totalSupply_pos sd hr
    positivity
  row_sum a := by
    have hS : ∑ a' : Fin r, (sd.supplyA a' : ℝ) ≠ 0 := ne_of_gt (totalSupply_pos sd hr)
    have hbal : (∑ a' : Fin r, (sd.supplyA a' : ℝ)) = -(∑ b : Fin n, (sd.demandB b : ℝ)) := by
      exact_mod_cast sd.balanced
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_neg_distrib, ← hbal]
    exact mul_div_cancel_right₀ _ hS
  col_sum b := by
    have hS : ∑ a' : Fin r, (sd.supplyA a' : ℝ) ≠ 0 := ne_of_gt (totalSupply_pos sd hr)
    rw [← Finset.sum_div, ← Finset.sum_mul]
    exact mul_div_cancel_left₀ _ hS

/-! ### Batch Contraction Excess Monotonicity & Scale Step -/

/-- Batch contraction of `D ⊆ orlinSupp f` (when `F_C ∪ orlinSupp f` is acyclic and `f = 0` on
`F_C`) never increases `orlinPosExcess`. -/
private theorem orlinPosExcess_contract_many_le {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    (hacyc : (bipGraph (F_C ∪ orlinSupp f)).IsAcyclic)
    (hzero : ∀ e ∈ F_C, f e.1 e.2 = 0) :
    ∀ D : Finset (Fin r × Fin n), D ⊆ orlinSupp f →
      orlinPosExcess sd (F_C ∪ D) (fun a b => if (a, b) ∈ D then 0 else f a b) ≤
        orlinPosExcess sd F_C f := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert e D' hnot ih =>
    intro hsub
    have hsub' : D' ⊆ orlinSupp f := (Finset.subset_insert e D').trans hsub
    have he_S : e ∈ orlinSupp f := hsub (Finset.mem_insert_self e D')
    have he_notC : e ∉ F_C := fun hC => by
      have h0 := hzero e hC
      have hpos := mem_orlinSupp.mp he_S
      linarith
    have hsub_u : insert e (F_C ∪ D') ⊆ F_C ∪ orlinSupp f := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hFD
      · exact Finset.mem_union_right _ he_S
      · rcases Finset.mem_union.mp hFD with hC | hD
        · exact Finset.mem_union_left _ hC
        · exact Finset.mem_union_right _ (hsub' hD)
    have hacyc_u : (bipGraph (insert e (F_C ∪ D'))).IsAcyclic :=
      isAcyclic_bipGraph_mono hsub_u hacyc
    have herase : (insert e (F_C ∪ D')).erase e = F_C ∪ D' :=
      Finset.erase_insert (by simp [he_notC, hnot])
    have hsep : ¬(bipGraph (F_C ∪ D')).Reachable (.inl e.1) (.inr e.2) := by
      rw [← herase]
      exact not_reachable_erase_of_isAcyclic hacyc_u (Finset.mem_insert_self e _)
    have hcf : (fun a b => if (a, b) ∈ insert e D' then 0 else f a b) =
        contractFlow (fun a b => if (a, b) ∈ D' then 0 else f a b) e := by
      funext a b
      rw [contractFlow_apply]
      simp only [Finset.mem_insert]
      by_cases h1 : a = e.1 ∧ b = e.2
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have hne : (a, b) ≠ e := fun hEq => h1 ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
        simp [h1, hne]
    have hU : F_C ∪ insert e D' = insert e (F_C ∪ D') := by ext x; simp
    rw [hU, hcf]
    exact (orlinPosExcess_contract_le hsep).trans (ih hsub')

private theorem bipComps_nonempty_of_pos_r (F_C : Finset (Fin r × Fin n)) (hr : 0 < r) :
    (bipComps F_C).Nonempty :=
  ⟨bipComp F_C (.inl ⟨0, hr⟩), bipComp_mem_bipComps F_C _⟩

/-- Compute the next scale parameter `Δ'`, contracted edge set `F_C'`, and post-contraction flow
`fStart'` at the end of a phase `(F_C, fEnd, Δ)`. -/
noncomputable def nextScaleAndContract (sd : SupplyDemand (Fin r) (Fin n)) (hr : 0 < r)
    (F_C : Finset (Fin r × Fin n)) (fEnd : Fin r → Fin n → ℝ) (Δ : ℝ) :
    ℝ × Finset (Fin r × Fin n) × (Fin r → Fin n → ℝ) :=
  let Δ' : ℝ :=
    have := Classical.dec (orlinSupp fEnd = ∅ ∧
      (∀ z ∈ bipComps F_C, orlinSetImb sd fEnd z < (3 / 4 : ℝ) * (Δ / 2)) ∧
      0 < orlinPosExcess sd F_C fEnd)
    if orlinSupp fEnd = ∅ ∧
        (∀ z ∈ bipComps F_C, orlinSetImb sd fEnd z < (3 / 4 : ℝ) * (Δ / 2)) ∧
        0 < orlinPosExcess sd F_C fEnd then
      (bipComps F_C).sup' (bipComps_nonempty_of_pos_r F_C hr) (fun z => orlinSetImb sd fEnd z)
    else
      Δ / 2
  let D : Finset (Fin r × Fin n) :=
    have := Classical.decPred fun e : Fin r × Fin n => (22 * (r + n) : ℝ) * Δ' ≤ fEnd e.1 e.2
    (orlinSupp fEnd).filter fun e => (22 * (r + n) : ℝ) * Δ' ≤ fEnd e.1 e.2
  (Δ', F_C ∪ D, fun a b => if (a, b) ∈ D then 0 else fEnd a b)

/-! ### Abstract `OrlinEngine` Interface -/

/-- Engine interface for Orlin's excess-scaling algorithm on `multiBcpSpec (Fin (r + 3)) c`. -/
structure OrlinEngine {r n : ℕ} (c : Fin r × Fin n → ℝ)
    (sd : SupplyDemand (Fin r) (Fin n)) where
  /-- Engine-specific auxiliary state carried across augmentations and scales. -/
  Aux : Type
  /-- Initial auxiliary state at empty support `F = ∅`. -/
  initAux : Aux
  /-- BCP state alignment invariant linking `(F = F_C ∪ orlinSupp f, πB, Δ, aux)` to `st`. -/
  bcpInv : Finset (Fin r × Fin n) → (Fin n → ℝ) → ℝ → Aux →
    (Fin (r + 3) → BcpState r n) → Prop
  /-- Nonnegative potential function (in BCP operations; scaled by `B`). -/
  pot : Finset (Fin r × Fin n) → Aux → ℕ
  /-- Amortized BCP operation budget per augmentation (scaled by `B`). -/
  augBudget : ℕ
  /-- Initialize BCP structures from empty state for `F = ∅`, `πB = 0`, `Δ = Δ₀`. -/
  doInit : ℝ → (multiBcpSpec (Fin (r + 3)) c).Client Unit
  /-- Activate newly alive `B`-vertices when scale drops `Δ → Δ' ≤ Δ`. -/
  doAct : ℝ → ℝ → ℝ → (multiBcpSpec (Fin (r + 3)) c).Client Unit
  /-- Execute one Hungarian search, push `Δ` along the extracted acyclic augmenting path, and
  update BCP structures; returns `(P, zS, zT, f', πA', πB', gShift', aux')`. -/
  doAug : Finset (Fin r × Fin n) → (Fin r → Fin n → ℝ) → ℝ →
    (Fin r → ℝ) → (Fin n → ℝ) → ℝ → Aux →
    (multiBcpSpec (Fin (r + 3)) c).Client
      (List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n) ×
       (Fin r → Fin n → ℝ) × (Fin r → ℝ) × (Fin n → ℝ) × ℝ × Aux)

/-- Soundness and amortized cost specification for an `OrlinEngine` under `bcpCharge ≤ B`. -/
structure OrlinEngineValid {r n : ℕ} {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} (eng : OrlinEngine c sd)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) (B : ℕ) : Prop where
  pot_empty : eng.pot ∅ eng.initAux = 0
  init_spec : ∀ Δ₀ : ℝ, 0 < Δ₀ →
    (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
      (· = fun _ => BcpState.empty r n)
      (eng.doInit Δ₀)
      (fun _ st => eng.bcpInv ∅ (fun _ => 0) Δ₀ eng.initAux st)
      (fun _ => B * (orlinAliveB sd Δ₀).card)
  act_spec : ∀ (F : Finset (Fin r × Fin n)) (πB : Fin n → ℝ) (Δ Δ' gShift : ℝ) (aux : eng.Aux),
    Δ' ≤ Δ → (∀ e ∈ F, e.2 ∈ orlinAliveB sd Δ) → (∀ b, b ∉ orlinAliveB sd Δ → πB b = gShift) →
    (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
      (eng.bcpInv F πB Δ aux)
      (eng.doAct Δ Δ' gShift)
      (fun _ st => eng.bcpInv F πB Δ' aux st)
      (fun _ => B * ((orlinAliveB sd Δ').card - (orlinAliveB sd Δ).card))
  aug_spec : ∀ (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
      (πA : Fin r → ℝ) (πB : Fin n → ℝ) (gShift : ℝ) (aux : eng.Aux),
    OrlinStateInv c sd F_C f πA πB Δ gShift →
    (activeExcessSuper sd F_C f Δ).Nonempty →
    (activeDeficitSuper sd F_C f Δ).Nonempty →
    ∀ s₀ : Fin (r + 3) → BcpState r n,
      eng.bcpInv (F_C ∪ orlinSupp f) πB Δ aux s₀ →
      let p := eng.doAug F_C f Δ πA πB gShift aux
      let res := (multiBcpSpec (Fin (r + 3)) c).clientResult s₀ p
      let st' := (multiBcpSpec (Fin (r + 3)) c).clientState s₀ p
      let cost := (multiBcpSpec (Fin (r + 3)) c).totalCost (multiBcpCharge bcpCharge) s₀
        ((multiBcpSpec (Fin (r + 3)) c).clientHistory s₀ p)
      let (P, zS, zT, f', πA', πB', gShift', aux') := res
      IsContractedAugPath c sd F_C f πA' πB' Δ P zS zT ∧
      f' = pushPath Δ f P ∧
      OrlinStateInv c sd F_C f' πA' πB' Δ gShift' ∧
      eng.bcpInv (F_C ∪ orlinSupp f') πB' Δ aux' st' ∧
      cost + B * eng.pot (F_C ∪ orlinSupp f') aux' ≤
        B * eng.pot (F_C ∪ orlinSupp f) aux + B * eng.augBudget

/-! ### Inner Phase Loop (`orlinPhaseLoop`) -/

/-- Output of a single excess-scaling phase `orlinPhaseLoop`. -/
structure OrlinPhaseOut (r n : ℕ) (Aux : Type) where
  /-- Flow at the end of the excess-scaling phase. -/
  fEnd : Fin r → Fin n → ℝ
  /-- Dual potentials on `A` at the end of the phase. -/
  πA' : Fin r → ℝ
  /-- Dual potentials on `B` at the end of the phase. -/
  πB' : Fin n → ℝ
  /-- Global dual shift for dead demand vertices at the end of the phase. -/
  gShift' : ℝ
  /-- Updated auxiliary engine state at the end of the phase. -/
  aux' : Aux
  /-- Sequence of augmenting paths pushed during the phase with their endpoints `(zS, zT)`. -/
  paths : List (List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n))
  /-- Termination flag (`true` if no active excess supernode remains, `false` if no deficit). -/
  flag : Bool

/-- Inner augmentation loop for a single scale `Δ`: repeatedly invokes `eng.doAug` until either
`activeExcessSuper` or `activeDeficitSuper` is empty. -/
noncomputable def orlinPhaseLoop (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (eng : OrlinEngine c sd) :
    ℕ → Finset (Fin r × Fin n) × (Fin r → Fin n → ℝ) × ℝ ×
      (Fin r → ℝ) × (Fin n → ℝ) × ℝ × eng.Aux →
    (multiBcpSpec (Fin (r + 3)) c).Client (OrlinPhaseOut r n eng.Aux)
  | 0, (_, f, _, πA, πB, gShift, aux) => pure ⟨f, πA, πB, gShift, aux, [], true⟩
  | fuel + 1, (F_C, f, Δ, πA, πB, gShift, aux) =>
    if activeExcessSuper sd F_C f Δ = ∅ then
      pure ⟨f, πA, πB, gShift, aux, [], true⟩
    else if activeDeficitSuper sd F_C f Δ = ∅ then
      pure ⟨f, πA, πB, gShift, aux, [], false⟩
    else do
      let (P, zS, zT, f₁, πA₁, πB₁, gShift₁, aux₁) ← eng.doAug F_C f Δ πA πB gShift aux
      let out ← orlinPhaseLoop c sd eng fuel (F_C, f₁, Δ, πA₁, πB₁, gShift₁, aux₁)
      pure ⟨out.fEnd, out.πA', out.πB', out.gShift', out.aux', (P, zS, zT) :: out.paths, out.flag⟩

/-- Exact correctness and amortized cost specification of `orlinPhaseLoop`. -/
private theorem orlinPhaseLoop_spec {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {eng : OrlinEngine c sd}
    {bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ} {B : ℕ}
    (hval : OrlinEngineValid eng bcpCharge B) :
    ∀ (fuel : ℕ) (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
      (πA : Fin r → ℝ) (πB : Fin n → ℝ) (gShift : ℝ) (aux : eng.Aux)
      (s₀ : Fin (r + 3) → BcpState r n),
      OrlinStateInv c sd F_C f πA πB Δ gShift →
      eng.bcpInv (F_C ∪ orlinSupp f) πB Δ aux s₀ →
      orlinPosExcess sd F_C f < ((fuel : ℝ) / 2) * Δ →
      let D := multiBcpSpec (Fin (r + 3)) c
      let p := orlinPhaseLoop c sd eng fuel (F_C, f, Δ, πA, πB, gShift, aux)
      let res := D.clientResult s₀ p
      let st' := D.clientState s₀ p
      let cost := D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p)
      ValidAugSeq c sd F_C Δ f res.paths res.fEnd ∧
      OrlinStateInv c sd F_C res.fEnd res.πA' res.πB' Δ res.gShift' ∧
      eng.bcpInv (F_C ∪ orlinSupp res.fEnd) res.πB' Δ res.aux' st' ∧
      (if res.flag then
          ∀ z ∈ bipComps F_C, orlinSetImb sd res.fEnd z < (3 / 4 : ℝ) * Δ
        else
          ∀ z ∈ bipComps F_C, -(3 / 4 : ℝ) * Δ < orlinSetImb sd res.fEnd z) ∧
      cost + B * eng.pot (F_C ∪ orlinSupp res.fEnd) res.aux' ≤
        B * eng.pot (F_C ∪ orlinSupp f) aux + B * res.paths.length * eng.augBudget := by
  intro fuel
  induction fuel with
  | zero =>
    intro F_C f Δ _ _ _ _ _ _ _ hlt
    have hnn := orlinPosExcess_nonneg sd F_C f
    simp only [Nat.cast_zero, zero_div, zero_mul] at hlt
    linarith
  | succ fuel ih =>
    intro F_C f Δ πA πB gShift aux s₀ hst hal hlt
    dsimp only
    unfold orlinPhaseLoop
    by_cases hEx : activeExcessSuper sd F_C f Δ = ∅
    · simp only [hEx, ↓reduceIte, StateTransitionSpec.clientResult_pure]
      refine ⟨(validAugSeq_nil_iff (c := c)).mpr rfl, hst, hal, ?_, ?_⟩
      · intro z hz
        by_contra hge; push Not at hge
        have hm : z ∈ activeExcessSuper sd F_C f Δ := mem_activeExcessSuper.mpr ⟨hz, hge⟩
        rw [hEx] at hm; simp at hm
      · rw [totalCost_clientHistory_pure]; simp
    · by_cases hDef : activeDeficitSuper sd F_C f Δ = ∅
      · simp only [hEx, hDef, ↓reduceIte, StateTransitionSpec.clientResult_pure]
        refine ⟨(validAugSeq_nil_iff (c := c)).mpr rfl, hst, hal, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro z hz
          by_contra hle; push Not at hle
          have hm : z ∈ activeDeficitSuper sd F_C f Δ := mem_activeDeficitSuper.mpr ⟨hz, hle⟩
          rw [hDef] at hm; simp at hm
        · rw [totalCost_clientHistory_pure]; simp
      · simp only [hEx, hDef, ↓reduceIte]
        have hex : (activeExcessSuper sd F_C f Δ).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEx
        have hdef : (activeDeficitSuper sd F_C f Δ).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hDef
        have haug := hval.aug_spec F_C f Δ πA πB gShift aux hst hex hdef s₀ hal
        set D := multiBcpSpec (Fin (r + 3)) c
        set p1 := eng.doAug F_C f Δ πA πB gShift aux
        set r1 := D.clientResult s₀ p1
        set s₁ := D.clientState s₀ p1
        rcases hr1 : r1 with ⟨P, zS, zT, f₁, πA₁, πB₁, gShift₁, aux₁⟩
        dsimp only at haug
        rw [show D.clientResult s₀ p1 = r1 from rfl, hr1] at haug
        obtain ⟨hP, hf₁_eq, hst₁, hal₁, hcost₁⟩ := haug
        have hdrop : orlinPosExcess sd F_C f₁ < ((fuel : ℝ) / 2) * Δ := by
          have hle := orlinPosExcess_pushPath_le hst.pos_Δ hP
          rw [← hf₁_eq] at hle
          push_cast at hlt
          linarith
        set p2 := orlinPhaseLoop c sd eng fuel (F_C, f₁, Δ, πA₁, πB₁, gShift₁, aux₁)
        obtain ⟨hseq₂, hst₂, hal₂, hstop₂, hcost₂⟩ :=
          ih F_C f₁ Δ πA₁ πB₁ gShift₁ aux₁ s₁ hst₁ hal₁ hdrop
        set out := D.clientResult s₁ p2
        set s₂ := D.clientState s₁ p2
        have hres_eq : D.clientResult s₀ (do
              let (P, zS, zT, f₁, πA₁, πB₁, gShift₁, aux₁) ← p1
              let out ← orlinPhaseLoop c sd eng fuel (F_C, f₁, Δ, πA₁, πB₁, gShift₁, aux₁)
              pure (⟨out.fEnd, out.πA', out.πB', out.gShift', out.aux',
                (P, zS, zT) :: out.paths, out.flag⟩ : OrlinPhaseOut r n eng.Aux)) =
            ⟨out.fEnd, out.πA', out.πB', out.gShift', out.aux',
              (P, zS, zT) :: out.paths, out.flag⟩ := by
          rw [StateTransitionSpec.clientResult_bind]
          change D.clientResult s₁ _ = _
          rw [show D.clientResult s₀ p1 = r1 from rfl, hr1]
          dsimp only
          rw [StateTransitionSpec.clientResult_bind]
          rfl
        have hst_eq : D.clientState s₀ (do
              let (P, zS, zT, f₁, πA₁, πB₁, gShift₁, aux₁) ← p1
              let out ← orlinPhaseLoop c sd eng fuel (F_C, f₁, Δ, πA₁, πB₁, gShift₁, aux₁)
              pure (⟨out.fEnd, out.πA', out.πB', out.gShift', out.aux',
                (P, zS, zT) :: out.paths, out.flag⟩ : OrlinPhaseOut r n eng.Aux)) = s₂ := by
          rw [StateTransitionSpec.clientState_bind]
          change D.clientState s₁ _ = _
          rw [show D.clientResult s₀ p1 = r1 from rfl, hr1]
          dsimp only
          rw [StateTransitionSpec.clientState_bind]
          rfl
        have hcost_eq : D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ (do
              let (P, zS, zT, f₁, πA₁, πB₁, gShift₁, aux₁) ← p1
              let out ← orlinPhaseLoop c sd eng fuel (F_C, f₁, Δ, πA₁, πB₁, gShift₁, aux₁)
              pure (⟨out.fEnd, out.πA', out.πB', out.gShift', out.aux',
                (P, zS, zT) :: out.paths, out.flag⟩ : OrlinPhaseOut r n eng.Aux))) =
            D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p1) +
            D.totalCost (multiBcpCharge bcpCharge) s₁ (D.clientHistory s₁ p2) := by
          rw [totalCost_clientHistory_bind]
          change _ + D.totalCost (multiBcpCharge bcpCharge) s₁ (D.clientHistory s₁ _) = _
          rw [show D.clientResult s₀ p1 = r1 from rfl, hr1]
          dsimp only
          rw [totalCost_clientHistory_bind]
          rw [totalCost_clientHistory_pure, add_zero]
        rw [hres_eq, hst_eq, hcost_eq]
        dsimp only
        refine ⟨(validAugSeq_cons_iff (c := c)).mpr ⟨⟨πA₁, πB₁, hP⟩, hf₁_eq ▸ hseq₂⟩,
          hst₂, hal₂, hstop₂, ?_⟩
        simp only [List.length_cons]
        have hcost₁' : D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p1) +
            B * eng.pot (F_C ∪ orlinSupp f₁) aux₁ ≤
            B * eng.pot (F_C ∪ orlinSupp f) aux + B * eng.augBudget := hcost₁
        have hcost₂' : D.totalCost (multiBcpCharge bcpCharge) s₁ (D.clientHistory s₁ p2) +
            B * eng.pot (F_C ∪ orlinSupp out.fEnd) out.aux' ≤
            B * eng.pot (F_C ∪ orlinSupp f₁) aux₁ + B * out.paths.length * eng.augBudget := hcost₂
        have hmul : B * (out.paths.length + 1) * eng.augBudget =
            B * eng.augBudget + B * out.paths.length * eng.augBudget := by ring
        rw [hmul]
        omega

/-! ### Outer Scale Loop (`orlinScaleLoop`) and Trace Construction -/

/-- Prefix trace invariant entering phase `t` of `orlinScaleLoop`. -/
private structure ScalePrefix (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (snap : ℕ → OrlinSnap r n) (t : ℕ)
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ) : Prop where
  init_eq : t = 0 → F_C = ∅ ∧ f = (fun _ _ => 0) ∧ Δ = ∑ a : Fin r, (sd.supplyA a : ℝ)
  prev_trace : 0 < t → IsOrlinTrace c sd snap (t - 1)
  prev_pos : ∀ j < t, 0 < orlinPosExcess sd (snap j).F_C (snap j).fEnd
  step_FC_sub : 0 < t → (snap (t - 1)).F_C ⊆ F_C
  step_Δ_le : 0 < t → Δ ≤ (snap (t - 1)).Δ / 2
  step_Δ_cases : 0 < t →
    Δ = (snap (t - 1)).Δ / 2 ∨
    (orlinSupp (snap (t - 1)).fEnd = ∅ ∧
      ∃ z ∈ bipComps (snap (t - 1)).F_C, Δ = orlinSetImb sd (snap (t - 1)).fEnd z ∧
      ∀ w ∈ bipComps (snap (t - 1)).F_C, orlinSetImb sd (snap (t - 1)).fEnd w ≤ Δ)
  step_aggressive : 0 < t →
    orlinSupp (snap (t - 1)).fEnd = ∅ →
    (∀ z ∈ bipComps (snap (t - 1)).F_C,
      orlinSetImb sd (snap (t - 1)).fEnd z < (3 / 4 : ℝ) * ((snap (t - 1)).Δ / 2)) →
    0 < orlinPosExcess sd (snap (t - 1)).F_C (snap (t - 1)).fEnd →
    ∃ z ∈ bipComps (snap (t - 1)).F_C, Δ = orlinSetImb sd (snap (t - 1)).fEnd z ∧
      ∀ w ∈ bipComps (snap (t - 1)).F_C, orlinSetImb sd (snap (t - 1)).fEnd w ≤ Δ
  step_contract_thresh : 0 < t → ∀ e ∈ F_C \ (snap (t - 1)).F_C,
    (22 * (r + n) : ℝ) * Δ ≤ (snap (t - 1)).fEnd e.1 e.2
  step_fStart_eq : 0 < t → ∀ a b,
    f a b = if (a, b) ∈ F_C \ (snap (t - 1)).F_C then 0 else (snap (t - 1)).fEnd a b
  contracted_all : ∀ a b, f a b < (22 * (r + n) : ℝ) * Δ
  excess_start : orlinPosExcess sd F_C f ≤ (3 / 2 : ℝ) * (r + n : ℕ) * Δ

/-- Extend a `ScalePrefix` at `t` with the completed phase-`t` snapshot into a full
`IsOrlinTrace c sd (Function.update snap t s_t) t`. -/
private theorem extend_isOrlinTrace {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {t : ℕ}
    {F_C : Finset (Fin r × Fin n)} {f fEnd : Fin r → Fin n → ℝ} {Δ : ℝ}
    {πA₀ πA' : Fin r → ℝ} {πB₀ πB' : Fin n → ℝ} {gShift₀ gShift' : ℝ}
    {paths : List (List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n))}
    {flag : Bool}
    (hpref : ScalePrefix c sd snap t F_C f Δ)
    (hst0 : OrlinStateInv c sd F_C f πA₀ πB₀ Δ gShift₀)
    (hseq : ValidAugSeq c sd F_C Δ f paths fEnd)
    (hst1 : OrlinStateInv c sd F_C fEnd πA' πB' Δ gShift')
    (hstop : if flag then
        ∀ z ∈ bipComps F_C, orlinSetImb sd fEnd z < (3 / 4 : ℝ) * Δ
      else
        ∀ z ∈ bipComps F_C, -(3 / 4 : ℝ) * Δ < orlinSetImb sd fEnd z) :
    IsOrlinTrace c sd
      (Function.update snap t ⟨F_C, f, fEnd, Δ, πA', πB', paths, flag⟩) t := by
  set s_t : OrlinSnap r n := ⟨F_C, f, fEnd, Δ, πA', πB', paths, flag⟩
  set snap' := Function.update snap t s_t
  have hup_self : snap' t = s_t := Function.update_self t s_t snap
  have hup_lt : ∀ j < t, snap' j = snap j := fun j hj =>
    Function.update_of_ne (show j ≠ t by omega) s_t snap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases t with
    | zero => rw [hup_self]; exact (hpref.init_eq rfl).1
    | succ k =>
      rw [hup_lt 0 (Nat.zero_lt_succ k)]; exact (hpref.prev_trace (Nat.zero_lt_succ k)).init_FC
  · cases t with
    | zero => rw [hup_self]; exact (hpref.init_eq rfl).2.1
    | succ k =>
      rw [hup_lt 0 (Nat.zero_lt_succ k)]; exact (hpref.prev_trace (Nat.zero_lt_succ k)).init_fStart
  · cases t with
    | zero => rw [hup_self]; exact (hpref.init_eq rfl).2.2
    | succ k =>
      rw [hup_lt 0 (Nat.zero_lt_succ k)]; exact (hpref.prev_trace (Nat.zero_lt_succ k)).init_Δ
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst0.pos_Δ
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).pos_Δ j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst0.acyc
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).acyc_start j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst1.acyc
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).acyc_end j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst0.zero_C
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).zero_C_start j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst1.zero_C
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).zero_C_end j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst1.nn_f
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).nn_end j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst0.int_f
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).int_start j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst1.int_f
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).int_end j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hst1.opt
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).opt_end j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hseq
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).aug_seq j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hpref.contracted_all
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).contracted_all j (by omega)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hup_self]; exact hstop
    · rw [hup_lt j hlt]; exact (hpref.prev_trace (by omega)).end_stopped j (by omega)
  · intro j hj
    by_cases hEq : j + 1 = t
    · rw [hup_lt j hj, hEq, hup_self]
      have hjEq : j = t - 1 := by omega
      rw [hjEq]; exact hpref.step_FC_sub (by omega)
    · rw [hup_lt j hj, hup_lt (j + 1) (by omega)]
      exact (hpref.prev_trace (by omega)).step_FC_sub j (by omega)
  · intro j hj
    by_cases hEq : j + 1 = t
    · rw [hup_lt j hj, hEq, hup_self]
      have hjEq : j = t - 1 := by omega
      rw [hjEq]; exact hpref.step_Δ_le (by omega)
    · rw [hup_lt j hj, hup_lt (j + 1) (by omega)]
      exact (hpref.prev_trace (by omega)).step_Δ_le j (by omega)
  · intro j hj
    by_cases hEq : j + 1 = t
    · rw [hup_lt j hj, hEq, hup_self]
      have hjEq : j = t - 1 := by omega
      rw [hjEq]; exact hpref.step_Δ_cases (by omega)
    · rw [hup_lt j hj, hup_lt (j + 1) (by omega)]
      exact (hpref.prev_trace (by omega)).step_Δ_cases j (by omega)
  · intro j hj
    by_cases hEq : j + 1 = t
    · rw [hup_lt j hj, hEq, hup_self]
      have hjEq : j = t - 1 := by omega
      rw [hjEq]; exact hpref.step_aggressive (by omega)
    · rw [hup_lt j hj, hup_lt (j + 1) (by omega)]
      exact (hpref.prev_trace (by omega)).step_aggressive j (by omega)
  · intro j hj
    by_cases hEq : j + 1 = t
    · rw [hup_lt j hj, hEq, hup_self]
      have hjEq : j = t - 1 := by omega
      rw [hjEq]; exact hpref.step_contract_thresh (by omega)
    · rw [hup_lt j hj, hup_lt (j + 1) (by omega)]
      exact (hpref.prev_trace (by omega)).step_contract_thresh j (by omega)
  · intro j hj
    by_cases hEq : j + 1 = t
    · rw [hup_lt j hj, hEq, hup_self]
      have hjEq : j = t - 1 := by omega
      rw [hjEq]; exact hpref.step_fStart_eq (by omega)
    · rw [hup_lt j hj, hup_lt (j + 1) (by omega)]
      exact (hpref.prev_trace (by omega)).step_fStart_eq j (by omega)

/-- Advance `IsOrlinTrace c sd snap' t` through `nextScaleAndContract` into a valid `ScalePrefix`
at `t + 1`, preserving `OrlinStateInv` and `F_C ∪ orlinSupp f`. -/
private theorem step_scalePrefix {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    (hr : 0 < r) {snap' : ℕ → OrlinSnap r n} {t : ℕ}
    {πA' : Fin r → ℝ} {πB' : Fin n → ℝ} {gShift' : ℝ}
    (htr' : IsOrlinTrace c sd snap' t)
    (hpos_all : ∀ j ≤ t, 0 < orlinPosExcess sd (snap' j).F_C (snap' j).fEnd)
    (hst1 : OrlinStateInv c sd (snap' t).F_C (snap' t).fEnd πA' πB' (snap' t).Δ gShift') :
    let (Δ', F_C', fStart') := nextScaleAndContract sd hr (snap' t).F_C (snap' t).fEnd (snap' t).Δ
    Δ' ≤ (snap' t).Δ ∧
    F_C' ∪ orlinSupp fStart' = (snap' t).F_C ∪ orlinSupp (snap' t).fEnd ∧
    OrlinStateInv c sd F_C' fStart' πA' πB' Δ' gShift' ∧
    ScalePrefix c sd snap' (t + 1) F_C' fStart' Δ' := by
  classical
  set F_C := (snap' t).F_C
  set fEnd := (snap' t).fEnd
  set Δ := (snap' t).Δ
  have hΔ : 0 < Δ := hst1.pos_Δ
  have hpos_t : 0 < orlinPosExcess sd F_C fEnd := hpos_all t le_rfl
  set cond : Prop :=
    orlinSupp fEnd = ∅ ∧
      (∀ z ∈ bipComps F_C, orlinSetImb sd fEnd z < (3 / 4 : ℝ) * (Δ / 2)) ∧
      0 < orlinPosExcess sd F_C fEnd
  set Δ' : ℝ :=
    if cond then
      (bipComps F_C).sup' (bipComps_nonempty_of_pos_r F_C hr) (fun z => orlinSetImb sd fEnd z)
    else Δ / 2
  set D : Finset (Fin r × Fin n) :=
    (orlinSupp fEnd).filter fun e => (22 * (r + n) : ℝ) * Δ' ≤ fEnd e.1 e.2
  set F_C' := F_C ∪ D
  set fStart' : Fin r → Fin n → ℝ := fun a b => if (a, b) ∈ D then 0 else fEnd a b
  have hnext_eq : nextScaleAndContract sd hr F_C fEnd Δ = (Δ', F_C', fStart') := by
    unfold nextScaleAndContract
    dsimp only
    by_cases hc : cond <;> simp only [Δ', F_C', fStart', D, cond, hc]
  rw [hnext_eq]
  dsimp only
  have hD_sub : D ⊆ orlinSupp fEnd := Finset.filter_subset _ _
  have hdisj_CD : Disjoint F_C D := Finset.disjoint_left.mpr fun e hC hD => by
    have h0 := hst1.zero_C e hC
    have hpos := mem_orlinSupp.mp (hD_sub hD)
    linarith
  have hsdiff_eq : F_C' \ F_C = D := by
    ext e; simp only [F_C', Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hnc⟩ => h.resolve_left hnc,
      fun hD => ⟨Or.inr hD, fun hC => Finset.disjoint_left.mp hdisj_CD hC hD⟩⟩
  have hΔ'_props : 0 < Δ' ∧ Δ' ≤ Δ / 2 ∧
      (Δ' = Δ / 2 ∨ (orlinSupp fEnd = ∅ ∧
        ∃ z ∈ bipComps F_C, Δ' = orlinSetImb sd fEnd z ∧
        ∀ w ∈ bipComps F_C, orlinSetImb sd fEnd w ≤ Δ')) ∧
      (cond → ∃ z ∈ bipComps F_C, Δ' = orlinSetImb sd fEnd z ∧
        ∀ w ∈ bipComps F_C, orlinSetImb sd fEnd w ≤ Δ') ∧
      orlinPosExcess sd F_C fEnd ≤ (3 / 2 : ℝ) * (r + n : ℕ) * Δ' ∧
      OrlinStateInv c sd F_C fEnd πA' πB' Δ' gShift' := by
    by_cases hc : cond
    · have hΔ'_eq : Δ' = (bipComps F_C).sup' (bipComps_nonempty_of_pos_r F_C hr)
          (fun z => orlinSetImb sd fEnd z) := by
        simp only [Δ', hc, ↓reduceIte]
      obtain ⟨z_max, hz_max, hmax_eq⟩ :=
        Finset.exists_mem_eq_sup' (bipComps_nonempty_of_pos_r F_C hr)
          (fun z => orlinSetImb sd fEnd z)
      have hmax_le : ∀ w ∈ bipComps F_C, orlinSetImb sd fEnd w ≤ Δ' := fun w hw => by
        rw [hΔ'_eq]; exact Finset.le_sup' (fun z => orlinSetImb sd fEnd z) hw
      have hpos_z : ∃ z ∈ bipComps F_C, 0 < orlinSetImb sd fEnd z := by
        by_contra hno; push Not at hno
        have h0 : orlinPosExcess sd F_C fEnd = 0 := by
          rw [orlinPosExcess_eq_sum]
          exact Finset.sum_eq_zero fun z hz => max_eq_left (hno z hz)
        linarith
      obtain ⟨zp, hzp, hzp_pos⟩ := hpos_z
      have hΔ'_pos : 0 < Δ' := lt_of_lt_of_le hzp_pos (hmax_le zp hzp)
      have hΔ'_le : Δ' ≤ Δ / 2 := by
        have hlt := hc.2.1 z_max hz_max
        rw [hΔ'_eq, hmax_eq]
        linarith
      have hex_le : orlinPosExcess sd F_C fEnd ≤ (3 / 2 : ℝ) * (r + n : ℕ) * Δ' := by
        rw [orlinPosExcess_eq_sum]
        have hcard : ((bipComps F_C).card : ℝ) ≤ (r + n : ℕ) := by
          exact_mod_cast card_bipComps_le F_C
        calc ∑ z ∈ bipComps F_C, max 0 (orlinSetImb sd fEnd z)
          _ ≤ ∑ _z ∈ bipComps F_C, Δ' :=
              Finset.sum_le_sum fun z hz => max_le (le_of_lt hΔ'_pos) (hmax_le z hz)
          _ = ((bipComps F_C).card : ℝ) * Δ' := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (r + n : ℕ) * Δ' := mul_le_mul_of_nonneg_right hcard (le_of_lt hΔ'_pos)
          _ ≤ (3 / 2 : ℝ) * (r + n : ℕ) * Δ' := by nlinarith
      have hst_sc := orlinStateInv_scale_aggressive hst1 hc.1 hΔ'_pos (by linarith)
      exact ⟨hΔ'_pos, hΔ'_le,
        Or.inr ⟨hc.1, z_max, hz_max, hΔ'_eq.trans hmax_eq, hmax_le⟩,
        fun _ => ⟨z_max, hz_max, hΔ'_eq.trans hmax_eq, hmax_le⟩,
        hex_le, hst_sc⟩
    · have hΔ'_eq : Δ' = Δ / 2 := by simp only [Δ', hc, ↓reduceIte]
      have hΔ'_pos : 0 < Δ' := by rw [hΔ'_eq]; linarith
      have hex_end := trace_posExcess_end_le htr' le_rfl
      have hex_le : orlinPosExcess sd F_C fEnd ≤ (3 / 2 : ℝ) * (r + n : ℕ) * Δ' := by
        rw [hΔ'_eq]; linarith
      have hst_sc := hΔ'_eq ▸ orlinStateInv_scale_half hst1
      exact ⟨hΔ'_pos, le_of_eq hΔ'_eq, Or.inl hΔ'_eq, fun h => absurd h hc, hex_le, hst_sc⟩
  obtain ⟨hΔ'_pos, hΔ'_half, hΔ'_cases, hΔ'_agg, hex_pre, hst_sc⟩ := hΔ'_props
  obtain ⟨hF_eq, hst_next⟩ := orlinStateInv_contract_many hst_sc hD_sub
  have hex_next : orlinPosExcess sd F_C' fStart' ≤ (3 / 2 : ℝ) * (r + n : ℕ) * Δ' :=
    (orlinPosExcess_contract_many_le hst1.acyc hst1.zero_C D hD_sub).trans hex_pre
  have hcontracted : ∀ a b, fStart' a b < (22 * (r + n) : ℝ) * Δ' := fun a b => by
    have hNpos : (0 : ℝ) < (22 * (r + n) : ℝ) * Δ' := by
      have : (1 : ℝ) ≤ (r + n : ℕ) := by exact_mod_cast (show 1 ≤ r + n by omega)
      push_cast at this ⊢; positivity
    dsimp only [fStart']
    split_ifs with hm
    · exact hNpos
    · by_cases hpos : 0 < fEnd a b
      · by_contra hge; push Not at hge
        exact hm (Finset.mem_filter.mpr ⟨mem_orlinSupp.mpr hpos, hge⟩)
      · linarith
  refine ⟨by linarith, hF_eq, hst_next, ?_⟩
  refine ⟨fun h0 => absurd h0 (Nat.succ_ne_zero t), fun _ => htr',
    fun j hj => hpos_all j (by omega), fun _ => Finset.subset_union_left,
    fun _ => hΔ'_half, fun _ => hΔ'_cases,
    fun _ h1 h2 h3 => hΔ'_agg ⟨h1, h2, h3⟩,
    fun _ e he => by
      have heD : e ∈ D := hsdiff_eq ▸ (show e ∈ F_C' \ F_C from he)
      exact (Finset.mem_filter.mp heD).2,
    fun _ a b => show fStart' a b = if (a, b) ∈ F_C' \ F_C then 0 else fEnd a b by
      simp only [fStart', hsdiff_eq], hcontracted, hex_next⟩

/-- Outer excess-scaling loop for Orlin's algorithm. Terminates cleanly as soon as
`orlinPosExcess = 0`; the `fuel` parameter is set to `orlinMaxScales (r + n) + 2`, which
`orlin_scales_bound` proves is strictly greater than the maximum possible number of phases. -/
noncomputable def orlinScaleLoop (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (hr : 0 < r) (eng : OrlinEngine c sd) :
    ℕ → Finset (Fin r × Fin n) × (Fin r → Fin n → ℝ) × ℝ ×
      (Fin r → ℝ) × (Fin n → ℝ) × ℝ × eng.Aux →
    (multiBcpSpec (Fin (r + 3)) c).Client
      (Finset (Fin r × Fin n) × (Fin r → Fin n → ℝ) × (Fin r → ℝ) × (Fin n → ℝ))
  | 0, (F_C, f, _, πA, πB, _, _) => pure (F_C, f, πA, πB)
  | fuel + 1, (F_C, f, Δ, πA, πB, gShift, aux) => do
    let out ← orlinPhaseLoop c sd eng (3 * (r + n) + 1) (F_C, f, Δ, πA, πB, gShift, aux)
    have := Classical.dec (orlinPosExcess sd F_C out.fEnd = 0)
    if orlinPosExcess sd F_C out.fEnd = 0 then
      pure (F_C, out.fEnd, out.πA', out.πB')
    else do
      let (Δ', F_C', fStart') := nextScaleAndContract sd hr F_C out.fEnd Δ
      eng.doAct Δ Δ' out.gShift'
      orlinScaleLoop c sd hr eng fuel (F_C', fStart', Δ', out.πA', out.πB', out.gShift', out.aux')

/-- Exact trace-building correctness and amortized cost theorem for `orlinScaleLoop`. -/
private theorem orlinScaleLoop_spec {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    (hr : 0 < r) {eng : OrlinEngine c sd}
    {bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ} {B : ℕ}
    (hval : OrlinEngineValid eng bcpCharge B) :
    ∀ (fuel t : ℕ) (snap : ℕ → OrlinSnap r n)
      (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
      (πA : Fin r → ℝ) (πB : Fin n → ℝ) (gShift : ℝ) (aux : eng.Aux)
      (s₀ : Fin (r + 3) → BcpState r n),
      t + fuel = orlinMaxScales (r + n) + 2 →
      t ≤ orlinMaxScales (r + n) + 1 →
      ScalePrefix c sd snap t F_C f Δ →
      OrlinStateInv c sd F_C f πA πB Δ gShift →
      eng.bcpInv (F_C ∪ orlinSupp f) πB Δ aux s₀ →
      let D := multiBcpSpec (Fin (r + 3)) c
      let p := orlinScaleLoop c sd hr eng fuel (F_C, f, Δ, πA, πB, gShift, aux)
      ∃ (T : ℕ) (snap_fin : ℕ → OrlinSnap r n),
        t ≤ T ∧
        (∀ j < t, snap_fin j = snap j) ∧
        IsOrlinTrace c sd snap_fin T ∧
        orlinPosExcess sd (snap_fin T).F_C (snap_fin T).fEnd = 0 ∧
        D.clientResult s₀ p =
          ((snap_fin T).F_C, (snap_fin T).fEnd, (snap_fin T).πA, (snap_fin T).πB) ∧
        D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p) ≤
          B * eng.pot (F_C ∪ orlinSupp f) aux + B * (n - (orlinAliveB sd Δ).card) +
          B * (∑ j ∈ Finset.Icc t T, (snap_fin j).paths.length) * eng.augBudget := by
  intro fuel
  induction fuel with
  | zero => intro t _ _ _ _ _ _ _ _ _ hsum hle; omega
  | succ fuel ih =>
    intro t snap F_C f Δ πA πB gShift aux s₀ hsum hle hpref hst hal
    dsimp only
    unfold orlinScaleLoop
    have hfuel_lt : orlinPosExcess sd F_C f < (((3 * (r + n) + 1 : ℕ) : ℝ) / 2) * Δ := by
      have hΔ := hst.pos_Δ
      have hex := hpref.excess_start
      push_cast at hex ⊢
      nlinarith
    set D := multiBcpSpec (Fin (r + 3)) c
    set p_ph := orlinPhaseLoop c sd eng (3 * (r + n) + 1) (F_C, f, Δ, πA, πB, gShift, aux)
    obtain ⟨hseq, hst1, hal1, hstop, hcost_ph⟩ :=
      orlinPhaseLoop_spec hval (3 * (r + n) + 1) F_C f Δ πA πB gShift aux s₀ hst hal hfuel_lt
    set out := D.clientResult s₀ p_ph
    set s₁ := D.clientState s₀ p_ph
    set s_t : OrlinSnap r n :=
      ⟨F_C, f, out.fEnd, Δ, out.πA', out.πB', out.paths, out.flag⟩
    set snap' := Function.update snap t s_t
    have htr' : IsOrlinTrace c sd snap' t :=
      extend_isOrlinTrace hpref hst hseq hst1 hstop
    have ht_bound : t ≤ orlinMaxScales (r + n) :=
      orlin_scales_bound htr' (by omega) fun j hj => by
        rw [show snap' j = snap j from Function.update_of_ne (show j ≠ t by omega) s_t snap]
        exact hpref.prev_pos j hj
    have hout_eq : (multiBcpSpec (Fin (r + 3)) c).clientResult s₀ p_ph = out := rfl
    have hcost_ph' : D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p_ph) +
        B * eng.pot (F_C ∪ orlinSupp out.fEnd) out.aux' ≤
        B * eng.pot (F_C ∪ orlinSupp f) aux + B * out.paths.length * eng.augBudget := hcost_ph
    by_cases hdone : orlinPosExcess sd F_C out.fEnd = 0
    · refine ⟨t, snap', le_rfl, fun j hj => Function.update_of_ne (show j ≠ t by omega) s_t snap,
        htr', by simpa [snap', s_t] using hdone, ?_, ?_⟩
      · rw [StateTransitionSpec.clientResult_bind, hout_eq]
        change D.clientResult s₁ _ = _
        dsimp only
        simp only [hdone, ↓reduceIte, StateTransitionSpec.clientResult_pure, snap', s_t,
          Function.update_self]
      · rw [totalCost_clientHistory_bind, hout_eq]
        change D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p_ph) +
          D.totalCost (multiBcpCharge bcpCharge) s₁ (D.clientHistory s₁ _) ≤ _
        dsimp only
        simp only [hdone, ↓reduceIte]
        rw [totalCost_clientHistory_pure, add_zero, Finset.Icc_self, Finset.sum_singleton]
        simp only [snap', s_t, Function.update_self]
        omega
    · have hpos_t : 0 < orlinPosExcess sd F_C out.fEnd :=
        lt_of_le_of_ne (orlinPosExcess_nonneg sd F_C out.fEnd) (Ne.symm hdone)
      have hpos_all : ∀ j ≤ t, 0 < orlinPosExcess sd (snap' j).F_C (snap' j).fEnd := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · simpa [snap', s_t] using hpos_t
        · rw [show snap' j = snap j from Function.update_of_ne (show j ≠ t by omega) s_t snap]
          exact hpref.prev_pos j hlt
      have hst1' : OrlinStateInv c sd (snap' t).F_C (snap' t).fEnd out.πA' out.πB'
          (snap' t).Δ out.gShift' := by
        simpa [snap', s_t] using hst1
      have hstep := step_scalePrefix hr htr' hpos_all hst1'
      set next := nextScaleAndContract sd hr F_C out.fEnd Δ
      rcases hnext : next with ⟨Δ', F_C', fStart'⟩
      have hstep' : Δ' ≤ Δ ∧ F_C' ∪ orlinSupp fStart' = F_C ∪ orlinSupp out.fEnd ∧
          OrlinStateInv c sd F_C' fStart' out.πA' out.πB' Δ' out.gShift' ∧
          ScalePrefix c sd snap' (t + 1) F_C' fStart' Δ' := by
        simpa [snap', s_t, next, hnext] using hstep
      obtain ⟨hΔ'_le, hF_eq, hst_next, hpref_next⟩ := hstep'
      have hact_ch := hval.act_spec (F_C ∪ orlinSupp out.fEnd) out.πB' Δ Δ' out.gShift' out.aux'
        hΔ'_le hst1.alive_supp hst1.dead_potB
      have hact_iff := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hact_ch
      have hal2 : eng.bcpInv (F_C' ∪ orlinSupp fStart') out.πB' Δ' out.aux'
          (D.clientState s₁ (eng.doAct Δ Δ' out.gShift')) := by
        rw [hF_eq]
        exact ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hact_iff.1 s₁ hal1).2
      have hcost_act : D.totalCost (multiBcpCharge bcpCharge) s₁
            (D.clientHistory s₁ (eng.doAct Δ Δ' out.gShift')) ≤
          B * ((orlinAliveB sd Δ').card - (orlinAliveB sd Δ).card) := hact_iff.2 s₁ hal1
      set s₂ := D.clientState s₁ (eng.doAct Δ Δ' out.gShift')
      obtain ⟨T, snap_fin, hT_ge, hsnap_eq, htr_fin, hdone_fin, hres_rec, hcost_rec⟩ :=
        ih (t + 1) snap' F_C' fStart' Δ' out.πA' out.πB' out.gShift' out.aux' s₂
          (by omega) (by omega) hpref_next hst_next hal2
      refine ⟨T, snap_fin, by omega, fun j hj => ?_, htr_fin, hdone_fin, ?_, ?_⟩
      · rw [hsnap_eq j (by omega)]
        exact Function.update_of_ne (show j ≠ t by omega) s_t snap
      · rw [StateTransitionSpec.clientResult_bind, hout_eq]
        change D.clientResult s₁ _ = _
        dsimp only
        simp only [hdone, ↓reduceIte,
          show nextScaleAndContract sd hr F_C out.fEnd Δ = next from rfl, hnext]
        rw [StateTransitionSpec.clientResult_bind]
        exact hres_rec
      · rw [totalCost_clientHistory_bind, hout_eq]
        change D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p_ph) +
          D.totalCost (multiBcpCharge bcpCharge) s₁ (D.clientHistory s₁ _) ≤ _
        dsimp only
        simp only [hdone, ↓reduceIte,
          show nextScaleAndContract sd hr F_C out.fEnd Δ = next from rfl, hnext]
        rw [totalCost_clientHistory_bind]
        set p_rec := orlinScaleLoop c sd hr eng fuel
          (F_C', fStart', Δ', out.πA', out.πB', out.gShift', out.aux')
        change D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p_ph) +
          (D.totalCost (multiBcpCharge bcpCharge) s₁
            (D.clientHistory s₁ (eng.doAct Δ Δ' out.gShift')) +
          D.totalCost (multiBcpCharge bcpCharge) s₂ (D.clientHistory s₂ p_rec)) ≤ _
        have hcost_rec' : D.totalCost (multiBcpCharge bcpCharge) s₂ (D.clientHistory s₂ p_rec) ≤
            B * eng.pot (F_C' ∪ orlinSupp fStart') out.aux' + B * (n - (orlinAliveB sd Δ').card) +
            B * (∑ j ∈ Finset.Icc (t + 1) T, (snap_fin j).paths.length) * eng.augBudget :=
          hcost_rec
        have hIcc : ∑ j ∈ Finset.Icc t T, (snap_fin j).paths.length =
            out.paths.length + ∑ j ∈ Finset.Icc (t + 1) T, (snap_fin j).paths.length := by
          have hset : Finset.Icc t T = insert t (Finset.Icc (t + 1) T) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp)]
          have hsnap_t : snap_fin t = s_t := by
            rw [hsnap_eq t (by omega)]; exact Function.update_self t s_t snap
          rw [hsnap_t]
        have halive_le : (orlinAliveB sd Δ).card ≤ (orlinAliveB sd Δ').card :=
          Finset.card_le_card (aliveB_mono hΔ'_le)
        have halive_n : (orlinAliveB sd Δ').card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (orlinAliveB sd Δ')
        have hdead_tel : B * ((orlinAliveB sd Δ').card - (orlinAliveB sd Δ).card) +
            B * (n - (orlinAliveB sd Δ').card) = B * (n - (orlinAliveB sd Δ).card) := by
          rw [← Nat.mul_add]
          congr 1; omega
        rw [hF_eq] at hcost_rec'
        rw [hIcc]
        have hmul_split :
            B * (out.paths.length + ∑ j ∈ Finset.Icc (t + 1) T, (snap_fin j).paths.length) *
              eng.augBudget =
            B * out.paths.length * eng.augBudget +
            B * (∑ j ∈ Finset.Icc (t + 1) T, (snap_fin j).paths.length) * eng.augBudget := by
          ring
        rw [hmul_split]
        omega

/-! ### Top-Level Driver `runOrlinEngine` and `CostHoare` Theorem -/

/-- Complete Orlin transportation client built from any valid `OrlinEngine`: initializes BCP
structures, runs the excess-scaling loop to zero excess, and recovers an optimal real-valued
`TransportMap sd`. -/
noncomputable def runOrlinEngine (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (hr : 0 < r) (eng : OrlinEngine c sd) :
    (multiBcpSpec (Fin (r + 3)) c).Client (TransportMap sd) := do
  let Δ₀ : ℝ := ∑ a : Fin r, (sd.supplyA a : ℝ)
  eng.doInit Δ₀
  let (F_C, fEnd, _, _) ←
    orlinScaleLoop c sd hr eng (orlinMaxScales (r + n) + 2)
      (∅, fun _ _ => 0, Δ₀, fun _ => 0, fun _ => 0, 0, eng.initAux)
  have := Classical.dec ((bipGraph F_C).IsAcyclic ∧ (∀ a b, 0 ≤ fEnd a b) ∧
    (∀ e ∈ F_C, fEnd e.1 e.2 = 0) ∧ (∀ z ∈ bipComps F_C, orlinSetImb sd fEnd z = 0) ∧
    (∀ e ∈ F_C, 0 ≤ orlinSetImb sd fEnd (splitCompA F_C e)))
  if h : (bipGraph F_C).IsAcyclic ∧ (∀ a b, 0 ≤ fEnd a b) ∧ (∀ e ∈ F_C, fEnd e.1 e.2 = 0) ∧
      (∀ z ∈ bipComps F_C, orlinSetImb sd fEnd z = 0) ∧
      (∀ e ∈ F_C, 0 ≤ orlinSetImb sd fEnd (splitCompA F_C e)) then
    pure (recoverTransportMap h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else
    pure (fallbackTransportMap sd hr)

/-- **Generic Orlin Driver Theorem**:
Starting from empty BCP structures, `runOrlinEngine` computes a provably optimal transportation
map `τ : TransportMap sd` with total cost at most
`B * n + B * orlinMaxAugs (r + n) * eng.augBudget`. -/
theorem costHoare_runOrlinEngine {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    (hr : 0 < r) (hnn : ∀ e, 0 ≤ c e) (eng : OrlinEngine c sd)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hval : OrlinEngineValid eng bcpCharge B) :
    (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
      (· = fun _ => BcpState.empty r n)
      (runOrlinEngine c sd hr eng)
      (fun τ _ => IsOptimalTransportMap c τ)
      (fun _ => B * n + B * orlinMaxAugs (r + n) * eng.augBudget) := by
  classical
  set D := multiBcpSpec (Fin (r + 3)) c
  set s_emp : Fin (r + 3) → BcpState r n := fun _ => BcpState.empty r n
  set Δ₀ : ℝ := ∑ a : Fin r, (sd.supplyA a : ℝ)
  have hΔ₀ : 0 < Δ₀ := totalSupply_pos sd hr
  have hinit_iff := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hval.init_spec Δ₀ hΔ₀)
  have hal0 : eng.bcpInv (∅ ∪ orlinSupp (fun _ _ => 0)) (fun _ => 0) Δ₀ eng.initAux
      (D.clientState s_emp (eng.doInit Δ₀)) := by
    have hsupp0 : orlinSupp (r := r) (n := n) (fun _ _ => 0) = ∅ := by
      ext ⟨a, b⟩; simp [mem_orlinSupp]
    rw [hsupp0, Finset.empty_union]
    exact ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hinit_iff.1 s_emp rfl).2
  have hcost_init : D.totalCost (multiBcpCharge bcpCharge) s_emp
        (D.clientHistory s_emp (eng.doInit Δ₀)) ≤ B * (orlinAliveB sd Δ₀).card :=
    hinit_iff.2 s_emp rfl
  have hst0 : OrlinStateInv c sd ∅ (fun _ _ => 0) (fun _ => 0) (fun _ => 0) Δ₀ 0 :=
    orlinStateInv_init hnn sd hr
  have hpref0 : ScalePrefix c sd (fun _ => ⟨∅, fun _ _ => 0, fun _ _ => 0, Δ₀, fun _ => 0,
      fun _ => 0, [], true⟩) 0 ∅ (fun _ _ => 0) Δ₀ := by
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by omega, fun _ h => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega, fun a b => ?_, ?_⟩
    · have hN : (1 : ℝ) ≤ (r + n : ℕ) := by exact_mod_cast (show 1 ≤ r + n by omega)
      push_cast at hN ⊢; positivity
    · rw [orlinPosExcess_empty_zero]
      have hN : (1 : ℝ) ≤ (r + n : ℕ) := by exact_mod_cast (show 1 ≤ r + n by omega)
      change Δ₀ ≤ (3 / 2 : ℝ) * (r + n : ℕ) * Δ₀
      nlinarith
  set s₀ := D.clientState s_emp (eng.doInit Δ₀)
  obtain ⟨T, snap_fin, _, _, htr_fin, hdone_fin, hres_loop, hcost_loop⟩ :=
    orlinScaleLoop_spec hr hval (orlinMaxScales (r + n) + 2) 0 _ ∅ (fun _ _ => 0) Δ₀
      (fun _ => 0) (fun _ => 0) 0 eng.initAux s₀ (by omega) (by omega) hpref0 hst0 hal0
  have hsupp0 : orlinSupp (r := r) (n := n) (fun _ _ => 0) = ∅ := by
    ext ⟨a, b⟩; simp [mem_orlinSupp]
  have hpot0 : eng.pot (∅ ∪ orlinSupp (fun _ _ => 0)) eng.initAux = 0 := by
    rw [hsupp0, Finset.empty_union]; exact hval.pot_empty
  have hrec_cond : (bipGraph (snap_fin T).F_C).IsAcyclic ∧
      (∀ a b, 0 ≤ (snap_fin T).fEnd a b) ∧
      (∀ e ∈ (snap_fin T).F_C, (snap_fin T).fEnd e.1 e.2 = 0) ∧
      (∀ z ∈ bipComps (snap_fin T).F_C, orlinSetImb sd (snap_fin T).fEnd z = 0) ∧
      (∀ e ∈ (snap_fin T).F_C,
        0 ≤ orlinSetImb sd (snap_fin T).fEnd (splitCompA (snap_fin T).F_C e)) :=
    ⟨isAcyclic_bipGraph_mono Finset.subset_union_left (htr_fin.acyc_end T le_rfl),
      htr_fin.nn_end T le_rfl, htr_fin.zero_C_end T le_rfl,
      (orlinPosExcess_eq_zero_iff sd (snap_fin T).F_C (snap_fin T).fEnd).mp hdone_fin,
      fun e he => le_of_lt (orlin_final_cut_pos htr_fin (by omega) he)⟩
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · subst hs
    refine ⟨validHistory_multiBcp s_emp _, ?_⟩
    unfold runOrlinEngine
    rw [StateTransitionSpec.clientResult_bind]
    change IsOptimalTransportMap c (D.clientResult s₀ _)
    rw [StateTransitionSpec.clientResult_bind, hres_loop]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hrec_cond), StateTransitionSpec.clientResult_pure]
    exact isOptimalTransportMap_recoverTransportMap hrec_cond.1 hrec_cond.2.1 hrec_cond.2.2.1
      hrec_cond.2.2.2.1 hrec_cond.2.2.2.2 (htr_fin.opt_end T le_rfl)
  · subst hs
    unfold runOrlinEngine
    rw [totalCost_clientHistory_bind]
    change D.totalCost (multiBcpCharge bcpCharge) s_emp (D.clientHistory s_emp (eng.doInit Δ₀)) +
        D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ _) ≤ _
    rw [totalCost_clientHistory_bind]
    set p_loop := orlinScaleLoop c sd hr eng (orlinMaxScales (r + n) + 2)
      (∅, fun _ _ => 0, Δ₀, fun _ => 0, fun _ => 0, 0, eng.initAux)
    change _ + (D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p_loop) + _) ≤ _
    rw [hres_loop]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hrec_cond), totalCost_clientHistory_pure, add_zero]
    have haugs : ∑ j ∈ Finset.Icc 0 T, (snap_fin j).paths.length ≤ orlinMaxAugs (r + n) := by
      have hIcc : Finset.Icc 0 T = Finset.range (T + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [hIcc]
      exact orlin_augs_bound htr_fin (by omega)
    have halive_n : (orlinAliveB sd Δ₀).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (orlinAliveB sd Δ₀)
    have hinit_sum : B * (orlinAliveB sd Δ₀).card + B * (n - (orlinAliveB sd Δ₀).card) = B * n := by
      rw [← Nat.mul_add]; congr 1; omega
    have haug_mul : B * (∑ j ∈ Finset.Icc 0 T, (snap_fin j).paths.length) * eng.augBudget ≤
        B * orlinMaxAugs (r + n) * eng.augBudget :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B haugs)
    rw [hpot0, mul_zero, zero_add] at hcost_loop
    have hcost_loop' : D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p_loop) ≤
        B * (n - (orlinAliveB sd Δ₀).card) +
        B * (∑ j ∈ Finset.Icc 0 T, (snap_fin j).paths.length) * eng.augBudget := hcost_loop
    omega

end

end Papers.arxiv_1903_09358
