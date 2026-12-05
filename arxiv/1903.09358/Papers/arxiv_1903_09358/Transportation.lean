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

public import Papers.arxiv_1903_09358.OrlinDriver
public import Papers.arxiv_1903_09358.OrlinStarUpdate
import Mathlib.Tactic

/-!
# Geometric Transportation Algorithm and Theorem 1.3 (`theorem:orlin`)

This module combines the star-BCP engine (`OrlinStarUpdate`, Lemmas 4.2–4.3, `O(r √n polylog n)`
amortized per augmentation) with a single-BCP engine (`O(n polylog n)` per augmentation) through
the shared excess-scaling driver `OrlinDriver`, yielding the unified geometric transportation
algorithm `orlinTransport` and proving **Theorem 1.3** (`theorem_orlin`, `main.tex:391-397`):
an optimal real-valued transportation map between planar point sets `A` and `B` of sizes `r ≤ n`
can be computed in `O(min(n^2, r n^(3/2)) polylog n)` time.
-/

namespace Papers.arxiv_1903_09358

open Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Shared Initialization Ops and Star-BCP Engine (`r ≤ √n`) -/

/-- Initial BCP operations inserting all initially alive `B`-vertices into `idxIso r` with
weight `0`. -/
noncomputable def initIsoOps (sd : SupplyDemand (Fin r) (Fin n)) (Δ₀ : ℝ) :
    List (Fin (r + 3) × BcpOp r n) :=
  (finsetToListB (orlinAliveB sd Δ₀)).map fun b => (idxIso r, BcpOp.insertB b 0)

theorem initIsoOps_length (sd : SupplyDemand (Fin r) (Fin n)) (Δ₀ : ℝ) :
    (initIsoOps sd Δ₀).length = (orlinAliveB sd Δ₀).card := by
  unfold initIsoOps
  rw [List.length_map, length_finsetToListB]

/-- Star-BCP `OrlinEngine` using Lemmas 4.2–4.3 (`starSearchAndAug` and `starPot`). -/
noncomputable def starOrlinEngine (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n)) :
    OrlinEngine c sd where
  Aux := (Fin r → Bool) × (Fin r → ℝ)
  initAux := (fun _ => false, fun _ => 0)
  bcpInv F πB Δ aux st := StarBcpAligned sd F πB Δ aux.1 aux.2 st
  pot F aux := starPot n F aux.1
  augBudget := starSearchBcpBudget r n + 12 * r
  doInit Δ₀ := runMultiOps (initIsoOps sd Δ₀)
  doAct Δ Δ' gShift := runMultiOps (activateAliveOps sd Δ Δ' gShift)
  doAug F_C f Δ πA πB gShift aux := do
    let out ← starSearchAndAug c sd F_C f Δ πA πB gShift aux.1 aux.2
    pure (out.P, out.zS, out.zT, out.f', out.πA', out.πB', out.globalShift',
      (out.isHeavy', out.heavyShift'))

/-- Verification of `OrlinEngineValid` for `starOrlinEngine`. -/
theorem starOrlinEngine_valid {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    OrlinEngineValid (starOrlinEngine c sd) bcpCharge B := by
  refine ⟨starPot_empty, ?_, ?_, ?_⟩
  · intro Δ₀ _
    set s_emp : Fin (r + 3) → BcpState r n := fun _ => BcpState.empty r n
    have hrun := costHoare_runMultiOps (c := c) bcpCharge hB (initIsoOps sd Δ₀) s_emp
    refine hrun.consequence (fun _ h => h) (fun _ st hst => ?_)
      (fun _ _ => by rw [initIsoOps_length])
    subst hst
    have hne : ∀ idx, idx ≠ idxIso r →
        applyMultiOps c (initIsoOps sd Δ₀) s_emp idx = BcpState.empty r n := fun idx hne =>
      applyMultiOps_of_not_mem c (initIsoOps sd Δ₀) s_emp idx fun p hp => by
        rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
    have hins := applyMultiOps_insertB_same c (idxIso r) (finsetToListB (orlinAliveB sd Δ₀))
      (fun _ => 0) s_emp
    have hdeg0 : ∀ b : Fin n, bipDegB (∅ : Finset (Fin r × Fin n)) b = 0 := fun b => by
      rw [bipDegB_eq_card]; simp
    have hmul0 : bipMulti (∅ : Finset (Fin r × Fin n)) = ∅ := by
      ext b; simp [mem_bipMulti, hdeg0 b]
    have hstar0 : bipStarAll (∅ : Finset (Fin r × Fin n)) = ∅ := by
      ext b; simp [mem_bipStarAll, hdeg0 b]
    have hstarOf0 : ∀ a : Fin r, bipStarOf (∅ : Finset (Fin r × Fin n)) a = ∅ := fun a => by
      ext b; simp [mem_bipStarOf]
    refine ⟨fun idx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ h => Bool.noConfusion h, fun a _ => ?_⟩
    · by_cases h0 : idx = idxIso r
      · subst h0; rw [initIsoOps, hins.1]; exact BcpState.empty_activeA r n
      · rw [hne idx h0]; exact BcpState.empty_activeA r n
    · rw [initIsoOps, hins.2.2.1, BcpState.empty_activeB, Finset.empty_union,
        toFinset_finsetToListB]
      ext b; simp [hdeg0 b]
    · intro b hb
      rw [initIsoOps, hins.2.2.1, BcpState.empty_activeB, Finset.empty_union,
        toFinset_finsetToListB] at hb
      rw [initIsoOps]
      exact hins.2.2.2.1 b (mem_finsetToListB.mpr hb)
    · rw [hne _ idxIso_ne_idxMulti.symm, BcpState.empty_activeB, hmul0]
    · intro b hb; rw [hne _ idxIso_ne_idxMulti.symm, BcpState.empty_activeB] at hb; simp at hb
    · rw [hne _ idxIso_ne_idxLight.symm, BcpState.empty_activeB, hstar0]; simp
    · intro b hb; rw [hne _ idxIso_ne_idxLight.symm, BcpState.empty_activeB] at hb; simp at hb
    · intro a; rw [hne _ (idxIso_ne_idxHeavy a).symm, BcpState.empty_activeB]
      simp [starOrlinEngine]
    · intro a b hb
      rw [hne _ (idxIso_ne_idxHeavy a).symm, BcpState.empty_activeB] at hb; simp at hb
    · rw [hstarOf0 a]; simp
  · intro F πB Δ Δ' gShift aux hle halive hdead
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
    refine ⟨fun s₀ hs₀ => ?_, fun s₀ _ => ?_⟩
    · have hrun := costHoare_runMultiOps (c := c) bcpCharge hB
        (activateAliveOps sd Δ Δ' gShift) s₀
      have hiff := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hrun
      have hpost := (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hiff.1 s₀ rfl
      refine ⟨hpost.1, ?_⟩
      change StarBcpAligned sd F πB Δ' aux.1 aux.2
        ((multiBcpSpec (Fin (r + 3)) c).clientState s₀ (runMultiOps _))
      rw [hpost.2]
      exact starBcpAligned_activateAlive hle halive hdead hs₀
    · have hrun := costHoare_runMultiOps (c := c) bcpCharge hB
        (activateAliveOps sd Δ Δ' gShift) s₀
      have hcost := ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hrun).2 s₀ rfl
      rw [activateAliveOps_length sd Δ Δ' gShift hle] at hcost
      exact hcost
  · intro F_C f Δ πA πB gShift aux hst hex hdef s₀ hal
    have h := costHoare_starSearchAndAug hst hex hdef bcpCharge hB s₀ hal
    dsimp only [starOrlinEngine]
    set D := multiBcpSpec (Fin (r + 3)) c
    set p0 := starSearchAndAug c sd F_C f Δ πA πB gShift aux.1 aux.2
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientHistory_bind, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.run_runClient]
    rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientHistory_pure]
    change _ ∧ _ ∧ _ ∧ _ ∧
      D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p0) + 0 + _ ≤ _
    rw [add_zero]
    exact h

/-! ### Single-BCP Engine (`r > √n`, Operating on `idxIso r`) -/

/-- Alignment of the single dynamic BCP instance `idxIso r` between augmentations. -/
structure SingleBcpAligned (sd : SupplyDemand (Fin r) (Fin n)) (πB : Fin n → ℝ) (Δ : ℝ)
    (st : Fin (r + 3) → BcpState r n) : Prop where
  active_A : (st (idxIso r)).activeA = ∅
  active_B : (st (idxIso r)).activeB = orlinAliveB sd Δ
  weight_B : ∀ b ∈ orlinAliveB sd Δ, (st (idxIso r)).weightB b = πB b

/-- Alignment of `idxIso r` during a single-BCP Hungarian search at visited set `X`. -/
structure SingleSearchBcpAligned (sd : SupplyDemand (Fin r) (Fin n))
    (F : Finset (Fin r × Fin n)) (X : Finset (Fin r ⊕ Fin n))
    (πA₀ : Fin r → ℝ) (πB₀ : Fin n → ℝ) (Δ : ℝ)
    (entryShift : Fin r ⊕ Fin n → ℝ) (st : Fin (r + 3) → BcpState r n) : Prop where
  entry_comp : ∀ u ∈ X, ∀ v, (bipGraph F).Adj u v → entryShift v = entryShift u
  active_A : (st (idxIso r)).activeA = searchXA X
  weight_A : ∀ a ∈ searchXA X, (st (idxIso r)).weightA a = πA₀ a - entryShift (.inl a)
  active_B : (st (idxIso r)).activeB = orlinAliveB sd Δ \ searchXB X
  weight_B : ∀ b ∈ orlinAliveB sd Δ \ searchXB X, (st (idxIso r)).weightB b = πB₀ b

/-- BCP ops adding component `C` into `X` on `idxIso r`: insert `searchXA C` with weight
`πA₀ a - shift'` and delete `orlinAliveB sd Δ ∩ searchXB C`. -/
noncomputable def singleAddCompOps (sd : SupplyDemand (Fin r) (Fin n)) (Δ : ℝ)
    (πA₀ : Fin r → ℝ) (shift' : ℝ) (C : Finset (Fin r ⊕ Fin n)) :
    List (Fin (r + 3) × BcpOp r n) :=
  (finsetToListA (searchXA C)).map (fun a => (idxIso r, BcpOp.insertA a (πA₀ a - shift'))) ++
  (finsetToListB (orlinAliveB sd Δ ∩ searchXB C)).map (fun b => (idxIso r, BcpOp.deleteB b))

/-- BCP ops rewinding `idxIso r` after a single-BCP search over `X_bcp`. -/
noncomputable def singleRewindOps (sd : SupplyDemand (Fin r) (Fin n)) (Δ : ℝ)
    (πB' : Fin n → ℝ) (X_bcp : Finset (Fin r ⊕ Fin n)) :
    List (Fin (r + 3) × BcpOp r n) :=
  (finsetToListA (searchXA X_bcp)).map (fun a => (idxIso r, BcpOp.deleteA a)) ++
  (finsetToListB (orlinAliveB sd Δ ∩ searchXB X_bcp)).map fun b =>
    (idxIso r, BcpOp.insertB b (πB' b))

private theorem singleAddCompOps_length (sd : SupplyDemand (Fin r) (Fin n)) (Δ : ℝ)
    (πA₀ : Fin r → ℝ) (shift' : ℝ) (C : Finset (Fin r ⊕ Fin n)) :
    (singleAddCompOps sd Δ πA₀ shift' C).length =
      (searchXA C).card + (orlinAliveB sd Δ ∩ searchXB C).card := by
  unfold singleAddCompOps
  rw [List.length_append, List.length_map, List.length_map,
    length_finsetToListA, length_finsetToListB]

private theorem singleRewindOps_length (sd : SupplyDemand (Fin r) (Fin n)) (Δ : ℝ)
    (πB' : Fin n → ℝ) (X_bcp : Finset (Fin r ⊕ Fin n)) :
    (singleRewindOps sd Δ πB' X_bcp).length ≤ r + n := by
  unfold singleRewindOps
  rw [List.length_append, List.length_map, List.length_map,
    length_finsetToListA, length_finsetToListB]
  have h1 : (searchXA X_bcp).card ≤ r := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (searchXA X_bcp)
  have h2 : (orlinAliveB sd Δ ∩ searchXB X_bcp).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (orlinAliveB sd Δ ∩ searchXB X_bcp)
  omega

private theorem singleSearchBcpAligned_empty {sd : SupplyDemand (Fin r) (Fin n)}
    {F : Finset (Fin r × Fin n)} {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {Δ : ℝ}
    {st : Fin (r + 3) → BcpState r n} (hal : SingleBcpAligned sd πB₀ Δ st) :
    SingleSearchBcpAligned sd F ∅ πA₀ πB₀ Δ (fun _ => 0) st := by
  have hXA0 : searchXA (∅ : Finset (Fin r ⊕ Fin n)) = ∅ := by ext a; simp
  have hXB0 : searchXB (∅ : Finset (Fin r ⊕ Fin n)) = ∅ := by ext b; simp
  refine ⟨fun _ h => by simp at h, by rw [hal.active_A, hXA0],
    fun a ha => by rw [hXA0] at ha; simp at ha,
    by rw [hal.active_B, hXB0, Finset.sdiff_empty],
    fun b hb => hal.weight_B b (Finset.mem_sdiff.mp hb).1⟩

private theorem singleSearchBcpAligned_addComp {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F : Finset (Fin r × Fin n)}
    {X C : Finset (Fin r ⊕ Fin n)} {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {Δ shift' : ℝ}
    {entryShift : Fin r ⊕ Fin n → ℝ} {st : Fin (r + 3) → BcpState r n}
    (hal : SingleSearchBcpAligned sd F X πA₀ πB₀ Δ entryShift st)
    (hdisj : Disjoint X C)
    (hX_cl : ∀ u ∈ X, ∀ v, (bipGraph F).Adj u v → v ∈ X)
    (hC_cl : ∀ u ∈ C, ∀ v, (bipGraph F).Adj u v → v ∈ C) :
    SingleSearchBcpAligned sd F (X ∪ C) πA₀ πB₀ Δ
      (fun v => if v ∈ C then shift' else entryShift v)
      (applyMultiOps c (singleAddCompOps sd Δ πA₀ shift' C) st) := by
  set insA := (finsetToListA (searchXA C)).map fun a =>
    (idxIso r, BcpOp.insertA a (πA₀ a - shift'))
  set delB := (finsetToListB (orlinAliveB sd Δ ∩ searchXB C)).map fun b =>
    (idxIso r, BcpOp.deleteB b)
  set st1 := applyMultiOps c insA st
  have hst2_eq : applyMultiOps c (singleAddCompOps sd Δ πA₀ shift' C) st =
      applyMultiOps c delB st1 := by
    unfold singleAddCompOps; rw [applyMultiOps_append]
  rw [hst2_eq]
  have hins := applyMultiOps_insertA_same c (idxIso r) (finsetToListA (searchXA C))
    (fun a => πA₀ a - shift') st
  have hdel := applyMultiOps_deleteB_same c (idxIso r)
    (finsetToListB (orlinAliveB sd Δ ∩ searchXB C)) st1
  have hXA_u : searchXA (X ∪ C) = searchXA X ∪ searchXA C := by
    ext a; simp [mem_searchXA]
  have hXB_u : searchXB (X ∪ C) = searchXB X ∪ searchXB C := by
    ext b; simp [mem_searchXB]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v huv
    rcases Finset.mem_union.mp hu with huX | huC
    · have hvX := hX_cl u huX v huv
      have huNC : u ∉ C := Finset.disjoint_left.mp hdisj huX
      have hvNC : v ∉ C := Finset.disjoint_left.mp hdisj hvX
      simp only [huNC, hvNC, ↓reduceIte]
      exact hal.entry_comp u huX v huv
    · have hvC := hC_cl u huC v huv
      simp only [huC, hvC, ↓reduceIte]
  · rw [hdel.1, hins.1, hal.active_A, toFinset_finsetToListA, hXA_u]
  · intro a ha
    rw [hdel.2.1]
    rw [hXA_u] at ha
    by_cases haC : a ∈ searchXA C
    · have hm : a ∈ finsetToListA (searchXA C) := mem_finsetToListA.mpr haC
      have haC' : (.inl a : Fin r ⊕ Fin n) ∈ C := mem_searchXA.mp haC
      rw [hins.2.2.2.1 a hm]
      simp only [haC', ↓reduceIte]
    · have hnm : a ∉ finsetToListA (searchXA C) := fun h => haC (mem_finsetToListA.mp h)
      have haX : a ∈ searchXA X := (Finset.mem_union.mp ha).resolve_right haC
      have haNC' : (.inl a : Fin r ⊕ Fin n) ∉ C := fun h => haC (mem_searchXA.mpr h)
      rw [hins.2.2.2.2 a hnm, hal.weight_A a haX]
      simp only [haNC', ↓reduceIte]
  · rw [hdel.2.2.1, hins.2.1, hal.active_B, toFinset_finsetToListB, hXB_u]
    ext b; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
  · intro b hb
    rw [hdel.2.2.2, hins.2.2.1]
    have hb1 : b ∈ orlinAliveB sd Δ \ searchXB X := by
      rw [hXB_u] at hb
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1,
        fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ h)⟩
    exact hal.weight_B b hb1

private theorem singleBcpAligned_rewind {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F : Finset (Fin r × Fin n)}
    {X_bcp : Finset (Fin r ⊕ Fin n)} {πA₀ : Fin r → ℝ} {πB₀ πB' : Fin n → ℝ} {Δ : ℝ}
    {entryShift : Fin r ⊕ Fin n → ℝ} {st : Fin (r + 3) → BcpState r n}
    (hal : SingleSearchBcpAligned sd F X_bcp πA₀ πB₀ Δ entryShift st)
    (hagree : ∀ b ∈ orlinAliveB sd Δ \ searchXB X_bcp, πB' b = πB₀ b) :
    SingleBcpAligned sd πB' Δ (applyMultiOps c (singleRewindOps sd Δ πB' X_bcp) st) := by
  set delA := (finsetToListA (searchXA X_bcp)).map (fun a => (idxIso r, BcpOp.deleteA a))
  set insB := (finsetToListB (orlinAliveB sd Δ ∩ searchXB X_bcp)).map
    (fun b => (idxIso r, BcpOp.insertB b (πB' b)))
  set st1 := applyMultiOps c delA st
  have hst2_eq : applyMultiOps c (singleRewindOps sd Δ πB' X_bcp) st =
      applyMultiOps c insB st1 := by
    unfold singleRewindOps; rw [applyMultiOps_append]
  rw [hst2_eq]
  have hdel := applyMultiOps_deleteA_same c (idxIso r) (finsetToListA (searchXA X_bcp)) st
  have hins := applyMultiOps_insertB_same c (idxIso r)
    (finsetToListB (orlinAliveB sd Δ ∩ searchXB X_bcp)) πB' st1
  refine ⟨?_, ?_, ?_⟩
  · rw [hins.1, hdel.1, hal.active_A, toFinset_finsetToListA, Finset.sdiff_self]
  · rw [hins.2.2.1, hdel.2.1, hal.active_B, toFinset_finsetToListB]
    ext b; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  · intro b hb
    by_cases hbX : b ∈ searchXB X_bcp
    · exact hins.2.2.2.1 b (mem_finsetToListB.mpr (Finset.mem_inter.mpr ⟨hb, hbX⟩))
    · have hnm : b ∉ finsetToListB (orlinAliveB sd Δ ∩ searchXB X_bcp) := fun h =>
        hbX (Finset.mem_inter.mp (mem_finsetToListB.mp h)).2
      rw [hins.2.2.2.2 b hnm, hdel.2.2, hal.weight_B b (Finset.mem_sdiff.mpr ⟨hb, hbX⟩),
        hagree b (Finset.mem_sdiff.mpr ⟨hb, hbX⟩)]

/-- Output of the single-BCP Hungarian search loop. -/
private structure SingleLoopOut (r n : ℕ) where
  X_bcp : Finset (Fin r ⊕ Fin n)
  X_res : Finset (Fin r ⊕ Fin n)
  E_res : Finset (Fin r × Fin n)
  πA' : Fin r → ℝ
  πB' : Fin n → ℝ
  gShift' : ℝ

/-- Loop invariant for `singleSearchLoop`. -/
private structure SingleLoopInv (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
    (πA₀ : Fin r → ℝ) (πB₀ : Fin n → ℝ)
    (X : Finset (Fin r ⊕ Fin n)) (E_new : Finset (Fin r × Fin n))
    (πA : Fin r → ℝ) (πB : Fin n → ℝ) (gShift shift : ℝ) (entryShift : Fin r ⊕ Fin n → ℝ)
    (st : Fin (r + 3) → BcpState r n) : Prop where
  search : OrlinSearchInv c sd F_C f Δ X E_new πA πB gShift
  bcp : SingleSearchBcpAligned sd (F_C ∪ orlinSupp f) X πA₀ πB₀ Δ entryShift st
  potA_eq : ∀ a, πA a =
    if a ∈ searchXA X then πA₀ a + (shift - entryShift (.inl a)) else πA₀ a
  potB_eq : ∀ b, πB b =
    if b ∈ searchXB X then πB₀ b + (shift - entryShift (.inr b))
    else if b ∉ orlinAliveB sd Δ then πB₀ b + shift else πB₀ b

/-- Inner loop of the single-BCP Hungarian search on `idxIso r`. -/
private noncomputable def singleSearchLoop (c : Fin r × Fin n → ℝ)
    (sd : SupplyDemand (Fin r) (Fin n)) (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ)
    (Δ : ℝ) (πA₀ : Fin r → ℝ) :
    ℕ → Finset (Fin r ⊕ Fin n) × Finset (Fin r × Fin n) × (Fin r → ℝ) × (Fin n → ℝ) ×
      ℝ × ℝ × (Fin r ⊕ Fin n → ℝ) →
    (multiBcpSpec (Fin (r + 3)) c).Client (SingleLoopOut r n)
  | 0, (X, E_new, πA, πB, gShift, _, _) => pure ⟨X, X, E_new, πA, πB, gShift⟩
  | fuel + 1, (X, E_new, πA, πB, gShift, shift, entryShift) =>
    if ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X then
      pure ⟨X, X, E_new, πA, πB, gShift⟩
    else do
      let res ← bcpCall (idxIso r) .query
      match res with
      | none => pure ⟨X, X, E_new, πA, πB, gShift⟩
      | some (a₀, b₀) =>
        let F := F_C ∪ orlinSupp f
        let δ := c (a₀, b₀) - πA a₀ + πB b₀
        let πA' := fun a => if a ∈ searchXA X then πA a + δ else πA a
        let πB' := fun b => if b ∈ searchXB X ∨ b ∉ orlinAliveB sd Δ then πB b + δ else πB b
        let shift' := shift + δ
        let C := bipComp F (.inr b₀)
        let X' := X ∪ C
        let E_new' := insert (a₀, b₀) E_new
        let entryShift' := fun v => if v ∈ C then shift' else entryShift v
        if ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X' then
          pure ⟨X, X', E_new', πA', πB', gShift + δ⟩
        else do
          runMultiOps (singleAddCompOps sd Δ πA₀ shift' C)
          singleSearchLoop c sd F_C f Δ πA₀ fuel
            (X', E_new', πA', πB', gShift + δ, shift', entryShift')

private theorem costHoare_singleSearchLoop {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {Δ : ℝ} {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ}
    (hex : (activeExcessSuper sd F_C f Δ).Nonempty)
    (hdef : (activeDeficitSuper sd F_C f Δ).Nonempty)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (fuel : ℕ) (X : Finset (Fin r ⊕ Fin n)) (E_new : Finset (Fin r × Fin n))
      (πA : Fin r → ℝ) (πB : Fin n → ℝ) (gShift shift : ℝ) (entryShift : Fin r ⊕ Fin n → ℝ),
      r - (searchXA X).card < fuel →
      (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
        (SingleLoopInv c sd F_C f Δ πA₀ πB₀ X E_new πA πB gShift shift entryShift)
        (singleSearchLoop c sd F_C f Δ πA₀ fuel (X, E_new, πA, πB, gShift, shift, entryShift))
        (fun out st' =>
          OrlinSearchInv c sd F_C f Δ out.X_res out.E_res out.πA' out.πB' out.gShift' ∧
          (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
          (∃ entryShift', SingleSearchBcpAligned sd (F_C ∪ orlinSupp f) out.X_bcp πA₀ πB₀ Δ
            entryShift' st') ∧
          (∀ b ∈ orlinAliveB sd Δ \ searchXB out.X_bcp, out.πB' b = πB₀ b))
        (fun _ => B * ((r - (searchXA X).card + 1) + (r - (searchXA X).card) +
          (orlinAliveB sd Δ \ searchXB X).card)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro X E_new πA πB gShift shift entryShift hfuel
    unfold singleSearchLoop
    by_cases hhit : ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X
    · simp only [hhit, ↓reduceIte]
      refine StateTransitionSpec.CostHoare.consequence (budget := fun _ => 0) ?_
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      exact StateTransitionSpec.CostHoare.pure _ fun st hinv =>
        ⟨hinv.search, hhit, ⟨entryShift, hinv.bcp⟩, fun b hb => by
          dsimp only at hb ⊢
          have ⟨hbal, hbN⟩ := Finset.mem_sdiff.mp hb
          rw [hinv.potB_eq b]; simp [hbN, hbal]⟩
    · simp only [hhit, ↓reduceIte]
      set F := F_C ∪ orlinSupp f
      suffices hfix : ∀ s₀ : Fin (r + 3) → BcpState r n,
          SingleLoopInv c sd F_C f Δ πA₀ πB₀ X E_new πA πB gShift shift entryShift s₀ →
          (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
            (do
              let res ← bcpCall (idxIso r) .query
              match res with
              | none => pure (⟨X, X, E_new, πA, πB, gShift⟩ : SingleLoopOut r n)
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
                  pure (⟨X, X', E_new', πA', πB', gShift + δ⟩ : SingleLoopOut r n)
                else do
                  runMultiOps (singleAddCompOps sd Δ πA₀ shift' C)
                  singleSearchLoop c sd F_C f Δ πA₀ fuel
                    (X', E_new', πA', πB', gShift + δ, shift', entryShift'))
            (fun out st' =>
              OrlinSearchInv c sd F_C f Δ out.X_res out.E_res out.πA' out.πB' out.gShift' ∧
              (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
              (∃ entryShift', SingleSearchBcpAligned sd F out.X_bcp πA₀ πB₀ Δ entryShift' st') ∧
              (∀ b ∈ orlinAliveB sd Δ \ searchXB out.X_bcp, out.πB' b = πB₀ b))
            (fun _ => B * ((r - (searchXA X).card + 1) + (r - (searchXA X).card) +
              (orlinAliveB sd Δ \ searchXB X).card)) by
        rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
        refine ⟨fun s₀ hs₀ => ?_, fun s₀ hs₀ => ?_⟩
        · have hh := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hfix s₀ hs₀)
          exact (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hh.1 s₀ rfl
        · exact ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hfix s₀ hs₀)).2 s₀ rfl
      intro s₀ hinv
      have hq : (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
          (bcpCall (idxIso r) .query)
          (fun res s => s = s₀ ∧ res = bcpQuery c (s₀ (idxIso r))) (fun _ => B) :=
        costHoare_bcpCall bcpCharge hB (idxIso r) .query fun s hs => by
          subst hs; exact ⟨by simp, by rw [bcpStep_query]⟩
      have hXA_ne : (searchXA X).Nonempty := searchXA_nonempty_of_excess hinv.search hex
      have hdef_disj : ∃ zT ∈ activeDeficitSuper sd F_C f Δ, Disjoint zT X := by
        obtain ⟨zT, hzT⟩ := hdef
        refine ⟨zT, hzT, Finset.disjoint_left.mpr fun v hvz hvX => hhit ⟨zT, hzT, v, hvz, hvX⟩⟩
      have hB_ne : (orlinAliveB sd Δ \ searchXB X).Nonempty :=
        aliveB_sdiff_searchXB_nonempty_of_deficit hinv.search hdef_disj
      refine hq.bind (next := fun _ _ =>
        B * ((r - (searchXA X).card) + (r - (searchXA X).card) +
          (orlinAliveB sd Δ \ searchXB X).card)) (fun res => ?_) ?_
      · cases res with
        | none =>
          refine StateTransitionSpec.CostHoare.consequence (budget := fun _ => 0) ?_
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
          exact StateTransitionSpec.CostHoare.pure _ fun st ⟨_, hnone⟩ => by
            have h0 := (bcpQuery_eq_none_iff c (s₀ (idxIso r))).mp hnone.symm
            rw [hinv.bcp.active_A, hinv.bcp.active_B] at h0
            rcases h0 with hA0 | hB0
            · obtain ⟨a, ha⟩ := hXA_ne; simp [hA0] at ha
            · obtain ⟨b, hb⟩ := hB_ne; simp [hB0] at hb
        | some ab =>
          rcases ab with ⟨a₀, b₀⟩
          refine (costHoare_and_left (Q := some (a₀, b₀) = bcpQuery c (s₀ (idxIso r)))
            fun hq_eq => ?_).consequence
            (fun st ⟨hst, hsp⟩ => ⟨hsp, hst⟩) (fun _ _ ⟨_, h⟩ => h) (fun _ _ => le_rfl)
          have hmemA : a₀ ∈ (s₀ (idxIso r)).activeA :=
            (bcpQuery_some_mem hq_eq.symm).1
          have hmemB : b₀ ∈ (s₀ (idxIso r)).activeB :=
            (bcpQuery_some_mem hq_eq.symm).2
          have ha₀ : a₀ ∈ searchXA X := hinv.bcp.active_A ▸ hmemA
          have hb₀ : b₀ ∈ orlinAliveB sd Δ \ searchXB X := hinv.bcp.active_B ▸ hmemB
          have hoff : ∀ a ∈ searchXA X, ∀ b ∈ orlinAliveB sd Δ \ searchXB X,
              c (a, b) - πA a + πB b =
                bcpPairCost c (s₀ (idxIso r)).weightA (s₀ (idxIso r)).weightB a b - shift := by
            intro a ha b hb
            have ⟨hbal, hbN⟩ := Finset.mem_sdiff.mp hb
            rw [hinv.potA_eq a, hinv.potB_eq b, bcpPairCost_eq, hinv.bcp.weight_A a ha,
              hinv.bcp.weight_B b hb]
            simp only [ha, hbN, hbal, not_true_eq_false, ↓reduceIte]; ring
          have hmin : ∀ a ∈ searchXA X, ∀ b ∈ orlinAliveB sd Δ \ searchXB X,
              c (a₀, b₀) - πA a₀ + πB b₀ ≤ c (a, b) - πA a + πB b := by
            intro a ha b hb
            rw [hoff a₀ ha₀ b₀ hb₀, hoff a ha b hb]
            have hle := bcpQuery_some_min hq_eq.symm
              (hinv.bcp.active_A.symm ▸ ha) (hinv.bcp.active_B.symm ▸ hb)
            linarith
          obtain ⟨hδ, hsearch'⟩ := orlinSearchInv_step hinv.search ha₀ hb₀ hmin
          dsimp only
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
              suffices hstay : ∀ {u₁ u₂}, (bipGraph F).Walk u₁ u₂ → u₁ ∈ X → u₂ ∈ X from
                hstay w hvX
              intro u₁ u₂ p
              induction p with
              | nil => intro h; exact h
              | @cons x y _ hxy _ ihw => intro hx; exact ihw (hinv.search.X_closed_F x hx y hxy)
            exact (Finset.mem_sdiff.mp hb₀).2 (mem_searchXB.mpr hb₀X)
          by_cases hhit' : ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X'
          · simp only [hhit', ↓reduceIte]
            refine StateTransitionSpec.CostHoare.consequence (budget := fun _ => 0) ?_
              (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
            exact StateTransitionSpec.CostHoare.pure _ fun st hst => by
              subst hst
              refine ⟨hsearch', hhit', ⟨entryShift, hinv.bcp⟩, fun b hb => ?_⟩
              have ⟨hbal, hbN⟩ := Finset.mem_sdiff.mp hb
              dsimp only [πB']
              rw [hinv.potB_eq b]
              simp [hbN, hbal]
          · simp only [hhit', ↓reduceIte]
            have hdeg_pos : 1 ≤ bipDegB F b₀ := by
              by_contra h0
              have hdeg0 : bipDegB F b₀ = 0 := by omega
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
                Finset.mem_union_right _ (mem_bipComp_self _ _)⟩
            have hC_A_pos : 1 ≤ (searchXA C).card := by
              rw [bipDegB_eq_card] at hdeg_pos
              obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp hdeg_pos
              refine Finset.card_pos.mpr ⟨a₁, mem_searchXA.mpr (mem_bipComp.mpr ?_)⟩
              exact SimpleGraph.Adj.reachable
                (bipGraph_adj_inr_inl.mpr (Finset.mem_filter.mp ha₁).2)
            have hXA_disj : Disjoint (searchXA X) (searchXA C) :=
              Finset.disjoint_left.mpr fun a h1 h2 =>
                Finset.disjoint_left.mp hdisj_XC (mem_searchXA.mp h1) (mem_searchXA.mp h2)
            have hXA_union : searchXA X' = searchXA X ∪ searchXA C := by
              ext a; simp [X', mem_searchXA]
            have hXB_union : searchXB X' = searchXB X ∪ searchXB C := by
              ext b; simp [X', mem_searchXB]
            have hXA_card : (searchXA X').card = (searchXA X).card + (searchXA C).card := by
              rw [hXA_union, Finset.card_union_of_disjoint hXA_disj]
            have hXA'_le : (searchXA X').card ≤ r := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (searchXA X')
            have hfuel' : r - (searchXA X').card < fuel := by omega
            have hC_cl : ∀ u ∈ C, ∀ v, (bipGraph F).Adj u v → v ∈ C := fun u hu v huv =>
              mem_bipComp.mpr ((mem_bipComp.mp hu).trans (SimpleGraph.Adj.reachable huv))
            have hB_card :
                (orlinAliveB sd Δ ∩ searchXB C).card + (orlinAliveB sd Δ \ searchXB X').card =
                (orlinAliveB sd Δ \ searchXB X).card := by
              have hdisj_B :
                  Disjoint (orlinAliveB sd Δ ∩ searchXB C) (orlinAliveB sd Δ \ searchXB X') :=
                Finset.disjoint_left.mpr fun b h1 h2 =>
                  (Finset.mem_sdiff.mp h2).2
                    (hXB_union ▸ Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
              have hunion_B : (orlinAliveB sd Δ ∩ searchXB C) ∪ (orlinAliveB sd Δ \ searchXB X') =
                  orlinAliveB sd Δ \ searchXB X := by
                ext b; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, hXB_union]
                constructor
                · rintro (⟨hbal, hbC⟩ | ⟨hbal, hbN⟩)
                  · exact ⟨hbal, fun hbX =>
                      Finset.disjoint_left.mp hdisj_XC (mem_searchXB.mp hbX) (mem_searchXB.mp hbC)⟩
                  · exact ⟨hbal, fun hbX => hbN (Or.inl hbX)⟩
                · rintro ⟨hbal, hbX⟩
                  by_cases hbC : b ∈ searchXB C
                  · exact Or.inl ⟨hbal, hbC⟩
                  · exact Or.inr ⟨hbal, by simp [hbX, hbC]⟩
              rw [← Finset.card_union_of_disjoint hdisj_B, hunion_B]
            have hadd := costHoare_runMultiOps (c := c) bcpCharge hB
              (singleAddCompOps sd Δ πA₀ shift' C) s₀
            have hrec := ih X' E_new' πA' πB' (gShift + δ) shift' entryShift' hfuel'
            have hloop_inv' : SingleLoopInv c sd F_C f Δ πA₀ πB₀ X' E_new' πA' πB' (gShift + δ)
                shift' entryShift'
                (applyMultiOps c (singleAddCompOps sd Δ πA₀ shift' C) s₀) := by
              refine ⟨hsearch', ?_, ?_, ?_⟩
              · change SingleSearchBcpAligned sd F X' πA₀ πB₀ Δ
                  (fun v => if v ∈ C then shift' else entryShift v)
                  (applyMultiOps c (singleAddCompOps sd Δ πA₀ shift' C) s₀)
                exact singleSearchBcpAligned_addComp hinv.bcp hdisj_XC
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
                dsimp only [πB', shift', entryShift']
                rw [hinv.potB_eq b]
                by_cases hbX : b ∈ searchXB X
                · have hbX' : b ∈ searchXB X' := hXB_union ▸ Finset.mem_union_left _ hbX
                  have hbNC : (.inr b : Fin r ⊕ Fin n) ∉ C :=
                    Finset.disjoint_left.mp hdisj_XC (mem_searchXB.mp hbX)
                  simp only [hbX, hbX', true_or, hbNC, ↓reduceIte]; ring
                · by_cases hbC : (.inr b : Fin r ⊕ Fin n) ∈ C
                  · have hbX' : b ∈ searchXB X' :=
                      hXB_union ▸ Finset.mem_union_right _ (mem_searchXB.mpr hbC)
                    have hbal : b ∈ orlinAliveB sd Δ := by
                      rcases (mem_bipComp.mp hbC).symm with ⟨w⟩
                      cases w with
                      | nil => exact (Finset.mem_sdiff.mp hb₀).1
                      | @cons _ z _ hbz _ =>
                        rw [bipGraph_adj_iff_mem] at hbz
                        rcases hbz with ⟨_, _, h1, _, _⟩ | ⟨a', _, h1, _, hm⟩
                        · cases h1
                        · cases h1; exact hinv.search.state.alive_supp (a', b) hm
                    simp only [hbX, hbX', hbal, not_true_eq_false, or_self, hbC, ↓reduceIte]; ring
                  · have hbX' : b ∉ searchXB X' := by
                      rw [hXB_union]; simp [hbX, mem_searchXB, hbC]
                    by_cases hbal : b ∈ orlinAliveB sd Δ
                    · simp only [hbX, hbX', hbal, not_true_eq_false, or_self, ↓reduceIte]
                    · simp only [hbX, hbX', hbal, not_false_eq_true, or_true, ↓reduceIte]; ring
            refine (hadd.bind (fun _ => hrec.consequence
              (pre' := fun st => st = applyMultiOps c (singleAddCompOps sd Δ πA₀ shift' C) s₀)
              (fun st hst => hst ▸ hloop_inv') (fun _ _ h => h) (fun _ _ => le_rfl))
              fun _ _ _ _ _ => le_rfl).consequence
              (fun _ h => h) (fun _ _ h => h) fun _ _ => ?_
            rw [singleAddCompOps_length, ← Nat.mul_add]
            refine Nat.mul_le_mul_left B ?_
            omega
      · intro _ _ _ _ _
        have halg : B + B * ((r - (searchXA X).card) + (r - (searchXA X).card) +
              (orlinAliveB sd Δ \ searchXB X).card) =
            B * ((r - (searchXA X).card + 1) + (r - (searchXA X).card) +
              (orlinAliveB sd Δ \ searchXB X).card) := by ring
        omega

/-- Full single-BCP Hungarian search + rewind on `idxIso r`. -/
private noncomputable def singleSearch (c : Fin r × Fin n → ℝ)
    (sd : SupplyDemand (Fin r) (Fin n)) (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ)
    (Δ : ℝ) (πA₀ : Fin r → ℝ) (πB₀ : Fin n → ℝ) (gShift₀ : ℝ) :
    (multiBcpSpec (Fin (r + 3)) c).Client (SingleLoopOut r n) :=
  let X₀ := initSearchX sd F_C f Δ
  if ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X₀ then
    pure ⟨∅, X₀, ∅, πA₀, πB₀, gShift₀⟩
  else do
    runMultiOps (singleAddCompOps sd Δ πA₀ 0 X₀)
    let out ← singleSearchLoop c sd F_C f Δ πA₀ (r + 1)
      (X₀, ∅, πA₀, πB₀, gShift₀, 0, fun _ => 0)
    runMultiOps (singleRewindOps sd Δ out.πB' out.X_bcp)
    pure out

private theorem costHoare_singleSearch {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {Δ : ℝ} {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {gShift₀ : ℝ}
    (hst : OrlinStateInv c sd F_C f πA₀ πB₀ Δ gShift₀)
    (hex : (activeExcessSuper sd F_C f Δ).Nonempty)
    (hdef : (activeDeficitSuper sd F_C f Δ).Nonempty)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
      (SingleBcpAligned sd πB₀ Δ)
      (singleSearch c sd F_C f Δ πA₀ πB₀ gShift₀)
      (fun out st' =>
        OrlinSearchInv c sd F_C f Δ out.X_res out.E_res out.πA' out.πB' out.gShift' ∧
        (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
        SingleBcpAligned sd out.πB' Δ st')
      (fun _ => B * (3 * r + 2 * n + 1)) := by
  unfold singleSearch
  set F := F_C ∪ orlinSupp f
  set X₀ := initSearchX sd F_C f Δ
  have hinit := orlinSearchInv_init hst
  dsimp only
  by_cases hhit0 : ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X₀
  · simp only [hhit0, ↓reduceIte]
    refine StateTransitionSpec.CostHoare.consequence (budget := fun _ => 0) ?_
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    exact StateTransitionSpec.CostHoare.pure _ fun st hal => ⟨hinit, hhit0, hal⟩
  · simp only [hhit0, ↓reduceIte]
    suffices hfix : ∀ s₀ : Fin (r + 3) → BcpState r n,
        SingleBcpAligned sd πB₀ Δ s₀ →
        (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
          (do
            runMultiOps (singleAddCompOps sd Δ πA₀ 0 X₀)
            let out ← singleSearchLoop c sd F_C f Δ πA₀ (r + 1)
              (X₀, ∅, πA₀, πB₀, gShift₀, 0, fun _ => 0)
            runMultiOps (singleRewindOps sd Δ out.πB' out.X_bcp)
            pure out)
          (fun out st' =>
            OrlinSearchInv c sd F_C f Δ out.X_res out.E_res out.πA' out.πB' out.gShift' ∧
            (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
            SingleBcpAligned sd out.πB' Δ st')
          (fun _ => B * (3 * r + 2 * n + 1)) by
      rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
      refine ⟨fun s₀ hs₀ => ?_, fun s₀ hs₀ => ?_⟩
      · have hh := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hfix s₀ hs₀)
        exact (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hh.1 s₀ rfl
      · exact ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hfix s₀ hs₀)).2 s₀ rfl
    intro s₀ hal
    have hadd := costHoare_runMultiOps (c := c) bcpCharge hB
      (singleAddCompOps sd Δ πA₀ 0 X₀) s₀
    have hloop_inv0 : SingleLoopInv c sd F_C f Δ πA₀ πB₀ X₀ ∅ πA₀ πB₀ gShift₀ 0 (fun _ => 0)
        (applyMultiOps c (singleAddCompOps sd Δ πA₀ 0 X₀) s₀) := by
      have hbcp0 := singleSearchBcpAligned_addComp (c := c) (shift' := 0)
        (singleSearchBcpAligned_empty (F := F) (πA₀ := πA₀) hal)
        (Finset.disjoint_empty_left X₀) (fun _ h => by simp at h) hinit.X_closed_F
      have hunion0 : (∅ : Finset (Fin r ⊕ Fin n)) ∪ X₀ = X₀ := Finset.empty_union X₀
      have hent0 : (fun v : Fin r ⊕ Fin n => if v ∈ X₀ then (0 : ℝ) else 0) = fun _ => 0 := by
        funext v; simp
      rw [hunion0, hent0] at hbcp0
      refine ⟨hinit, hbcp0, fun a => by simp, fun b => by simp⟩
    have hloop := costHoare_singleSearchLoop (c := c) (πA₀ := πA₀) (πB₀ := πB₀) hex hdef
      bcpCharge hB (r + 1) X₀ ∅ πA₀ πB₀ gShift₀ 0 (fun _ => 0) (by omega)
    have hloop' := hloop.consequence
      (pre' := fun st => st = applyMultiOps c (singleAddCompOps sd Δ πA₀ 0 X₀) s₀)
      (fun st hst' => hst' ▸ hloop_inv0) (fun _ _ h => h) (fun _ _ => le_rfl)
    let loopBud : ℕ :=
      B * ((r - (searchXA X₀).card + 1) + (r - (searchXA X₀).card) +
        (orlinAliveB sd Δ \ searchXB X₀).card)
    let rewBud : ℕ := B * (r + n)
    refine (hadd.bind (budget := fun _ => B * (singleAddCompOps sd Δ πA₀ 0 X₀).length +
      (loopBud + rewBud)) (next := fun _ _ => loopBud + rewBud)
      (fun _ => hloop'.bind (budget := fun _ => loopBud + rewBud)
        (next := fun _ _ => rewBud) (fun out => ?_) ?_) ?_).consequence
      (fun _ h => h) (fun _ _ h => h) fun _ _ => ?_
    · suffices hrew_fix : ∀ st₁ : Fin (r + 3) → BcpState r n,
          (OrlinSearchInv c sd F_C f Δ out.X_res out.E_res out.πA' out.πB' out.gShift' ∧
            (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out.X_res) ∧
            (∃ entryShift', SingleSearchBcpAligned sd F out.X_bcp πA₀ πB₀ Δ entryShift' st₁) ∧
            (∀ b ∈ orlinAliveB sd Δ \ searchXB out.X_bcp, out.πB' b = πB₀ b)) →
          (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = st₁)
            (do
              runMultiOps (singleRewindOps sd Δ out.πB' out.X_bcp)
              pure out)
            (fun out' st' =>
              OrlinSearchInv c sd F_C f Δ out'.X_res out'.E_res out'.πA' out'.πB' out'.gShift' ∧
              (∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ out'.X_res) ∧
              SingleBcpAligned sd out'.πB' Δ st')
            (fun _ => rewBud) by
        rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
        refine ⟨fun st₁ hst₁ => ?_, fun st₁ hst₁ => ?_⟩
        · have hh := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hrew_fix st₁ hst₁)
          exact (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hh.1 st₁ rfl
        · exact ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp
            (hrew_fix st₁ hst₁)).2 st₁ rfl
      intro st₁ ⟨hS_res, hHit_res, ⟨entryShift', hBcp_res⟩, hAgree⟩
      have hrew := costHoare_runMultiOps (c := c) bcpCharge hB
        (singleRewindOps sd Δ out.πB' out.X_bcp) st₁
      refine (hrew.bind (fun _ => StateTransitionSpec.CostHoare.pure _ fun st' hst' =>
        ⟨hS_res, hHit_res, hst' ▸ singleBcpAligned_rewind hBcp_res hAgree⟩)
        fun _ _ _ _ _ => le_rfl).consequence
        (fun _ h => h) (fun _ _ h => h) fun _ _ =>
          Nat.mul_le_mul_left B (singleRewindOps_length sd Δ out.πB' out.X_bcp)
    · intro _ _ _ _ _; exact le_rfl
    · intro _ _ _ _ _; exact le_rfl
    · dsimp only [loopBud, rewBud]
      rw [singleAddCompOps_length, ← Nat.mul_add, ← Nat.mul_add]
      refine Nat.mul_le_mul_left B ?_
      have hXA0_le : (searchXA X₀).card ≤ r := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (searchXA X₀)
      have hB0_sum :
          (orlinAliveB sd Δ ∩ searchXB X₀).card + (orlinAliveB sd Δ \ searchXB X₀).card ≤ n := by
        have hdisj :
            Disjoint (orlinAliveB sd Δ ∩ searchXB X₀) (orlinAliveB sd Δ \ searchXB X₀) :=
          Finset.disjoint_left.mpr fun b h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hunion :
            (orlinAliveB sd Δ ∩ searchXB X₀) ∪ (orlinAliveB sd Δ \ searchXB X₀) =
              orlinAliveB sd Δ := by
          ext b; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases h : b ∈ searchXB X₀ <;> simp [h]
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
        simpa [Fintype.card_fin] using Finset.card_le_univ (orlinAliveB sd Δ)
      omega

/-- BCP operations activating newly alive vertices in `idxIso r` for `singleOrlinEngine`. -/
private noncomputable def singleActivateAliveOps (sd : SupplyDemand (Fin r) (Fin n))
    (Δ Δ' globalShift : ℝ) : List (Fin (r + 3) × BcpOp r n) :=
  (finsetToListB (orlinAliveB sd Δ' \ orlinAliveB sd Δ)).map fun b =>
    (idxIso r, BcpOp.insertB b globalShift)

private theorem singleActivateAliveOps_length (sd : SupplyDemand (Fin r) (Fin n))
    (Δ Δ' globalShift : ℝ) (hle : Δ' ≤ Δ) :
    (singleActivateAliveOps sd Δ Δ' globalShift).length =
      (orlinAliveB sd Δ').card - (orlinAliveB sd Δ).card := by
  unfold singleActivateAliveOps
  rw [List.length_map, length_finsetToListB, Finset.card_sdiff_of_subset (aliveB_mono hle)]

/-- Single-BCP `OrlinEngine` operating exclusively on `idxIso r` (`pot = 0`,
`augBudget = 3 * r + 2 * n + 1`). -/
noncomputable def singleOrlinEngine (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n)) :
    OrlinEngine c sd where
  Aux := Unit
  initAux := ()
  bcpInv _ πB Δ _ st := SingleBcpAligned sd πB Δ st
  pot _ _ := 0
  augBudget := 3 * r + 2 * n + 1
  doInit Δ₀ := runMultiOps (initIsoOps sd Δ₀)
  doAct Δ Δ' gShift := runMultiOps (singleActivateAliveOps sd Δ Δ' gShift)
  doAug F_C f Δ πA πB gShift _ := do
    let out ← singleSearch c sd F_C f Δ πA πB gShift
    let (P, zS, zT) : List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n) :=
      have := Classical.dec (∃ P zS zT, IsContractedAugPath c sd F_C f out.πA' out.πB' Δ P zS zT ∧
        OrlinStateInv c sd F_C (pushPath Δ f P) out.πA' out.πB' Δ out.gShift')
      if h : ∃ P zS zT, IsContractedAugPath c sd F_C f out.πA' out.πB' Δ P zS zT ∧
          OrlinStateInv c sd F_C (pushPath Δ f P) out.πA' out.πB' Δ out.gShift' then
        let P := Classical.choose h
        let h1 := Classical.choose_spec h
        let zS := Classical.choose h1
        let zT := Classical.choose (Classical.choose_spec h1)
        (P, zS, zT)
      else ([], ∅, ∅)
    pure (P, zS, zT, pushPath Δ f P, out.πA', out.πB', out.gShift', ())

/-- Verification of `OrlinEngineValid` for `singleOrlinEngine`. -/
theorem singleOrlinEngine_valid {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    OrlinEngineValid (singleOrlinEngine c sd) bcpCharge B := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro Δ₀ _
    set s_emp : Fin (r + 3) → BcpState r n := fun _ => BcpState.empty r n
    have hrun := costHoare_runMultiOps (c := c) bcpCharge hB (initIsoOps sd Δ₀) s_emp
    refine hrun.consequence (fun _ h => h) (fun _ st hst => ?_)
      (fun _ _ => by rw [initIsoOps_length])
    subst hst
    have hins := applyMultiOps_insertB_same c (idxIso r) (finsetToListB (orlinAliveB sd Δ₀))
      (fun _ => 0) s_emp
    refine ⟨by rw [initIsoOps, hins.1]; exact BcpState.empty_activeA r n,
      by rw [initIsoOps, hins.2.2.1, BcpState.empty_activeB, Finset.empty_union,
        toFinset_finsetToListB],
      fun b hb => by rw [initIsoOps]; exact hins.2.2.2.1 b (mem_finsetToListB.mpr hb)⟩
  · intro F πB Δ Δ' gShift _ hle _ hdead
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
    refine ⟨fun s₀ hal => ?_, fun s₀ _ => ?_⟩
    · have hrun := costHoare_runMultiOps (c := c) bcpCharge hB
        (singleActivateAliveOps sd Δ Δ' gShift) s₀
      have hiff := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hrun
      have hpost := (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hiff.1 s₀ rfl
      refine ⟨hpost.1, ?_⟩
      change SingleBcpAligned sd πB Δ'
        ((multiBcpSpec (Fin (r + 3)) c).clientState s₀ (runMultiOps _))
      rw [hpost.2]
      set bs := finsetToListB (orlinAliveB sd Δ' \ orlinAliveB sd Δ)
      have hins := applyMultiOps_insertB_same c (idxIso r) bs (fun _ => gShift) s₀
      refine ⟨by rw [singleActivateAliveOps, hins.1, hal.active_A], ?_, ?_⟩
      · rw [singleActivateAliveOps, hins.2.2.1, hal.active_B, toFinset_finsetToListB]
        exact Finset.union_sdiff_of_subset (aliveB_mono hle)
      · intro b hb
        rw [singleActivateAliveOps]
        by_cases hbm : b ∈ bs
        · rw [hins.2.2.2.1 b hbm]
          exact (hdead b (Finset.mem_sdiff.mp (mem_finsetToListB.mp hbm)).2).symm
        · rw [hins.2.2.2.2 b hbm]
          have hb0 : b ∈ orlinAliveB sd Δ := by
            by_contra hnot
            exact hbm (mem_finsetToListB.mpr (Finset.mem_sdiff.mpr ⟨hb, hnot⟩))
          exact hal.weight_B b hb0
    · have hrun := costHoare_runMultiOps (c := c) bcpCharge hB
        (singleActivateAliveOps sd Δ Δ' gShift) s₀
      have hcost := ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hrun).2 s₀ rfl
      rw [singleActivateAliveOps_length sd Δ Δ' gShift hle] at hcost
      exact hcost
  · intro F_C f Δ πA πB gShift _ hst hex hdef s₀ hal
    have hch := costHoare_singleSearch hst hex hdef bcpCharge hB
    have hiff := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hch
    have hpost := ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hiff.1 s₀ hal).2
    have hcost := hiff.2 s₀ hal
    dsimp only [singleOrlinEngine]
    set D := multiBcpSpec (Fin (r + 3)) c
    set p0 := singleSearch c sd F_C f Δ πA πB gShift
    set out := D.clientResult s₀ p0
    have hex_P : ∃ P zS zT, IsContractedAugPath c sd F_C f out.πA' out.πB' Δ P zS zT ∧
        OrlinStateInv c sd F_C (pushPath Δ f P) out.πA' out.πB' Δ out.gShift' :=
      orlinSearchInv_extract_path hpost.1 hpost.2.1
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientHistory_bind, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.run_runClient]
    rw [dite_eq_left_of_eq_true (eq_true hex_P)]
    rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientHistory_pure]
    set P := Classical.choose hex_P
    set hP1 := Classical.choose_spec hex_P
    set zS := Classical.choose hP1
    set hP2 := Classical.choose_spec hP1
    set zT := Classical.choose hP2
    have ⟨haug, hst'⟩ := Classical.choose_spec hP2
    refine ⟨haug, rfl, hst', hpost.2.2, ?_⟩
    have hcost' : D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p0) ≤
        B * (3 * r + 2 * n + 1) := hcost
    change D.totalCost (multiBcpCharge bcpCharge) s₀ (D.clientHistory s₀ p0) + 0 + B * 0 ≤
      B * 0 + B * (3 * r + 2 * n + 1)
    omega

/-! ### Unified `orlinTransport` Client, Monotone Budget, and Theorem 1.3 -/

/-- When `r = 0`, a balanced `SupplyDemand (Fin r) (Fin n)` forces `n = 0`. -/
private theorem eq_zero_of_supplyDemand_fin_zero {r n : ℕ} (hr0 : r = 0)
    (sd : SupplyDemand (Fin r) (Fin n)) : n = 0 := by
  subst hr0
  by_contra hne
  have hpos : 0 < n := Nat.pos_of_ne_zero hne
  have hbal := sd.balanced
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hbal
  have hlt : ∑ b : Fin n, sd.demandB b < 0 :=
    Finset.sum_neg (fun b _ => sd.demandB_neg b) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  omega

/-- Unique trivial `TransportMap` when `r = 0` (and hence `n = 0`). -/
private def emptyTransportMap {r n : ℕ} (hr0 : r = 0) (sd : SupplyDemand (Fin r) (Fin n)) :
    TransportMap sd where
  val a _ := absurd a.2 (by omega)
  nonneg a _ := absurd a.2 (by omega)
  row_sum a := absurd a.2 (by omega)
  col_sum b := absurd b.2 (by have := eq_zero_of_supplyDemand_fin_zero hr0 sd; omega)

/-- Unified Orlin transportation client selecting the faster of `starOrlinEngine` and
`singleOrlinEngine` for the given `(r, n)`. -/
noncomputable def orlinTransport (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n)) :
    (multiBcpSpec (Fin (r + 3)) c).Client (TransportMap sd) :=
  if hr : 0 < r then
    if starSearchBcpBudget r n + 12 * r ≤ 3 * r + 2 * n + 1 then
      runOrlinEngine c sd hr (starOrlinEngine c sd)
    else
      runOrlinEngine c sd hr (singleOrlinEngine c sd)
  else
    pure (emptyTransportMap (by omega) sd)

/-- Monotone upper-bound budget for `orlinTransport` under BCP cost bound `B`
(`r = 0` gives `0`). -/
@[expose] def orlinTransportBudget (B r n : ℕ) : ℕ :=
  if r = 0 then 0
  else
    let r' := min r n
    B * n + B * orlinMaxAugs (r' + n) *
      min (29 * (r' + 1) * (Nat.sqrt n + 1)) (5 * n + 1)

private theorem orlinMaxAugs_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    orlinMaxAugs N₁ ≤ orlinMaxAugs N₂ := by
  rw [orlinMaxAugs_eq, orlinMaxAugs_eq, orlinEpochLen_eq, orlinEpochLen_eq]
  have hlog : Nat.log 2 (N₁ + 1) ≤ Nat.log 2 (N₂ + 1) := Nat.log_mono_right (by omega)
  have h1 : 4 * N₁ * (2 * Nat.log 2 (N₁ + 1) + 10 + 1) ≤
      4 * N₂ * (2 * Nat.log 2 (N₂ + 1) + 10 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 h) (by omega)
  omega

theorem orlinTransportBudget_mono {B₁ B₂ r₁ r₂ n₁ n₂ : ℕ}
    (hB : B₁ ≤ B₂) (hr : r₁ ≤ r₂) (hn : n₁ ≤ n₂) :
    orlinTransportBudget B₁ r₁ n₁ ≤ orlinTransportBudget B₂ r₂ n₂ := by
  unfold orlinTransportBudget
  by_cases h0 : r₁ = 0
  · simp [h0]
  · have h02 : r₂ ≠ 0 := by omega
    simp only [h0, h02, ↓reduceIte]
    have hr' : min r₁ n₁ ≤ min r₂ n₂ := min_le_min hr hn
    have haug : orlinMaxAugs (min r₁ n₁ + n₁) ≤ orlinMaxAugs (min r₂ n₂ + n₂) :=
      orlinMaxAugs_mono (by omega)
    have hsq : Nat.sqrt n₁ ≤ Nat.sqrt n₂ := Nat.sqrt_le_sqrt hn
    have hmin : min (29 * (min r₁ n₁ + 1) * (Nat.sqrt n₁ + 1)) (5 * n₁ + 1) ≤
        min (29 * (min r₂ n₂ + 1) * (Nat.sqrt n₂ + 1)) (5 * n₂ + 1) :=
      min_le_min (Nat.mul_le_mul (Nat.mul_le_mul_left 29 (by omega)) (by omega)) (by omega)
    exact Nat.add_le_add (Nat.mul_le_mul hB hn)
      (Nat.mul_le_mul (Nat.mul_le_mul hB haug) hmin)

/-- **Unified `CostHoare` Theorem for `orlinTransport`**:
For any nonnegative cost matrix `c : Fin r × Fin n → ℝ` with `r ≤ n` and balanced
`sd : SupplyDemand (Fin r) (Fin n)`, `orlinTransport c sd` computes a provably optimal real-valued
transportation map within `orlinTransportBudget B r n`. -/
theorem costHoare_orlinTransport {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    (hnn : ∀ e, 0 ≤ c e) (hrn : r ≤ n)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge)
      (· = fun _ => BcpState.empty r n)
      (orlinTransport c sd)
      (fun τ _ => IsOptimalTransportMap c τ)
      (fun _ => orlinTransportBudget B r n) := by
  unfold orlinTransport
  by_cases hr : 0 < r
  · simp only [hr, ↓reduceDIte]
    have hmin_le : min (starSearchBcpBudget r n + 12 * r) (3 * r + 2 * n + 1) ≤
        min (29 * (r + 1) * (Nat.sqrt n + 1)) (5 * n + 1) := by
      refine le_min ?_ ?_
      · by_cases hsq : r ≤ Nat.sqrt n
        · exact (min_le_left _ _).trans (by
            have h1 := starSearchBcpBudget_le_of_le_sqrt hsq; nlinarith)
        · have hgt : Nat.sqrt n + 1 ≤ r := by omega
          have hn_lt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
          have hn_le : n ≤ r * (Nat.sqrt n + 1) := by nlinarith
          exact (min_le_right _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by omega)
    have hbud_eq : orlinTransportBudget B r n =
        B * n + B * orlinMaxAugs (r + n) * min (29 * (r + 1) * (Nat.sqrt n + 1)) (5 * n + 1) := by
      unfold orlinTransportBudget
      simp only [show r ≠ 0 by omega, ↓reduceIte, min_eq_left hrn]
    split_ifs with hcmp
    · have h := costHoare_runOrlinEngine hr hnn (starOrlinEngine c sd) bcpCharge
        (starOrlinEngine_valid bcpCharge hB)
      refine h.consequence (fun _ h => h) (fun _ _ h => h) fun _ _ => ?_
      rw [hbud_eq]
      have haug_le : (starOrlinEngine c sd).augBudget ≤
          min (29 * (r + 1) * (Nat.sqrt n + 1)) (5 * n + 1) := by
        simpa [starOrlinEngine, min_eq_left hcmp] using hmin_le
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ haug_le) _
    · have h := costHoare_runOrlinEngine hr hnn (singleOrlinEngine c sd) bcpCharge
        (singleOrlinEngine_valid bcpCharge hB)
      refine h.consequence (fun _ h => h) (fun _ _ h => h) fun _ _ => ?_
      rw [hbud_eq]
      have haug_le : (singleOrlinEngine c sd).augBudget ≤
          min (29 * (r + 1) * (Nat.sqrt n + 1)) (5 * n + 1) := by
        simpa [singleOrlinEngine, min_eq_right (Nat.le_of_not_ge hcmp)] using hmin_le
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ haug_le) _
  · have hr0 : r = 0 := by omega
    subst hr0
    simp only [lt_self_iff_false, ↓reduceDIte]
    have hbud0 : orlinTransportBudget B 0 n = 0 := by simp [orlinTransportBudget]
    rw [hbud0]
    refine StateTransitionSpec.CostHoare.pure _ fun _ _ => ?_
    intro τ'
    simp [TransportMap.cost_eq_sum]

/-- Pull back a `SupplyDemand` along side equivalences `eA : ιA ≃ ιA'` and `eB : ιB ≃ ιB'`. -/
def pullbackSupplyDemand {ιA ιB ιA' ιB' : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιA'] [Fintype ιB'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (sd : SupplyDemand ιA' ιB') : SupplyDemand ιA ιB where
  supplyA a := sd.supplyA (eA a)
  demandB b := sd.demandB (eB b)
  supplyA_pos a := sd.supplyA_pos (eA a)
  demandB_neg b := sd.demandB_neg (eB b)
  balanced := by
    rw [Equiv.sum_comp eA sd.supplyA, Equiv.sum_comp eB sd.demandB]
    exact sd.balanced

/-- Pull back a `TransportMap` from `Fin A.card × Fin B.card` to `↥A × ↥B`. -/
def transportMapToSubtype {ιA ιB ιA' ιB' : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιA'] [Fintype ιB'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    {sd : SupplyDemand ιA' ιB'} (τ : TransportMap (pullbackSupplyDemand eA eB sd)) :
    TransportMap sd where
  val a' b' := τ.val (eA.symm a') (eB.symm b')
  nonneg a' b' := τ.nonneg _ _
  row_sum a' := by
    rw [Equiv.sum_comp eB.symm (fun b => τ.val (eA.symm a') b)]
    simpa [pullbackSupplyDemand] using τ.row_sum (eA.symm a')
  col_sum b' := by
    rw [Equiv.sum_comp eA.symm (fun a => τ.val a (eB.symm b'))]
    simpa [pullbackSupplyDemand] using τ.col_sum (eB.symm b')

private theorem isOptimalTransportMap_transportMapToSubtype {ιA ιB ιA' ιB' : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιA'] [Fintype ιB']
    (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    {sd : SupplyDemand ιA' ιB'} {c' : ιA' × ιB' → ℝ}
    {τ : TransportMap (pullbackSupplyDemand eA eB sd)}
    (hτ : IsOptimalTransportMap (fun p => c' (eA p.1, eB p.2)) τ) :
    IsOptimalTransportMap c' (transportMapToSubtype eA eB τ) := by
  intro τ'
  let τ₀ : TransportMap (pullbackSupplyDemand eA eB sd) :=
    { val := fun a b => τ'.val (eA a) (eB b)
      nonneg := fun a b => τ'.nonneg _ _
      row_sum := fun a => by
        rw [Equiv.sum_comp eB (fun b' => τ'.val (eA a) b')]
        simpa [pullbackSupplyDemand] using τ'.row_sum (eA a)
      col_sum := fun b => by
        rw [Equiv.sum_comp eA (fun a' => τ'.val a' (eB b))]
        simpa [pullbackSupplyDemand] using τ'.col_sum (eB b) }
  have hle := hτ τ₀
  have hcost1 : (transportMapToSubtype eA eB τ).cost c' =
      τ.cost (fun p => c' (eA p.1, eB p.2)) := by
    simp only [TransportMap.cost_eq_sum, transportMapToSubtype]
    rw [← Equiv.sum_comp eA]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp eB]
    simp only [Equiv.symm_apply_apply]
  have hcost2 : τ'.cost c' = τ₀.cost (fun p => c' (eA p.1, eB p.2)) := by
    rw [TransportMap.cost_eq_sum, TransportMap.cost_eq_sum]
    rw [← Equiv.sum_comp eA]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp eB]
  rw [hcost1, hcost2]
  exact hle

/-- Asymptotic `O(min(n^2, r n √n) (log n)^(d + 1))` bound for `orlinTransportBudget`. -/
private theorem orlinTransportBudget_isBigO (C d : ℕ) :
    (fun x : ℕ × ℕ => (orlinTransportBudget (C * (Nat.log 2 x.2 + 1) ^ d) x.1 x.2 : ℝ))
      =O[Filter.comap Prod.snd Filter.atTop]
      (fun x : ℕ × ℕ =>
        ((min (x.2 ^ 2) (x.1 * x.2 * Nat.sqrt x.2) * (Nat.log 2 x.2) ^ (d + 1) : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((18329 * C * 2 ^ d : ℕ) : ℝ)
    (Filter.eventually_comap.mpr ?_)
  filter_upwards [Filter.eventually_ge_atTop 2] with _ hn ⟨r, n⟩ rfl
  rw [Real.norm_natCast, Real.norm_natCast]
  suffices hnat : orlinTransportBudget (C * (Nat.log 2 n + 1) ^ d) r n ≤
      18329 * C * 2 ^ d * (min (n ^ 2) (r * n * Nat.sqrt n) * (Nat.log 2 n) ^ (d + 1)) by
    exact_mod_cast hnat
  unfold orlinTransportBudget
  by_cases hr0 : r = 0
  · simp [hr0]
  · simp only [hr0, ↓reduceIte]
    set r' := min r n
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr'_pos : 1 ≤ r' := le_min hr_pos (by omega)
    have hr'_le_n : r' ≤ n := min_le_right r n
    have hr'_le_r : r' ≤ r := min_le_left r n
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hsq_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hpl_le : C * (Nat.log 2 n + 1) ^ d ≤ C * 2 ^ d * (Nat.log 2 n) ^ d := by
      have hpow : (Nat.log 2 n + 1) ^ d ≤ 2 ^ d * (Nat.log 2 n) ^ d := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
      calc C * (Nat.log 2 n + 1) ^ d
        _ ≤ C * (2 ^ d * (Nat.log 2 n) ^ d) := Nat.mul_le_mul_left C hpow
        _ = C * 2 ^ d * (Nat.log 2 n) ^ d := by ring
    have hlog_N : Nat.log 2 (r' + n + 1) ≤ Nat.log 2 n + 2 := by
      have h4n : r' + n + 1 ≤ n * 2 * 2 := by omega
      have h1 : Nat.log 2 (r' + n + 1) ≤ Nat.log 2 (n * 2 * 2) := Nat.log_mono_right h4n
      have h2 : Nat.log 2 (n * 2 * 2) = Nat.log 2 n + 2 := by
        rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega)]
      omega
    have haugs_le : orlinMaxAugs (r' + n) ≤ 158 * n * Nat.log 2 n := by
      rw [orlinMaxAugs_eq, orlinEpochLen_eq]
      have hEp : 2 * Nat.log 2 (r' + n + 1) + 10 + 1 ≤ 17 * Nat.log 2 n := by omega
      have h1 : 4 * (r' + n) * (2 * Nat.log 2 (r' + n + 1) + 10 + 1) ≤
          4 * (2 * n) * (17 * Nat.log 2 n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hEp
      have h2 : 10 * (r' + n) + 2 ≤ 22 * n * Nat.log 2 n := by nlinarith
      nlinarith
    have hmin_step : min (29 * (r' + 1) * (Nat.sqrt n + 1)) (5 * n + 1) ≤
        116 * min n (r * Nat.sqrt n) := by
      by_cases hcmp : n ≤ r * Nat.sqrt n
      · rw [min_eq_left hcmp]
        exact (min_le_right _ _).trans (by omega)
      · rw [min_eq_right (Nat.le_of_not_ge hcmp)]
        have h1 : 29 * (r' + 1) * (Nat.sqrt n + 1) ≤ 29 * (2 * r) * (2 * Nat.sqrt n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 29 (by omega)) (by omega)
        exact (min_le_left _ _).trans (by nlinarith)
    have hmin_mul : n * min n (r * Nat.sqrt n) = min (n ^ 2) (r * n * Nat.sqrt n) := by
      by_cases hcmp : n ≤ r * Nat.sqrt n
      · have hcmp' : n ^ 2 ≤ r * n * Nat.sqrt n := by
          have := Nat.mul_le_mul_left n hcmp; linarith
        rw [min_eq_left hcmp, min_eq_left hcmp']; ring
      · have hcmp' : r * n * Nat.sqrt n ≤ n ^ 2 := by
          have := Nat.mul_le_mul_left n (Nat.le_of_not_ge hcmp); linarith
        rw [min_eq_right (Nat.le_of_not_ge hcmp), min_eq_right hcmp']; ring
    have hn_le_min : n ≤ min (n ^ 2) (r * n * Nat.sqrt n) := by
      have hrsq : 1 ≤ r * Nat.sqrt n := Nat.mul_pos hr_pos hsq_pos
      refine le_min (by nlinarith) ?_
      have hmul := Nat.mul_le_mul_left n hrsq
      linarith
    have hprod_le : orlinMaxAugs (r' + n) *
          min (29 * (r' + 1) * (Nat.sqrt n + 1)) (5 * n + 1) ≤
        18328 * (min (n ^ 2) (r * n * Nat.sqrt n) * Nat.log 2 n) := by
      calc orlinMaxAugs (r' + n) * min (29 * (r' + 1) * (Nat.sqrt n + 1)) (5 * n + 1)
        _ ≤ (158 * n * Nat.log 2 n) * (116 * min n (r * Nat.sqrt n)) :=
            Nat.mul_le_mul haugs_le hmin_step
        _ = 18328 * ((n * min n (r * Nat.sqrt n)) * Nat.log 2 n) := by ring
        _ = 18328 * (min (n ^ 2) (r * n * Nat.sqrt n) * Nat.log 2 n) := by rw [hmin_mul]
    have hterm1 : n ≤ min (n ^ 2) (r * n * Nat.sqrt n) * Nat.log 2 n :=
      hn_le_min.trans (Nat.le_mul_of_pos_right _ hL)
    set B0 := C * (Nat.log 2 n + 1) ^ d
    calc B0 * n + B0 * orlinMaxAugs (r' + n) *
          min (29 * (r' + 1) * (Nat.sqrt n + 1)) (5 * n + 1)
      _ = B0 * (n + orlinMaxAugs (r' + n) *
            min (29 * (r' + 1) * (Nat.sqrt n + 1)) (5 * n + 1)) := by ring
      _ ≤ (C * 2 ^ d * (Nat.log 2 n) ^ d) *
            (18329 * (min (n ^ 2) (r * n * Nat.sqrt n) * Nat.log 2 n)) :=
          Nat.mul_le_mul hpl_le (by omega)
      _ = 18329 * C * 2 ^ d * (min (n ^ 2) (r * n * Nat.sqrt n) * (Nat.log 2 n) ^ (d + 1)) := by
          rw [pow_succ]; ring

/-- **Theorem 1.3** (`theorem:orlin`, `main.tex:391-397`):
Given two planar point sets `A` and `B` of sizes `r` and `n` respectively with `r ≤ n`, along with
a balanced integer supply-demand function `sd : SupplyDemand ↥A ↥B`, for any dynamic BCP data
structure with `O((log n)^d)` per-operation time (such as Kaplan et al. [KMRSS17]), `orlinTransport`
computes an optimal real-valued transportation map between `A` and `B` under `c(a, b) = ‖a - b‖_p^q`
in `O(min(n^2, r n^(3/2)) (log n)^(d + 1))` time. -/
theorem theorem_orlin (p q : ℕ+) (C d : ℕ) :
    ∃ f : ℕ × ℕ → ℕ,
      Monotone f ∧
      (fun x : ℕ × ℕ => (f x : ℝ))
        =O[Filter.comap Prod.snd Filter.atTop]
        (fun x : ℕ × ℕ =>
          ((min (x.2 ^ 2) (x.1 * x.2 * Nat.sqrt x.2) * (Nat.log 2 x.2) ^ (d + 1) : ℕ) : ℝ)) ∧
      ∀ (r n : ℕ) (A B : Finset (EuclideanSpace ℝ (Fin 2))) (sd : SupplyDemand ↥A ↥B),
        A.card = r → B.card = n → r ≤ n →
        let eA := A.equivFin.symm
        let eB := B.equivFin.symm
        let c : Fin A.card × Fin B.card → ℝ := fun e => lpDistPow p q (eA e.1).1 (eB e.2).1
        ∀ bcpCharge : Fin (A.card + 3) → BcpState A.card B.card → BcpOp A.card B.card → ℕ,
          (∀ idx s op, bcpCharge idx s op ≤ C * (Nat.log 2 n + 1) ^ d) →
          (multiBcpSpec (Fin (A.card + 3)) c).CostHoare (multiBcpCharge bcpCharge)
            (· = fun _ => BcpState.empty A.card B.card)
            (do
              let τ ← orlinTransport c (pullbackSupplyDemand eA eB sd)
              pure (transportMapToSubtype eA eB τ))
            (fun τ _ => IsOptimalTransportMap (planarCost p q A B) τ)
            (fun _ => f (r, n)) := by
  let polylog (n : ℕ) : ℕ := C * (Nat.log 2 n + 1) ^ d
  refine ⟨fun x => orlinTransportBudget (polylog x.2) x.1 x.2, ?_,
    orlinTransportBudget_isBigO C d, ?_⟩
  · rintro ⟨r₁, n₁⟩ ⟨r₂, n₂⟩ ⟨hr, hn⟩
    have hpl : polylog n₁ ≤ polylog n₂ :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hn) 1) d)
    exact orlinTransportBudget_mono hpl hr hn
  · intro r n A B sd hAr hBn hrn eA eB c bcpCharge hcharge
    have hch := costHoare_orlinTransport (c := c) (sd := pullbackSupplyDemand eA eB sd)
      (fun e => lpDistPow_nonneg p q _ _) (by omega) bcpCharge hcharge
    have hbind := hch.bind
      (post := fun τ' _ => IsOptimalTransportMap (planarCost p q A B) τ')
      (fun τ => StateTransitionSpec.CostHoare.pure (transportMapToSubtype eA eB τ)
        (post := fun τ' _ => IsOptimalTransportMap (planarCost p q A B) τ')
        fun _ hτ => isOptimalTransportMap_transportMapToSubtype (c' := planarCost p q A B) eA eB hτ)
      fun _ _ _ _ _ => le_rfl
    exact hbind.consequence (fun _ h => h) (fun _ _ h => h) fun _ _ => by
      simp [hAr, hBn, polylog]

end

end Papers.arxiv_1903_09358
