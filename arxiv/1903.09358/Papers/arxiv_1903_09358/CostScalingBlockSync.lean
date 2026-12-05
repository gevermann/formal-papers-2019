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

public import Papers.arxiv_1903_09358.CostScalingBlockOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Final 4-BCP Sync After Blocking Flow (Section 3.3)

Synchronizes the four dynamic BCP structures from `BlockBcpAligned` back to
`RefineBcpAligned k f' (recoverDeadPotStrict k θ f' π)` in `≤ 510 * k * B` cost via
Lemma 3.7 (`lemma_cost_scale_count`, `main.tex:1108-1122`).
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Final 4-BCP Sync After Blocking Flow (`O(k * B)` via Lemma 3.7) -/

/-- Synchronize the 4 BCP structures from `BlockBcpAligned k f₀ π st` to
`RefineBcpAligned k f' (recoverDeadPotStrict k θ f' π)` touching only `resIncident st.g`
(`≤ 48k` by Lemma 3.7) and alive/excess sets (`≤ 30k`), in `≤ 510 * k * B` cost. -/
noncomputable def syncBlockBcp (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ : IntPseudoflow r n) (π : NetVertex r n → ℝ) (st : BlockState r n) :
    (multiBcpSpec (Fin 4) c).Client Unit := do
  let f' := augmentFlow f₀ st.g
  let π' := recoverDeadPotStrict k θ f' π
  let del1A := (List.finRange r).filter fun a =>
    decide (.left a ∈ resIncident st.g ∧ a ∉ deadA k f')
  let ins1A := (List.finRange r).filter fun a =>
    decide (.left a ∈ resIncident st.g ∧ a ∈ deadA k f')
  let del2B := (List.finRange n).filter fun b =>
    decide (.right b ∈ resIncident st.g ∧ b ∉ deadB k f')
  let ins2B := (List.finRange n).filter fun b =>
    decide (.right b ∈ resIncident st.g ∧ b ∈ deadB k f')
  let delOldB := (List.finRange n).filter fun b => decide (b ∈ aliveB k f₀)
  let insNewB := (List.finRange n).filter fun b => decide (b ∈ aliveB k f' \ excB k f')
  let insExcA' := (List.finRange r).filter fun a => decide (a ∈ excA k f')
  let _ ← (do
    let _ ← (do deleteListB (0 : Fin 4) delOldB
                insertListB (0 : Fin 4) (fun b => π' (.right b)) insNewB)
    insertListA (0 : Fin 4) (fun a => π' (.left a)) insExcA')
  let _ ← (do
    let _ ← (do deleteListA (1 : Fin 4) del1A
                insertListA (1 : Fin 4) (fun _ => 0) ins1A)
    (do deleteListB (1 : Fin 4) delOldB
        insertListB (1 : Fin 4) (fun b => π' (.right b)) insNewB))
  let _ ← (do
    let _ ← (do deleteListB (2 : Fin 4) del2B
                insertListB (2 : Fin 4) (fun _ => 0) ins2B)
    insertListA (2 : Fin 4) (fun a => π' (.left a)) insExcA')
  (do
    let _ ← (do deleteListA (3 : Fin 4) del1A
                insertListA (3 : Fin 4) (fun _ => 0) ins1A)
    (do deleteListB (3 : Fin 4) del2B
        insertListB (3 : Fin 4) (fun _ => 0) ins2B))

private theorem replaceListA_costHoare {c : Fin r × Fin n → ℝ}
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : Fin 4)
    (del ins : List (Fin r)) (wA : Fin r → ℝ) (s₀ : Fin 4 → BcpState r n) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
      (do deleteListA idx del; insertListA idx wA ins)
      (fun _ s =>
        (∀ j, j ≠ idx → s j = s₀ j) ∧
        (s idx).activeA = ((s₀ idx).activeA \ del.toFinset) ∪ ins.toFinset ∧
        (s idx).activeB = (s₀ idx).activeB ∧
        (∀ a, (s idx).weightA a = if a ∈ ins then wA a else (s₀ idx).weightA a) ∧
        (s idx).weightB = (s₀ idx).weightB)
      (fun _ => B * (del.length + ins.length)) := by
  have h1 := costHoare_deleteListA (c := c) bcpCharge hB idx del s₀
  refine h1.bind (next := fun _ _ => B * ins.length) (fun _ => ?_)
    (fun _ _ _ _ _ => by ring_nf; omega)
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hstep : ∀ s₁,
      ((∀ j, j ≠ idx → s₁ j = s₀ j) ∧ (s₁ idx).activeA = (s₀ idx).activeA \ del.toFinset ∧
        (s₁ idx).activeB = (s₀ idx).activeB ∧ (s₁ idx).weightA = (s₀ idx).weightA ∧
        (s₁ idx).weightB = (s₀ idx).weightB) →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
        (insertListA idx wA ins)
        (fun _ s =>
          (∀ j, j ≠ idx → s j = s₀ j) ∧
          (s idx).activeA = ((s₀ idx).activeA \ del.toFinset) ∪ ins.toFinset ∧
          (s idx).activeB = (s₀ idx).activeB ∧
          (∀ a, (s idx).weightA a = if a ∈ ins then wA a else (s₀ idx).weightA a) ∧
          (s idx).weightB = (s₀ idx).weightB)
        (fun _ => B * ins.length) := by
    intro s₁ hs₁
    have h2 := costHoare_insertListA (c := c) bcpCharge hB idx wA ins s₁
    exact h2.consequence (fun _ h => h) (fun _ s₂ hs₂ =>
      ⟨fun j hj => (hs₂.1 j hj).trans (hs₁.1 j hj), by rw [hs₂.2.1, hs₁.2.1],
        by rw [hs₂.2.2.1, hs₁.2.2.1], fun a => by rw [hs₂.2.2.2.1 a, hs₁.2.2.2.1],
        by rw [hs₂.2.2.2.2, hs₁.2.2.2.2]⟩) (fun _ _ => le_rfl)
  exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).1) s₁ rfl,
    fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).2 s₁ rfl⟩

private theorem replaceListB_costHoare {c : Fin r × Fin n → ℝ}
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : Fin 4)
    (del ins : List (Fin n)) (wB : Fin n → ℝ) (s₀ : Fin 4 → BcpState r n) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
      (do deleteListB idx del; insertListB idx wB ins)
      (fun _ s =>
        (∀ j, j ≠ idx → s j = s₀ j) ∧
        (s idx).activeA = (s₀ idx).activeA ∧
        (s idx).activeB = ((s₀ idx).activeB \ del.toFinset) ∪ ins.toFinset ∧
        (s idx).weightA = (s₀ idx).weightA ∧
        (∀ b, (s idx).weightB b = if b ∈ ins then wB b else (s₀ idx).weightB b))
      (fun _ => B * (del.length + ins.length)) := by
  have h1 := costHoare_deleteListB (c := c) bcpCharge hB idx del s₀
  refine h1.bind (next := fun _ _ => B * ins.length) (fun _ => ?_)
    (fun _ _ _ _ _ => by ring_nf; omega)
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hstep : ∀ s₁,
      ((∀ j, j ≠ idx → s₁ j = s₀ j) ∧ (s₁ idx).activeA = (s₀ idx).activeA ∧
        (s₁ idx).activeB = (s₀ idx).activeB \ del.toFinset ∧
        (s₁ idx).weightA = (s₀ idx).weightA ∧ (s₁ idx).weightB = (s₀ idx).weightB) →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
        (insertListB idx wB ins)
        (fun _ s =>
          (∀ j, j ≠ idx → s j = s₀ j) ∧
          (s idx).activeA = (s₀ idx).activeA ∧
          (s idx).activeB = ((s₀ idx).activeB \ del.toFinset) ∪ ins.toFinset ∧
          (s idx).weightA = (s₀ idx).weightA ∧
          (∀ b, (s idx).weightB b = if b ∈ ins then wB b else (s₀ idx).weightB b))
        (fun _ => B * ins.length) := by
    intro s₁ hs₁
    have h2 := costHoare_insertListB (c := c) bcpCharge hB idx wB ins s₁
    exact h2.consequence (fun _ h => h) (fun _ s₂ hs₂ =>
      ⟨fun j hj => (hs₂.1 j hj).trans (hs₁.1 j hj), by rw [hs₂.2.1, hs₁.2.1],
        by rw [hs₂.2.2.1, hs₁.2.2.1], by rw [hs₂.2.2.2.1, hs₁.2.2.2.1],
        fun b => by rw [hs₂.2.2.2.2 b, hs₁.2.2.2.2]⟩) (fun _ _ => le_rfl)
  exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).1) s₁ rfl,
    fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).2 s₁ rfl⟩

theorem costHoare_syncBlockBcp {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ : IntPseudoflow r n} (hexc₀ : totalExcess k f₀ ≤ 3 * k)
    {π : NetVertex r n → ℝ} {st : BlockState r n}
    (hg : IsStrictAdmissibleResFlow c f₀ π st.g)
    (hexc' : totalExcess k (augmentFlow f₀ st.g) ≤ 3 * k)
    (huA_sub : st.uA ⊆ deadA k f₀) (huB_sub : st.uB ⊆ deadB k f₀)
    (husedA : ∀ a ∈ deadA k f₀, a ∉ st.uA → .left a ∈ resIncident st.g)
    (husedB : ∀ b ∈ deadB k f₀, b ∉ st.uB → .right b ∈ resIncident st.g)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    let f' := augmentFlow f₀ st.g
    let π' := recoverDeadPotStrict k θ f' π
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (BlockBcpAligned k f₀ π st)
      (syncBlockBcp c k θ f₀ π st)
      (fun _ s => RefineBcpAligned k f' π' s)
      (fun _ => 510 * k * B) := by
  dsimp only
  set f' := augmentFlow f₀ st.g
  set π' := recoverDeadPotStrict k θ f' π
  obtain ⟨hal0, _, hinc_le, hchg⟩ := lemma_cost_scale_count hexc₀ hg.isAdmissible hexc'
  have hal' : (aliveA k f').card + (aliveB k f').card ≤ 30 * k := by
    have h1 := card_alive_le k f'
    have h2 := lemma_supp_size_pseudoflow k f'
    omega
  set del1A := (List.finRange r).filter fun a =>
    decide (.left a ∈ resIncident st.g ∧ a ∉ deadA k f')
  set ins1A := (List.finRange r).filter fun a =>
    decide (.left a ∈ resIncident st.g ∧ a ∈ deadA k f')
  set del2B := (List.finRange n).filter fun b =>
    decide (.right b ∈ resIncident st.g ∧ b ∉ deadB k f')
  set ins2B := (List.finRange n).filter fun b =>
    decide (.right b ∈ resIncident st.g ∧ b ∈ deadB k f')
  set delOldB := (List.finRange n).filter fun b => decide (b ∈ aliveB k f₀)
  set insNewB := (List.finRange n).filter fun b => decide (b ∈ aliveB k f' \ excB k f')
  set insExcA' := (List.finRange r).filter fun a => decide (a ∈ excA k f')
  -- Length bounds from Lemma 3.7
  have hlen_del1A : del1A.length ≤ 48 * k := by
    have hnd : del1A.Nodup := (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnd,
      ← Finset.card_image_of_injective _ (fun _ _ h => NetVertex.left.inj h)]
    refine (Finset.card_le_card fun v hv => ?_).trans hinc_le
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact (by simpa [del1A] using List.mem_toFinset.mp ha : _ ∧ _).1
  have hlen_ins1A : ins1A.length ≤ 48 * k := by
    have hnd : ins1A.Nodup := (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnd,
      ← Finset.card_image_of_injective _ (fun _ _ h => NetVertex.left.inj h)]
    refine (Finset.card_le_card fun v hv => ?_).trans hinc_le
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact (by simpa [ins1A] using List.mem_toFinset.mp ha : _ ∧ _).1
  have hlen_del2B : del2B.length ≤ 48 * k := by
    have hnd : del2B.Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd,
      ← Finset.card_image_of_injective _ (fun _ _ h => NetVertex.right.inj h)]
    refine (Finset.card_le_card fun v hv => ?_).trans hinc_le
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact (by simpa [del2B] using List.mem_toFinset.mp hb : _ ∧ _).1
  have hlen_ins2B : ins2B.length ≤ 48 * k := by
    have hnd : ins2B.Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd,
      ← Finset.card_image_of_injective _ (fun _ _ h => NetVertex.right.inj h)]
    refine (Finset.card_le_card fun v hv => ?_).trans hinc_le
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact (by simpa [ins2B] using List.mem_toFinset.mp hb : _ ∧ _).1
  have hlen_delOldB : delOldB.length ≤ 30 * k := by
    have hnd : delOldB.Nodup := (List.nodup_finRange n).filter _
    have hset : delOldB.toFinset = aliveB k f₀ := by ext b; simp [delOldB]
    rw [← List.toFinset_card_of_nodup hnd, hset]; omega
  have hlen_insNewB : insNewB.length ≤ 30 * k := by
    have hnd : insNewB.Nodup := (List.nodup_finRange n).filter _
    have hset : insNewB.toFinset = aliveB k f' \ excB k f' := by ext b; simp [insNewB]
    rw [← List.toFinset_card_of_nodup hnd, hset]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
  have hlen_insExcA' : insExcA'.length ≤ 3 * k := by
    have hnd : insExcA'.Nodup := (List.nodup_finRange r).filter _
    have hset : insExcA'.toFinset = excA k f' := by ext a; simp [insExcA']
    rw [← List.toFinset_card_of_nodup hnd, hset]
    exact (card_excA_le k f').trans hexc'
  -- Exact active-set identities after each update
  have hdeadA_eq : (st.uA \ del1A.toFinset) ∪ ins1A.toFinset = deadA k f' := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, del1A, ins1A,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro (⟨hau, hndel⟩ | ⟨_, hd'⟩)
      · by_contra hnd'
        have hd0 : a ∈ deadA k f₀ := huA_sub hau
        have hinc : NetVertex.left (n := n) a ∈ resIncident st.g := by
          refine hchg (.left a) ?_
          rw [← mem_aliveA_iff, ← mem_aliveA_iff]
          have h1 : a ∉ aliveA k f₀ := fun h =>
            ((mem_aliveA_iff k f₀ a).mp h) ((mem_deadA_iff k f₀ a).mp hd0)
          have h2 : a ∈ aliveA k f' := (mem_aliveA_iff k f' a).mpr
            (mt (mem_deadA_iff k f' a).mpr hnd')
          tauto
        exact hndel ⟨hinc, hnd'⟩
      · exact hd'
    · intro hd'
      by_cases hinc : NetVertex.left (n := n) a ∈ resIncident st.g
      · exact Or.inr ⟨hinc, hd'⟩
      · refine Or.inl ⟨?_, fun h => h.2 hd'⟩
        have hd0 : a ∈ deadA k f₀ := by
          by_contra hnd0
          have h1 : IsAlive k f₀ (.left a) := mt (mem_deadA_iff k f₀ a).mpr hnd0
          have h2 : ¬IsAlive k f' (.left a) := fun h => h ((mem_deadA_iff k f' a).mp hd')
          exact hinc (hchg (.left a) (by tauto))
        by_contra hnu
        exact hinc (husedA a hd0 hnu)
  have hdeadB_eq : (st.uB \ del2B.toFinset) ∪ ins2B.toFinset = deadB k f' := by
    ext b
    simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, del2B, ins2B,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro (⟨hbu, hndel⟩ | ⟨_, hd'⟩)
      · by_contra hnd'
        have hd0 : b ∈ deadB k f₀ := huB_sub hbu
        have hinc : NetVertex.right (r := r) b ∈ resIncident st.g := by
          refine hchg (.right b) ?_
          have h1 : ¬IsAlive k f₀ (.right b) := fun h => h ((mem_deadB_iff k f₀ b).mp hd0)
          have h2 : IsAlive k f' (.right b) := mt (mem_deadB_iff k f' b).mpr hnd'
          tauto
        exact hndel ⟨hinc, hnd'⟩
      · exact hd'
    · intro hd'
      by_cases hinc : NetVertex.right (r := r) b ∈ resIncident st.g
      · exact Or.inr ⟨hinc, hd'⟩
      · refine Or.inl ⟨?_, fun h => h.2 hd'⟩
        have hd0 : b ∈ deadB k f₀ := by
          by_contra hnd0
          have h1 : IsAlive k f₀ (.right b) := mt (mem_deadB_iff k f₀ b).mpr hnd0
          have h2 : ¬IsAlive k f' (.right b) := fun h => h ((mem_deadB_iff k f' b).mp hd')
          exact hinc (hchg (.right b) (by tauto))
        by_contra hnu
        exact hinc (husedB b hd0 hnu)
  have hB_clear :
      ((aliveB k f₀).filter (fun b => .right b ∉ st.blocked)) \ delOldB.toFinset = ∅ := by
    ext b; simp [delOldB]; tauto
  have hinsNewB_set : insNewB.toFinset = aliveB k f' \ excB k f' := by ext b; simp [insNewB]
  have hinsExcA'_set : insExcA'.toFinset = excA k f' := by ext a; simp [insExcA']
  have hupd0 : ∀ s₀, BlockBcpAligned k f₀ π st s₀ →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (do
          let _ ← (do deleteListB (0 : Fin 4) delOldB
                      insertListB (0 : Fin 4) (fun b => π' (.right b)) insNewB)
          insertListA (0 : Fin 4) (fun a => π' (.left a)) insExcA')
        (fun _ s =>
          (∀ j, j ≠ 0 → s j = s₀ j) ∧
          (s 0).activeA = excA k f' ∧ (s 0).activeB = aliveB k f' \ excB k f' ∧
          (∀ a ∈ excA k f', (s 0).weightA a = π' (.left a)) ∧
          (∀ b ∈ aliveB k f' \ excB k f', (s 0).weightB b = π' (.right b)))
        (fun _ => B * (delOldB.length + insNewB.length + insExcA'.length)) := by
    intro s₀ hal0
    have ha := replaceListB_costHoare (c := c) bcpCharge hB 0 delOldB insNewB
      (fun b => π' (.right b)) s₀
    refine ha.bind (next := fun _ _ => B * insExcA'.length) (fun _ => ?_)
      (fun _ _ _ _ _ => by ring_nf; omega)
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    have hst : ∀ s₁,
        ((∀ j, j ≠ 0 → s₁ j = s₀ j) ∧ (s₁ 0).activeA = (s₀ 0).activeA ∧
          (s₁ 0).activeB = ((s₀ 0).activeB \ delOldB.toFinset) ∪ insNewB.toFinset ∧
          (s₁ 0).weightA = (s₀ 0).weightA ∧
          (∀ b, (s₁ 0).weightB b = if b ∈ insNewB then π' (.right b) else (s₀ 0).weightB b)) →
        (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
          (insertListA (0 : Fin 4) (fun a => π' (.left a)) insExcA')
          (fun _ s =>
            (∀ j, j ≠ 0 → s j = s₀ j) ∧
            (s 0).activeA = excA k f' ∧ (s 0).activeB = aliveB k f' \ excB k f' ∧
            (∀ a ∈ excA k f', (s 0).weightA a = π' (.left a)) ∧
            (∀ b ∈ aliveB k f' \ excB k f', (s 0).weightB b = π' (.right b)))
          (fun _ => B * insExcA'.length) := by
      intro s₁ hs₁
      have hb := costHoare_insertListA (c := c) bcpCharge hB 0 (fun a => π' (.left a)) insExcA' s₁
      refine hb.consequence (fun _ h => h) (fun _ s₂ hs₂ =>
        ⟨fun j hj => (hs₂.1 j hj).trans (hs₁.1 j hj),
          by rw [hs₂.2.1, hs₁.2.1, hal0.act0A, Finset.empty_union, hinsExcA'_set],
          by rw [hs₂.2.2.1, hs₁.2.2.1, hal0.act0B, hB_clear, Finset.empty_union, hinsNewB_set],
          fun a ha => by rw [hs₂.2.2.2.1 a]; simp [insExcA', ha],
          fun b hb => by
            rw [hs₂.2.2.2.2, hs₁.2.2.2.2 b]
            have hm : b ∈ insNewB := by simp [insNewB, Finset.mem_sdiff.mp hb]
            simp [hm]⟩) (fun _ _ => le_rfl)
    exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
      ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hst s₁ hs₁)).1) s₁ rfl,
      fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hst s₁ hs₁)).2 s₁ rfl⟩
  -- Compose all 4 BCP phases sequentially via a clean frame helper
  have hframe : ∀ (idx : Fin 4) (prog : (multiBcpSpec (Fin 4) c).Client Unit)
      (P : BcpState r n → Prop) (Q : BcpState r n → Prop) (cost : ℕ),
      (∀ s, P (s idx) →
        (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s) prog
          (fun _ s' => (∀ j, j ≠ idx → s' j = s j) ∧ Q (s' idx)) (fun _ => cost)) →
      ∀ (Inv : (Fin 4 → BcpState r n) → Prop),
        (∀ s s', (∀ j, j ≠ idx → s' j = s j) → Inv s → Inv s') →
        (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
          (fun s => Inv s ∧ P (s idx)) prog (fun _ s => Inv s ∧ Q (s idx)) (fun _ => cost) := by
    intro idx prog P Q cost hstep Inv hInv
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s ⟨hi, hp⟩ => ?_,
      fun s ⟨_, hp⟩ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s hp)).2 s rfl⟩
    have hh := ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s hp)).1) s rfl
    exact ⟨hh.1, hInv s _ hh.2.1 hi, hh.2.2⟩
  -- Per-index frame specs for BCP 0, 1, 2, 3
  let Q0 (b : BcpState r n) : Prop :=
    b.activeA = excA k f' ∧ b.activeB = aliveB k f' \ excB k f' ∧
    (∀ a ∈ excA k f', b.weightA a = π' (.left a)) ∧
    (∀ y ∈ aliveB k f' \ excB k f', b.weightB y = π' (.right y))
  let Q1 (b : BcpState r n) : Prop :=
    b.activeA = deadA k f' ∧ b.activeB = aliveB k f' \ excB k f' ∧
    (∀ a ∈ deadA k f', b.weightA a = 0) ∧
    (∀ y ∈ aliveB k f' \ excB k f', b.weightB y = π' (.right y))
  let Q2 (b : BcpState r n) : Prop :=
    b.activeA = excA k f' ∧ b.activeB = deadB k f' ∧
    (∀ a ∈ excA k f', b.weightA a = π' (.left a)) ∧
    (∀ y ∈ deadB k f', b.weightB y = 0)
  let Q3 (b : BcpState r n) : Prop :=
    b.activeA = deadA k f' ∧ b.activeB = deadB k f' ∧
    (∀ a ∈ deadA k f', b.weightA a = 0) ∧
    (∀ y ∈ deadB k f', b.weightB y = 0)
  have h1_local : ∀ s, (s 1).activeA = st.uA ∧
      (s 1).activeB = (aliveB k f₀).filter (fun b => .right b ∉ st.blocked) ∧
      (∀ a ∈ st.uA, (s 1).weightA a = 0) →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s)
        (do
          let _ ← (do deleteListA (1 : Fin 4) del1A
                      insertListA (1 : Fin 4) (fun _ => 0) ins1A)
          (do deleteListB (1 : Fin 4) delOldB
              insertListB (1 : Fin 4) (fun b => π' (.right b)) insNewB))
        (fun _ s' => (∀ j, j ≠ 1 → s' j = s j) ∧ Q1 (s' 1))
        (fun _ => B * (del1A.length + ins1A.length + delOldB.length + insNewB.length)) := by
    intro s ⟨h1A, h1B, hw1A⟩
    have ha := replaceListA_costHoare (c := c) bcpCharge hB 1 del1A ins1A (fun _ => 0) s
    refine ha.bind (next := fun _ _ => B * (delOldB.length + insNewB.length)) (fun _ => ?_)
      (fun _ _ _ _ _ => by ring_nf; omega)
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    have hst : ∀ s₁,
        ((∀ j, j ≠ 1 → s₁ j = s j) ∧
          (s₁ 1).activeA = ((s 1).activeA \ del1A.toFinset) ∪ ins1A.toFinset ∧
          (s₁ 1).activeB = (s 1).activeB ∧
          (∀ a, (s₁ 1).weightA a = if a ∈ ins1A then 0 else (s 1).weightA a) ∧
          (s₁ 1).weightB = (s 1).weightB) →
        (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
          (do deleteListB (1 : Fin 4) delOldB
              insertListB (1 : Fin 4) (fun b => π' (.right b)) insNewB)
          (fun _ s₂ => (∀ j, j ≠ 1 → s₂ j = s j) ∧ Q1 (s₂ 1))
          (fun _ => B * (delOldB.length + insNewB.length)) := by
      intro s₁ hs₁
      have hb := replaceListB_costHoare (c := c) bcpCharge hB 1 delOldB insNewB
        (fun b => π' (.right b)) s₁
      refine hb.consequence (fun _ h => h) (fun _ s₂ hs₂ =>
        ⟨fun j hj => (hs₂.1 j hj).trans (hs₁.1 j hj),
          by rw [hs₂.2.1, hs₁.2.1, h1A, hdeadA_eq],
          by rw [hs₂.2.2.1, hs₁.2.2.1, h1B, hB_clear, Finset.empty_union, hinsNewB_set],
          fun a ha => by
            rw [hs₂.2.2.2.1, hs₁.2.2.2.1 a]
            split_ifs with hmem
            · rfl
            · rw [← hdeadA_eq] at ha
              rcases Finset.mem_union.mp ha with h1 | h2
              · exact hw1A a (Finset.mem_sdiff.mp h1).1
              · exact absurd (List.mem_toFinset.mp h2) hmem,
          fun b hb => by
            rw [hs₂.2.2.2.2 b]
            have hm : b ∈ insNewB := by simp [insNewB, Finset.mem_sdiff.mp hb]
            simp [hm]⟩) (fun _ _ => le_rfl)
    exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
      ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hst s₁ hs₁)).1) s₁ rfl,
      fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hst s₁ hs₁)).2 s₁ rfl⟩
  have h2_local : ∀ s, (s 2).activeA = ∅ ∧ (s 2).activeB = st.uB ∧
      (∀ b ∈ st.uB, (s 2).weightB b = 0) →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s)
        (do
          let _ ← (do deleteListB (2 : Fin 4) del2B
                      insertListB (2 : Fin 4) (fun _ => 0) ins2B)
          insertListA (2 : Fin 4) (fun a => π' (.left a)) insExcA')
        (fun _ s' => (∀ j, j ≠ 2 → s' j = s j) ∧ Q2 (s' 2))
        (fun _ => B * (del2B.length + ins2B.length + insExcA'.length)) := by
    intro s ⟨h2A, h2B, hw2B⟩
    have ha := replaceListB_costHoare (c := c) bcpCharge hB 2 del2B ins2B (fun _ => 0) s
    refine ha.bind (next := fun _ _ => B * insExcA'.length) (fun _ => ?_)
      (fun _ _ _ _ _ => by ring_nf; omega)
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    have hst : ∀ s₁,
        ((∀ j, j ≠ 2 → s₁ j = s j) ∧ (s₁ 2).activeA = (s 2).activeA ∧
          (s₁ 2).activeB = ((s 2).activeB \ del2B.toFinset) ∪ ins2B.toFinset ∧
          (s₁ 2).weightA = (s 2).weightA ∧
          (∀ b, (s₁ 2).weightB b = if b ∈ ins2B then 0 else (s 2).weightB b)) →
        (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
          (insertListA (2 : Fin 4) (fun a => π' (.left a)) insExcA')
          (fun _ s₂ => (∀ j, j ≠ 2 → s₂ j = s j) ∧ Q2 (s₂ 2))
          (fun _ => B * insExcA'.length) := by
      intro s₁ hs₁
      have hb := costHoare_insertListA (c := c) bcpCharge hB 2 (fun a => π' (.left a)) insExcA' s₁
      refine hb.consequence (fun _ h => h) (fun _ s₂ hs₂ =>
        ⟨fun j hj => (hs₂.1 j hj).trans (hs₁.1 j hj),
          by rw [hs₂.2.1, hs₁.2.1, h2A, Finset.empty_union, hinsExcA'_set],
          by rw [hs₂.2.2.1, hs₁.2.2.1, h2B, hdeadB_eq],
          fun a ha => by rw [hs₂.2.2.2.1 a]; simp [insExcA', ha],
          fun b hb => by
            rw [hs₂.2.2.2.2, hs₁.2.2.2.2 b]
            split_ifs with hmem
            · rfl
            · rw [← hdeadB_eq] at hb
              rcases Finset.mem_union.mp hb with h1 | h2
              · exact hw2B b (Finset.mem_sdiff.mp h1).1
              · exact absurd (List.mem_toFinset.mp h2) hmem⟩) (fun _ _ => le_rfl)
    exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
      ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hst s₁ hs₁)).1) s₁ rfl,
      fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hst s₁ hs₁)).2 s₁ rfl⟩
  have h3_local : ∀ s, (s 3).activeA = st.uA ∧ (s 3).activeB = st.uB ∧
      (∀ a ∈ st.uA, (s 3).weightA a = 0) ∧ (∀ b ∈ st.uB, (s 3).weightB b = 0) →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s)
        (do
          let _ ← (do deleteListA (3 : Fin 4) del1A
                      insertListA (3 : Fin 4) (fun _ => 0) ins1A)
          (do deleteListB (3 : Fin 4) del2B
              insertListB (3 : Fin 4) (fun _ => 0) ins2B))
        (fun _ s' => (∀ j, j ≠ 3 → s' j = s j) ∧ Q3 (s' 3))
        (fun _ => B * (del1A.length + ins1A.length + del2B.length + ins2B.length)) := by
    intro s ⟨h3A, h3B, hw3A, hw3B⟩
    have ha := replaceListA_costHoare (c := c) bcpCharge hB 3 del1A ins1A (fun _ => 0) s
    refine ha.bind (next := fun _ _ => B * (del2B.length + ins2B.length)) (fun _ => ?_)
      (fun _ _ _ _ _ => by ring_nf; omega)
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    have hst : ∀ s₁,
        ((∀ j, j ≠ 3 → s₁ j = s j) ∧
          (s₁ 3).activeA = ((s 3).activeA \ del1A.toFinset) ∪ ins1A.toFinset ∧
          (s₁ 3).activeB = (s 3).activeB ∧
          (∀ a, (s₁ 3).weightA a = if a ∈ ins1A then 0 else (s 3).weightA a) ∧
          (s₁ 3).weightB = (s 3).weightB) →
        (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
          (do deleteListB (3 : Fin 4) del2B
              insertListB (3 : Fin 4) (fun _ => 0) ins2B)
          (fun _ s₂ => (∀ j, j ≠ 3 → s₂ j = s j) ∧ Q3 (s₂ 3))
          (fun _ => B * (del2B.length + ins2B.length)) := by
      intro s₁ hs₁
      have hb := replaceListB_costHoare (c := c) bcpCharge hB 3 del2B ins2B (fun _ => 0) s₁
      refine hb.consequence (fun _ h => h) (fun _ s₂ hs₂ =>
        ⟨fun j hj => (hs₂.1 j hj).trans (hs₁.1 j hj),
          by rw [hs₂.2.1, hs₁.2.1, h3A, hdeadA_eq],
          by rw [hs₂.2.2.1, hs₁.2.2.1, h3B, hdeadB_eq],
          fun a ha => by
            rw [hs₂.2.2.2.1, hs₁.2.2.2.1 a]
            split_ifs with hmem
            · rfl
            · rw [← hdeadA_eq] at ha
              rcases Finset.mem_union.mp ha with h1 | h2
              · exact hw3A a (Finset.mem_sdiff.mp h1).1
              · exact absurd (List.mem_toFinset.mp h2) hmem,
          fun b hb => by
            rw [hs₂.2.2.2.2 b]
            split_ifs with hmem
            · rfl
            · rw [hs₁.2.2.2.2]
              rw [← hdeadB_eq] at hb
              rcases Finset.mem_union.mp hb with h1 | h2
              · exact hw3B b (Finset.mem_sdiff.mp h1).1
              · exact absurd (List.mem_toFinset.mp h2) hmem⟩) (fun _ _ => le_rfl)
    exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
      ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hst s₁ hs₁)).1) s₁ rfl,
      fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hst s₁ hs₁)).2 s₁ rfl⟩
  -- Assemble the 4 framed steps in sequence
  let P1 (b : BcpState r n) : Prop :=
    b.activeA = st.uA ∧ b.activeB = (aliveB k f₀).filter (fun y => .right y ∉ st.blocked) ∧
    ∀ a ∈ st.uA, b.weightA a = 0
  let P2 (b : BcpState r n) : Prop :=
    b.activeA = ∅ ∧ b.activeB = st.uB ∧ ∀ y ∈ st.uB, b.weightB y = 0
  let P3 (b : BcpState r n) : Prop :=
    b.activeA = st.uA ∧ b.activeB = st.uB ∧
    (∀ a ∈ st.uA, b.weightA a = 0) ∧ (∀ y ∈ st.uB, b.weightB y = 0)
  have hf3 := hframe 3 _ P3 Q3 _ h3_local
    (fun s => Q0 (s 0) ∧ Q1 (s 1) ∧ Q2 (s 2))
    (fun s s' h ⟨h0, h1, h2⟩ =>
      ⟨h 0 (by decide) ▸ h0, h 1 (by decide) ▸ h1, h 2 (by decide) ▸ h2⟩)
  have hf2 := hframe 2 _ P2 Q2 _ h2_local
    (fun s => Q0 (s 0) ∧ Q1 (s 1) ∧ P3 (s 3))
    (fun s s' h ⟨h0, h1, h3⟩ =>
      ⟨h 0 (by decide) ▸ h0, h 1 (by decide) ▸ h1, h 3 (by decide) ▸ h3⟩)
  have hf1 := hframe 1 _ P1 Q1 _ h1_local
    (fun s => Q0 (s 0) ∧ P2 (s 2) ∧ P3 (s 3))
    (fun s s' h ⟨h0, h2, h3⟩ =>
      ⟨h 0 (by decide) ▸ h0, h 2 (by decide) ▸ h2, h 3 (by decide) ▸ h3⟩)
  have h23 := (hf2.consequence (fun _ h => h)
    (fun _ _ ⟨⟨h0, h1, h3⟩, h2⟩ => ⟨⟨h0, h1, h2⟩, h3⟩) (fun _ _ => le_rfl)).bind
    (next := fun _ _ => B * (del1A.length + ins1A.length + del2B.length + ins2B.length))
    (budget := fun _ => B * (del2B.length + ins2B.length + insExcA'.length) +
      B * (del1A.length + ins1A.length + del2B.length + ins2B.length))
    (fun _ => hf3) (fun _ _ _ _ _ => le_rfl)
  have h123 := (hf1.consequence (fun _ h => h)
    (fun _ _ ⟨⟨h0, h2, h3⟩, h1⟩ => ⟨⟨h0, h1, h3⟩, h2⟩) (fun _ _ => le_rfl)).bind
    (next := fun _ _ => B * (del2B.length + ins2B.length + insExcA'.length) +
      B * (del1A.length + ins1A.length + del2B.length + ins2B.length))
    (budget := fun _ => B * (del1A.length + ins1A.length + delOldB.length + insNewB.length) +
      (B * (del2B.length + ins2B.length + insExcA'.length) +
        B * (del1A.length + ins1A.length + del2B.length + ins2B.length)))
    (fun _ => h23) (fun _ _ _ _ _ => le_rfl)
  unfold syncBlockBcp
  -- Group `syncBlockBcp` into the 4 per-BCP blocks matching `hupd0` and `h123`
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hall : ∀ s₀, BlockBcpAligned k f₀ π st s₀ →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (do
          let _ ← (do
            let _ ← (do deleteListB (0 : Fin 4) delOldB
                        insertListB (0 : Fin 4) (fun b => π' (.right b)) insNewB)
            insertListA (0 : Fin 4) (fun a => π' (.left a)) insExcA')
          let _ ← (do
            let _ ← (do deleteListA (1 : Fin 4) del1A
                        insertListA (1 : Fin 4) (fun _ => 0) ins1A)
            (do deleteListB (1 : Fin 4) delOldB
                insertListB (1 : Fin 4) (fun b => π' (.right b)) insNewB))
          let _ ← (do
            let _ ← (do deleteListB (2 : Fin 4) del2B
                        insertListB (2 : Fin 4) (fun _ => 0) ins2B)
            insertListA (2 : Fin 4) (fun a => π' (.left a)) insExcA')
          (do
            let _ ← (do deleteListA (3 : Fin 4) del1A
                        insertListA (3 : Fin 4) (fun _ => 0) ins1A)
            (do deleteListB (3 : Fin 4) del2B
                insertListB (3 : Fin 4) (fun _ => 0) ins2B)))
        (fun _ s => RefineBcpAligned k f' π' s)
        (fun _ => 510 * k * B) := by
    intro s₀ hal0
    have h0 := (hupd0 s₀ hal0).consequence
      (post' := fun _ (s : Fin 4 → BcpState r n) =>
        (Q0 (s 0) ∧ P2 (s 2) ∧ P3 (s 3)) ∧ P1 (s 1))
      (fun _ h => h) (fun _ s ⟨hoth, hq0⟩ =>
      ⟨⟨hq0, ⟨hoth 2 (by decide) ▸ hal0.act2A, hoth 2 (by decide) ▸ hal0.act2B,
          fun y hy => hoth 2 (by decide) ▸ hal0.wt2B y hy⟩,
        ⟨hoth 3 (by decide) ▸ hal0.act3A, hoth 3 (by decide) ▸ hal0.act3B,
          fun a ha => hoth 3 (by decide) ▸ hal0.wt3A a ha,
          fun y hy => hoth 3 (by decide) ▸ hal0.wt3B y hy⟩⟩,
        ⟨hoth 1 (by decide) ▸ hal0.act1A, hoth 1 (by decide) ▸ hal0.act1B,
          fun a ha => hoth 1 (by decide) ▸ hal0.wt1A a ha⟩⟩) (fun _ _ => le_rfl)
    refine (h0.bind
      (next := fun _ _ => B * (del1A.length + ins1A.length + delOldB.length + insNewB.length) +
        (B * (del2B.length + ins2B.length + insExcA'.length) +
          B * (del1A.length + ins1A.length + del2B.length + ins2B.length)))
      (budget := fun _ => B * (delOldB.length + insNewB.length + insExcA'.length) +
        (B * (del1A.length + ins1A.length + delOldB.length + insNewB.length) +
          (B * (del2B.length + ins2B.length + insExcA'.length) +
            B * (del1A.length + ins1A.length + del2B.length + ins2B.length))))
      (fun _ => h123) (fun _ _ _ _ _ => le_rfl)).consequence (fun _ h => h)
      (fun _ s ⟨⟨⟨h0A, h0B, hw0A, hw0B⟩, ⟨h1A, h1B, hw1A, hw1B⟩, ⟨h2A, h2B, hw2A, hw2B⟩⟩,
        h3A, h3B, hw3A, hw3B⟩ =>
        ⟨h0A, h0B, hw0A, hw0B, h1A, h1B, hw1A, hw1B, h2A, h2B, hw2A, hw2B,
          h3A, h3B, hw3A, hw3B⟩) fun _ _ => by
      have htot :
          (delOldB.length + insNewB.length + insExcA'.length) +
          (del1A.length + ins1A.length + delOldB.length + insNewB.length) +
          (del2B.length + ins2B.length + insExcA'.length) +
          (del1A.length + ins1A.length + del2B.length + ins2B.length) ≤ 510 * k := by omega
      have hmul : B * ((delOldB.length + insNewB.length + insExcA'.length) +
          (del1A.length + ins1A.length + delOldB.length + insNewB.length) +
          (del2B.length + ins2B.length + insExcA'.length) +
          (del1A.length + ins1A.length + del2B.length + ins2B.length)) ≤ B * (510 * k) :=
        Nat.mul_le_mul_left B htot
      have hring :
          B * (delOldB.length + insNewB.length + insExcA'.length) +
          (B * (del1A.length + ins1A.length + delOldB.length + insNewB.length) +
            (B * (del2B.length + ins2B.length + insExcA'.length) +
              B * (del1A.length + ins1A.length + del2B.length + ins2B.length))) =
          B * ((delOldB.length + insNewB.length + insExcA'.length) +
            (del1A.length + ins1A.length + delOldB.length + insNewB.length) +
            (del2B.length + ins2B.length + insExcA'.length) +
            (del1A.length + ins1A.length + del2B.length + ins2B.length)) := by ring
      have hring2 : B * (510 * k) = 510 * k * B := by ring
      omega
  exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₀ h =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ h)).1) s₀ rfl,
    fun s₀ h => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ h)).2 s₀ rfl⟩

end

end Papers.arxiv_1903_09358
