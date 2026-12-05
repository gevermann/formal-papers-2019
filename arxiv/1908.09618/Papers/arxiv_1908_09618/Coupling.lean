module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Coviello Gonzalez, Marek Chrobak, "A
   Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips",
   arXiv:1908.09618, https://arxiv.org/abs/1908.09618. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_1908_09618.MixingGraph

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graph Coupling `G₂ • G₁` for Mixing Graphs

This module formalizes the graph-coupling operation `G₂ • G₁` from Section 2 of Coviello Gonzalez
and Chrobak (`arXiv:1908.09618`): repeatedly matching sinks of `G₁` with sources of `G₂` carrying
identical concentrations, deleting matched sink/source pairs, and splicing their incident edges.

## Main definitions

- `Papers.arxiv_1908_09618.MixingGraph.PortMatching`: maximal label-preserving matching between
  sinks of `G₁` and sources of `G₂`.
- `Papers.arxiv_1908_09618.MixingGraph.maxMatch`: computable construction of a maximal matching.
- `Papers.arxiv_1908_09618.MixingGraph.coupleWith` and `couple`: graph coupling `G₂ • G₁`.

## Main results

- `Papers.arxiv_1908_09618.MixingGraph.inputConfig_couple`:
  `(couple G₂ G₁).inputConfig = G₁.inputConfig + (G₂.inputConfig - G₁.outputConfig)`.
- `Papers.arxiv_1908_09618.MixingGraph.outputConfig_couple`:
  `(couple G₂ G₁).outputConfig = (G₁.outputConfig - G₂.inputConfig) + G₂.outputConfig`.
- `Papers.arxiv_1908_09618.MixingGraph.numMixers_couple`:
  `(couple G₂ G₁).numMixers = G₁.numMixers + G₂.numMixers`.
-/

public section

namespace Papers.arxiv_1908_09618
namespace MixingGraph

/-- A maximal label-preserving matching between `s₁` sinks of `G₁` and `s₂` sources of `G₂`. -/
structure PortMatching {s₁ s₂ : ℕ} (f₁ : Fin s₁ → ℚ) (f₂ : Fin s₂ → ℚ) where
  /-- Number of matched sink–source pairs. -/
  k : ℕ
  /-- `k ≤ s₁`. -/
  hk₁ : k ≤ s₁
  /-- `k ≤ s₂`. -/
  hk₂ : k ≤ s₂
  /-- Decomposition of `Fin s₁` into `k` matched sinks and `s₁ - k` unmatched sinks. -/
  e₁ : Fin s₁ ≃ Fin k ⊕ Fin (s₁ - k)
  /-- Decomposition of `Fin s₂` into `k` matched sources and `s₂ - k` unmatched sources. -/
  e₂ : Fin s₂ ≃ Fin k ⊕ Fin (s₂ - k)
  /-- Every matched sink–source pair carries identical concentration labels. -/
  label_eq : ∀ r : Fin k, f₁ (e₁.symm (.inl r)) = f₂ (e₂.symm (.inl r))
  /-- Maximality: no unmatched sink of `G₁` shares a concentration with an unmatched source of `G₂`.
  -/
  maximal : ∀ (i : Fin (s₁ - k)) (j : Fin (s₂ - k)),
    f₁ (e₁.symm (.inr i)) ≠ f₂ (e₂.symm (.inr j))

private def composeViaInterface {X Y A B K : Type*}
    (f : X ≃ A ⊕ K) (g : K ⊕ B ≃ Y) : X ⊕ B ≃ A ⊕ Y where
  toFun
    | .inl x => match f x with
      | .inl a => .inl a
      | .inr r => .inr (g (.inl r))
    | .inr b => .inr (g (.inr b))
  invFun
    | .inl a => .inl (f.symm (.inl a))
    | .inr y => match g.symm y with
      | .inl r => .inl (f.symm (.inr r))
      | .inr b => .inr b
  left_inv p := by
    cases p with
    | inl x =>
      cases h : f x with
      | inl a =>
        dsimp only
        rw [h]
        dsimp only
        rw [← h, Equiv.symm_apply_apply]
      | inr r =>
        dsimp only
        rw [h]
        dsimp only
        rw [Equiv.symm_apply_apply]
        dsimp only
        rw [← h, Equiv.symm_apply_apply]
    | inr b => simp
  right_inv q := by
    cases q with
    | inl a => simp
    | inr y =>
      cases h : g.symm y with
      | inl r =>
        dsimp only
        rw [h]
        dsimp only
        rw [Equiv.apply_symm_apply]
        dsimp only
        rw [← h, Equiv.apply_symm_apply]
      | inr b =>
        dsimp only
        rw [h]
        dsimp only
        rw [← h, Equiv.apply_symm_apply]

/-- Splitting `Fin (n + 1) ≃ Fin n ⊕ Unit` by peeling off `Fin.last n`. -/
@[expose] def finSplitLast (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit where
  toFun := Fin.lastCases (.inr ()) (fun i => .inl i)
  invFun
    | .inl i => i.castSucc
    | .inr () => Fin.last n
  left_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv x := by
    rcases x with i | ⟨⟩
    · simp
    · simp

theorem finSplitLast_castSucc (n : ℕ) (i : Fin n) :
    finSplitLast n i.castSucc = .inl i := by
  simp [finSplitLast]

theorem finSplitLast_last (n : ℕ) :
    finSplitLast n (Fin.last n) = .inr () := by
  simp [finSplitLast]

theorem finSplitLast_symm_inl (n : ℕ) (i : Fin n) :
    (finSplitLast n).symm (.inl i) = i.castSucc := rfl

theorem finSplitLast_symm_inr (n : ℕ) :
    (finSplitLast n).symm (.inr ()) = Fin.last n := rfl

private def finExtractElem {n : ℕ} (j₀ : Fin (n + 1)) : Fin (n + 1) ≃ Unit ⊕ Fin n :=
  (Equiv.swap j₀ (Fin.last n)).trans ((finSplitLast n).trans (Equiv.sumComm _ _))

/-- Computable construction of a maximal `PortMatching` between `f₁` and `f₂`. -/
def maxMatch : ∀ {s₁ s₂ : ℕ} (f₁ : Fin s₁ → ℚ) (f₂ : Fin s₂ → ℚ), PortMatching f₁ f₂
  | 0, s₂, _, _ =>
    { k := 0
      hk₁ := Nat.zero_le 0
      hk₂ := Nat.zero_le s₂
      e₁ := (Equiv.emptySum (Fin 0) (Fin 0)).symm
      e₂ := (Equiv.emptySum (Fin 0) (Fin s₂)).symm
      label_eq := fun r => Fin.elim0 r
      maximal := fun i => Fin.elim0 i }
  | s₁ + 1, s₂, f₁, f₂ =>
    let M := maxMatch (fun i : Fin s₁ => f₁ i.castSucc) f₂
    let target := f₁ (Fin.last s₁)
    if hex : ∃ j : Fin (s₂ - M.k), f₂ (M.e₂.symm (.inr j)) = target then
      let j₀ : Fin (s₂ - M.k) := Fin.find _ hex
      have hj₀ : f₂ (M.e₂.symm (.inr j₀)) = target := Fin.find_spec hex
      have hk2_lt : M.k < s₂ := by
        have hpos : 0 < s₂ - M.k := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
        omega
      have hsub1 : s₁ + 1 - (M.k + 1) = s₁ - M.k := by omega
      have hsub2 : s₂ - M.k = (s₂ - (M.k + 1)) + 1 := by omega
      let e1_step : Fin (s₁ + 1) ≃ Fin (M.k + 1) ⊕ Fin (s₁ + 1 - (M.k + 1)) :=
        (finSplitLast s₁).trans
          ((Equiv.sumCongr M.e₁ (Equiv.refl Unit)).trans
            ((Equiv.sumAssoc _ _ _).trans
              ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
                ((Equiv.sumAssoc _ _ _).symm.trans
                  (Equiv.sumCongr (finSplitLast M.k).symm (finCongr hsub1.symm))))))
      let j₀' : Fin ((s₂ - (M.k + 1)) + 1) := finCongr hsub2 j₀
      let e2_step : Fin s₂ ≃ Fin (M.k + 1) ⊕ Fin (s₂ - (M.k + 1)) :=
        M.e₂.trans
          ((Equiv.sumCongr (Equiv.refl _) ((finCongr hsub2).trans (finExtractElem j₀'))).trans
            ((Equiv.sumAssoc _ _ _).symm.trans
              (Equiv.sumCongr (finSplitLast M.k).symm (Equiv.refl _))))
      { k := M.k + 1
        hk₁ := by have := M.hk₁; omega
        hk₂ := by omega
        e₁ := e1_step
        e₂ := e2_step
        label_eq := fun r => by
          refine Fin.lastCases ?_ ?_ r
          · have hs1 : e1_step.symm (.inl (Fin.last M.k)) = Fin.last s₁ := by
              simp [e1_step, finSplitLast]
            have hs2 : e2_step.symm (.inl (Fin.last M.k)) = M.e₂.symm (.inr j₀) := by
              simp [e2_step, finSplitLast, finExtractElem, j₀']
            rw [hs1, hs2, hj₀]
          · intro r'
            have hs1 : e1_step.symm (.inl r'.castSucc) = (M.e₁.symm (.inl r')).castSucc := by
              simp [e1_step, finSplitLast]
            have hs2 : e2_step.symm (.inl r'.castSucc) = M.e₂.symm (.inl r') := by
              simp [e2_step, finSplitLast]
            rw [hs1, hs2]
            exact M.label_eq r'
        maximal := fun i j => by
          have hs1 : e1_step.symm (.inr i) = (M.e₁.symm (.inr (finCongr hsub1 i))).castSucc := by
            simp [e1_step, finSplitLast]
          have hs2 : e2_step.symm (.inr j) =
              M.e₂.symm (.inr ((finCongr hsub2).symm
                (Equiv.swap j₀' (Fin.last (s₂ - (M.k + 1))) j.castSucc))) := by
            simp [e2_step, finExtractElem, finSplitLast]
          rw [hs1, hs2]
          exact M.maximal (finCongr hsub1 i)
            ((finCongr hsub2).symm (Equiv.swap j₀' (Fin.last (s₂ - (M.k + 1))) j.castSucc)) }
    else
      have hsub1 : s₁ + 1 - M.k = (s₁ - M.k) + 1 := by
        have := M.hk₁; omega
      let e1_step : Fin (s₁ + 1) ≃ Fin M.k ⊕ Fin (s₁ + 1 - M.k) :=
        (finSplitLast s₁).trans
          ((Equiv.sumCongr M.e₁ (Equiv.refl Unit)).trans
            ((Equiv.sumAssoc _ _ _).trans
              (Equiv.sumCongr (Equiv.refl _)
                ((finSplitLast (s₁ - M.k)).symm.trans (finCongr hsub1.symm)))))
      { k := M.k
        hk₁ := by have := M.hk₁; omega
        hk₂ := M.hk₂
        e₁ := e1_step
        e₂ := M.e₂
        label_eq := fun r => by
          have hs : e1_step.symm (.inl r) = (M.e₁.symm (.inl r)).castSucc := by
            simp [e1_step, finSplitLast]
          rw [hs]
          exact M.label_eq r
        maximal := fun i j => by
          cases hsplit : finSplitLast (s₁ - M.k) (finCongr hsub1 i) with
          | inl i' =>
            have hs : e1_step.symm (.inr i) = (M.e₁.symm (.inr i')).castSucc := by
              have hcast : (finCongr hsub1.symm).symm i = finCongr hsub1 i := rfl
              simp only [e1_step, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
                Sum.map_inr, Equiv.symm_symm, hcast, hsplit]
              simp [finSplitLast]
            rw [hs]
            exact M.maximal i' j
          | inr u =>
            cases u
            have hs : e1_step.symm (.inr i) = Fin.last s₁ := by
              have hcast : (finCongr hsub1.symm).symm i = finCongr hsub1 i := rfl
              simp only [e1_step, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
                Sum.map_inr, Equiv.symm_symm, hcast, hsplit]
              simp [finSplitLast]
            rw [hs]
            intro heq
            exact hex ⟨j, heq.symm⟩ }

private theorem univ_val_split_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β ⊕ γ) :
    (Finset.univ : Finset α).val =
      (Finset.univ : Finset β).val.map (fun b => e.symm (.inl b)) +
        (Finset.univ : Finset γ).val.map (fun c => e.symm (.inr c)) := by
  classical
  rw [Multiset.ext]
  intro x
  rw [Multiset.count_add]
  have h1 : Multiset.count x (Finset.univ : Finset α).val = 1 := by simp
  rw [h1]
  cases hx : e x with
  | inl b =>
    have hleft : Multiset.count x
        ((Finset.univ : Finset β).val.map (fun b' => e.symm (.inl b'))) = 1 := by
      have : x = e.symm (.inl b) := by rw [← hx, Equiv.symm_apply_apply]
      rw [this, multiset_count_map_of_injective _ _
        (fun u v huv => Sum.inl.inj (e.symm.injective huv))]
      simp
    have hright : Multiset.count x
        ((Finset.univ : Finset γ).val.map (fun c' => e.symm (.inr c'))) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hm
      rcases Multiset.mem_map.mp hm with ⟨c', _, hc'⟩
      have heq := congrArg e hc'
      rw [Equiv.apply_symm_apply, hx] at heq
      cases heq
    omega
  | inr c =>
    have hleft : Multiset.count x
        ((Finset.univ : Finset β).val.map (fun b' => e.symm (.inl b'))) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hm
      rcases Multiset.mem_map.mp hm with ⟨b', _, hb'⟩
      have heq := congrArg e hb'
      rw [Equiv.apply_symm_apply, hx] at heq
      cases heq
    have hright : Multiset.count x
        ((Finset.univ : Finset γ).val.map (fun c' => e.symm (.inr c'))) = 1 := by
      have : x = e.symm (.inr c) := by rw [← hx, Equiv.symm_apply_apply]
      rw [this, multiset_count_map_of_injective _ _
        (fun u v huv => Sum.inr.inj (e.symm.injective huv))]
      simp
    omega

private theorem portMatching_multiset_eq {s₁ s₂ : ℕ} {f₁ : Fin s₁ → ℚ} {f₂ : Fin s₂ → ℚ}
    (M : PortMatching f₁ f₂) :
    let A := (Finset.univ : Finset (Fin s₁)).val.map f₁
    let B := (Finset.univ : Finset (Fin s₂)).val.map f₂
    let U₁ := (Finset.univ : Finset (Fin (s₁ - M.k))).val.map (fun i => f₁ (M.e₁.symm (.inr i)))
    let U₂ := (Finset.univ : Finset (Fin (s₂ - M.k))).val.map (fun j => f₂ (M.e₂.symm (.inr j)))
    U₁ = A - B ∧ U₂ = B - A := by
  intro A B U₁ U₂
  let L := (Finset.univ : Finset (Fin M.k)).val.map (fun r => f₁ (M.e₁.symm (.inl r)))
  have hL₂ : L = (Finset.univ : Finset (Fin M.k)).val.map (fun r => f₂ (M.e₂.symm (.inl r))) :=
    congrArg (fun g => (Finset.univ : Finset (Fin M.k)).val.map g) (funext M.label_eq)
  have hA : A = L + U₁ := by
    change (Finset.univ : Finset (Fin s₁)).val.map f₁ = L + U₁
    rw [univ_val_split_equiv M.e₁, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    rfl
  have hB : B = L + U₂ := by
    change (Finset.univ : Finset (Fin s₂)).val.map f₂ = L + U₂
    rw [univ_val_split_equiv M.e₂, Multiset.map_add, Multiset.map_map, Multiset.map_map, hL₂]
    rfl
  have hdisj : ∀ x, U₁.count x = 0 ∨ U₂.count x = 0 := by
    intro x
    by_cases h1 : x ∈ U₁
    · right
      rw [Multiset.count_eq_zero]
      intro h2
      rcases Multiset.mem_map.mp h1 with ⟨i, _, hi⟩
      rcases Multiset.mem_map.mp h2 with ⟨j, _, hj⟩
      exact M.maximal i j (hi.trans hj.symm)
    · left
      exact Multiset.count_eq_zero.mpr h1
  constructor
  · rw [Multiset.ext]
    intro x
    rw [hA, hB, Multiset.count_sub, Multiset.count_add, Multiset.count_add]
    rcases hdisj x with h0 | h0 <;> omega
  · rw [Multiset.ext]
    intro x
    rw [hA, hB, Multiset.count_sub, Multiset.count_add, Multiset.count_add]
    rcases hdisj x with h0 | h0 <;> omega

private def coupleOutSplit (s₁ s₂ m₁ m₂ k : ℕ) :
    OutPort (s₁ + (s₂ - k)) (m₁ + m₂) ≃ OutPort s₁ m₁ ⊕ (Fin (s₂ - k) ⊕ (Fin m₂ × Fin 2)) :=
  (OutPort.equivSum (s₁ + (s₂ - k)) (m₁ + m₂)).trans
    ((Equiv.sumCongr finSumFinEquiv.symm
      ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        (Equiv.sumProdDistrib _ _ _))).trans
      (((Equiv.sumAssoc _ _ _).trans
        (Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumAssoc _ _ _).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
              (Equiv.sumAssoc _ _ _))))).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          (Equiv.sumCongr (OutPort.equivSum s₁ m₁).symm (Equiv.refl _)))))

private def coupleInSplit (s₁ s₂ m₁ m₂ k : ℕ) (hs : s₁ + (s₂ - k) = (s₁ - k) + s₂) :
    InPort (s₁ + (s₂ - k)) (m₁ + m₂) ≃ ((Fin m₁ × Fin 2) ⊕ Fin (s₁ - k)) ⊕ InPort s₂ m₂ :=
  (InPort.equivSum (s₁ + (s₂ - k)) (m₁ + m₂)).trans
    ((Equiv.sumCongr
      ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        (Equiv.sumProdDistrib _ _ _))
      ((finCongr hs).trans finSumFinEquiv.symm)).trans
      (((Equiv.sumAssoc _ _ _).trans
        (Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumAssoc _ _ _).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
              (Equiv.sumAssoc _ _ _))))).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          (Equiv.sumCongr (Equiv.refl _) (InPort.equivSum s₂ m₂).symm))))

private def coupleF (G₁ : MixingGraph) {s₂ : ℕ} {f₂ : Fin s₂ → ℚ}
    (M : PortMatching G₁.sinkLabel f₂) :
    OutPort G₁.numSources G₁.numMixers ≃
      ((Fin G₁.numMixers × Fin 2) ⊕ Fin (G₁.numSources - M.k)) ⊕ Fin M.k :=
  G₁.edge.trans
    ((InPort.equivSum G₁.numSources G₁.numMixers).trans
      ((Equiv.sumCongr (Equiv.refl _) (M.e₁.trans (Equiv.sumComm _ _))).trans
        (Equiv.sumAssoc _ _ _).symm))

private def coupleG (G₂ : MixingGraph) {s₁ : ℕ} {f₁ : Fin s₁ → ℚ}
    (M : PortMatching f₁ G₂.sourceLabel) :
    Fin M.k ⊕ (Fin (G₂.numSources - M.k) ⊕ (Fin G₂.numMixers × Fin 2)) ≃
      InPort G₂.numSources G₂.numMixers :=
  ((Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr M.e₂.symm (Equiv.refl _)).trans
      (OutPort.equivSum G₂.numSources G₂.numMixers).symm)).trans G₂.edge

private def coupleEdge (G₂ G₁ : MixingGraph) (M : PortMatching G₁.sinkLabel G₂.sourceLabel) :
    OutPort (G₁.numSources + (G₂.numSources - M.k)) (G₁.numMixers + G₂.numMixers) ≃
      InPort (G₁.numSources + (G₂.numSources - M.k)) (G₁.numMixers + G₂.numMixers) :=
  let hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources := by
    have := M.hk₁; have := M.hk₂; omega
  (coupleOutSplit G₁.numSources G₂.numSources G₁.numMixers G₂.numMixers M.k).trans
    ((composeViaInterface (coupleF G₁ M) (coupleG G₂ M)).trans
      (coupleInSplit G₁.numSources G₂.numSources G₁.numMixers G₂.numMixers M.k hs).symm)

private def liftOutG1 {s₁ s₂ m₁ m₂ k : ℕ} :
    OutPort s₁ m₁ → OutPort (s₁ + (s₂ - k)) (m₁ + m₂)
  | .source i₁ => .source (finSumFinEquiv (.inl i₁))
  | .mixer u₁ p => .mixer (finSumFinEquiv (.inl u₁)) p

private def liftInG2 {s₁ s₂ m₁ m₂ k : ℕ} (hs : s₁ + (s₂ - k) = (s₁ - k) + s₂) :
    InPort s₂ m₂ → InPort (s₁ + (s₂ - k)) (m₁ + m₂)
  | .mixer v₂ q => .mixer (finSumFinEquiv (.inr v₂)) q
  | .sink j₂ => .sink ((finCongr hs).symm (finSumFinEquiv (.inr j₂)))

private theorem coupleOutSplit_liftOutG1 {s₁ s₂ m₁ m₂ k : ℕ} (p₁ : OutPort s₁ m₁) :
    coupleOutSplit s₁ s₂ m₁ m₂ k (liftOutG1 p₁) = .inl p₁ := by
  cases p₁ <;>
    simp [coupleOutSplit, liftOutG1, OutPort.equivSum_source, OutPort.equivSum_mixer,
      OutPort.equivSum_symm_inl, OutPort.equivSum_symm_inr]

private theorem coupleInSplit_symm_mixer_left {s₁ s₂ m₁ m₂ k : ℕ}
    (hs : s₁ + (s₂ - k) = (s₁ - k) + s₂) (v₁ : Fin m₁) (q : Fin 2) :
    (coupleInSplit s₁ s₂ m₁ m₂ k hs).symm (.inl (.inl (v₁, q))) =
      .mixer (finSumFinEquiv (.inl v₁)) q := by
  simp [coupleInSplit, InPort.equivSum_symm_inl]

private theorem coupleInSplit_symm_sink_left {s₁ s₂ m₁ m₂ k : ℕ}
    (hs : s₁ + (s₂ - k) = (s₁ - k) + s₂) (i₁ : Fin (s₁ - k)) :
    (coupleInSplit s₁ s₂ m₁ m₂ k hs).symm (.inl (.inr i₁)) =
      .sink ((finCongr hs).symm (finSumFinEquiv (.inl i₁))) := by
  simp [coupleInSplit, InPort.equivSum_symm_inr]

private theorem coupleInSplit_symm_right {s₁ s₂ m₁ m₂ k : ℕ}
    (hs : s₁ + (s₂ - k) = (s₁ - k) + s₂) (q₂ : InPort s₂ m₂) :
    (coupleInSplit s₁ s₂ m₁ m₂ k hs).symm (.inr q₂) = liftInG2 hs q₂ := by
  cases q₂ <;>
    simp [coupleInSplit, liftInG2, InPort.equivSum_mixer, InPort.equivSum_sink,
      InPort.equivSum_symm_inl, InPort.equivSum_symm_inr]

private theorem coupleEdge_liftOutG1_mixer (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel)
    (p₁ : OutPort G₁.numSources G₁.numMixers) (v₁ : Fin G₁.numMixers) (q : Fin 2)
    (hg1 : G₁.edge p₁ = .mixer v₁ q) :
    coupleEdge G₂ G₁ M (liftOutG1 p₁) = .mixer (finSumFinEquiv (.inl v₁)) q := by
  unfold coupleEdge
  rw [Equiv.trans_apply, coupleOutSplit_liftOutG1, Equiv.trans_apply]
  have hf : coupleF G₁ M p₁ = .inl (.inl (v₁, q)) := by
    simp [coupleF, hg1, InPort.equivSum_mixer]
  simp only [composeViaInterface, Equiv.coe_fn_mk, hf]
  exact coupleInSplit_symm_mixer_left _ v₁ q

private theorem coupleEdge_liftOutG1_sink_unmatched (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel)
    (hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources)
    (p₁ : OutPort G₁.numSources G₁.numMixers) (i₁ : Fin (G₁.numSources - M.k))
    (hg1 : G₁.edge p₁ = .sink (M.e₁.symm (.inr i₁))) :
    coupleEdge G₂ G₁ M (liftOutG1 p₁) = .sink ((finCongr hs).symm (finSumFinEquiv (.inl i₁))) := by
  unfold coupleEdge
  rw [Equiv.trans_apply, coupleOutSplit_liftOutG1, Equiv.trans_apply]
  have hf : coupleF G₁ M p₁ = .inl (.inr i₁) := by
    simp [coupleF, hg1, InPort.equivSum_sink]
  simp only [composeViaInterface, Equiv.coe_fn_mk, hf]
  exact coupleInSplit_symm_sink_left hs i₁

private theorem coupleEdge_liftOutG1_sink_matched (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel)
    (hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources)
    (p₁ : OutPort G₁.numSources G₁.numMixers) (r : Fin M.k)
    (hg1 : G₁.edge p₁ = .sink (M.e₁.symm (.inl r))) :
    coupleEdge G₂ G₁ M (liftOutG1 p₁) =
      liftInG2 hs (G₂.edge (.source (M.e₂.symm (.inl r)))) := by
  unfold coupleEdge
  rw [Equiv.trans_apply, coupleOutSplit_liftOutG1, Equiv.trans_apply]
  have hf : coupleF G₁ M p₁ = .inr r := by
    simp [coupleF, hg1, InPort.equivSum_sink]
  have hg : coupleG G₂ M (.inl r) = G₂.edge (.source (M.e₂.symm (.inl r))) := by
    simp [coupleG, OutPort.equivSum_symm_inl]
  simp only [composeViaInterface, Equiv.coe_fn_mk, hf, hg]
  exact coupleInSplit_symm_right hs _

private theorem coupleEdge_source_right (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel)
    (hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources)
    (j₂ : Fin (G₂.numSources - M.k)) :
    coupleEdge G₂ G₁ M (.source (finSumFinEquiv (.inr j₂))) =
      liftInG2 hs (G₂.edge (.source (M.e₂.symm (.inr j₂)))) := by
  unfold coupleEdge
  have hout : coupleOutSplit G₁.numSources G₂.numSources G₁.numMixers G₂.numMixers M.k
      (.source (finSumFinEquiv (.inr j₂))) = .inr (.inl j₂) := by
    simp [coupleOutSplit, OutPort.equivSum_source]
  have hg : coupleG G₂ M (.inr (.inl j₂)) = G₂.edge (.source (M.e₂.symm (.inr j₂))) := by
    simp [coupleG, OutPort.equivSum_symm_inl]
  rw [Equiv.trans_apply, hout, Equiv.trans_apply]
  simp only [composeViaInterface, Equiv.coe_fn_mk, hg]
  exact coupleInSplit_symm_right hs _

private theorem coupleEdge_mixer_right (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel)
    (hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources)
    (u₂ : Fin G₂.numMixers) (p : Fin 2) :
    coupleEdge G₂ G₁ M (.mixer (finSumFinEquiv (.inr u₂)) p) =
      liftInG2 hs (G₂.edge (.mixer u₂ p)) := by
  unfold coupleEdge
  have hout : coupleOutSplit G₁.numSources G₂.numSources G₁.numMixers G₂.numMixers M.k
      (.mixer (finSumFinEquiv (.inr u₂)) p) = .inr (.inr (u₂, p)) := by
    simp [coupleOutSplit, OutPort.equivSum_mixer]
  have hg : coupleG G₂ M (.inr (.inr (u₂, p))) = G₂.edge (.mixer u₂ p) := by
    simp [coupleG, OutPort.equivSum_symm_inr]
  rw [Equiv.trans_apply, hout, Equiv.trans_apply]
  simp only [composeViaInterface, Equiv.coe_fn_mk, hg]
  exact coupleInSplit_symm_right hs _

/-- Graph coupling `G₂ • G₁` using an explicit maximal sink–source matching `M` (Section 2,
steps (1)–(5)): identifies each matched sink of `G₁` with its matched source of `G₂`. -/
def coupleWith (G₂ G₁ : MixingGraph) (M : PortMatching G₁.sinkLabel G₂.sourceLabel) :
    MixingGraph where
  numSources := G₁.numSources + (G₂.numSources - M.k)
  numMixers := G₁.numMixers + G₂.numMixers
  sourceLabel := fun i =>
    match finSumFinEquiv.symm i with
    | .inl i₁ => G₁.sourceLabel i₁
    | .inr j₂ => G₂.sourceLabel (M.e₂.symm (.inr j₂))
  edge := coupleEdge G₂ G₁ M
  acyclic := by
    have hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources := by
      have := M.hk₁; have := M.hk₂; omega
    intro u p v q h
    cases hu : finSumFinEquiv.symm u with
    | inl u₁ =>
      have hu_eq : u = finSumFinEquiv (.inl u₁) := by rw [← hu, Equiv.apply_symm_apply]
      rw [hu_eq] at h ⊢
      cases hv : finSumFinEquiv.symm v with
      | inl v₁ =>
        have hv_eq : v = finSumFinEquiv (.inl v₁) := by rw [← hv, Equiv.apply_symm_apply]
        rw [hv_eq] at h ⊢
        cases hg1 : G₁.edge (.mixer u₁ p) with
        | mixer w₁ r₁ =>
          have he := coupleEdge_liftOutG1_mixer G₂ G₁ M (.mixer u₁ p) w₁ r₁ hg1
          change coupleEdge G₂ G₁ M (.mixer (finSumFinEquiv (.inl u₁)) p) = _ at he
          rw [he] at h
          have hw : w₁ = v₁ := Sum.inl.inj (finSumFinEquiv.injective (InPort.mixer.inj h).1)
          have hr : r₁ = q := (InPort.mixer.inj h).2
          subst hw; subst hr
          simpa using G₁.acyclic u₁ p w₁ r₁ hg1
        | sink t₁ =>
          cases ht : M.e₁ t₁ with
          | inl r =>
            have ht_eq : t₁ = M.e₁.symm (.inl r) := by rw [← ht, Equiv.symm_apply_apply]
            rw [ht_eq] at hg1
            have he := coupleEdge_liftOutG1_sink_matched G₂ G₁ M hs (.mixer u₁ p) r hg1
            change coupleEdge G₂ G₁ M (.mixer (finSumFinEquiv (.inl u₁)) p) = _ at he
            rw [he] at h
            cases hg2 : G₂.edge (.source (M.e₂.symm (.inl r))) with
            | mixer w₂ r₂ =>
              rw [hg2] at h
              have := finSumFinEquiv.injective (InPort.mixer.inj h).1
              cases this
            | sink _ =>
              rw [hg2] at h
              cases h
          | inr i₁ =>
            have ht_eq : t₁ = M.e₁.symm (.inr i₁) := by rw [← ht, Equiv.symm_apply_apply]
            rw [ht_eq] at hg1
            have he := coupleEdge_liftOutG1_sink_unmatched G₂ G₁ M hs (.mixer u₁ p) i₁ hg1
            change coupleEdge G₂ G₁ M (.mixer (finSumFinEquiv (.inl u₁)) p) = _ at he
            rw [he] at h
            cases h
      | inr v₂ =>
        have hv_eq : v = finSumFinEquiv (.inr v₂) := by rw [← hv, Equiv.apply_symm_apply]
        rw [hv_eq]
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
          Fin.val_natAdd]
        omega
    | inr u₂ =>
      have hu_eq : u = finSumFinEquiv (.inr u₂) := by rw [← hu, Equiv.apply_symm_apply]
      rw [hu_eq] at h ⊢
      have he := coupleEdge_mixer_right G₂ G₁ M hs u₂ p
      rw [he] at h
      cases hg2 : G₂.edge (.mixer u₂ p) with
      | sink _ =>
        rw [hg2] at h
        cases h
      | mixer w₂ r₂ =>
        rw [hg2] at h
        have hv_eq : finSumFinEquiv (.inr w₂) = v := (InPort.mixer.inj h).1
        rw [← hv_eq]
        have hlt := G₂.acyclic u₂ p w₂ r₂ hg2
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
        omega

/-- Graph coupling `G₂ • G₁` (Section 2) using the canonical computable maximal matching. -/
def couple (G₂ G₁ : MixingGraph) : MixingGraph :=
  coupleWith G₂ G₁ (maxMatch G₁.sinkLabel G₂.sourceLabel)

theorem numMixers_coupleWith (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel) :
    (coupleWith G₂ G₁ M).numMixers = G₁.numMixers + G₂.numMixers := by rfl

theorem numMixers_couple (G₂ G₁ : MixingGraph) :
    (couple G₂ G₁).numMixers = G₁.numMixers + G₂.numMixers := by rfl

private theorem mixerLabel_coupleWith_left (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel) (u₁ : Fin G₁.numMixers) :
    (coupleWith G₂ G₁ M).mixerLabel (finSumFinEquiv (.inl u₁)) = G₁.mixerLabel u₁ := by
  induction hn : u₁.val using Nat.strong_induction_on generalizing u₁ with
  | _ n ih =>
    rw [mixerLabel_eq (coupleWith G₂ G₁ M) (finSumFinEquiv (.inl u₁)), mixerLabel_eq G₁ u₁]
    have hport : ∀ q : Fin 2,
        (coupleWith G₂ G₁ M).outPortLabel
          ((coupleWith G₂ G₁ M).edge.symm (.mixer (finSumFinEquiv (.inl u₁)) q)) =
        G₁.outPortLabel (G₁.edge.symm (.mixer u₁ q)) := by
      intro q
      cases hp : G₁.edge.symm (.mixer u₁ q) with
      | source i₁ =>
        have hg1 : G₁.edge (.source i₁) = .mixer u₁ q := by rw [← hp, Equiv.apply_symm_apply]
        have hedge : (coupleWith G₂ G₁ M).edge (.source (finSumFinEquiv (.inl i₁))) =
            .mixer (finSumFinEquiv (.inl u₁)) q :=
          coupleEdge_liftOutG1_mixer G₂ G₁ M (.source i₁) u₁ q hg1
        have hsymm : (coupleWith G₂ G₁ M).edge.symm (.mixer (finSumFinEquiv (.inl u₁)) q) =
            .source (finSumFinEquiv (.inl i₁)) := (Equiv.symm_apply_eq _).mpr hedge.symm
        rw [hsymm, outPortLabel_source (coupleWith G₂ G₁ M) (finSumFinEquiv (.inl i₁)),
          outPortLabel_source G₁ i₁]
        simp [coupleWith]
      | mixer v₁ r =>
        have hg1 : G₁.edge (.mixer v₁ r) = .mixer u₁ q := by rw [← hp, Equiv.apply_symm_apply]
        have hedge : (coupleWith G₂ G₁ M).edge (.mixer (finSumFinEquiv (.inl v₁)) r) =
            .mixer (finSumFinEquiv (.inl u₁)) q :=
          coupleEdge_liftOutG1_mixer G₂ G₁ M (.mixer v₁ r) u₁ q hg1
        have hsymm : (coupleWith G₂ G₁ M).edge.symm (.mixer (finSumFinEquiv (.inl u₁)) q) =
            .mixer (finSumFinEquiv (.inl v₁)) r := (Equiv.symm_apply_eq _).mpr hedge.symm
        rw [hsymm, outPortLabel_mixer (coupleWith G₂ G₁ M) (finSumFinEquiv (.inl v₁)) r,
          outPortLabel_mixer G₁ v₁ r]
        have hlt : v₁.val < n := by
          rw [← hn]
          exact G₁.acyclic v₁ r u₁ q hg1
        exact ih v₁.val hlt v₁ rfl
    rw [hport 0, hport 1]

private theorem outPortLabel_coupleWith_of_g1 (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel) (p₁ : OutPort G₁.numSources G₁.numMixers) :
    (coupleWith G₂ G₁ M).outPortLabel (liftOutG1 p₁) = G₁.outPortLabel p₁ := by
  cases p₁ with
  | source i₁ =>
    calc (coupleWith G₂ G₁ M).outPortLabel (liftOutG1 (.source i₁))
        = (coupleWith G₂ G₁ M).sourceLabel (finSumFinEquiv (.inl i₁)) :=
          outPortLabel_source (coupleWith G₂ G₁ M) (finSumFinEquiv (.inl i₁))
      _ = G₁.sourceLabel i₁ := by simp [coupleWith]
      _ = G₁.outPortLabel (.source i₁) := (outPortLabel_source G₁ i₁).symm
  | mixer u₁ r =>
    calc (coupleWith G₂ G₁ M).outPortLabel (liftOutG1 (.mixer u₁ r))
        = (coupleWith G₂ G₁ M).mixerLabel (finSumFinEquiv (.inl u₁)) :=
          outPortLabel_mixer (coupleWith G₂ G₁ M) (finSumFinEquiv (.inl u₁)) r
      _ = G₁.mixerLabel u₁ := mixerLabel_coupleWith_left G₂ G₁ M u₁
      _ = G₁.outPortLabel (.mixer u₁ r) := (outPortLabel_mixer G₁ u₁ r).symm

private theorem mixerLabel_coupleWith_right (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel) (u₂ : Fin G₂.numMixers) :
    (coupleWith G₂ G₁ M).mixerLabel (finSumFinEquiv (.inr u₂)) = G₂.mixerLabel u₂ := by
  have hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources := by
    have := M.hk₁; have := M.hk₂; omega
  induction hn : u₂.val using Nat.strong_induction_on generalizing u₂ with
  | _ n ih =>
    rw [mixerLabel_eq (coupleWith G₂ G₁ M) (finSumFinEquiv (.inr u₂)), mixerLabel_eq G₂ u₂]
    have hport : ∀ q : Fin 2,
        (coupleWith G₂ G₁ M).outPortLabel
          ((coupleWith G₂ G₁ M).edge.symm (.mixer (finSumFinEquiv (.inr u₂)) q)) =
        G₂.outPortLabel (G₂.edge.symm (.mixer u₂ q)) := by
      intro q
      cases hp : G₂.edge.symm (.mixer u₂ q) with
      | source i₂ =>
        have hg2 : G₂.edge (.source i₂) = .mixer u₂ q := by rw [← hp, Equiv.apply_symm_apply]
        cases hm : M.e₂ i₂ with
        | inl r =>
          let t₁ := M.e₁.symm (.inl r)
          have hi2 : M.e₂.symm (.inl r) = i₂ := by rw [← hm, Equiv.symm_apply_apply]
          have ht1_eq : G₁.sinkLabel t₁ = G₂.sourceLabel i₂ := by
            rw [← hi2]
            exact M.label_eq r
          let p₁ := G₁.edge.symm (.sink t₁)
          have hg1 : G₁.edge p₁ = .sink (M.e₁.symm (.inl r)) := Equiv.apply_symm_apply _ _
          have hedge : (coupleWith G₂ G₁ M).edge (liftOutG1 p₁) =
              .mixer (finSumFinEquiv (.inr u₂)) q := by
            have he := coupleEdge_liftOutG1_sink_matched G₂ G₁ M hs p₁ r hg1
            rw [hi2, hg2] at he
            exact he
          have hsymm : (coupleWith G₂ G₁ M).edge.symm (.mixer (finSumFinEquiv (.inr u₂)) q) =
              liftOutG1 p₁ := (Equiv.symm_apply_eq _).mpr hedge.symm
          rw [hsymm, outPortLabel_coupleWith_of_g1, outPortLabel_source G₂ i₂,
            ← sinkLabel_eq_outPortLabel G₁ t₁]
          exact ht1_eq
        | inr j₂ =>
          have hi2 : M.e₂.symm (.inr j₂) = i₂ := by rw [← hm, Equiv.symm_apply_apply]
          have hedge : (coupleWith G₂ G₁ M).edge (.source (finSumFinEquiv (.inr j₂))) =
              .mixer (finSumFinEquiv (.inr u₂)) q := by
            have he := coupleEdge_source_right G₂ G₁ M hs j₂
            rw [hi2, hg2] at he
            exact he
          have hsymm : (coupleWith G₂ G₁ M).edge.symm (.mixer (finSumFinEquiv (.inr u₂)) q) =
              .source (finSumFinEquiv (.inr j₂)) := (Equiv.symm_apply_eq _).mpr hedge.symm
          rw [hsymm, outPortLabel_source (coupleWith G₂ G₁ M) (finSumFinEquiv (.inr j₂)),
            outPortLabel_source G₂ i₂]
          simp [coupleWith, hi2]
      | mixer v₂ r =>
        have hg2 : G₂.edge (.mixer v₂ r) = .mixer u₂ q := by rw [← hp, Equiv.apply_symm_apply]
        have hedge : (coupleWith G₂ G₁ M).edge (.mixer (finSumFinEquiv (.inr v₂)) r) =
            .mixer (finSumFinEquiv (.inr u₂)) q := by
          have he := coupleEdge_mixer_right G₂ G₁ M hs v₂ r
          rw [hg2] at he
          exact he
        have hsymm : (coupleWith G₂ G₁ M).edge.symm (.mixer (finSumFinEquiv (.inr u₂)) q) =
            .mixer (finSumFinEquiv (.inr v₂)) r := (Equiv.symm_apply_eq _).mpr hedge.symm
        rw [hsymm, outPortLabel_mixer (coupleWith G₂ G₁ M) (finSumFinEquiv (.inr v₂)) r,
          outPortLabel_mixer G₂ v₂ r]
        have hlt : v₂.val < n := by
          rw [← hn]
          exact G₂.acyclic v₂ r u₂ q hg2
        exact ih v₂.val hlt v₂ rfl
    rw [hport 0, hport 1]

private theorem sinkLabel_coupleWith (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel)
    (hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources)
    (j : Fin (G₁.numSources + (G₂.numSources - M.k))) :
    (coupleWith G₂ G₁ M).sinkLabel j =
      match finSumFinEquiv.symm (finCongr hs j) with
      | .inl i₁ => G₁.sinkLabel (M.e₁.symm (.inr i₁))
      | .inr j₂ => G₂.sinkLabel j₂ := by
  cases hj : finSumFinEquiv.symm (finCongr hs j) with
  | inl i₁ =>
    dsimp only
    let t₁ := M.e₁.symm (.inr i₁)
    let p₁ := G₁.edge.symm (.sink t₁)
    have hg1 : G₁.edge p₁ = .sink (M.e₁.symm (.inr i₁)) := Equiv.apply_symm_apply _ _
    have hj_eq : (finCongr hs).symm (finSumFinEquiv (.inl i₁)) = j := by
      rw [← hj, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hedge : (coupleWith G₂ G₁ M).edge (liftOutG1 p₁) = .sink j := by
      have he := coupleEdge_liftOutG1_sink_unmatched G₂ G₁ M hs p₁ i₁ hg1
      rwa [hj_eq] at he
    have hsymm : (coupleWith G₂ G₁ M).edge.symm (.sink j) = liftOutG1 p₁ :=
      (Equiv.symm_apply_eq _).mpr hedge.symm
    rw [sinkLabel_eq_outPortLabel (coupleWith G₂ G₁ M) j, hsymm, outPortLabel_coupleWith_of_g1,
      sinkLabel_eq_outPortLabel G₁ t₁]
  | inr j₂ =>
    dsimp only
    have hj_eq : (finCongr hs).symm (finSumFinEquiv (.inr j₂)) = j := by
      rw [← hj, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    cases hp2 : G₂.edge.symm (.sink j₂) with
    | source i₂ =>
      have hg2 : G₂.edge (.source i₂) = .sink j₂ := by rw [← hp2, Equiv.apply_symm_apply]
      cases hm : M.e₂ i₂ with
      | inl r =>
        let t₁ := M.e₁.symm (.inl r)
        have hi2 : M.e₂.symm (.inl r) = i₂ := by rw [← hm, Equiv.symm_apply_apply]
        have ht1_eq : G₁.sinkLabel t₁ = G₂.sourceLabel i₂ := by
          rw [← hi2]
          exact M.label_eq r
        let p₁ := G₁.edge.symm (.sink t₁)
        have hg1 : G₁.edge p₁ = .sink (M.e₁.symm (.inl r)) := Equiv.apply_symm_apply _ _
        have hedge : (coupleWith G₂ G₁ M).edge (liftOutG1 p₁) = .sink j := by
          have he := coupleEdge_liftOutG1_sink_matched G₂ G₁ M hs p₁ r hg1
          rw [hi2, hg2] at he
          change coupleEdge G₂ G₁ M (liftOutG1 p₁) =
            .sink ((finCongr hs).symm (finSumFinEquiv (.inr j₂))) at he
          rwa [hj_eq] at he
        have hsymm : (coupleWith G₂ G₁ M).edge.symm (.sink j) = liftOutG1 p₁ :=
          (Equiv.symm_apply_eq _).mpr hedge.symm
        rw [sinkLabel_eq_outPortLabel (coupleWith G₂ G₁ M) j, hsymm, outPortLabel_coupleWith_of_g1,
          sinkLabel_eq_outPortLabel G₂ j₂, hp2, outPortLabel_source G₂ i₂,
          ← sinkLabel_eq_outPortLabel G₁ t₁]
        exact ht1_eq
      | inr u₂ =>
        have hi2 : M.e₂.symm (.inr u₂) = i₂ := by rw [← hm, Equiv.symm_apply_apply]
        have hedge : (coupleWith G₂ G₁ M).edge (.source (finSumFinEquiv (.inr u₂))) = .sink j := by
          have he := coupleEdge_source_right G₂ G₁ M hs u₂
          rw [hi2, hg2] at he
          change coupleEdge G₂ G₁ M (.source (finSumFinEquiv (.inr u₂))) =
            .sink ((finCongr hs).symm (finSumFinEquiv (.inr j₂))) at he
          rwa [hj_eq] at he
        have hsymm : (coupleWith G₂ G₁ M).edge.symm (.sink j) =
            .source (finSumFinEquiv (.inr u₂)) := (Equiv.symm_apply_eq _).mpr hedge.symm
        rw [sinkLabel_eq_outPortLabel (coupleWith G₂ G₁ M) j, hsymm,
          outPortLabel_source (coupleWith G₂ G₁ M) (finSumFinEquiv (.inr u₂)),
          sinkLabel_eq_outPortLabel G₂ j₂, hp2, outPortLabel_source G₂ i₂]
        simp [coupleWith, hi2]
    | mixer v₂ r₂ =>
      have hg2 : G₂.edge (.mixer v₂ r₂) = .sink j₂ := by rw [← hp2, Equiv.apply_symm_apply]
      have hedge : (coupleWith G₂ G₁ M).edge (.mixer (finSumFinEquiv (.inr v₂)) r₂) = .sink j := by
        have he := coupleEdge_mixer_right G₂ G₁ M hs v₂ r₂
        rw [hg2] at he
        change coupleEdge G₂ G₁ M (.mixer (finSumFinEquiv (.inr v₂)) r₂) =
          .sink ((finCongr hs).symm (finSumFinEquiv (.inr j₂))) at he
        rwa [hj_eq] at he
      have hsymm : (coupleWith G₂ G₁ M).edge.symm (.sink j) =
          .mixer (finSumFinEquiv (.inr v₂)) r₂ := (Equiv.symm_apply_eq _).mpr hedge.symm
      rw [sinkLabel_eq_outPortLabel (coupleWith G₂ G₁ M) j, hsymm,
        outPortLabel_mixer (coupleWith G₂ G₁ M) (finSumFinEquiv (.inr v₂)) r₂,
        sinkLabel_eq_outPortLabel G₂ j₂, hp2, outPortLabel_mixer G₂ v₂ r₂]
      exact mixerLabel_coupleWith_right G₂ G₁ M v₂

private theorem multiset_map_fin_add {a b : ℕ} (f : Fin (a + b) → ℚ) :
    (Finset.univ : Finset (Fin (a + b))).val.map f =
      (Finset.univ : Finset (Fin a)).val.map (fun i => f (finSumFinEquiv (.inl i))) +
        (Finset.univ : Finset (Fin b)).val.map (fun j => f (finSumFinEquiv (.inr j))) := by
  rw [univ_val_split_equiv finSumFinEquiv.symm, Multiset.map_add, Multiset.map_map,
    Multiset.map_map]
  rfl

/-- Exact input configuration of graph coupling `G₂ • G₁`:
`I(G₂ • G₁) = I(G₁) + (I(G₂) - T(G₁))`. -/
theorem inputConfig_coupleWith (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel) :
    (coupleWith G₂ G₁ M).inputConfig = G₁.inputConfig + (G₂.inputConfig - G₁.outputConfig) := by
  rw [inputConfig_eq_map, inputConfig_eq_map, inputConfig_eq_map, outputConfig_eq_map]
  let src : Fin (G₁.numSources + (G₂.numSources - M.k)) → ℚ := (coupleWith G₂ G₁ M).sourceLabel
  change (Finset.univ : Finset (Fin (G₁.numSources + (G₂.numSources - M.k)))).val.map src = _
  rw [multiset_map_fin_add src]
  have hL :
      (Finset.univ : Finset (Fin G₁.numSources)).val.map (fun i => src (finSumFinEquiv (.inl i))) =
      (Finset.univ : Finset (Fin G₁.numSources)).val.map G₁.sourceLabel :=
    congrArg (fun fn => (Finset.univ : Finset (Fin G₁.numSources)).val.map fn)
      (funext fun i => by simp [src, coupleWith])
  have hR :
      (Finset.univ : Finset (Fin (G₂.numSources - M.k))).val.map
        (fun j => src (finSumFinEquiv (.inr j))) =
      (Finset.univ : Finset (Fin G₂.numSources)).val.map G₂.sourceLabel -
        (Finset.univ : Finset (Fin G₁.numSources)).val.map G₁.sinkLabel := by
    have hpm := (portMatching_multiset_eq M).2
    rw [← hpm]
    exact congrArg (fun fn => (Finset.univ : Finset (Fin (G₂.numSources - M.k))).val.map fn)
      (funext fun j => by simp [src, coupleWith])
  rw [hL, hR]

/-- Exact output configuration of graph coupling `G₂ • G₁`:
`T(G₂ • G₁) = (T(G₁) - I(G₂)) + T(G₂)`. -/
theorem outputConfig_coupleWith (G₂ G₁ : MixingGraph)
    (M : PortMatching G₁.sinkLabel G₂.sourceLabel) :
    (coupleWith G₂ G₁ M).outputConfig = (G₁.outputConfig - G₂.inputConfig) + G₂.outputConfig := by
  have hs : G₁.numSources + (G₂.numSources - M.k) = (G₁.numSources - M.k) + G₂.numSources := by
    have := M.hk₁; have := M.hk₂; omega
  rw [outputConfig_eq_map, outputConfig_eq_map, inputConfig_eq_map, outputConfig_eq_map]
  let snk : Fin (G₁.numSources + (G₂.numSources - M.k)) → ℚ := (coupleWith G₂ G₁ M).sinkLabel
  have hcast :
      (Finset.univ : Finset (Fin (G₁.numSources + (G₂.numSources - M.k)))).val.map snk =
      (Finset.univ : Finset (Fin ((G₁.numSources - M.k) + G₂.numSources))).val.map
        (fun j => snk ((finCongr hs).symm j)) := by
    have heq : (Finset.univ : Finset (Fin (G₁.numSources + (G₂.numSources - M.k)))).val =
        (Finset.univ : Finset (Fin ((G₁.numSources - M.k) + G₂.numSources))).val.map
          (finCongr hs).symm := by
      rw [Multiset.ext]
      intro x
      have h1 : Multiset.count x (Finset.univ : Finset _).val = 1 := by simp
      rw [h1]
      have hx : x = (finCongr hs).symm (finCongr hs x) := by simp
      conv_rhs => rw [hx]
      rw [multiset_count_map_of_injective _ _ (finCongr hs).symm.injective]
      simp
    rw [heq, Multiset.map_map]
    rfl
  change (Finset.univ : Finset (Fin (G₁.numSources + (G₂.numSources - M.k)))).val.map snk = _
  rw [hcast, multiset_map_fin_add]
  have hL :
      (Finset.univ : Finset (Fin (G₁.numSources - M.k))).val.map
        (fun i => snk ((finCongr hs).symm (finSumFinEquiv (.inl i)))) =
      (Finset.univ : Finset (Fin G₁.numSources)).val.map G₁.sinkLabel -
        (Finset.univ : Finset (Fin G₂.numSources)).val.map G₂.sourceLabel := by
    have hpm := (portMatching_multiset_eq M).1
    rw [← hpm]
    exact congrArg (fun fn => (Finset.univ : Finset (Fin (G₁.numSources - M.k))).val.map fn)
      (funext fun i => by
        change (coupleWith G₂ G₁ M).sinkLabel ((finCongr hs).symm (finSumFinEquiv (.inl i))) = _
        rw [sinkLabel_coupleWith G₂ G₁ M hs]
        simp)
  have hR :
      (Finset.univ : Finset (Fin G₂.numSources)).val.map
        (fun j => snk ((finCongr hs).symm (finSumFinEquiv (.inr j)))) =
      (Finset.univ : Finset (Fin G₂.numSources)).val.map G₂.sinkLabel :=
    congrArg (fun fn => (Finset.univ : Finset (Fin G₂.numSources)).val.map fn)
      (funext fun j => by
        change (coupleWith G₂ G₁ M).sinkLabel ((finCongr hs).symm (finSumFinEquiv (.inr j))) = _
        rw [sinkLabel_coupleWith G₂ G₁ M hs]
        simp)
  rw [hL, hR]

/-- Input configuration of `couple G₂ G₁`. -/
theorem inputConfig_couple (G₂ G₁ : MixingGraph) :
    (couple G₂ G₁).inputConfig = G₁.inputConfig + (G₂.inputConfig - G₁.outputConfig) :=
  inputConfig_coupleWith G₂ G₁ _

/-- Output configuration of `couple G₂ G₁`. -/
theorem outputConfig_couple (G₂ G₁ : MixingGraph) :
    (couple G₂ G₁).outputConfig = (G₁.outputConfig - G₂.inputConfig) + G₂.outputConfig :=
  outputConfig_coupleWith G₂ G₁ _

/-- When every source of `G₂` is supplied by a sink of `G₁` (`G₂.inputConfig ≤ G₁.outputConfig`),
coupling `G₂ • G₁` preserves the input configuration of `G₁` exactly. -/
theorem inputConfig_couple_of_le {G₂ G₁ : MixingGraph} (hle : G₂.inputConfig ≤ G₁.outputConfig) :
    (couple G₂ G₁).inputConfig = G₁.inputConfig := by
  rw [inputConfig_couple]
  have hzero : G₂.inputConfig - G₁.outputConfig = 0 := by
    rw [Multiset.ext]
    intro x
    rw [Multiset.count_sub, Multiset.count_zero]
    have hle_x := Multiset.le_iff_count.mp hle x
    omega
  rw [hzero, add_zero]

/-- When `G₂.inputConfig ≤ G₁.outputConfig`, `G₂ • G₁` has the same number of sources as `G₁`. -/
theorem numSources_couple_of_le {G₂ G₁ : MixingGraph} (hle : G₂.inputConfig ≤ G₁.outputConfig) :
    (couple G₂ G₁).numSources = G₁.numSources := by
  have hc := congrArg Multiset.card (inputConfig_couple_of_le hle)
  rwa [card_inputConfig, card_inputConfig] at hc

/-- When `G₂.inputConfig ≤ G₁.outputConfig`, every output of `G₂` remains an output of `G₂ • G₁`.
-/
theorem produces_couple_of_produces {G₂ G₁ : MixingGraph} {t : ℚ} (h : G₂.Produces t) :
    (couple G₂ G₁).Produces t := by
  rw [produces_iff, outputConfig_couple]
  exact Multiset.mem_add.mpr (Or.inr ((produces_iff G₂ t).mp h))

end MixingGraph
end Papers.arxiv_1908_09618
