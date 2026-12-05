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

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_1908_09618.Coupling
public import Papers.arxiv_1908_09618.Dyadic
public import Papers.arxiv_1908_09618.MixingGraph

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step-by-Step Mixing Graph Builder and Baseline `MinMix` Algorithm

This module provides a verified step-by-step constructor (`identityGraph`, `addMixer`, `ofSteps`)
for building finite concrete mixing graphs (base cases, initial converters, extenders, and
`MinMix`) directly from explicit lists of 1-1 micro-mixer operations, together with the baseline
`MinMix` algorithm of Thies et al. (Sections 1 and 6 of `arXiv:1908.09618`).

## Main definitions

- `Papers.arxiv_1908_09618.MixingGraph.identityGraph`: zero-mixer pass-through mixing graph.
- `Papers.arxiv_1908_09618.MixingGraph.addMixer`: attach one 1-1 mixer to two distinct sinks.
- `Papers.arxiv_1908_09618.MixingGraph.ofSteps`: construct a mixing graph from an explicit list
  of distinct-slot 1-1 mixing steps.
- `Papers.arxiv_1908_09618.minMixGraph`: Thies et al.'s `MinMix` algorithm.

## Main results

- `Papers.arxiv_1908_09618.MixingGraph.outputConfig_ofSteps`: exact output multiset of `ofSteps`.
- `Papers.arxiv_1908_09618.minMixGraph_spec`: `MinMix` produces any dyadic `t ∈ (0, 1)` of
  precision `d` with binary inputs, `d` mixers, and exactly `d` waste droplets.
-/

public section

namespace Papers.arxiv_1908_09618
namespace MixingGraph

/-- The trivial `0`-mixer pass-through mixing graph with source labels `sources`. -/
def identityGraph {s : ℕ} (sources : Fin s → ℚ) : MixingGraph where
  numSources := s
  numMixers := 0
  sourceLabel := sources
  edge :=
    { toFun
        | .source i => .sink i
        | .mixer u _ => Fin.elim0 u
      invFun
        | .sink j => .source j
        | .mixer u _ => Fin.elim0 u
      left_inv p := by cases p with | source _ => rfl | mixer u _ => exact Fin.elim0 u
      right_inv q := by cases q with | sink _ => rfl | mixer u _ => exact Fin.elim0 u }
  acyclic := fun u => Fin.elim0 u

theorem numSources_identityGraph {s : ℕ} (sources : Fin s → ℚ) :
    (identityGraph sources).numSources = s := by rfl

theorem numMixers_identityGraph {s : ℕ} (sources : Fin s → ℚ) :
    (identityGraph sources).numMixers = 0 := by rfl

theorem inputConfig_identityGraph {s : ℕ} (sources : Fin s → ℚ) :
    (identityGraph sources).inputConfig = (Finset.univ : Finset (Fin s)).val.map sources := by
  rw [inputConfig_eq_map]
  rfl

private theorem sinkLabel_identityGraph {s : ℕ} (sources : Fin s → ℚ) (j : Fin s) :
    (identityGraph sources).sinkLabel j = sources j := by
  rw [sinkLabel_eq_outPortLabel (identityGraph sources) j]
  exact outPortLabel_source (identityGraph sources) j

theorem outputConfig_identityGraph {s : ℕ} (sources : Fin s → ℚ) :
    (identityGraph sources).outputConfig = (Finset.univ : Finset (Fin s)).val.map sources := by
  rw [outputConfig_eq_map]
  exact congrArg (fun fn => (Finset.univ : Finset (Fin s)).val.map fn)
    (funext (sinkLabel_identityGraph sources))

private def addMixerSplitOut (s m : ℕ) : OutPort s (m + 1) ≃ OutPort s m ⊕ Fin 2 :=
  (OutPort.equivSum s (m + 1)).trans
    ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.prodCongr (finSplitLast m) (Equiv.refl _)).trans
        ((Equiv.sumProdDistrib _ _ _).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd (Fin 2)))))).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        (Equiv.sumCongr (OutPort.equivSum s m).symm (Equiv.refl _))))

private def addMixerSplitIn (s m : ℕ) : InPort s (m + 1) ≃ InPort s m ⊕ Fin 2 :=
  (InPort.equivSum s (m + 1)).trans
    ((Equiv.sumCongr
      ((Equiv.prodCongr (finSplitLast m) (Equiv.refl _)).trans
        ((Equiv.sumProdDistrib _ _ _).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd (Fin 2)))))
      (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
          ((Equiv.sumAssoc _ _ _).symm.trans
            (Equiv.sumCongr (InPort.equivSum s m).symm (Equiv.refl _))))))

private def addMixerSwap {s : ℕ} (m : ℕ) (j₀ j₁ : Fin s) :
    InPort s m ⊕ Fin 2 ≃ InPort s m ⊕ Fin 2 :=
  (Equiv.swap (.inl (.sink j₀)) (.inr 0)).trans (Equiv.swap (.inl (.sink j₁)) (.inr 1))

private def addMixerEdge (G : MixingGraph) (j₀ j₁ : Fin G.numSources) :
    OutPort G.numSources (G.numMixers + 1) ≃ InPort G.numSources (G.numMixers + 1) :=
  (addMixerSplitOut G.numSources G.numMixers).trans
    (((Equiv.sumCongr G.edge (Equiv.refl _)).trans (addMixerSwap G.numMixers j₀ j₁)).trans
      (addMixerSplitIn G.numSources G.numMixers).symm)

private def liftOutOld {s m : ℕ} : OutPort s m → OutPort s (m + 1)
  | .source i => .source i
  | .mixer u p => .mixer u.castSucc p

private theorem addMixerSplitOut_liftOutOld {s m : ℕ} (p : OutPort s m) :
    addMixerSplitOut s m (liftOutOld p) = .inl p := by
  cases p <;>
    simp [addMixerSplitOut, liftOutOld, OutPort.equivSum_source, OutPort.equivSum_mixer,
      OutPort.equivSum_symm_inl, OutPort.equivSum_symm_inr, finSplitLast_castSucc]

private theorem addMixerSplitOut_last {s m : ℕ} (p : Fin 2) :
    addMixerSplitOut s m (.mixer (Fin.last m) p) = .inr p := by
  simp [addMixerSplitOut, OutPort.equivSum_mixer, finSplitLast_last]

private theorem addMixerSplitIn_symm_mixer {s m : ℕ} (v : Fin m) (q : Fin 2) :
    (addMixerSplitIn s m).symm (.inl (.mixer v q)) = .mixer v.castSucc q := by
  simp [addMixerSplitIn, InPort.equivSum_mixer, InPort.equivSum_symm_inl, finSplitLast_symm_inl]

private theorem addMixerSplitIn_symm_sink {s m : ℕ} (j : Fin s) :
    (addMixerSplitIn s m).symm (.inl (.sink j)) = .sink j := by
  simp [addMixerSplitIn, InPort.equivSum_sink, InPort.equivSum_symm_inr]

private theorem addMixerSplitIn_symm_last {s m : ℕ} (q : Fin 2) :
    (addMixerSplitIn s m).symm (.inr q) = .mixer (Fin.last m) q := by
  simp [addMixerSplitIn, InPort.equivSum_symm_inl, finSplitLast_symm_inr]

private theorem addMixerEdge_old_mixer (G : MixingGraph) (j₀ j₁ : Fin G.numSources)
    (p : OutPort G.numSources G.numMixers) (v : Fin G.numMixers) (q : Fin 2)
    (hg : G.edge p = .mixer v q) :
    addMixerEdge G j₀ j₁ (liftOutOld p) = .mixer v.castSucc q := by
  unfold addMixerEdge
  rw [Equiv.trans_apply, addMixerSplitOut_liftOutOld, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, hg]
  have hsw : addMixerSwap G.numMixers j₀ j₁ (.inl (.mixer v q)) = .inl (.mixer v q) := by
    simp [addMixerSwap, Equiv.swap_apply_of_ne_of_ne]
  rw [hsw]
  exact addMixerSplitIn_symm_mixer v q

private theorem addMixerEdge_old_sink_j0 (G : MixingGraph) (j₀ j₁ : Fin G.numSources)
    (p : OutPort G.numSources G.numMixers) (hg : G.edge p = .sink j₀) :
    addMixerEdge G j₀ j₁ (liftOutOld p) = .mixer (Fin.last G.numMixers) 0 := by
  unfold addMixerEdge
  rw [Equiv.trans_apply, addMixerSplitOut_liftOutOld, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, hg]
  have hsw : addMixerSwap G.numMixers j₀ j₁ (.inl (.sink j₀)) = .inr 0 := by
    simp [addMixerSwap, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
  rw [hsw]
  exact addMixerSplitIn_symm_last 0

private theorem addMixerEdge_old_sink_j1 (G : MixingGraph) (j₀ j₁ : Fin G.numSources)
    (hne : j₀ ≠ j₁) (p : OutPort G.numSources G.numMixers) (hg : G.edge p = .sink j₁) :
    addMixerEdge G j₀ j₁ (liftOutOld p) = .mixer (Fin.last G.numMixers) 1 := by
  unfold addMixerEdge
  rw [Equiv.trans_apply, addMixerSplitOut_liftOutOld, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, hg]
  have hsw : addMixerSwap G.numMixers j₀ j₁ (.inl (.sink j₁)) = .inr 1 := by
    simp [addMixerSwap, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne, hne.symm]
  rw [hsw]
  exact addMixerSplitIn_symm_last 1

private theorem addMixerEdge_old_sink_other (G : MixingGraph) (j₀ j₁ : Fin G.numSources)
    (p : OutPort G.numSources G.numMixers) (j : Fin G.numSources)
    (hj0 : j ≠ j₀) (hj1 : j ≠ j₁) (hg : G.edge p = .sink j) :
    addMixerEdge G j₀ j₁ (liftOutOld p) = .sink j := by
  unfold addMixerEdge
  rw [Equiv.trans_apply, addMixerSplitOut_liftOutOld, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, hg]
  have hsw : addMixerSwap G.numMixers j₀ j₁ (.inl (.sink j)) = .inl (.sink j) := by
    simp [addMixerSwap, Equiv.swap_apply_of_ne_of_ne, hj0, hj1]
  rw [hsw]
  exact addMixerSplitIn_symm_sink j

private theorem addMixerEdge_last_0 (G : MixingGraph) (j₀ j₁ : Fin G.numSources) (hne : j₀ ≠ j₁) :
    addMixerEdge G j₀ j₁ (.mixer (Fin.last G.numMixers) 0) = .sink j₀ := by
  unfold addMixerEdge
  rw [Equiv.trans_apply, addMixerSplitOut_last, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
  have hsw : addMixerSwap G.numMixers j₀ j₁ (.inr 0) = .inl (.sink j₀) := by
    simp [addMixerSwap, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, hne]
  rw [hsw]
  exact addMixerSplitIn_symm_sink j₀

private theorem addMixerEdge_last_1 (G : MixingGraph) (j₀ j₁ : Fin G.numSources) :
    addMixerEdge G j₀ j₁ (.mixer (Fin.last G.numMixers) 1) = .sink j₁ := by
  unfold addMixerEdge
  rw [Equiv.trans_apply, addMixerSplitOut_last, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
  have hsw : addMixerSwap G.numMixers j₀ j₁ (.inr 1) = .inl (.sink j₁) := by
    simp [addMixerSwap, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
  rw [hsw]
  exact addMixerSplitIn_symm_sink j₁

/-- Attach one new internal 1-1 micro-mixer combining the outputs arriving at distinct sinks
`j₀ ≠ j₁` of `G` and routing its two outlets back to sinks `j₀` and `j₁`. -/
def addMixer (G : MixingGraph) (j₀ j₁ : Fin G.numSources) (hne : j₀ ≠ j₁) : MixingGraph where
  numSources := G.numSources
  numMixers := G.numMixers + 1
  sourceLabel := G.sourceLabel
  edge := addMixerEdge G j₀ j₁
  acyclic := by
    intro u p v q
    refine Fin.lastCases ?_ ?_ u
    · intro h
      fin_cases p
      · change addMixerEdge G j₀ j₁ (.mixer (Fin.last G.numMixers) 0) = .mixer v q at h
        rw [addMixerEdge_last_0 G j₀ j₁ hne] at h; cases h
      · change addMixerEdge G j₀ j₁ (.mixer (Fin.last G.numMixers) 1) = .mixer v q at h
        rw [addMixerEdge_last_1 G j₀ j₁] at h; cases h
    · intro u'
      refine Fin.lastCases ?_ ?_ v
      · intro _; simp [Fin.val_castSucc, Fin.val_last]
      · intro v' h
        cases hg : G.edge (.mixer u' p) with
        | mixer w r =>
          have he := addMixerEdge_old_mixer G j₀ j₁ (.mixer u' p) w r hg
          change addMixerEdge G j₀ j₁ (.mixer u'.castSucc p) = _ at he
          rw [he] at h
          have hw : w = v' := Fin.castSucc_injective _ (InPort.mixer.inj h).1
          have hr : r = q := (InPort.mixer.inj h).2
          subst hw; subst hr
          simpa using G.acyclic u' p w r hg
        | sink j =>
          by_cases hj0 : j = j₀
          · subst hj0
            have he := addMixerEdge_old_sink_j0 G j j₁ (.mixer u' p) hg
            change addMixerEdge G j j₁ (.mixer u'.castSucc p) = _ at he
            rw [he] at h
            have := (InPort.mixer.inj h).1
            exact absurd this (Fin.castSucc_ne_last v').symm
          · by_cases hj1 : j = j₁
            · subst hj1
              have he := addMixerEdge_old_sink_j1 G j₀ j hne (.mixer u' p) hg
              change addMixerEdge G j₀ j (.mixer u'.castSucc p) = _ at he
              rw [he] at h
              have := (InPort.mixer.inj h).1
              exact absurd this (Fin.castSucc_ne_last v').symm
            · have he := addMixerEdge_old_sink_other G j₀ j₁ (.mixer u' p) j hj0 hj1 hg
              change addMixerEdge G j₀ j₁ (.mixer u'.castSucc p) = _ at he
              rw [he] at h
              cases h

theorem numSources_addMixer (G : MixingGraph) (j₀ j₁ : Fin G.numSources) (hne : j₀ ≠ j₁) :
    (G.addMixer j₀ j₁ hne).numSources = G.numSources := by rfl

theorem numMixers_addMixer (G : MixingGraph) (j₀ j₁ : Fin G.numSources) (hne : j₀ ≠ j₁) :
    (G.addMixer j₀ j₁ hne).numMixers = G.numMixers + 1 := by rfl

theorem inputConfig_addMixer (G : MixingGraph) (j₀ j₁ : Fin G.numSources) (hne : j₀ ≠ j₁) :
    (G.addMixer j₀ j₁ hne).inputConfig = G.inputConfig := by
  rw [inputConfig_eq_map, inputConfig_eq_map]
  rfl

private theorem mixerLabel_addMixer_castSucc (G : MixingGraph) (j₀ j₁ : Fin G.numSources)
    (hne : j₀ ≠ j₁) (u : Fin G.numMixers) :
    (G.addMixer j₀ j₁ hne).mixerLabel u.castSucc = G.mixerLabel u := by
  induction hn : u.val using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rw [mixerLabel_eq (G.addMixer j₀ j₁ hne) u.castSucc, mixerLabel_eq G u]
    have hport : ∀ q : Fin 2,
        (G.addMixer j₀ j₁ hne).outPortLabel
          ((G.addMixer j₀ j₁ hne).edge.symm (.mixer u.castSucc q)) =
        G.outPortLabel (G.edge.symm (.mixer u q)) := by
      intro q
      cases hp : G.edge.symm (.mixer u q) with
      | source i =>
        have hg : G.edge (.source i) = .mixer u q := by rw [← hp, Equiv.apply_symm_apply]
        have hedge : (G.addMixer j₀ j₁ hne).edge (.source i) = .mixer u.castSucc q :=
          addMixerEdge_old_mixer G j₀ j₁ (.source i) u q hg
        have hsymm : (G.addMixer j₀ j₁ hne).edge.symm (.mixer u.castSucc q) = .source i :=
          (Equiv.symm_apply_eq _).mpr hedge.symm
        rw [hsymm]
        calc (G.addMixer j₀ j₁ hne).outPortLabel (.source i)
            = (G.addMixer j₀ j₁ hne).sourceLabel i := outPortLabel_source (G.addMixer j₀ j₁ hne) i
          _ = G.sourceLabel i := rfl
          _ = G.outPortLabel (.source i) := (outPortLabel_source G i).symm
      | mixer v r =>
        have hg : G.edge (.mixer v r) = .mixer u q := by rw [← hp, Equiv.apply_symm_apply]
        have hedge : (G.addMixer j₀ j₁ hne).edge (.mixer v.castSucc r) = .mixer u.castSucc q :=
          addMixerEdge_old_mixer G j₀ j₁ (.mixer v r) u q hg
        have hsymm : (G.addMixer j₀ j₁ hne).edge.symm (.mixer u.castSucc q) =
            .mixer v.castSucc r := (Equiv.symm_apply_eq _).mpr hedge.symm
        rw [hsymm]
        have hlt : v.val < n := by
          rw [← hn]
          exact G.acyclic v r u q hg
        calc (G.addMixer j₀ j₁ hne).outPortLabel (.mixer v.castSucc r)
            = (G.addMixer j₀ j₁ hne).mixerLabel v.castSucc :=
              outPortLabel_mixer (G.addMixer j₀ j₁ hne) v.castSucc r
          _ = G.mixerLabel v := ih v.val hlt v rfl
          _ = G.outPortLabel (.mixer v r) := (outPortLabel_mixer G v r).symm
    rw [hport 0, hport 1]

private theorem outPortLabel_addMixer_old (G : MixingGraph) (j₀ j₁ : Fin G.numSources)
    (hne : j₀ ≠ j₁) (p : OutPort G.numSources G.numMixers) :
    (G.addMixer j₀ j₁ hne).outPortLabel (liftOutOld p) = G.outPortLabel p := by
  cases p with
  | source i =>
    calc (G.addMixer j₀ j₁ hne).outPortLabel (liftOutOld (.source i))
        = (G.addMixer j₀ j₁ hne).sourceLabel i := outPortLabel_source (G.addMixer j₀ j₁ hne) i
      _ = G.sourceLabel i := rfl
      _ = G.outPortLabel (.source i) := (outPortLabel_source G i).symm
  | mixer u r =>
    calc (G.addMixer j₀ j₁ hne).outPortLabel (liftOutOld (.mixer u r))
        = (G.addMixer j₀ j₁ hne).mixerLabel u.castSucc :=
          outPortLabel_mixer (G.addMixer j₀ j₁ hne) u.castSucc r
      _ = G.mixerLabel u := mixerLabel_addMixer_castSucc G j₀ j₁ hne u
      _ = G.outPortLabel (.mixer u r) := (outPortLabel_mixer G u r).symm

private theorem mixerLabel_addMixer_last (G : MixingGraph) (j₀ j₁ : Fin G.numSources)
    (hne : j₀ ≠ j₁) :
    (G.addMixer j₀ j₁ hne).mixerLabel (Fin.last G.numMixers) =
      (G.sinkLabel j₀ + G.sinkLabel j₁) / 2 := by
  rw [mixerLabel_eq (G.addMixer j₀ j₁ hne) (Fin.last G.numMixers)]
  let p₀ := G.edge.symm (.sink j₀)
  let p₁ := G.edge.symm (.sink j₁)
  have hg0 : G.edge p₀ = .sink j₀ := Equiv.apply_symm_apply _ _
  have hg1 : G.edge p₁ = .sink j₁ := Equiv.apply_symm_apply _ _
  have hsymm0 : (G.addMixer j₀ j₁ hne).edge.symm (.mixer (Fin.last G.numMixers) 0) =
      liftOutOld p₀ :=
    (Equiv.symm_apply_eq _).mpr (addMixerEdge_old_sink_j0 G j₀ j₁ p₀ hg0).symm
  have hsymm1 : (G.addMixer j₀ j₁ hne).edge.symm (.mixer (Fin.last G.numMixers) 1) =
      liftOutOld p₁ :=
    (Equiv.symm_apply_eq _).mpr (addMixerEdge_old_sink_j1 G j₀ j₁ hne p₁ hg1).symm
  have h0 : (G.addMixer j₀ j₁ hne).outPortLabel
      ((G.addMixer j₀ j₁ hne).edge.symm (.mixer (Fin.last G.numMixers) 0)) = G.sinkLabel j₀ :=
    (congrArg (G.addMixer j₀ j₁ hne).outPortLabel hsymm0).trans
      ((outPortLabel_addMixer_old G j₀ j₁ hne p₀).trans (sinkLabel_eq_outPortLabel G j₀).symm)
  have h1 : (G.addMixer j₀ j₁ hne).outPortLabel
      ((G.addMixer j₀ j₁ hne).edge.symm (.mixer (Fin.last G.numMixers) 1)) = G.sinkLabel j₁ :=
    (congrArg (G.addMixer j₀ j₁ hne).outPortLabel hsymm1).trans
      ((outPortLabel_addMixer_old G j₀ j₁ hne p₁).trans (sinkLabel_eq_outPortLabel G j₁).symm)
  rw [h0, h1]

private theorem sinkLabel_addMixer (G : MixingGraph) (j₀ j₁ : Fin G.numSources) (hne : j₀ ≠ j₁)
    (j : Fin G.numSources) :
    (G.addMixer j₀ j₁ hne).sinkLabel j =
      if j = j₀ ∨ j = j₁ then (G.sinkLabel j₀ + G.sinkLabel j₁) / 2 else G.sinkLabel j := by
  by_cases hj0 : j = j₀
  · subst hj0
    have hsymm : (G.addMixer j j₁ hne).edge.symm (.sink j) = .mixer (Fin.last G.numMixers) 0 :=
      (Equiv.symm_apply_eq _).mpr (addMixerEdge_last_0 G j j₁ hne).symm
    calc (G.addMixer j j₁ hne).sinkLabel j
        = (G.addMixer j j₁ hne).outPortLabel ((G.addMixer j j₁ hne).edge.symm (.sink j)) :=
          sinkLabel_eq_outPortLabel (G.addMixer j j₁ hne) j
      _ = (G.addMixer j j₁ hne).outPortLabel (.mixer (Fin.last G.numMixers) 0) :=
          congrArg (G.addMixer j j₁ hne).outPortLabel hsymm
      _ = (G.addMixer j j₁ hne).mixerLabel (Fin.last G.numMixers) :=
          outPortLabel_mixer (G.addMixer j j₁ hne) (Fin.last G.numMixers) 0
      _ = (G.sinkLabel j + G.sinkLabel j₁) / 2 := mixerLabel_addMixer_last G j j₁ hne
      _ = _ := by simp
  · by_cases hj1 : j = j₁
    · subst hj1
      have hsymm : (G.addMixer j₀ j hne).edge.symm (.sink j) = .mixer (Fin.last G.numMixers) 1 :=
        (Equiv.symm_apply_eq _).mpr (addMixerEdge_last_1 G j₀ j).symm
      calc (G.addMixer j₀ j hne).sinkLabel j
          = (G.addMixer j₀ j hne).outPortLabel ((G.addMixer j₀ j hne).edge.symm (.sink j)) :=
            sinkLabel_eq_outPortLabel (G.addMixer j₀ j hne) j
        _ = (G.addMixer j₀ j hne).outPortLabel (.mixer (Fin.last G.numMixers) 1) :=
            congrArg (G.addMixer j₀ j hne).outPortLabel hsymm
        _ = (G.addMixer j₀ j hne).mixerLabel (Fin.last G.numMixers) :=
            outPortLabel_mixer (G.addMixer j₀ j hne) (Fin.last G.numMixers) 1
        _ = (G.sinkLabel j₀ + G.sinkLabel j) / 2 := mixerLabel_addMixer_last G j₀ j hne
        _ = _ := by simp
    · let p := G.edge.symm (.sink j)
      have hg : G.edge p = .sink j := Equiv.apply_symm_apply _ _
      have hsymm : (G.addMixer j₀ j₁ hne).edge.symm (.sink j) = liftOutOld p :=
        (Equiv.symm_apply_eq _).mpr (addMixerEdge_old_sink_other G j₀ j₁ p j hj0 hj1 hg).symm
      calc (G.addMixer j₀ j₁ hne).sinkLabel j
          = (G.addMixer j₀ j₁ hne).outPortLabel ((G.addMixer j₀ j₁ hne).edge.symm (.sink j)) :=
            sinkLabel_eq_outPortLabel (G.addMixer j₀ j₁ hne) j
        _ = (G.addMixer j₀ j₁ hne).outPortLabel (liftOutOld p) :=
            congrArg (G.addMixer j₀ j₁ hne).outPortLabel hsymm
        _ = G.outPortLabel p := outPortLabel_addMixer_old G j₀ j₁ hne p
        _ = G.sinkLabel j := (sinkLabel_eq_outPortLabel G j).symm
        _ = _ := by simp [hj0, hj1]

/-- Pure concentration-vector update for one 1-1 mixing step on slots `j₀, j₁`. -/
@[expose] def stepVec {s : ℕ} (v : Fin s → ℚ) (j₀ j₁ : Fin s) : Fin s → ℚ :=
  fun j => if j = j₀ ∨ j = j₁ then (v j₀ + v j₁) / 2 else v j

theorem stepVec_apply {s : ℕ} (v : Fin s → ℚ) (j₀ j₁ j : Fin s) :
    stepVec v j₀ j₁ j = if j = j₀ ∨ j = j₁ then (v j₀ + v j₁) / 2 else v j := rfl

/-- Pure concentration-vector evaluation for a list of 1-1 mixing steps. -/
@[expose] def evalSteps {s : ℕ} (v : Fin s → ℚ) : List (Fin s × Fin s) → (Fin s → ℚ)
  | [] => v
  | (j₀, j₁) :: rest => evalSteps (stepVec v j₀ j₁) rest

theorem evalSteps_nil {s : ℕ} (v : Fin s → ℚ) :
    evalSteps v [] = v := rfl

theorem evalSteps_cons {s : ℕ} (v : Fin s → ℚ) (j₀ j₁ : Fin s) (rest : List (Fin s × Fin s)) :
    evalSteps v ((j₀, j₁) :: rest) = evalSteps (stepVec v j₀ j₁) rest := rfl

private def foldMixers {s : ℕ} (G : MixingGraph) (hs : G.numSources = s) :
    (steps : List (Fin s × Fin s)) → (∀ p ∈ steps, p.1 ≠ p.2) → MixingGraph
  | [], _ => G
  | (j₀, j₁) :: rest, h =>
    have hne : finCongr hs.symm j₀ ≠ finCongr hs.symm j₁ :=
      fun heq => h _ (List.mem_cons_self ..) ((finCongr hs.symm).injective heq)
    foldMixers (G.addMixer (finCongr hs.symm j₀) (finCongr hs.symm j₁) hne) hs rest
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem numSources_foldMixers {s : ℕ} (G : MixingGraph) (hs : G.numSources = s)
    (steps : List (Fin s × Fin s)) (h : ∀ p ∈ steps, p.1 ≠ p.2) :
    (foldMixers G hs steps h).numSources = s := by
  induction steps generalizing G with
  | nil => exact hs
  | cons p rest ih => exact ih (G.addMixer _ _ _) hs _

private theorem numMixers_foldMixers {s : ℕ} (G : MixingGraph) (hs : G.numSources = s)
    (steps : List (Fin s × Fin s)) (h : ∀ p ∈ steps, p.1 ≠ p.2) :
    (foldMixers G hs steps h).numMixers = G.numMixers + steps.length := by
  induction steps generalizing G with
  | nil => simp [foldMixers]
  | cons p rest ih =>
    simp only [foldMixers, List.length_cons]
    rw [ih (G.addMixer _ _ _) hs]
    rw [numMixers_addMixer]
    omega

private theorem inputConfig_foldMixers {s : ℕ} (G : MixingGraph) (hs : G.numSources = s)
    (steps : List (Fin s × Fin s)) (h : ∀ p ∈ steps, p.1 ≠ p.2) :
    (foldMixers G hs steps h).inputConfig = G.inputConfig := by
  induction steps generalizing G with
  | nil => rfl
  | cons p rest ih =>
    exact (ih (G.addMixer _ _ _) hs _).trans (inputConfig_addMixer G _ _ _)

private theorem sinkLabel_foldMixers {s : ℕ} (G : MixingGraph) (hs : G.numSources = s)
    (steps : List (Fin s × Fin s)) (h : ∀ p ∈ steps, p.1 ≠ p.2) :
    ∀ j : Fin s,
      (foldMixers G hs steps h).sinkLabel
        (finCongr (numSources_foldMixers G hs steps h).symm j) =
      evalSteps (fun i => G.sinkLabel (finCongr hs.symm i)) steps j := by
  induction steps generalizing G with
  | nil => intro j; rfl
  | cons p rest ih =>
    intro j
    rcases p with ⟨j₀, j₁⟩
    have hne : finCongr hs.symm j₀ ≠ finCongr hs.symm j₁ :=
      fun heq => h _ (List.mem_cons_self ..) ((finCongr hs.symm).injective heq)
    have hstep := ih (G.addMixer (finCongr hs.symm j₀) (finCongr hs.symm j₁) hne) hs
      (fun q hq => h q (List.mem_cons_of_mem _ hq)) j
    have heq :
        (fun i : Fin s => (G.addMixer (finCongr hs.symm j₀) (finCongr hs.symm j₁) hne).sinkLabel
          (finCongr hs.symm i)) =
        stepVec (fun i => G.sinkLabel (finCongr hs.symm i)) j₀ j₁ := by
      ext i
      rw [sinkLabel_addMixer]
      simp [stepVec]
    exact hstep.trans (congrArg (fun fn => evalSteps fn rest j) heq)

/-- Build a mixing graph from an initial source vector `sources` and a list of distinct-slot
1-1 mixing steps. -/
def ofSteps {s : ℕ} (sources : Fin s → ℚ) (steps : List (Fin s × Fin s))
    (hsteps : ∀ p ∈ steps, p.1 ≠ p.2) : MixingGraph :=
  foldMixers (identityGraph sources) rfl steps hsteps

theorem numSources_ofSteps {s : ℕ} (sources : Fin s → ℚ) (steps : List (Fin s × Fin s))
    (hsteps : ∀ p ∈ steps, p.1 ≠ p.2) :
    (ofSteps sources steps hsteps).numSources = s :=
  numSources_foldMixers (identityGraph sources) rfl steps hsteps

theorem numMixers_ofSteps {s : ℕ} (sources : Fin s → ℚ) (steps : List (Fin s × Fin s))
    (hsteps : ∀ p ∈ steps, p.1 ≠ p.2) :
    (ofSteps sources steps hsteps).numMixers = steps.length := by
  have h := numMixers_foldMixers (identityGraph sources) rfl steps hsteps
  rw [numMixers_identityGraph, Nat.zero_add] at h
  exact h

theorem inputConfig_ofSteps {s : ℕ} (sources : Fin s → ℚ) (steps : List (Fin s × Fin s))
    (hsteps : ∀ p ∈ steps, p.1 ≠ p.2) :
    (ofSteps sources steps hsteps).inputConfig = (Finset.univ : Finset (Fin s)).val.map sources :=
  (inputConfig_foldMixers (identityGraph sources) rfl steps hsteps).trans
    (inputConfig_identityGraph sources)

theorem outputConfig_ofSteps {s : ℕ} (sources : Fin s → ℚ) (steps : List (Fin s × Fin s))
    (hsteps : ∀ p ∈ steps, p.1 ≠ p.2) :
    (ofSteps sources steps hsteps).outputConfig =
      (Finset.univ : Finset (Fin s)).val.map (evalSteps sources steps) := by
  rw [outputConfig_eq_map]
  have hs := numSources_ofSteps sources steps hsteps
  have heq : (Finset.univ : Finset (Fin (ofSteps sources steps hsteps).numSources)).val =
      (Finset.univ : Finset (Fin s)).val.map (finCongr hs.symm) := by
    rw [Multiset.ext]
    intro x
    have h1 : Multiset.count x (Finset.univ : Finset _).val = 1 := by simp
    rw [h1]
    have hx : x = finCongr hs.symm (finCongr hs x) := by simp
    conv_rhs => rw [hx]
    rw [multiset_count_map_of_injective _ _ (finCongr hs.symm).injective]
    simp
  rw [heq, Multiset.map_map]
  have hfn :
      (fun j : Fin s => (ofSteps sources steps hsteps).sinkLabel (finCongr hs.symm j)) =
        evalSteps sources steps := by
    ext j
    have hfold := sinkLabel_foldMixers (identityGraph sources) rfl steps hsteps j
    have hid : (fun i : Fin s => (identityGraph sources).sinkLabel (finCongr rfl.symm i)) =
        sources := funext (sinkLabel_identityGraph sources)
    exact hfold.trans (congrArg (fun fn => evalSteps fn steps j) hid)
  exact congrArg (fun fn => (Finset.univ : Finset (Fin s)).val.map fn) hfn

end MixingGraph

/-! ### Baseline `MinMix` Algorithm (Sections 1 and 6, Thies et al.) -/

private def minMixSteps (d : ℕ) : List (Fin (d + 1) × Fin (d + 1)) :=
  (List.finRange d).map (fun k => (⟨0, Nat.zero_lt_succ d⟩, k.succ))

private theorem minMixSteps_ne (d : ℕ) :
    ∀ p ∈ minMixSteps d, p.1 ≠ p.2 := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
  exact (Fin.succ_ne_zero k).symm

private def minMixSources (a d : ℕ) : Fin (d + 1) → ℚ :=
  fun i => if i.val = 0 then 0 else if (a / 2 ^ (i.val - 1)) % 2 = 1 then 1 else 0

private theorem evalSteps_minMix (a d : ℕ) :
    ∀ k ≤ d,
      MixingGraph.evalSteps (minMixSources a d)
        (((List.finRange d).take k).map (fun r => (⟨0, Nat.zero_lt_succ d⟩, r.succ)))
        ⟨0, Nat.zero_lt_succ d⟩ = ((a % 2 ^ k : ℕ) : ℚ) / (2 : ℚ) ^ k ∧
      ∀ (j : Fin d), k ≤ j.val →
        MixingGraph.evalSteps (minMixSources a d)
          (((List.finRange d).take k).map (fun r => (⟨0, Nat.zero_lt_succ d⟩, r.succ)))
          j.succ = minMixSources a d j.succ := by
  intro k hk
  induction k with
  | zero =>
    constructor
    · simp [MixingGraph.evalSteps, minMixSources, Nat.mod_one]
    · intro j _; rfl
  | succ k ih =>
    rcases ih (by omega) with ⟨h0, hrest⟩
    have hkd : k < d := by omega
    have htake :
        ((List.finRange d).take (k + 1)).map
          (fun r : Fin d => ((⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)), r.succ)) =
          ((List.finRange d).take k).map
            (fun r : Fin d => ((⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)), r.succ)) ++
            [((⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)), (⟨k, hkd⟩ : Fin d).succ)] := by
      have hlen : k < (List.finRange d).length := by simp [hkd]
      rw [List.take_succ_eq_append_getElem hlen, List.map_append]
      simp [List.getElem_finRange]
    have heval_append : ∀ (v : Fin (d + 1) → ℚ) (l₁ l₂ : List (Fin (d + 1) × Fin (d + 1))),
        MixingGraph.evalSteps v (l₁ ++ l₂) =
          MixingGraph.evalSteps (MixingGraph.evalSteps v l₁) l₂ := by
      intro v l₁ l₂
      induction l₁ generalizing v with
      | nil => rfl
      | cons p t ih' => exact ih' _
    rw [htake, heval_append]
    set v := MixingGraph.evalSteps (minMixSources a d)
      (((List.finRange d).take k).map (fun r => (⟨0, Nat.zero_lt_succ d⟩, r.succ)))
    constructor
    · change MixingGraph.stepVec v ⟨0, Nat.zero_lt_succ d⟩ (⟨k, hkd⟩ : Fin d).succ
        ⟨0, Nat.zero_lt_succ d⟩ = ((a % 2 ^ (k + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (k + 1)
      simp only [MixingGraph.stepVec, true_or, ↓reduceIte]
      rw [h0, hrest ⟨k, hkd⟩ le_rfl]
      have hsrc : minMixSources a d (⟨k, hkd⟩ : Fin d).succ =
          (((a / 2 ^ k) % 2 : ℕ) : ℚ) := by
        unfold minMixSources
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hmod : (a / 2 ^ k) % 2 = 0 ∨ (a / 2 ^ k) % 2 = 1 := by omega
        rcases hmod with h | h <;> simp [h]
      rw [hsrc]
      have hmod_split : a % 2 ^ (k + 1) = a % 2 ^ k + ((a / 2 ^ k) % 2) * 2 ^ k := by
        have h1 := Nat.div_add_mod a (2 ^ k)
        have h2 := Nat.div_add_mod (a / 2 ^ k) 2
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
        have hdiv : a / 2 ^ (k + 1) = (a / 2 ^ k) / 2 := by rw [hpow, Nat.div_div_eq_div_mul]
        have h3 := Nat.div_add_mod a (2 ^ (k + 1))
        have h4 : 2 ^ k * (2 * (a / 2 ^ k / 2) + a / 2 ^ k % 2) = 2 ^ k * (a / 2 ^ k) :=
          congrArg (2 ^ k * ·) h2
        rw [hdiv] at h3
        rw [hpow] at h3 ⊢
        linarith
      rw [hmod_split]
      push_cast
      have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
    · intro j hj
      change MixingGraph.stepVec v ⟨0, Nat.zero_lt_succ d⟩ (⟨k, hkd⟩ : Fin d).succ j.succ =
        minMixSources a d j.succ
      have hne0 : j.succ ≠ ⟨0, Nat.zero_lt_succ d⟩ := Fin.succ_ne_zero j
      have hnek : j.succ ≠ (⟨k, hkd⟩ : Fin d).succ := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_succ] at hval
        omega
      simp only [MixingGraph.stepVec, hne0, hnek, or_self, ↓reduceIte]
      exact hrest j (by omega)

/-- The `MinMix` algorithm (Thies et al., Sections 1 and 6): constructs a mixing graph for a
dyadic target `t ∈ (0, 1)` of precision `d = precision t` by mixing `0` sequentially with the
bits of `t` from least-significant to most-significant. -/
def minMixGraph (t : ℚ) : MixingGraph :=
  MixingGraph.ofSteps (minMixSources t.num.natAbs (precision t))
    (minMixSteps (precision t)) (minMixSteps_ne (precision t))

/-- Specification of `MinMix` (Sections 1 and 6): for every dyadic `t ∈ (0, 1)`, `minMixGraph t`
has binary inputs, produces `t`, uses `precision t` micro-mixers, and produces exactly
`precision t` waste droplets. -/
theorem minMixGraph_spec {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) :
    (minMixGraph t).HasBinaryInputs ∧
      (minMixGraph t).Produces t ∧
      (minMixGraph t).numMixers = precision t ∧
      (minMixGraph t).waste = precision t := by
  set d := precision t
  have hsrc : (minMixGraph t).numSources = d + 1 := MixingGraph.numSources_ofSteps _ _ _
  have hmix : (minMixGraph t).numMixers = d := by
    rw [minMixGraph, MixingGraph.numMixers_ofSteps, minMixSteps, List.length_map,
      List.length_finRange]
  have hbin : (minMixGraph t).HasBinaryInputs := by
    rw [MixingGraph.hasBinaryInputs_iff_forall_mem, minMixGraph, MixingGraph.inputConfig_ofSteps]
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
    unfold minMixSources
    split_ifs <;> simp
  have hprod : (minMixGraph t).Produces t := by
    rw [MixingGraph.produces_iff, minMixGraph, MixingGraph.outputConfig_ofSteps]
    apply Multiset.mem_map.mpr
    refine ⟨⟨0, Nat.zero_lt_succ (precision t)⟩, by simp, ?_⟩
    have hev := (evalSteps_minMix t.num.natAbs d d le_rfl).1
    have htake : (List.finRange d).take d = List.finRange d := by
      simp [List.take_of_length_le]
    rw [htake] at hev
    change MixingGraph.evalSteps (minMixSources t.num.natAbs d) (minMixSteps d)
      ⟨0, Nat.zero_lt_succ d⟩ = t
    rw [minMixSteps, hev]
    rcases dyadic_unit_num_props ht h0 h1 with ⟨hnum0, hnum1, _, hrepr⟩
    change t.num < (2 : ℤ) ^ d at hnum1
    have h2pow : ((2 ^ d : ℕ) : ℤ) = (2 : ℤ) ^ d := by push_cast; rfl
    have ha_lt : t.num.natAbs < 2 ^ d := by omega
    rw [Nat.mod_eq_of_lt ha_lt]
    have hnum_cast : (t.num.natAbs : ℚ) = (t.num : ℚ) := by
      have hza : (t.num.natAbs : ℤ) = t.num := by omega
      conv_rhs => rw [← hza]
      exact (Int.cast_natCast t.num.natAbs).symm
    rw [hnum_cast, ← hrepr]
  refine ⟨hbin, hprod, hmix, ?_⟩
  rw [MixingGraph.waste_eq]
  omega

end Papers.arxiv_1908_09618
