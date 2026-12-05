module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import CslibFrontier.Foundations.Combinatorics.Expander.Existence
public import CslibFrontier.Foundations.Combinatorics.Expander.Multigraph
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Cycle-Space Bounds and Expander Component Estimates

This auxiliary module provides the binary cycle-space rank bounds and spectral-expander
connected-component estimates on `Cslib.RotationMap` multigraphs used to prove the exponential
DNNF lower bound in `Papers.lipics_stacs_2019_18.LowerBoundDNNF` (Lemma 13).
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib Cslib.RotationMap

section CycleSpace

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Non-loop edges of a rotation map `G : RotationMap V D`. -/
@[expose] def nonLoopEdges (G : RotationMap V D) : Finset G.edges :=
  Finset.univ.filter fun e => ¬ (G.edgeEnds e).IsDiag

/-- Every non-loop edge has two distinct vertices as endpoints. -/
theorem edgeEnds_not_isDiag {G : RotationMap V D} {e : G.edges} (he : e ∈ nonLoopEdges G) :
    ¬ (G.edgeEnds e).IsDiag :=
  (Finset.mem_filter.mp he).2

/-- Membership characterization of `nonLoopEdges G`. -/
@[simp] theorem mem_nonLoopEdges {G : RotationMap V D} {e : G.edges} :
    e ∈ nonLoopEdges G ↔ ¬ (G.edgeEnds e).IsDiag := by
  simp [nonLoopEdges]

/-- Simple graph formed by an edge subset `S ⊆ nonLoopEdges G`. -/
@[expose] def edgeSubgraph (G : RotationMap V D) (S : Finset G.edges) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ S, G.edgeEnds e = s(u, v)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Binary incidence (boundary) map `∂_S : (S → ZMod 2) →+ (V → ZMod 2)` on an edge subset `S`. -/
@[expose] def boundaryMap (G : RotationMap V D) (S : Finset G.edges) :
    (S → ZMod 2) →+ (V → ZMod 2) where
  toFun x v := ∑ e : S, if v ∈ G.edgeEnds e.1 then x e else 0
  map_zero' := by funext v; simp
  map_add' x y := by
    funext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp

/-- Pointwise evaluation of `boundaryMap`. -/
theorem boundaryMap_apply (G : RotationMap V D) (S : Finset G.edges) (x : S → ZMod 2) (v : V) :
    boundaryMap G S x v = ∑ e : S, if v ∈ G.edgeEnds e.1 then x e else 0 := rfl

private theorem boundaryMap_single_edge {G : RotationMap V D} {S : Finset G.edges}
    {e : G.edges} (he : e ∈ S) {u v : V} (huv : u ≠ v) (hend : G.edgeEnds e = s(u, v)) :
    boundaryMap G S (Pi.single (⟨e, he⟩ : S) (1 : ZMod 2)) =
      Pi.single u (1 : ZMod 2) + Pi.single v (1 : ZMod 2) := by
  funext w
  simp only [boundaryMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
  rw [Finset.sum_eq_single (⟨e, he⟩ : S)]
  · simp only [Pi.single_eq_same, hend, Sym2.mem_iff]
    by_cases hwu : w = u
    · subst hwu; simp [huv]
    · by_cases hwv : w = v
      · subst hwv; simp [Ne.symm huv]
      · simp [hwu, hwv]
  · intro e' _ hne
    have h0 : Pi.single (M := fun _ : S => ZMod 2) (⟨e, he⟩ : S) (1 : ZMod 2) e' = 0 :=
      Pi.single_eq_of_ne hne _
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem exists_boundary_eq_pair {G : RotationMap V D} {S : Finset G.edges}
    {u v : V} (hr : (edgeSubgraph G S).Reachable u v) :
    ∃ x : S → ZMod 2,
      boundaryMap G S x = Pi.single u (1 : ZMod 2) + Pi.single v (1 : ZMod 2) := by
  obtain ⟨w⟩ := hr
  induction w with
  | @nil v₀ =>
    refine ⟨0, ?_⟩
    funext a
    simp only [map_zero, Pi.zero_apply, Pi.add_apply]
    by_cases ha : a = v₀
    · subst ha; simp only [Pi.single_eq_same]; decide
    · simp [Pi.single_eq_of_ne ha]
  | @cons a b c hab _ ih =>
    obtain ⟨hne, e, he, hend⟩ := hab
    obtain ⟨x, hx⟩ := ih
    refine ⟨Pi.single (⟨e, he⟩ : S) (1 : ZMod 2) + x, ?_⟩
    rw [map_add, boundaryMap_single_edge he hne hend, hx]
    funext w
    simp only [Pi.add_apply]
    by_cases hwb : w = b
    · subst hwb
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      have hsw : Pi.single (M := fun _ : V => ZMod 2) w (1 : ZMod 2) w = 1 := Pi.single_eq_same w 1
      calc Pi.single (M := fun _ : V => ZMod 2) a (1 : ZMod 2) w +
              Pi.single (M := fun _ : V => ZMod 2) w (1 : ZMod 2) w +
              (Pi.single (M := fun _ : V => ZMod 2) w (1 : ZMod 2) w +
                Pi.single (M := fun _ : V => ZMod 2) c (1 : ZMod 2) w)
          = Pi.single (M := fun _ : V => ZMod 2) a (1 : ZMod 2) w + ((1 : ZMod 2) + 1) +
              Pi.single (M := fun _ : V => ZMod 2) c (1 : ZMod 2) w := by
            rw [hsw]; ring
        _ = Pi.single (M := fun _ : V => ZMod 2) a (1 : ZMod 2) w +
              Pi.single (M := fun _ : V => ZMod 2) c (1 : ZMod 2) w := by
            rw [h2, add_zero]
    · simp [Pi.single_eq_of_ne hwb]

private theorem card_ker_mul_card_image_eq {α β : Type*} [Fintype α]
    [DecidableEq β] [AddCommGroup α] [AddCommGroup β] (f : α →+ β) :
    Fintype.card {x : α // f x = 0} * (Finset.univ.image f).card = Fintype.card α := by
  classical
  have hfib : ∀ y ∈ Finset.univ.image f,
      (Finset.univ.filter fun x : α => f x = y).card = Fintype.card {x : α // f x = 0} := by
    intro y hy
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, sub_self]
    · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z + x₀, ?_, add_sub_cancel_right z x₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hz, zero_add]
  calc Fintype.card {x : α // f x = 0} * (Finset.univ.image f).card
      = ∑ _y ∈ Finset.univ.image f, Fintype.card {x : α // f x = 0} := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ y ∈ Finset.univ.image f, (Finset.univ.filter fun x : α => f x = y).card :=
          Finset.sum_congr rfl fun y hy => (hfib y hy).symm
    _ = Finset.univ.card :=
          (Finset.card_eq_sum_card_image f Finset.univ).symm
    _ = Fintype.card α := Finset.card_univ

/-- Lower bound on the binary cycle space of any non-loop edge set `S ⊆ nonLoopEdges G`:
`2 ^ #S ≤ 2 ^ (|V| - 1) * |ker ∂_S|`. -/
theorem card_ker_boundary_ge {G : RotationMap V D} {S : Finset G.edges}
    (hS : S ⊆ nonLoopEdges G) (hV : 1 ≤ Fintype.card V) :
    2 ^ S.card ≤
      2 ^ (Fintype.card V - 1) * Fintype.card {x : S → ZMod 2 // boundaryMap G S x = 0} := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  have hsum_zero : ∀ x : S → ZMod 2, ∑ v : V, boundaryMap G S x v = 0 := by
    intro x
    simp only [boundaryMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hnd : ¬ (G.edgeEnds e.1).IsDiag := edgeEnds_not_isDiag (hS e.2)
    obtain ⟨u, w, huw_eq⟩ : ∃ u w, G.edgeEnds e.1 = s(u, w) :=
      Sym2.ind (f := fun z => ∃ u w, z = s(u, w)) (fun u w => ⟨u, w, rfl⟩) (G.edgeEnds e.1)
    have huw : u ≠ w := by rwa [huw_eq, Sym2.mk_isDiag_iff] at hnd
    have hterm : (∑ v : V, if v ∈ G.edgeEnds e.1 then x e else 0) = x e + x e := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      have hfilt : (Finset.univ.filter fun v : V => v ∈ G.edgeEnds e.1) = {u, w} := by
        ext v; simp [huw_eq, Sym2.mem_iff]
      rw [hfilt, Finset.card_pair huw, two_nsmul]
    rw [hterm]
    exact CharTwo.add_self_eq_zero _
  have himg_le : (Finset.univ.image (boundaryMap G S)).card ≤ 2 ^ (Fintype.card V - 1) := by
    let proj : (V → ZMod 2) → ({v : V // v ≠ v₀} → ZMod 2) := fun b v => b v.1
    have hinj : Set.InjOn proj ↑(Finset.univ.image (boundaryMap G S)) := by
      intro b₁ hb₁ b₂ hb₂ hEq
      obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₁)
      obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₂)
      funext v
      by_cases hv : v = v₀
      · subst hv
        have h1 := hsum_zero x₁
        have h2 := hsum_zero x₂
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at h1 h2
        have hs : ∑ w ∈ Finset.univ.erase v₀, boundaryMap G S x₁ w =
            ∑ w ∈ Finset.univ.erase v₀, boundaryMap G S x₂ w :=
          Finset.sum_congr rfl fun w hw => congrFun hEq ⟨w, (Finset.mem_erase.mp hw).1⟩
        rw [hs] at h1
        exact add_right_cancel (h1.trans h2.symm)
      · exact congrFun hEq ⟨v, hv⟩
    have hle := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
      Fintype.card_unique] at hle
    exact hle
  have hmul := card_ker_mul_card_image_eq (boundaryMap G S)
  have hcard_dom : Fintype.card (S → ZMod 2) = 2 ^ S.card := by
    simp [ZMod.card]
  rw [hcard_dom] at hmul
  calc 2 ^ S.card
      = Fintype.card {x : S → ZMod 2 // boundaryMap G S x = 0} *
          (Finset.univ.image (boundaryMap G S)).card := hmul.symm
    _ ≤ Fintype.card {x : S → ZMod 2 // boundaryMap G S x = 0} *
          2 ^ (Fintype.card V - 1) := Nat.mul_le_mul_left _ himg_le
    _ = 2 ^ (Fintype.card V - 1) *
          Fintype.card {x : S → ZMod 2 // boundaryMap G S x = 0} := Nat.mul_comm _ _

/-- Upper bound on the binary cycle space of any edge subset `S`:
`|ker ∂_S| * 2 ^ (|V| - c(H_S)) ≤ 2 ^ #S`. -/
theorem card_ker_boundary_le (G : RotationMap V D) (S : Finset G.edges) :
    Fintype.card {x : S → ZMod 2 // boundaryMap G S x = 0} *
      2 ^ (Fintype.card V - Fintype.card (edgeSubgraph G S).ConnectedComponent) ≤ 2 ^ S.card := by
  classical
  let H := edgeSubgraph G S
  let rep : H.ConnectedComponent → V := fun C => C.nonempty_supp.choose
  have hrep_mem : ∀ C : H.ConnectedComponent, H.connectedComponentMk (rep C) = C := fun C =>
    C.nonempty_supp.choose_spec
  let NonRep := {v : V // v ≠ rep (H.connectedComponentMk v)}
  have hpath : ∀ v : NonRep, ∃ x : S → ZMod 2,
      boundaryMap G S x = Pi.single v.1 (1 : ZMod 2) +
        Pi.single (rep (H.connectedComponentMk v.1)) (1 : ZMod 2) := fun v =>
    exists_boundary_eq_pair (SimpleGraph.ConnectedComponent.exact (hrep_mem _).symm)
  let basis : NonRep → (S → ZMod 2) := fun v => (hpath v).choose
  have hbasis : ∀ v : NonRep,
      boundaryMap G S (basis v) =
        Pi.single v.1 (1 : ZMod 2) +
          Pi.single (rep (H.connectedComponentMk v.1)) (1 : ZMod 2) := fun v =>
    (hpath v).choose_spec
  let embed : (NonRep → ZMod 2) → (V → ZMod 2) := fun f =>
    boundaryMap G S (∑ v : NonRep, f v • basis v)
  have hembed_mem : ∀ f, embed f ∈ Finset.univ.image (boundaryMap G S) := fun f =>
    Finset.mem_image.mpr ⟨∑ v : NonRep, f v • basis v, Finset.mem_univ _, rfl⟩
  have hembed_eval : ∀ (f : NonRep → ZMod 2) (w : NonRep), embed f w.1 = f w := by
    intro f w
    have hw_not_rep : ∀ C : H.ConnectedComponent, w.1 ≠ rep C := fun C hEq => by
      have hC : H.connectedComponentMk w.1 = C := hEq ▸ hrep_mem C
      exact w.2 (hC.symm ▸ hEq)
    have hsmul : ∀ (a : ZMod 2) (x : S → ZMod 2),
        boundaryMap G S (a • x) = a • boundaryMap G S x := by
      intro a x; ext v
      simp [boundaryMap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    simp only [embed, map_sum, Finset.sum_apply, hsmul, Pi.smul_apply, hbasis, Pi.add_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single w]
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne (hw_not_rep _)]
    · intro v _ hne
      have hne1 : w.1 ≠ v.1 := fun h => hne (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne (hw_not_rep _)]
    · intro h; exact absurd (Finset.mem_univ w) h
  have hinj : Function.Injective embed := fun f₁ f₂ h => by
    funext w
    rw [← hembed_eval f₁ w, ← hembed_eval f₂ w, h]
  have hcard_nonrep : Fintype.card NonRep =
      Fintype.card V - Fintype.card H.ConnectedComponent := by
    let repSet : Finset V := Finset.univ.image rep
    have hrep_inj : Function.Injective rep := fun C₁ C₂ h => by
      rw [← hrep_mem C₁, ← hrep_mem C₂, h]
    have hrep_card : repSet.card = Fintype.card H.ConnectedComponent := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ]
    have heq_set : (Finset.univ.filter fun v : V => v ≠ rep (H.connectedComponentMk v)) =
        Finset.univ \ repSet := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        repSet, Finset.mem_image, not_exists]
      constructor
      · intro hne C hC; exact hne ((hC ▸ hrep_mem C).symm ▸ hC.symm)
      · intro hall hEq; exact hall (H.connectedComponentMk v) hEq.symm
    rw [Fintype.card_subtype, heq_set, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hrep_card]
  have himg_ge : 2 ^ (Fintype.card V - Fintype.card H.ConnectedComponent) ≤
      (Finset.univ.image (boundaryMap G S)).card := by
    have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (NonRep → ZMod 2)))
      embed (fun f _ => Finset.mem_coe.mpr (hembed_mem f)) (fun f₁ _ f₂ _ h => hinj h)
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, hcard_nonrep] at hle
    exact hle
  have hmul := card_ker_mul_card_image_eq (boundaryMap G S)
  have hcard_dom : Fintype.card (S → ZMod 2) = 2 ^ S.card := by
    simp [ZMod.card]
  rw [hcard_dom] at hmul
  calc Fintype.card {x : S → ZMod 2 // boundaryMap G S x = 0} *
        2 ^ (Fintype.card V - Fintype.card H.ConnectedComponent)
      ≤ Fintype.card {x : S → ZMod 2 // boundaryMap G S x = 0} *
          (Finset.univ.image (boundaryMap G S)).card := Nat.mul_le_mul_left _ himg_ge
    _ = 2 ^ S.card := hmul

end CycleSpace

section ExpanderBounds

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

/-- Non-loop edge count satisfies `2 * #(nonLoopEdges G) + #{loop darts} = n * |D|`. -/
theorem two_mul_card_nonLoopEdges_add_loops (G : RotationMap (Fin n) D) :
    2 * (nonLoopEdges G).card +
      (Finset.univ.filter fun p : Fin n × D => G.neighbor p.1 p.2 = p.1).card =
      n * Fintype.card D := by
  classical
  let L := Finset.univ.filter fun p : Fin n × D => G.neighbor p.1 p.2 = p.1
  let NL := Finset.univ.filter fun p : Fin n × D => G.neighbor p.1 p.2 ≠ p.1
  have htot : NL.card + L.card = n * Fintype.card D := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × D)))
      (p := fun p : Fin n × D => G.neighbor p.1 p.2 = p.1)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    change L.card + NL.card = n * Fintype.card D at h
    omega
  -- Each non-loop edge `e` has exactly two darts `{p, G.rot p}` in `NL`.
  let toEdge : Fin n × D → G.edges := fun p => ⟨s(p, G.rot p), G.mk_mem_edges p⟩
  have hfib : ∀ e ∈ nonLoopEdges G, (NL.filter fun p => toEdge p = e).card = 2 := by
    intro e he
    have hnd : ¬ (G.edgeEnds e).IsDiag := edgeEnds_not_isDiag he
    obtain ⟨p, hp⟩ := G.exists_eq_of_mem_edges e.2
    have hp_ne : G.neighbor p.1 p.2 ≠ p.1 := by
      intro heq
      apply hnd
      have hmap : G.edgeEnds e = s(p.1, (G.rot p).1) := by
        change (e.1).map Prod.fst = s(p.1, (G.rot p).1)
        rw [← hp]; rfl
      rw [hmap, Sym2.mk_isDiag_iff]
      exact heq.symm
    have hp_rot_ne : p ≠ G.rot p := fun h => hp_ne (by
      change (G.rot p).1 = p.1; rw [← h])
    have hset : (NL.filter fun q => toEdge q = e) = {p, G.rot p} := by
      ext q
      simp only [NL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, toEdge, Subtype.ext_iff, ← hp, Sym2.eq_iff]
      constructor
      · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hp_ne, Or.inl ⟨rfl, rfl⟩⟩
        · refine ⟨?_, Or.inr ⟨rfl, G.rot_rot p⟩⟩
          intro heq
          apply hp_ne
          have h1 : G.neighbor (G.rot p).1 (G.rot p).2 = p.1 := G.neighbor_neighbor_rot p.1 p.2
          rw [h1] at heq
          exact heq.symm
    rw [hset, Finset.card_pair hp_rot_ne]
  have hNL_eq : NL.card = 2 * (nonLoopEdges G).card := by
    have hmaps : ∀ p ∈ NL, toEdge p ∈ nonLoopEdges G := by
      intro p hp
      have hne : G.neighbor p.1 p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2
      rw [nonLoopEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change ¬ (s(p.1, (G.rot p).1)).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact Ne.symm hne
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ e ∈ nonLoopEdges G, (NL.filter fun p => toEdge p = e).card
        = ∑ _e ∈ nonLoopEdges G, 2 := Finset.sum_congr rfl hfib
      _ = (nonLoopEdges G).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (nonLoopEdges G).card := Nat.mul_comm _ _
  change 2 * (nonLoopEdges G).card + L.card = n * Fintype.card D
  omega

/-- Every vertex has a unique outgoing dart for each incident non-loop edge in `S`. -/
private theorem card_incident_edges_le_interedges (G : RotationMap (Fin n) D)
    {S : Finset G.edges} (_hS : S ⊆ nonLoopEdges G) {v : Fin n} {T : Finset (Fin n)}
    (hT : ∀ e ∈ S, v ∈ G.edgeEnds e → ∃ w ∈ T, G.edgeEnds e = s(v, w)) :
    (S.filter fun e => v ∈ G.edgeEnds e).card ≤ (G.interedges {v} T).card := by
  classical
  rcases isEmpty_or_nonempty D with hD | hD
  · have hemp : S.filter (fun e => v ∈ G.edgeEnds e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e _
      obtain ⟨p, _⟩ := G.exists_eq_of_mem_edges e.2
      exact IsEmpty.false p.2
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hex : ∀ e ∈ S.filter (fun e => v ∈ G.edgeEnds e),
      ∃ p : Fin n × D, p ∈ G.interedges {v} T ∧ s(p, G.rot p) = e.1 := by
    intro e he
    have heS : e ∈ S := (Finset.mem_filter.mp he).1
    have hv : v ∈ G.edgeEnds e := (Finset.mem_filter.mp he).2
    obtain ⟨w, hwT, hvw⟩ := hT e heS hv
    obtain ⟨p, hp⟩ := G.exists_eq_of_mem_edges e.2
    have hmap : s(p.1, (G.rot p).1) = s(v, w) := by
      have : (e.1).map Prod.fst = s(v, w) := hvw
      rw [← hp] at this
      exact this
    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨p, G.mem_interedges.mpr ⟨Finset.mem_singleton.mpr h1, ?_⟩, hp⟩
      change (G.rot p).1 ∈ T; rwa [h2]
    · refine ⟨G.rot p, G.mem_interedges.mpr ⟨Finset.mem_singleton.mpr h2, ?_⟩, ?_⟩
      · change (G.rot (G.rot p)).1 ∈ T; rw [G.rot_rot]; rwa [h1]
      · rw [G.rot_rot, Sym2.eq_swap]; exact hp
  choose f hf using hex
  refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ S.filter (fun e => v ∈ G.edgeEnds e)
      then f e h else (v, (G.rot (v, Classical.arbitrary D)).2)) ?_ ?_
  · intro e he
    rw [Finset.mem_coe] at he
    dsimp only
    rw [dite_eq_left he]; exact Finset.mem_coe.mpr (hf e he).1
  · intro e₁ h1 e₂ h2 hEq
    rw [Finset.mem_coe] at h1 h2
    dsimp only at hEq
    rw [dite_eq_left h1, dite_eq_left h2] at hEq
    apply Subtype.ext
    rw [← (hf e₁ h1).2, ← (hf e₂ h2).2, hEq]

/-- Handshake lemma for any subset `S ⊆ nonLoopEdges G`:
`∑ v, #{e ∈ S | v ∈ G.edgeEnds e} = 2 * #S`. -/
theorem sum_incident_edges_eq_two_mul (G : RotationMap (Fin n) D)
    {S : Finset G.edges} (hS : S ⊆ nonLoopEdges G) :
    ∑ v : Fin n, (S.filter fun e => v ∈ G.edgeEnds e).card = 2 * S.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ e ∈ S, ∑ v : Fin n, (if v ∈ G.edgeEnds e then 1 else 0)
      = ∑ _e ∈ S, 2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hnd : ¬ (G.edgeEnds e).IsDiag := edgeEnds_not_isDiag (hS he)
        obtain ⟨u, w, hEq⟩ : ∃ u w, G.edgeEnds e = s(u, w) :=
          Sym2.ind (f := fun z => ∃ u w, z = s(u, w)) (fun u w => ⟨u, w, rfl⟩) (G.edgeEnds e)
        have huw : u ≠ w := by rwa [hEq, Sym2.mk_isDiag_iff] at hnd
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : (Finset.univ.filter fun v : Fin n => v ∈ G.edgeEnds e) = {u, w} := by
          ext v; simp [hEq, Sym2.mem_iff]
        rw [hfilt, Finset.card_pair huw]
    _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * S.card := Nat.mul_comm _ _

/-- In a rotation-map expander with `G.spectralExpansion ≤ 1 / 200`, `14400 ≤ |D|`, and
`10000 ≤ n`, every vertex has at least `2` non-loop incident edges and `2 * #E_G ≥ (99/100) n |D|`.
-/
theorem expander_nonLoop_bounds (G : RotationMap (Fin n) D)
    (hn : 10000 ≤ n) (hD : 14400 ≤ Fintype.card D) (hlam : G.spectralExpansion ≤ 1 / 200) :
    (∀ v : Fin n, 2 ≤ ((nonLoopEdges G).filter fun e => v ∈ G.edgeEnds e).card) ∧
    (99 : ℝ) / 100 * (n : ℝ) * (Fintype.card D : ℝ) ≤ 2 * ((nonLoopEdges G).card : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card D)
  have hloop_v : ∀ v : Fin n,
      ((G.interedges {v} {v}).card : ℝ) ≤ (1 / 100 : ℝ) * (Fintype.card D : ℝ) := by
    intro v
    have hmix := G.abs_card_interedges_sub_le_mul_sqrt {v} {v}
    simp only [Finset.card_singleton, Nat.cast_one, mul_one, Real.sqrt_one, Fintype.card_fin]
      at hmix
    have hle := (le_abs_self _).trans hmix
    have hdiv : (Fintype.card D : ℝ) / (n : ℝ) ≤ (1 / 10000 : ℝ) * (Fintype.card D : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hlam' : G.spectralExpansion * (Fintype.card D : ℝ) ≤
        (1 / 200 : ℝ) * (Fintype.card D : ℝ) :=
      mul_le_mul_of_nonneg_right hlam hD_pos.le
    linarith
  have hloops_tot : ((Finset.univ.filter fun p : Fin n × D =>
      G.neighbor p.1 p.2 = p.1).card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) * (Fintype.card D : ℝ) := by
    have hsum : (Finset.univ.filter fun p : Fin n × D => G.neighbor p.1 p.2 = p.1).card =
        ∑ v : Fin n, (G.interedges {v} {v}).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interedges, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h2 ▸ h1⟩, fun ⟨h2, h1⟩ => ⟨h2 ▸ h1, h2⟩⟩
    rw [hsum, Nat.cast_sum]
    calc ∑ v : Fin n, ((G.interedges {v} {v}).card : ℝ)
        ≤ ∑ _v : Fin n, (1 / 100 : ℝ) * (Fintype.card D : ℝ) :=
          Finset.sum_le_sum fun v _ => hloop_v v
      _ = (n : ℝ) * ((1 / 100 : ℝ) * (Fintype.card D : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 / 100 : ℝ) * (n : ℝ) * (Fintype.card D : ℝ) := by ring
  refine ⟨fun v => ?_, ?_⟩
  · -- Each non-loop dart at `v` maps injectively to its non-loop edge at `v`.
    let outNL := Finset.univ.filter fun i : D => G.neighbor v i ≠ v
    have hcard_out : outNL.card + (G.interedges {v} {v}).card = Fintype.card D := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset D)) (p := fun i : D => G.neighbor v i = v)
      have h2 : (Finset.univ.filter fun i : D => G.neighbor v i = v).card =
          (G.interedges {v} {v}).card := by
        refine Finset.card_bij (fun i _ => (v, i)) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [mem_interedges, hi]
        · intro _ _ _ _ h; exact (Prod.mk.inj h).2
        · intro p hp
          obtain ⟨h1, h2⟩ := mem_interedges.mp hp
          rw [Finset.mem_singleton] at h1 h2
          refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext h1.symm rfl⟩
          rw [← h1]
          exact h2.trans h1.symm
      rw [h2, Finset.card_univ] at h1
      change (G.interedges {v} {v}).card + outNL.card = Fintype.card D at h1
      omega
    have hinj : outNL.card ≤ ((nonLoopEdges G).filter fun e => v ∈ G.edgeEnds e).card := by
      refine Finset.card_le_card_of_injOn (fun i => ⟨s((v, i), G.rot (v, i)), G.mk_mem_edges _⟩)
        ?_ ?_
      · intro i hi
        have hne : G.neighbor v i ≠ v := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_coe, Finset.mem_filter, nonLoopEdges, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change ¬ (s(v, (G.rot (v, i)).1)).IsDiag
          rw [Sym2.mk_isDiag_iff]
          exact Ne.symm hne
        · change v ∈ s(v, (G.rot (v, i)).1)
          exact Sym2.mem_mk_left _ _
      · intro i₁ h1 i₂ h2 hEq
        have hne1 : G.neighbor v i₁ ≠ v := (Finset.mem_filter.mp h1).2
        have hsym := congrArg Subtype.val hEq
        dsimp only at hsym
        rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨_, h'⟩
        · exact (Prod.mk.inj h).2
        · exfalso; exact hne1 (congrArg Prod.fst h')
    have hlv := hloop_v v
    have hD_r : (14400 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hD
    have hout_r : (outNL.card : ℝ) + ((G.interedges {v} {v}).card : ℝ) = (Fintype.card D : ℝ) := by
      exact_mod_cast hcard_out
    have hout_ge : (2 : ℝ) ≤ (outNL.card : ℝ) := by linarith
    exact (by exact_mod_cast hout_ge : 2 ≤ outNL.card).trans hinj
  · have htot := two_mul_card_nonLoopEdges_add_loops G
    have htot_r : 2 * ((nonLoopEdges G).card : ℝ) +
        ((Finset.univ.filter fun p : Fin n × D => G.neighbor p.1 p.2 = p.1).card : ℝ) =
        (n : ℝ) * (Fintype.card D : ℝ) := by exact_mod_cast htot
    linarith

/-- Connected-component upper bound in a rotation-map expander (`G.spectralExpansion ≤ 1 / 200`,
`14400 ≤ |D|`, and `10000 ≤ n`): any subset `S ⊆ nonLoopEdges G` with `#E_G ≤ 3 * #S + 6 * n`
satisfies `51 * c(edgeSubgraph G S) ≤ 25 * n`. -/
theorem card_components_le_of_expander (G : RotationMap (Fin n) D)
    (hn : 10000 ≤ n) (hD : 14400 ≤ Fintype.card D) (hlam : G.spectralExpansion ≤ 1 / 200)
    (S : Finset G.edges) (hS : S ⊆ nonLoopEdges G)
    (hS_large : (nonLoopEdges G).card ≤ 3 * S.card + 6 * n) :
    51 * Fintype.card (edgeSubgraph G S).ConnectedComponent ≤ 25 * n := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card D)
  let H := edgeSubgraph G S
  let compFinset : H.ConnectedComponent → Finset (Fin n) := fun C =>
    Finset.univ.filter fun v : Fin n => H.connectedComponentMk v = C
  let U : Finset (Fin n) := Finset.univ.filter fun v : Fin n =>
    51 ≤ (compFinset (H.connectedComponentMk v)).card
  let degS : Fin n → ℕ := fun v => (S.filter fun e => v ∈ G.edgeEnds e).card
  have hdeg_sum : ∑ v : Fin n, degS v = 2 * S.card := sum_incident_edges_eq_two_mul G hS
  -- Bound degrees outside `U` (each component has size ≤ 50).
  have hdeg_out : (∑ v ∈ Finset.univ \ U, (degS v : ℝ)) ≤
      (9 / 200 : ℝ) * (n : ℝ) * (Fintype.card D : ℝ) := by
    have h_each : ∀ v ∈ Finset.univ \ U, (degS v : ℝ) ≤ (9 / 200 : ℝ) * (Fintype.card D : ℝ) := by
      intro v hv
      have hsmall : (compFinset (H.connectedComponentMk v)).card ≤ 50 := by
        have hnot : ¬ (51 ≤ (compFinset (H.connectedComponentMk v)).card) := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U, Finset.mem_filter] at hv
          exact hv
        omega
      have hle_inter :
          degS v ≤ (G.interedges {v} (compFinset (H.connectedComponentMk v))).card := by
        refine card_incident_edges_le_interedges G hS fun e he hv_mem => ?_
        have hnd : ¬ (G.edgeEnds e).IsDiag := edgeEnds_not_isDiag (hS he)
        obtain ⟨a, b, hab⟩ : ∃ a b, G.edgeEnds e = s(a, b) :=
          Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (G.edgeEnds e)
        have hne : a ≠ b := by rwa [hab, Sym2.mk_isDiag_iff] at hnd
        rw [hab, Sym2.mem_iff] at hv_mem
        rcases hv_mem with rfl | rfl
        · refine ⟨b, ?_, hab⟩
          simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Reachable.symm (SimpleGraph.Adj.reachable ⟨hne, e, he, hab⟩))
        · refine ⟨a, ?_, hab.trans Sym2.eq_swap⟩
          simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Reachable.symm (SimpleGraph.Adj.reachable
              ⟨hne.symm, e, he, hab.trans Sym2.eq_swap⟩))
      have hmix := G.abs_card_interedges_sub_le_mul_sqrt {v} (compFinset (H.connectedComponentMk v))
      simp only [Finset.card_singleton, Nat.cast_one, mul_one, one_mul, Fintype.card_fin] at hmix
      have hle_mix := (le_abs_self _).trans hmix
      have hc_le : ((compFinset (H.connectedComponentMk v)).card : ℝ) ≤ 50 := by
        exact_mod_cast hsmall
      have hsqrt : Real.sqrt ((compFinset (H.connectedComponentMk v)).card : ℝ) ≤ 8 := by
        calc Real.sqrt ((compFinset (H.connectedComponentMk v)).card : ℝ)
            ≤ Real.sqrt 50 := Real.sqrt_le_sqrt hc_le
          _ ≤ Real.sqrt 64 := Real.sqrt_le_sqrt (by norm_num)
          _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hterm1 : (Fintype.card D : ℝ) * ((compFinset (H.connectedComponentMk v)).card : ℝ) /
          (n : ℝ) ≤ (1 / 200 : ℝ) * (Fintype.card D : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        have hn_r : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hterm2 : G.spectralExpansion * (Fintype.card D : ℝ) *
          Real.sqrt ((compFinset (H.connectedComponentMk v)).card : ℝ) ≤
          (8 / 200 : ℝ) * (Fintype.card D : ℝ) := by
        have h1 : G.spectralExpansion * (Fintype.card D : ℝ) ≤
            (1 / 200 : ℝ) * (Fintype.card D : ℝ) :=
          mul_le_mul_of_nonneg_right hlam hD_pos.le
        have h2 : 0 ≤ G.spectralExpansion * (Fintype.card D : ℝ) :=
          mul_nonneg G.spectralExpansion_nonneg hD_pos.le
        nlinarith
      have hdeg_r : (degS v : ℝ) ≤
          ((G.interedges {v} (compFinset (H.connectedComponentMk v))).card : ℝ) := by
        exact_mod_cast hle_inter
      linarith
    calc ∑ v ∈ Finset.univ \ U, (degS v : ℝ)
        ≤ ∑ _v ∈ Finset.univ \ U, (9 / 200 : ℝ) * (Fintype.card D : ℝ) :=
          Finset.sum_le_sum h_each
      _ = ((Finset.univ \ U).card : ℝ) * ((9 / 200 : ℝ) * (Fintype.card D : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((9 / 200 : ℝ) * (Fintype.card D : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast ((Finset.card_le_card (Finset.subset_univ _)).trans (by simp))
      _ = (9 / 200 : ℝ) * (n : ℝ) * (Fintype.card D : ℝ) := by ring
  -- Bound degrees inside `U` using `G.interedges U U`.
  have hdeg_in : (∑ v ∈ U, (degS v : ℝ)) ≤
      (Fintype.card D : ℝ) * (U.card : ℝ) ^ 2 / (n : ℝ) +
        (1 / 200 : ℝ) * (Fintype.card D : ℝ) * (U.card : ℝ) := by
    have hnat : ∑ v ∈ U, degS v ≤ (G.interedges U U).card := by
      have hU_closed : ∀ v ∈ U, ∀ e ∈ S, v ∈ G.edgeEnds e → ∃ w ∈ U, G.edgeEnds e = s(v, w) := by
        intro v hv e he hv_mem
        have hnd : ¬ (G.edgeEnds e).IsDiag := edgeEnds_not_isDiag (hS he)
        obtain ⟨a, b, hab⟩ : ∃ a b, G.edgeEnds e = s(a, b) :=
          Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (G.edgeEnds e)
        have hne : a ≠ b := by rwa [hab, Sym2.mk_isDiag_iff] at hnd
        rw [hab, Sym2.mem_iff] at hv_mem
        rcases hv_mem with rfl | rfl
        · refine ⟨b, ?_, hab⟩
          have heq : H.connectedComponentMk b = H.connectedComponentMk v :=
            SimpleGraph.ConnectedComponent.sound
              (SimpleGraph.Reachable.symm (SimpleGraph.Adj.reachable ⟨hne, e, he, hab⟩))
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rwa [heq]
        · refine ⟨a, ?_, hab.trans Sym2.eq_swap⟩
          have heq : H.connectedComponentMk a = H.connectedComponentMk v :=
            SimpleGraph.ConnectedComponent.sound
              (SimpleGraph.Reachable.symm (SimpleGraph.Adj.reachable
                ⟨hne.symm, e, he, hab.trans Sym2.eq_swap⟩))
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rwa [heq]
      have hpart : (G.interedges U U).card = ∑ v ∈ U, (G.interedges {v} U).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := U)
          (fun p hp => (mem_interedges.mp hp).1)]
        refine Finset.sum_congr rfl fun v hv => ?_
        congr 1; ext p
        simp only [Finset.mem_filter, mem_interedges, Finset.mem_singleton]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨h3 ▸ hv, h2⟩, h3⟩⟩
      rw [hpart]
      exact Finset.sum_le_sum fun v hv => card_incident_edges_le_interedges G hS (hU_closed v hv)
    have hmix := G.abs_card_interedges_sub_le_mul_sqrt U U
    simp only [Fintype.card_fin] at hmix
    have hle_mix := (le_abs_self _).trans hmix
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)] at hle_mix
    have h1 : G.spectralExpansion * (Fintype.card D : ℝ) * (U.card : ℝ) ≤
        (1 / 200 : ℝ) * (Fintype.card D : ℝ) * (U.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hlam hD_pos.le
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    have hnat_r : (∑ v ∈ U, (degS v : ℝ)) ≤ ((G.interedges U U).card : ℝ) := by exact_mod_cast hnat
    have hsq : (Fintype.card D : ℝ) * (U.card : ℝ) * (U.card : ℝ) / (n : ℝ) =
        (Fintype.card D : ℝ) * (U.card : ℝ) ^ 2 / (n : ℝ) := by ring
    linarith
  -- Deduce `52 * n ≤ 100 * U.card`.
  have hE_lb := (expander_nonLoop_bounds G hn hD hlam).2
  have hS_lb : (98 / 300 : ℝ) * (n : ℝ) * (Fintype.card D : ℝ) ≤ 2 * (S.card : ℝ) := by
    have h1 : ((nonLoopEdges G).card : ℝ) ≤ 3 * (S.card : ℝ) + 6 * (n : ℝ) := by
      exact_mod_cast hS_large
    have hD_r : (14400 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hD
    nlinarith
  have hsplit_sum : (∑ v ∈ U, (degS v : ℝ)) + (∑ v ∈ Finset.univ \ U, (degS v : ℝ)) =
      2 * (S.card : ℝ) := by
    have hnat : (∑ v ∈ U, degS v) + (∑ v ∈ Finset.univ \ U, degS v) = 2 * S.card := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff (s := U) (t := Finset.univ)),
        Finset.union_sdiff_of_subset (Finset.subset_univ U), hdeg_sum]
    exact_mod_cast hnat
  have hU_large : 52 * n ≤ 100 * U.card := by
    by_contra hlt
    push Not at hlt
    have hU_r : (U.card : ℝ) < (52 / 100 : ℝ) * (n : ℝ) := by
      have : (100 : ℝ) * (U.card : ℝ) < (52 : ℝ) * (n : ℝ) := by exact_mod_cast hlt
      linarith
    have hU_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    have hU_sq : (U.card : ℝ) ^ 2 ≤ ((52 / 100 : ℝ) * (n : ℝ)) ^ 2 := by nlinarith
    have hterm1 : (Fintype.card D : ℝ) * (U.card : ℝ) ^ 2 / (n : ℝ) ≤
        (52 / 100 : ℝ) ^ 2 * (n : ℝ) * (Fintype.card D : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have hmul := mul_le_mul_of_nonneg_left hU_sq hD_pos.le
      nlinarith
    have hterm2 : (1 / 200 : ℝ) * (Fintype.card D : ℝ) * (U.card : ℝ) ≤
        (1 / 200 : ℝ) * (52 / 100 : ℝ) * (n : ℝ) * (Fintype.card D : ℝ) := by nlinarith
    have hcomb : (98 / 300 : ℝ) * (n : ℝ) * (Fintype.card D : ℝ) ≤
        ((52 / 100 : ℝ) ^ 2 + (1 / 200 : ℝ) * (52 / 100 : ℝ) + 9 / 200) *
          (n : ℝ) * (Fintype.card D : ℝ) := by linarith
    have hnD : (0 : ℝ) < (n : ℝ) * (Fintype.card D : ℝ) := mul_pos hn_pos hD_pos
    nlinarith
  -- Convert `52 * n ≤ 100 * U.card` into `51 * c(H) ≤ 25 * n`.
  let bigC := Finset.univ.filter fun C : H.ConnectedComponent => 51 ≤ (compFinset C).card
  let smallC := Finset.univ.filter fun C : H.ConnectedComponent => ¬ (51 ≤ (compFinset C).card)
  have hpart_comp : Fintype.card H.ConnectedComponent = bigC.card + smallC.card := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
      (p := fun C : H.ConnectedComponent => 51 ≤ (compFinset C).card)]
  have hsum_big : ∑ C ∈ bigC, (compFinset C).card = U.card := by
    have hbi : U = bigC.biUnion compFinset := by
      ext v
      simp only [U, bigC, compFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      exact ⟨fun h => ⟨H.connectedComponentMk v, h, rfl⟩, fun ⟨C, hC, hvC⟩ => hvC ▸ hC⟩
    rw [hbi, Finset.card_biUnion]
    intro C₁ _ C₂ _ hne
    change Disjoint (compFinset C₁) (compFinset C₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hne (hv1.symm.trans hv2)
  have hbig_bound : 51 * bigC.card ≤ U.card := by
    rw [← hsum_big]
    calc 51 * bigC.card
        = ∑ _C ∈ bigC, 51 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ bigC, (compFinset C).card := Finset.sum_le_sum fun C hC =>
          (Finset.mem_filter.mp hC).2
  have hsum_small : ∑ C ∈ smallC, (compFinset C).card = (Finset.univ \ U).card := by
    have hbi : Finset.univ \ U = smallC.biUnion compFinset := by
      ext v
      simp only [U, smallC, compFinset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨H.connectedComponentMk v, h, rfl⟩, fun ⟨C, hC, hvC⟩ => hvC ▸ hC⟩
    rw [hbi, Finset.card_biUnion]
    intro C₁ _ C₂ _ hne
    change Disjoint (compFinset C₁) (compFinset C₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hne (hv1.symm.trans hv2)
  have hsmall_bound : smallC.card ≤ n - U.card := by
    have h1 : smallC.card ≤ (Finset.univ \ U).card := by
      rw [← hsum_small]
      calc smallC.card
          = ∑ _C ∈ smallC, 1 := by simp
        _ ≤ ∑ C ∈ smallC, (compFinset C).card := Finset.sum_le_sum fun C _ => by
            obtain ⟨v, hv⟩ := C.nonempty_supp
            exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      at h1
    exact h1
  have hU_le_n : U.card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  change Fintype.card H.ConnectedComponent = bigC.card + smallC.card at hpart_comp
  change 51 * Fintype.card H.ConnectedComponent ≤ 25 * n
  omega

/-- Existence of a fixed constant exponent `t ≥ 2` such that for every `n : ℕ`, the `t`-th power
of `Cslib.RotationMap.expander (Fin n)` has degree `120 ^ t ≥ 14400` and spectral expansion at most
`1 / 200`. -/
theorem exists_expander_pow_params :
    ∃ t : ℕ, 2 ≤ t ∧ 14400 ≤ Fintype.card (Fin t → Fin 120) ∧
      ∀ n : ℕ, ((Cslib.RotationMap.expander (Fin n)).pow t).spectralExpansion ≤ 1 / 200 := by
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 200)
    (by norm_num : (1 - 1 / 360000 : ℝ) < 1)
  refine ⟨max t₀ 2, le_max_right _ _, ?_, fun n => ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin]
    calc 14400 = 120 ^ 2 := by norm_num
      _ ≤ 120 ^ max t₀ 2 := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  · calc ((Cslib.RotationMap.expander (Fin n)).pow (max t₀ 2)).spectralExpansion
        ≤ (Cslib.RotationMap.expander (Fin n)).spectralExpansion ^ (max t₀ 2) :=
          spectralExpansion_pow_le _ _
      _ ≤ (1 - 1 / 360000 : ℝ) ^ (max t₀ 2) :=
          pow_le_pow_left₀ (spectralExpansion_nonneg _) (spectralExpansion_expander_le (Fin n)) _
      _ ≤ (1 - 1 / 360000 : ℝ) ^ t₀ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      _ ≤ 1 / 200 := ht₀.le

end ExpanderBounds

end Papers.lipics_stacs_2019_18
