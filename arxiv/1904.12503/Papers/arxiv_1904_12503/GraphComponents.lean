module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.BagMask
public import Papers.arxiv_1904_12503.SeparatorPolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Fixed-Parameter Tractable Tree-Decomposition Approximation

This module implements and verifies the Robertson–Seymour single-exponential constant-factor
tree-decomposition approximation algorithm (Cygan et al., *Parameterized Algorithms*,
Section 7.6, Theorem 7.18) as an explicit multi-tape Turing-machine transition system:

* `RawRTD`, `RawRTD.ValidFor`, `RawRTD.toRootedTreeDecomposition`, `RawRTD.bagOrder`:
  encoded parent-and-bag representation of a `SimpleGraph.RootedTreeDecomposition` and its
  duplicate-free bag ordering `Cslib.Algorithms.Lean.TreeDecomposition.IsBagOrder`.
* `initApproxTD`, `approxTDStep`: polynomial-time initial state and one-step worklist transition
  (`computableInPolyTime_initApproxTD`, `computableInPolyTime_approxTDStep`).
* `approxTD_terminates`: for every graph `G` of treewidth `tw = G.induced.treewidth` with `n`
  distinct vertices, iterating `approxTDStep` terminates within `128 * (n + 1) * 2 ^ (6 * tw)`
  steps with polynomially bounded intermediate encodings and outputs a valid rooted tree
  decomposition of width at most `4 * tw + 4` with at most `n + 1` bags.
-/

public section

namespace Papers.arxiv_1904_12503

open SimpleGraph Cslib.Complexity Cslib.Algorithms.Lean.TreeDecomposition
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Executable List Difference, Boundary, and Connected Components -/

/-- Elements of `A` not appearing in `B`, preserving order and duplicate-freeness. -/
@[expose] def sdiffList (A B : List ℕ) : List ℕ :=
  A.filter fun x => !memListBool B x

@[simp]
lemma mem_sdiffList {A B : List ℕ} {x : ℕ} : x ∈ sdiffList A B ↔ x ∈ A ∧ x ∉ B := by
  simp [sdiffList]

lemma nodup_sdiffList {A : List ℕ} (hA : A.Nodup) (B : List ℕ) : (sdiffList A B).Nodup :=
  hA.filter _

@[fun_prop]
lemma computableInPolyTime_sdiffList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => sdiffList p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  unfold sdiffList
  have hm := computableInPolyTime_memListBool encNat (by fun_prop)
  have hp := id' (encIn := encPair (encList encNat) (encList encNat))
  apply filterWithInput hp.fst'
  have hr := id' (encIn := encPair (encPair (encList encNat) (encList encNat)) encNat)
  exact bool_not.comp (hm.comp (hr.fst'.snd'.prod hr.snd'))

/-- Vertices of `B` having at least one neighbor in `C` inside `G`. -/
@[expose] def neighborsIn (G : Graph) (C B : List ℕ) : List ℕ :=
  B.filter fun b => C.any fun x => G.adjBool x b

@[simp]
lemma mem_neighborsIn {G : Graph} {C B : List ℕ} {b : ℕ} :
    b ∈ neighborsIn G C B ↔ b ∈ B ∧ ∃ x ∈ C, G.toSimpleGraph.Adj x b := by
  simp [neighborsIn, Graph.adjBool_eq_true_iff]

lemma nodup_neighborsIn (G : Graph) (C : List ℕ) {B : List ℕ} (hB : B.Nodup) :
    (neighborsIn G C B).Nodup :=
  hB.filter _

@[fun_prop]
lemma computableInPolyTime_neighborsIn :
    ComputableInPolyTime (fun x : (Graph × List ℕ) × List ℕ => neighborsIn x.1.1 x.1.2 x.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold neighborsIn; fun_prop

/-- One breadth-first neighbor-expansion pass inside `G[U]`. -/
@[expose] def compStep (G : Graph) (U S : List ℕ) : List ℕ :=
  S.foldl (fun acc x =>
    U.foldl (fun a y => if G.adjBool x y then insertNodupNat a y else a) acc) S

/-- Connected component of `v` in `G[U]`. -/
@[expose] def compOf (G : Graph) (U : List ℕ) (v : ℕ) : List ℕ :=
  (compStep G U)^[U.length] [v]

private lemma insertNodupNat_step (acc : List ℕ) (y : ℕ) (hnd : acc.Nodup) :
    (insertNodupNat acc y).Nodup ∧ acc <+: insertNodupNat acc y ∧
      ∀ z, z ∈ insertNodupNat acc y ↔ z ∈ acc ∨ z = y := by
  rw [insertNodupNat_eq_ite]
  by_cases hy : memListBool acc y = true
  · rw [ite_eq_left hy]
    have hym : y ∈ acc := (memListBool_eq_true_iff _ _).mp hy
    exact ⟨hnd, List.prefix_refl _,
      fun z => ⟨Or.inl, fun h => h.elim id fun hz => hz ▸ hym⟩⟩
  · rw [ite_eq_right hy]
    have hyn : y ∉ acc := by simpa using hy
    refine ⟨?_, List.prefix_append _ _, fun z => by simp⟩
    rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton y, fun a ha b hb he => by
      rw [List.mem_singleton.mp hb] at he; exact hyn (he ▸ ha)⟩

private lemma compStep_spec (G : Graph) {U S : List ℕ} {v : ℕ} (hv : v ∈ U)
    (hnd : S.Nodup) (hreach : ∀ w ∈ S,
      ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩) :
    (compStep G U S).Nodup ∧ S <+: compStep G U S ∧
      (∀ w ∈ compStep G U S,
        ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩) ∧
      (∀ x ∈ S, ∀ y ∈ U, G.toSimpleGraph.Adj x y → y ∈ compStep G U S) := by
  have hinner : ∀ (x : ℕ),
      (∃ hx : x ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨x, hx⟩) →
      ∀ (ys acc : List ℕ), (∀ y ∈ ys, y ∈ U) → acc.Nodup →
      (∀ w ∈ acc,
        ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩) →
      let out := ys.foldl (fun a y => if G.adjBool x y then insertNodupNat a y else a) acc
      out.Nodup ∧ acc <+: out ∧
        (∀ w ∈ out,
          ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩) ∧
        (∀ y ∈ ys, G.toSimpleGraph.Adj x y → y ∈ out) := by
    intro x ⟨hxU, hrx⟩ ys
    induction ys with
    | nil => intro acc _ h1 h2; exact ⟨h1, List.prefix_refl _, h2, fun _ (h : _ ∈ []) => nomatch h⟩
    | cons y ys ih =>
      intro acc hys h1 h2
      dsimp only [List.foldl_cons]
      have hyU : y ∈ U := hys y List.mem_cons_self
      have hys' : ∀ z ∈ ys, z ∈ U := fun z hz => hys z (List.mem_cons_of_mem _ hz)
      by_cases hadj : G.adjBool x y = true
      · rw [ite_eq_left hadj]
        have hxy : G.toSimpleGraph.Adj x y := (G.adjBool_eq_true_iff x y).mp hadj
        obtain ⟨hnd1, hpre1, hmem1⟩ := insertNodupNat_step acc y h1
        have hr1 : ∀ w ∈ insertNodupNat acc y,
            ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
          intro w hw
          rcases (hmem1 w).mp hw with hwa | rfl
          · exact h2 w hwa
          · exact ⟨hyU, hrx.trans (SimpleGraph.Adj.reachable hxy)⟩
        obtain ⟨hnd2, hpre2, hr2, hcl2⟩ := ih _ hys' hnd1 hr1
        refine ⟨hnd2, hpre1.trans hpre2, hr2, fun z hz hxz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hpre2.subset ((hmem1 z).mpr (Or.inr rfl))
        · exact hcl2 z hzs hxz
      · rw [ite_eq_right hadj]
        obtain ⟨hnd2, hpre2, hr2, hcl2⟩ := ih acc hys' h1 h2
        refine ⟨hnd2, hpre2, hr2, fun z hz hxz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact absurd ((G.adjBool_eq_true_iff x z).mpr hxz) hadj
        · exact hcl2 z hzs hxz
  have houter : ∀ xs acc : List ℕ, (∀ x ∈ xs, x ∈ acc) → acc.Nodup →
      (∀ w ∈ acc,
        ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩) →
      let out := xs.foldl (fun a x =>
        U.foldl (fun b y => if G.adjBool x y then insertNodupNat b y else b) a) acc
      out.Nodup ∧ acc <+: out ∧
        (∀ w ∈ out,
          ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩) ∧
        (∀ x ∈ xs, ∀ y ∈ U, G.toSimpleGraph.Adj x y → y ∈ out) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ h1 h2
      exact ⟨h1, List.prefix_refl _, h2, fun _ (h : _ ∈ []) => nomatch h⟩
    | cons x xs ih =>
      intro acc hxs h1 h2
      dsimp only [List.foldl_cons]
      obtain ⟨hnd1, hpre1, hr1, hcl1⟩ :=
        hinner x (h2 x (hxs x List.mem_cons_self)) U acc (fun _ h => h) h1 h2
      obtain ⟨hnd2, hpre2, hr2, hcl2⟩ :=
        ih _ (fun z hz => hpre1.subset (hxs z (List.mem_cons_of_mem _ hz))) hnd1 hr1
      refine ⟨hnd2, hpre1.trans hpre2, hr2, fun z hz y hy hzy => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hpre2.subset (hcl1 y hy hzy)
      · exact hcl2 z hzs y hy hzy
  exact houter S S (fun _ h => h) hnd hreach

lemma compOf_spec (G : Graph) {U : List ℕ} {v : ℕ} (hv : v ∈ U) :
    (compOf G U v).Nodup ∧ v ∈ compOf G U v ∧
      ∀ w, w ∈ compOf G U v ↔
        ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  let f := compStep G U
  let s : ℕ → List ℕ := fun i => f^[i] [v]
  have hinv : ∀ i, (s i).Nodup ∧ v ∈ s i ∧
      ∀ w ∈ s i,
        ∃ hw : w ∈ U, (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
    intro i; induction i with
    | zero =>
      exact ⟨List.nodup_singleton v, List.mem_cons_self, fun w hw => by
        rw [List.mem_singleton.mp hw]; exact ⟨hv, SimpleGraph.Reachable.refl _⟩⟩
    | succ i ih =>
      have hstep : s (i + 1) = f (s i) := Function.iterate_succ_apply' _ _ _
      obtain ⟨hnd', hpre', hr', _⟩ := compStep_spec G hv ih.1 ih.2.2
      rw [hstep]
      exact ⟨hnd', hpre'.subset ih.2.1, hr'⟩
  have hfix : ∃ i ≤ U.length, f (s i) = s i := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ i ≤ U.length, 1 + i ≤ (s i).length := by
      intro i; induction i with
      | zero => intro _; simp [s]
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hpre := (compStep_spec G hv (hinv i).1 (hinv i).2.2).2.1
        have hlt : (s i).length < (f (s i)).length :=
          lt_of_le_of_ne hpre.length_le fun heq =>
            hno i (by omega) (List.IsPrefix.eq_of_length hpre heq).symm
        have hst : s (i + 1) = f (s i) := Function.iterate_succ_apply' _ _ _
        rw [hst]; omega
    have htop := hgrow U.length le_rfl
    have hcap : (s U.length).length ≤ U.length := by
      calc (s U.length).length = (s U.length).toFinset.card :=
            (List.toFinset_card_of_nodup (hinv U.length).1).symm
        _ ≤ U.toFinset.card := Finset.card_le_card fun w hw =>
            List.mem_toFinset.mpr ((hinv U.length).2.2 w (List.mem_toFinset.mp hw)).1
        _ ≤ U.length := List.toFinset_card_le U
    omega
  obtain ⟨i, hi, hfi⟩ := hfix
  have heq_end : ∀ k, s (i + k) = s i := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      calc s (i + (k + 1)) = f (s (i + k)) := by
            dsimp only [s]; rw [← Nat.add_assoc, Function.iterate_succ_apply']
        _ = f (s i) := by rw [ih]
        _ = s i := hfi
  have hfin : compOf G U v = s i := by
    change s U.length = s i
    rw [show U.length = i + (U.length - i) by omega, heq_end]
  have hclosed : ∀ x ∈ s i, ∀ y ∈ U, G.toSimpleGraph.Adj x y → y ∈ s i := by
    intro x hx y hy hxy
    have hm := (compStep_spec G hv (hinv i).1 (hinv i).2.2).2.2.2 x hx y hy hxy
    change y ∈ f (s i) at hm
    rwa [hfi] at hm
  rw [hfin]
  refine ⟨(hinv i).1, (hinv i).2.1, fun w => ⟨(hinv i).2.2 w, ?_⟩⟩
  rintro ⟨hw, ⟨wlk⟩⟩
  have hwalk : ∀ {a b : {z : ℕ // z ∈ U}},
      (G.toSimpleGraph.induce {z | z ∈ U}).Walk a b → a.1 ∈ s i → b.1 ∈ s i := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y _ hxy _ ihp => exact fun hx => ihp (hclosed x.1 hx y.1 y.2 hxy)
  exact hwalk wlk (hinv i).2.1

/-- Executable list of all connected components of `G[U]`. -/
@[expose] def graphComponents (G : Graph) (U : List ℕ) : List (List ℕ) :=
  U.foldl (fun cs v => if cs.any (fun C => memListBool C v) then cs else cs ++ [compOf G U v]) []

@[simp]
lemma graphComponents_nil (G : Graph) : graphComponents G [] = [] := rfl

lemma graphComponents_spec (G : Graph) (U : List ℕ) :
    (∀ C ∈ graphComponents G U, C.Nodup ∧ C ≠ [] ∧ ∀ x ∈ C, x ∈ U) ∧
      (∀ x ∈ U, ∃ C ∈ graphComponents G U, x ∈ C) ∧
      (graphComponents G U).Pairwise List.Disjoint ∧
      (∀ C ∈ graphComponents G U, ∀ x ∈ C, ∀ y ∈ C,
        ∃ (hx : x ∈ U) (hy : y ∈ U),
          (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨x, hx⟩ ⟨y, hy⟩) ∧
      (∀ C ∈ graphComponents G U, ∀ x ∈ C, ∀ y ∈ U, G.toSimpleGraph.Adj x y → y ∈ C) := by
  let prop (cs : List (List ℕ)) : Prop :=
    (∀ C ∈ cs, C.Nodup ∧ C ≠ [] ∧ ∀ x ∈ C, x ∈ U) ∧
      cs.Pairwise List.Disjoint ∧
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ C,
        ∃ (hx : x ∈ U) (hy : y ∈ U),
          (G.toSimpleGraph.induce {z | z ∈ U}).Reachable ⟨x, hx⟩ ⟨y, hy⟩) ∧
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ U, G.toSimpleGraph.Adj x y → y ∈ C)
  have hfold : ∀ (vs cs : List _), (∀ v ∈ vs, v ∈ U) → prop cs →
      let out := vs.foldl (fun a v =>
        if a.any (fun C => memListBool C v) then a else a ++ [compOf G U v]) cs
      prop out ∧ cs <+: out ∧ (∀ v ∈ vs, ∃ C ∈ out, v ∈ C) := by
    intro vs
    induction vs with
    | nil =>
      intro cs _ hcs
      exact ⟨hcs, List.prefix_refl _, fun _ (h : _ ∈ []) => nomatch h⟩
    | cons v vs ih =>
      intro cs hvs hcs
      dsimp only [List.foldl_cons]
      have hvU : v ∈ U := hvs v List.mem_cons_self
      have hvs' : ∀ w ∈ vs, w ∈ U := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
      by_cases hex : (cs.any fun C => memListBool C v) = true
      · rw [ite_eq_left hex]
        obtain ⟨C, hC, hvC⟩ : ∃ C ∈ cs, v ∈ C := by simpa using hex
        obtain ⟨hp2, hpre2, hcov2⟩ := ih cs hvs' hcs
        refine ⟨hp2, hpre2, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hws
        · exact ⟨C, hpre2.subset hC, hvC⟩
        · exact hcov2 w hws
      · rw [ite_eq_right hex]
        have hv_none : ∀ C ∈ cs, v ∉ C := by
          intro C hC hvC
          exact hex (List.any_eq_true.mpr ⟨C, hC, (memListBool_eq_true_iff _ _).mpr hvC⟩)
        obtain ⟨hndN, hvN, hmemN⟩ := compOf_spec G hvU
        have hN_cl : ∀ x ∈ compOf G U v, ∀ y ∈ U, G.toSimpleGraph.Adj x y →
            y ∈ compOf G U v := by
          intro x hx y hy hxy
          obtain ⟨_, hrx⟩ := (hmemN x).mp hx
          exact (hmemN y).mpr ⟨hy, hrx.trans (SimpleGraph.Adj.reachable hxy)⟩
        have hcs_cl_reach : ∀ C ∈ cs, ∀ a b : {z : ℕ // z ∈ U},
            (G.toSimpleGraph.induce {z | z ∈ U}).Reachable a b → a.1 ∈ C → b.1 ∈ C := by
          intro C hC a b ⟨wlk⟩
          induction wlk with
          | nil => exact id
          | @cons x y _ hxy _ ihw => exact fun hx => ihw (hcs.2.2.2 C hC x.1 hx y.1 y.2 hxy)
        have hdisjN : ∀ C ∈ cs, List.Disjoint C (compOf G U v) := by
          intro C hC w hwC hwN
          obtain ⟨hwU, hrw⟩ := (hmemN w).mp hwN
          exact hv_none C hC (hcs_cl_reach C hC ⟨w, hwU⟩ ⟨v, hvU⟩ hrw.symm hwC)
        have hcs' : prop (cs ++ [compOf G U v]) := by
          refine ⟨fun C hC => ?_, ?_, fun C hC x hx y hy => ?_, fun C hC => ?_⟩
          · rcases List.mem_append.mp hC with h1 | h2
            · exact hcs.1 C h1
            · rw [List.mem_singleton.mp h2]
              exact ⟨hndN, List.ne_nil_of_mem hvN, fun x hx => ((hmemN x).mp hx).1⟩
          · rw [List.pairwise_append]
            exact ⟨hcs.2.1, List.pairwise_singleton _ _, fun C hC D hD => by
              rw [List.mem_singleton.mp hD]; exact hdisjN C hC⟩
          · rcases List.mem_append.mp hC with h1 | h2
            · exact hcs.2.2.1 C h1 x hx y hy
            · rw [List.mem_singleton.mp h2] at hx hy
              obtain ⟨hxU, hrx⟩ := (hmemN x).mp hx
              obtain ⟨hyU, hry⟩ := (hmemN y).mp hy
              exact ⟨hxU, hyU, hrx.symm.trans hry⟩
          · rcases List.mem_append.mp hC with h1 | h2
            · exact hcs.2.2.2 C h1
            · rw [List.mem_singleton.mp h2]; exact hN_cl
        obtain ⟨hp2, hpre2, hcov2⟩ := ih _ hvs' hcs'
        refine ⟨hp2, (List.prefix_append _ _).trans hpre2, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hws
        · exact ⟨compOf G U w, hpre2.subset (List.mem_append_right _ List.mem_cons_self), hvN⟩
        · exact hcov2 w hws
  have hnil : prop [] := by refine ⟨?_, List.Pairwise.nil, ?_, ?_⟩ <;> simp
  obtain ⟨hp, _, hcov⟩ := hfold U [] (fun _ h => h) hnil
  exact ⟨hp.1, hcov, hp.2.1, hp.2.2.1, hp.2.2.2⟩

lemma length_graphComponents_le (G : Graph) {U : List ℕ} (hU : U.Nodup) :
    (graphComponents G U).length ≤ U.length := by
  classical
  obtain ⟨hbasic, _, hpw, _, _⟩ := graphComponents_spec G U
  have hsum : ∀ cs : List (List ℕ),
      (∀ C ∈ cs, C.Nodup ∧ C ≠ [] ∧ ∀ x ∈ C, x ∈ U) →
      cs.Pairwise List.Disjoint →
      cs.length ≤ (cs.flatten.toFinset).card ∧ cs.flatten.toFinset ⊆ U.toFinset := by
    intro cs; induction cs with
    | nil => intro _ _; simp
    | cons C cs ih =>
      intro hb hp
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
      obtain ⟨ih1, ih2⟩ := ih (fun D hD => hb D (List.mem_cons_of_mem _ hD)) h2
      obtain ⟨_, hCne, hCU⟩ := hb C List.mem_cons_self
      obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil C hCne
      have hdisj : Disjoint C.toFinset cs.flatten.toFinset := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨D, hD, hzD⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hz2)
        exact h1 D hD (List.mem_toFinset.mp hz1) hzD
      have hCpos : 1 ≤ C.toFinset.card :=
        Finset.card_pos.mpr ⟨x₀, List.mem_toFinset.mpr hx₀⟩
      simp only [List.flatten_cons, List.toFinset_append, List.length_cons]
      rw [Finset.card_union_of_disjoint hdisj]
      refine ⟨by omega, Finset.union_subset (fun z hz =>
        List.mem_toFinset.mpr (hCU z (List.mem_toFinset.mp hz))) ih2⟩
  obtain ⟨h1, h2⟩ := hsum (graphComponents G U) hbasic hpw
  exact h1.trans ((Finset.card_le_card h2).trans (by rw [List.toFinset_card_of_nodup hU]))

private def encCompX : (Graph × List ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair encGraph (encList encNat)) (encList encNat)

private def encCompQ : (((Graph × List ℕ) × List ℕ) × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encCompX (encList encNat)) encNat

private def encCompInnerS : ((Graph × ℕ) × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encPair encGraph encNat) (encList encNat)) encNat

private lemma computableInPolyTime_compStep :
    ComputableInPolyTime (fun x : (Graph × List ℕ) × List ℕ => compStep x.1.1 x.1.2 x.2)
      encCompX (encList encNat) := by
  unfold compStep
  have hinner : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × List ℕ) × ℕ =>
        q.1.1.1.2.foldl (fun a y =>
          if q.1.1.1.1.adjBool q.2 y then insertNodupNat a y else a) q.1.2)
      encCompQ (encList encNat) := by
    have hq := id' (encIn := encCompQ)
    have hpar : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × List ℕ) × ℕ => (q.1.1.1.1, q.2))
        encCompQ (encPair encGraph encNat) := by
      unfold encCompQ encCompX
      have hq' := id' (encIn := encPair (encPair
        (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat)) encNat)
      exact hq'.fst'.fst'.fst'.fst'.prod hq'.snd'
    have hlist : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.2)
        encCompQ (encList encNat) := by
      unfold encCompQ encCompX
      exact (id' (encIn := encPair (encPair
        (encPair (encPair encGraph (encList encNat)) (encList encNat))
        (encList encNat)) encNat)).fst'.fst'.fst'.snd'
    refine foldlWith_of_bounded_growth
      (encIn := encCompQ) (encP := encPair encGraph encNat)
      (encA := encNat) (encB := encList encNat)
      (par := fun q => (q.1.1.1.1, q.2))
      (list := fun q => q.1.1.1.2)
      (init := fun q => q.1.2)
      (step := fun par a y => if par.1.adjBool par.2 y then insertNodupNat a y else a)
      hpar hlist hq.fst'.snd'
      (by
        have hs := id' (encIn := encCompInnerS)
        have hcond : ComputableInPolyTime
            (fun s : ((Graph × ℕ) × List ℕ) × ℕ => s.1.1.1.adjBool s.1.1.2 s.2)
            encCompInnerS encBool := by
          unfold encCompInnerS; fun_prop
        exact hcond.ite (computableInPolyTime_insertNodupNat.comp (hs.fst'.snd'.prod hs.snd'))
          hs.fst'.snd')
      (growth := fun q => 2 * (encCompQ q).length + 2)
      (PolyBounded.of_forall_le 2 1 fun q => by rw [pow_one]; omega) ?_
    intro q a y hy
    split_ifs
    · rw [insertNodupNat_eq_ite]; split_ifs
      · omega
      · have hyL := length_le_encList_of_mem encNat hy
        have hUL : (encList encNat q.1.1.1.2).length ≤ (encCompQ q).length := by
          unfold encCompQ encCompX; simp only [length_encPair]; omega
        simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
          length_frame]
        omega
    · omega
  have hx := id' (encIn := encCompX)
  refine foldlWith_of_bounded_growth
    (encIn := encCompX) (encP := encCompX) (encA := encNat) (encB := encList encNat)
    (par := fun x => x) (list := fun x => x.2) (init := fun x => x.2)
    (step := fun x acc z => x.1.2.foldl (fun a y =>
      if x.1.1.adjBool z y then insertNodupNat a y else a) acc)
    hx hx.snd' hx.snd' hinner
    (growth := fun x => 2 * ((encCompX x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 2 2 fun _ => le_rfl) ?_
  intro x acc z _
  set L := (encCompX x).length
  have hUL : (encList encNat x.1.2).length ≤ L := by
    dsimp only [L]; unfold encCompX; simp only [length_encPair]; omega
  have hrec : ∀ ys : List ℕ, (∀ y ∈ ys, y ∈ x.1.2) → ∀ a : List ℕ,
      (encList encNat (ys.foldl (fun b y =>
        if x.1.1.adjBool z y then insertNodupNat b y else b) a)).length ≤
        (encList encNat a).length + ys.length * (2 * L + 2) := by
    intro ys; induction ys with
    | nil => intro _ a; simp
    | cons y ys ih =>
      intro hys a; dsimp only [List.foldl_cons]
      have h1 : (encList encNat (if x.1.1.adjBool z y then insertNodupNat a y else a)).length ≤
          (encList encNat a).length + (2 * L + 2) := by
        split_ifs
        · rw [insertNodupNat_eq_ite]; split_ifs
          · omega
          · have hyL := length_le_encList_of_mem encNat (hys y List.mem_cons_self)
            simp only [encList_append, List.length_append, encList_cons, encList_nil,
              List.append_nil, length_frame]
            omega
        · omega
      have h2 := ih (fun w hw => hys w (List.mem_cons_of_mem _ hw))
        (if x.1.1.adjBool z y then insertNodupNat a y else a)
      rw [List.length_cons, Nat.succ_mul]; omega
  have hnl : x.1.2.length ≤ L := (length_le_length_encList encNat x.1.2).trans hUL
  have hm : x.1.2.length * (2 * L + 2) ≤ 2 * (L + 1) ^ 2 :=
    (Nat.mul_le_mul_right _ hnl).trans (by nlinarith)
  exact (hrec x.1.2 (fun _ h => h) acc).trans (Nat.add_le_add_left hm _)

private lemma compOf_nodup_subset (G : Graph) (U : List ℕ) (v : ℕ) (i : ℕ) :
    ((compStep G U)^[i] [v]).Nodup ∧ ∀ w ∈ (compStep G U)^[i] [v], w ∈ v :: U := by
  induction i with
  | zero => exact ⟨List.nodup_singleton v, fun w hw => List.mem_cons.mpr (Or.inl
      (List.mem_singleton.mp hw))⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set S := (compStep G U)^[i] [v]
    have hin : ∀ (x : ℕ) (ys acc : List ℕ), (∀ y ∈ ys, y ∈ U) →
        acc.Nodup → (∀ w ∈ acc, w ∈ v :: U) →
        let out := ys.foldl (fun a y => if G.adjBool x y then insertNodupNat a y else a) acc
        out.Nodup ∧ ∀ w ∈ out, w ∈ v :: U := by
      intro x ys; induction ys with
      | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
      | cons y ys ihy =>
        intro acc hys h1 h2; dsimp only [List.foldl_cons]
        split_ifs
        · obtain ⟨hnd', _, hm'⟩ := insertNodupNat_step acc y h1
          exact ihy _ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hnd' fun w hw =>
            ((hm' w).mp hw).elim (h2 w) fun hwy =>
              hwy ▸ List.mem_cons_of_mem _ (hys y List.mem_cons_self)
        · exact ihy acc (fun z hz => hys z (List.mem_cons_of_mem _ hz)) h1 h2
    have hout : ∀ xs acc : List ℕ, acc.Nodup → (∀ w ∈ acc, w ∈ v :: U) →
        let out := xs.foldl (fun a x =>
          U.foldl (fun b y => if G.adjBool x y then insertNodupNat b y else b) a) acc
        out.Nodup ∧ ∀ w ∈ out, w ∈ v :: U := by
      intro xs; induction xs with
      | nil => intro acc h1 h2; exact ⟨h1, h2⟩
      | cons x xs ihx =>
        intro acc h1 h2; dsimp only [List.foldl_cons]
        obtain ⟨h1', h2'⟩ := hin x U acc (fun _ h => h) h1 h2
        exact ihx _ h1' h2'
    exact hout S S ih.1 ih.2

private def encGCIn : Graph × List ℕ ↪ List Bool :=
  encPair encGraph (encList encNat)

private def encGCS : ((Graph × List ℕ) × List (List ℕ)) × ℕ ↪ List Bool :=
  encPair (encPair encGCIn (encList (encList encNat))) encNat

private def encCompOfIn : (Graph × List ℕ) × ℕ ↪ List Bool :=
  encPair encGCIn encNat

private lemma computableInPolyTime_compOf_aux :
    ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => compOf x.1.1 x.1.2 x.2)
      encCompOfIn (encList encNat) := by
  unfold compOf
  have hx := id' (encIn := encCompOfIn)
  have hfst : ComputableInPolyTime Prod.fst encCompOfIn encGCIn := hx.fst'
  have hsnd : ComputableInPolyTime Prod.snd encCompOfIn encNat := hx.snd'
  have hU : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.2)
      encCompOfIn (encList encNat) :=
    (show ComputableInPolyTime Prod.snd encGCIn (encList encNat) from
      (id' (encIn := encPair encGraph (encList encNat))).snd').comp hfst
  have hlen : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.2.length)
      encCompOfIn encUnary := (length_list encNat).comp hU
  refine iterateWith
    (encIn := encCompOfIn) (encPar := encGCIn) (encState := encList encNat)
    (par := fun x => x.1) (count := fun x => x.1.2.length)
    (init := fun x => [x.2]) (step := fun par S => compStep par.1 par.2 S)
    hfst hlen
    (hsnd.cons' (const (encOut := encList encNat) [])) computableInPolyTime_compStep
    (bound := fun x => 4 * ((encCompOfIn x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 4 2 fun _ => le_rfl) ?_
  intro x i _
  obtain ⟨hnd, hsub⟩ := compOf_nodup_subset x.1.1 x.1.2 x.2 i
  have h1 := length_encList_le_of_nodup_subset encNat hnd hsub
  have hpool : (encList encNat (x.2 :: x.1.2)).length ≤ 2 * (encCompOfIn x).length + 1 := by
    unfold encCompOfIn encGCIn
    simp only [encList_cons, List.length_append, length_frame, length_encPair]; omega
  have hplen : (x.2 :: x.1.2).length ≤ (encCompOfIn x).length + 1 := by
    simp only [List.length_cons]
    have := length_le_length_encList encNat x.1.2
    unfold encCompOfIn encGCIn; simp only [length_encPair]; omega
  have harith : ∀ a b L : ℕ, a ≤ L + 1 → b ≤ 2 * L + 1 →
      a * (2 * b + 2) ≤ 4 * (L + 1) ^ 2 := fun a b L ha hb =>
    (Nat.mul_le_mul ha (by omega : 2 * b + 2 ≤ 4 * (L + 1))).trans (by nlinarith)
  exact h1.trans (harith _ _ _ hplen hpool)

@[fun_prop]
lemma computableInPolyTime_compOf :
    ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => compOf x.1.1 x.1.2 x.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
  computableInPolyTime_compOf_aux

@[fun_prop]
lemma computableInPolyTime_graphComponents :
    ComputableInPolyTime (fun x : Graph × List ℕ => graphComponents x.1 x.2)
      (encPair encGraph (encList encNat)) (encList (encList encNat)) := by
  unfold graphComponents
  have hx := id' (encIn := encGCIn)
  refine foldlWith_of_bounded_growth
    (encIn := encGCIn) (encP := encGCIn) (encA := encNat) (encB := encList (encList encNat))
    (par := fun x => x) (list := fun x => x.2) (init := fun _ => ([] : List (List ℕ)))
    (step := fun x cs v =>
      if cs.any (fun C => memListBool C v) then cs else cs ++ [compOf x.1 x.2 v])
    hx hx.snd' (const (encOut := encList (encList encNat)) [])
    (by
      have hs := id' (encIn := encGCS)
      have hm := computableInPolyTime_memListBool encNat (by fun_prop)
      have hcond : ComputableInPolyTime
          (fun s : ((Graph × List ℕ) × List (List ℕ)) × ℕ =>
            s.1.2.any fun C => memListBool C s.2) encGCS encBool := by
        apply anyWithInput (encIn := encGCS) (encA := encList encNat) hs.fst'.snd'
        have hr := id' (encIn := encPair encGCS (encList encNat))
        exact hm.comp (hr.snd'.prod hr.fst'.snd')
      have hc : ComputableInPolyTime
          (fun s : ((Graph × List ℕ) × List (List ℕ)) × ℕ => compOf s.1.1.1 s.1.1.2 s.2)
          encGCS (encList encNat) :=
        computableInPolyTime_compOf_aux.comp (hs.fst'.fst'.prod hs.snd')
      have happ :=
        hs.fst'.snd'.listAppend' (hc.cons' (const (encOut := encList (encList encNat)) []))
      exact hcond.ite hs.fst'.snd' happ)
    (growth := fun x => 8 * ((encGCIn x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 fun _ => le_rfl) ?_
  intro x cs v hv
  split_ifs
  · omega
  · obtain ⟨hnd, _, hmem⟩ := compOf_spec x.1 hv
    have hsub : ∀ w ∈ compOf x.1 x.2 v, w ∈ x.2 := fun w hw => ((hmem w).mp hw).1
    set L := (encGCIn x).length
    have hUL : (encList encNat x.2).length ≤ L := by
      dsimp only [L]; unfold encGCIn; simp only [length_encPair]; omega
    have hUl : x.2.length ≤ L := (length_le_length_encList encNat x.2).trans hUL
    have hcb : (encList encNat (compOf x.1 x.2 v)).length ≤ L * (2 * L + 2) :=
      (length_encList_le_of_nodup_subset encNat hnd hsub).trans (Nat.mul_le_mul hUl (by omega))
    simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
      length_frame]
    have hbd : 2 * (L * (2 * L + 2)) + 1 ≤ 8 * (L + 1) ^ 2 := by nlinarith
    omega

/-! ### Part 2: Little-Endian Ternary Masks for Three-Way Partitions -/

/-- Increment a little-endian base-3 digit list `m`, returning `(m', carry)`. -/
@[expose] def incTernary (m : List ℕ) : List ℕ × Bool :=
  m.foldl (fun acc d =>
    if acc.2 then
      if decide (d < 2) then (acc.1 ++ [d + 1], false) else (acc.1 ++ [0], true)
    else (acc.1 ++ [d], false)) ([], true)

/-- Numeric value of a little-endian base-3 digit list. -/
def ternaryVal : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 3 * ternaryVal ds

/-- `m` is a little-endian ternary word of length `L`. -/
@[expose] def IsTernary (m : List ℕ) (L : ℕ) : Prop :=
  m.length = L ∧ ∀ d ∈ m, d < 3

lemma isTernary_replicate_zero (L : ℕ) : IsTernary (List.replicate L 0) L :=
  ⟨List.length_replicate, fun _ hd => by rw [List.eq_of_mem_replicate hd]; omega⟩

lemma ternaryVal_replicate_zero (L : ℕ) : ternaryVal (List.replicate L 0) = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [List.replicate_succ, ternaryVal, ih]

lemma ternaryVal_lt {m : List ℕ} {L : ℕ} (hm : IsTernary m L) : ternaryVal m < 3 ^ L := by
  obtain ⟨rfl, hd⟩ := hm
  induction m with
  | nil => simp [ternaryVal]
  | cons d ds ih =>
    have hd0 := hd d List.mem_cons_self
    have hds := ih fun x hx => hd x (List.mem_cons_of_mem _ hx)
    simp only [ternaryVal, List.length_cons, pow_succ]
    omega

lemma ternaryVal_inj {m₁ m₂ : List ℕ} {L : ℕ}
    (h₁ : IsTernary m₁ L) (h₂ : IsTernary m₂ L) (heq : ternaryVal m₁ = ternaryVal m₂) :
    m₁ = m₂ := by
  induction L generalizing m₁ m₂ with
  | zero => rw [List.eq_nil_of_length_eq_zero h₁.1, List.eq_nil_of_length_eq_zero h₂.1]
  | succ L ih =>
    rcases m₁ with _ | ⟨d₁, s₁⟩; · cases h₁.1
    rcases m₂ with _ | ⟨d₂, s₂⟩; · cases h₂.1
    have hd₁ : d₁ < 3 := h₁.2 d₁ List.mem_cons_self
    have hd₂ : d₂ < 3 := h₂.2 d₂ List.mem_cons_self
    simp only [ternaryVal] at heq
    have hdeq : d₁ = d₂ := by omega
    have hseq : s₁ = s₂ := ih
      ⟨Nat.succ.inj h₁.1, fun x hx => h₁.2 x (List.mem_cons_of_mem _ hx)⟩
      ⟨Nat.succ.inj h₂.1, fun x hx => h₂.2 x (List.mem_cons_of_mem _ hx)⟩ (by omega)
    rw [hdeq, hseq]

lemma incTernary_spec {m : List ℕ} {L : ℕ} (hm : IsTernary m L) :
    IsTernary (incTernary m).1 L ∧
      ternaryVal (incTernary m).1 + (if (incTernary m).2 then 3 ^ L else 0) =
        ternaryVal m + 1 := by
  let step (acc : List ℕ × Bool) (d : ℕ) : List ℕ × Bool :=
    if acc.2 then
      if decide (d < 2) then (acc.1 ++ [d + 1], false) else (acc.1 ++ [0], true)
    else (acc.1 ++ [d], false)
  have hshift : ∀ (ds : List ℕ) (pre : List ℕ) (c : Bool),
      let r := ds.foldl step ([], c)
      ds.foldl step (pre, c) = (pre ++ r.1, r.2) := by
    intro ds; induction ds with
    | nil => intro pre c; simp
    | cons d ds ih =>
      intro pre c; rw [List.foldl_cons, List.foldl_cons]
      cases c
      · have h0 : step (pre, false) d = (pre ++ [d], false) := rfl
        have h1 : step ([], false) d = ([d], false) := rfl
        rw [h0, h1, ih (pre ++ [d]), ih [d]]
        simp [List.append_assoc]
      · by_cases h : d < 2
        · have h0 : step (pre, true) d = (pre ++ [d + 1], false) := by simp [step]; omega
          have h1 : step ([], true) d = ([d + 1], false) := by simp [step]; omega
          rw [h0, h1, ih (pre ++ [d + 1]), ih [d + 1]]
          simp [List.append_assoc]
        · have h0 : step (pre, true) d = (pre ++ [0], true) := by simp [step]; omega
          have h1 : step ([], true) d = ([0], true) := by simp [step]; omega
          rw [h0, h1, ih (pre ++ [0]), ih [0]]
          simp [List.append_assoc]
  have hfalse : ∀ ds : List ℕ, ds.foldl step ([], false) = (ds, false) := by
    intro ds; induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.foldl_cons]
      have h0 : step ([], false) d = ([d], false) := rfl
      rw [h0, hshift ds [d] false, ih]; simp
  obtain ⟨rfl, hd⟩ := hm
  change IsTernary (m.foldl step ([], true)).1 m.length ∧
    ternaryVal (m.foldl step ([], true)).1 +
      (if (m.foldl step ([], true)).2 then 3 ^ m.length else 0) = ternaryVal m + 1
  induction m with
  | nil => exact ⟨⟨rfl, fun _ h => nomatch h⟩, rfl⟩
  | cons d ds ih =>
    have hd0 : d < 3 := hd d List.mem_cons_self
    have hds : ∀ x ∈ ds, x < 3 := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    rw [List.foldl_cons]
    by_cases hlt : d < 2
    · have h0 : step ([], true) d = ([d + 1], false) := by simp [step]; omega
      rw [h0, hshift ds [d + 1] false, hfalse ds]
      refine ⟨⟨by simp, fun x hx => ?_⟩, by simp [ternaryVal]; omega⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · omega
      · exact hds x hxs
    · have h0 : step ([], true) d = ([0], true) := by simp [step]; omega
      rw [h0, hshift ds [0] true]
      have hd2 : d = 2 := by omega
      obtain ⟨⟨hlen, hdig⟩, hval⟩ := ih hds
      refine ⟨⟨by simp [hlen], fun x hx => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxs
        · omega
        · exact hdig x hxs
      · simp only [List.singleton_append, ternaryVal, List.length_cons, pow_succ, hd2]
        cases hb : (ds.foldl step ([], true)).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
          at hval ⊢ <;> omega

lemma incTernary_carry_iff {m : List ℕ} {L : ℕ} (hm : IsTernary m L) :
    (incTernary m).2 = true ↔ ternaryVal m + 1 = 3 ^ L := by
  obtain ⟨ht', hval⟩ := incTernary_spec hm
  have hlt := ternaryVal_lt ht'
  have hlt0 := ternaryVal_lt hm
  cases hc : (incTernary m).2 <;> simp [hc] at hval ⊢ <;> omega

private def encIncAcc : List ℕ × Bool ↪ List Bool :=
  encPair (encList encUnary) encBool

private def encIncS : (Bool × (List ℕ × Bool)) × ℕ ↪ List Bool :=
  encPair (encPair encBool encIncAcc) encUnary

@[fun_prop]
lemma computableInPolyTime_incTernary :
    ComputableInPolyTime incTernary (encList encUnary) (encPair (encList encUnary) encBool) := by
  unfold incTernary
  refine foldlWith_of_bounded_growth
    (encIn := encList encUnary) (encP := encBool) (encA := encUnary) (encB := encIncAcc)
    (par := fun _ => false) (list := fun m => m)
    (init := fun _ => (([], true) : List ℕ × Bool))
    (step := fun _ acc d =>
      if acc.2 then
        if decide (d < 2) then (acc.1 ++ [d + 1], false) else (acc.1 ++ [0], true)
      else (acc.1 ++ [d], false))
    (const (encOut := encBool) false) (id' (encIn := encList encUnary))
    (const (encOut := encIncAcc) ([], true))
    (by
      have hs := id' (encIn := encIncS)
      have ha : ComputableInPolyTime (fun s : (Bool × (List ℕ × Bool)) × ℕ => s.1.2)
          encIncS (encPair (encList encUnary) encBool) := hs.fst'.snd'
      have ha1 := ha.fst'
      have ha2 := ha.snd'
      have hd := hs.snd'
      have hlt : ComputableInPolyTime (fun s : (Bool × (List ℕ × Bool)) × ℕ => decide (s.2 < 2))
          encIncS encBool := by unfold encIncS encIncAcc; fun_prop
      have hd1 : ComputableInPolyTime (fun s : (Bool × (List ℕ × Bool)) × ℕ => s.2 + 1)
          encIncS encUnary := by unfold encIncS encIncAcc; fun_prop
      have happ1 : ComputableInPolyTime _ encIncS encIncAcc :=
        (ha1.listAppend' (hd1.cons' (const (encOut := encList encUnary) []))).prod
          (const (encOut := encBool) false)
      have happ0 : ComputableInPolyTime _ encIncS encIncAcc :=
        (ha1.listAppend' (const (encOut := encList encUnary) [0])).prod
          (const (encOut := encBool) true)
      have happd : ComputableInPolyTime _ encIncS encIncAcc :=
        (ha1.listAppend' (hd.cons' (const (encOut := encList encUnary) []))).prod
          (const (encOut := encBool) false)
      exact ha2.ite (hlt.ite happ1 happ0) happd)
    (growth := fun m => 4 * (encList encUnary m).length + 8)
    (PolyBounded.of_forall_le 8 1 fun m => by rw [pow_one]; omega) ?_
  intro m acc d hd
  have hdL : d ≤ (encList encUnary m).length := by
    have := length_le_encList_of_mem encUnary hd
    simpa [encUnary_apply] using this
  unfold encIncAcc
  split_ifs <;>
    simp only [length_encPair, encList_append, List.length_append, encList_cons, encList_nil,
      List.append_nil, length_frame, encUnary_apply, List.length_replicate, encBool_apply,
      List.length_singleton] <;>
    omega

/-- Elements of `X` whose corresponding ternary tag in `m` equals `tag`. -/
@[expose] def ternaryPart (X m : List ℕ) (tag : ℕ) : List ℕ :=
  ((X.zip m).filter fun p => decide (p.2 = tag)).map Prod.fst

private lemma ternaryPart_cons (a d : ℕ) (X m : List ℕ) (tag : ℕ) :
    ternaryPart (a :: X) (d :: m) tag =
      if d = tag then a :: ternaryPart X m tag else ternaryPart X m tag := by
  unfold ternaryPart
  by_cases h : d = tag <;> simp [h]

lemma ternaryPart_nodup {X : List ℕ} (hX : X.Nodup) (m : List ℕ) (tag : ℕ) :
    (ternaryPart X m tag).Nodup := by
  have hsub_fst : ∀ (a b : List ℕ), List.Sublist ((a.zip b).map Prod.fst) a := by
    intro a; induction a with
    | nil => intro b; simp
    | cons x xs ih =>
      intro b; cases b with
      | nil => simp
      | cons y ys => simp [ih ys]
  exact ((List.filter_sublist.map Prod.fst).trans (hsub_fst X m)).nodup hX

lemma mem_ternaryPart_sub {X m : List ℕ} {tag x : ℕ} (hx : x ∈ ternaryPart X m tag) :
    x ∈ X := by
  obtain ⟨⟨a, t⟩, hp, rfl⟩ := List.mem_map.mp hx
  exact List.of_mem_zip (List.mem_filter.mp hp).1 |>.1

lemma ternaryPart_disjoint {X : List ℕ} (hX : X.Nodup) (m : List ℕ) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    List.Disjoint (ternaryPart X m t₁) (ternaryPart X m t₂) := by
  induction X generalizing m with
  | nil => simp [ternaryPart]
  | cons a X ih =>
    obtain ⟨haX, hX'⟩ := List.nodup_cons.mp hX
    rcases m with _ | ⟨d, m⟩
    · simp [ternaryPart]
    · intro x hx₁ hx₂
      simp only [ternaryPart, List.zip_cons_cons, List.filter_cons] at hx₁ hx₂
      by_cases h1 : d = t₁
      · have h2 : d ≠ t₂ := fun h => hne (h1.symm.trans h)
        simp only [decide_eq_true h1, ↓reduceIte, List.map_cons, List.mem_cons] at hx₁
        simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at hx₂
        rcases hx₁ with rfl | hx₁'
        · exact haX (mem_ternaryPart_sub hx₂)
        · exact ih hX' m hx₁' hx₂
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte] at hx₁
        by_cases h2 : d = t₂
        · simp only [decide_eq_true h2, ↓reduceIte, List.map_cons, List.mem_cons] at hx₂
          rcases hx₂ with rfl | hx₂'
          · exact haX (mem_ternaryPart_sub hx₁)
          · exact ih hX' m hx₁ hx₂'
        · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at hx₂
          exact ih hX' m hx₁ hx₂

lemma mem_ternaryPart_partition {X m : List ℕ} (hm : IsTernary m X.length) {x : ℕ} :
    x ∈ X ↔ x ∈ ternaryPart X m 0 ∨ x ∈ ternaryPart X m 1 ∨ x ∈ ternaryPart X m 2 := by
  induction X generalizing m with
  | nil => simp [ternaryPart]
  | cons a X ih =>
    obtain ⟨hlen, hdig⟩ := hm
    rcases m with _ | ⟨d, m⟩; · cases hlen
    have hd : d < 3 := hdig d List.mem_cons_self
    have hih := ih ⟨Nat.succ.inj hlen, fun z hz => hdig z (List.mem_cons_of_mem _ hz)⟩
    have h0 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> simp [ternaryPart_cons, hih] <;> tauto

lemma sum_length_ternaryPart {X m : List ℕ} (hm : IsTernary m X.length) :
    (ternaryPart X m 0).length + (ternaryPart X m 1).length + (ternaryPart X m 2).length =
      X.length := by
  induction X generalizing m with
  | nil => simp [ternaryPart]
  | cons a X ih =>
    obtain ⟨hlen, hdig⟩ := hm
    rcases m with _ | ⟨d, m⟩; · cases hlen
    have hd : d < 3 := hdig d List.mem_cons_self
    have hih := ih ⟨Nat.succ.inj hlen, fun z hz => hdig z (List.mem_cons_of_mem _ hz)⟩
    have h0 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> simp [ternaryPart_cons] <;> omega

lemma ternaryPart_map_filter (X : List ℕ) (f : ℕ → ℕ) (tag : ℕ) :
    ternaryPart X (X.map f) tag = X.filter fun x => decide (f x = tag) := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    simp only [List.map_cons, ternaryPart, List.zip_cons_cons, List.filter_cons]
    by_cases h : f a = tag <;> simp [h, ← ih, ternaryPart]

@[fun_prop]
lemma computableInPolyTime_ternaryPart :
    ComputableInPolyTime (fun x : (List ℕ × List ℕ) × ℕ => ternaryPart x.1.1 x.1.2 x.2)
      (encPair (encPair (encList encNat) (encList encUnary)) encUnary) (encList encNat) := by
  unfold ternaryPart
  let encIn := encPair (encPair (encList encNat) (encList encUnary)) encUnary
  have hx := id' (encIn := encIn)
  have hzip : ComputableInPolyTime (fun x : (List ℕ × List ℕ) × ℕ => x.1.1.zip x.1.2)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zip encNat encUnary).comp hx.fst'
  have hfilt : ComputableInPolyTime
      (fun x : (List ℕ × List ℕ) × ℕ => (x.1.1.zip x.1.2).filter fun p => decide (p.2 = x.2))
      encIn (encList (encPair encNat encUnary)) := by
    apply filterWithInput hzip; fun_prop
  apply mapWithInput hfilt
  have hr := id' (encIn := encPair encIn (encPair encNat encUnary))
  exact hr.snd'.fst'

/-- Cardinality predicate for a balanced three-way partition `(X₀, X₁, X₂)` of `X`. -/
@[expose] def validSplit (k : ℕ) (X m : List ℕ) : Bool :=
  let X₀ := ternaryPart X m 0
  let X₁ := ternaryPart X m 1
  let X₂ := ternaryPart X m 2
  decide (X₀.length ≤ k + 1) && decide (1 ≤ X₁.length) && decide (X₁.length ≤ 2 * k + 2) &&
    decide (1 ≤ X₂.length) && decide (X₂.length ≤ 2 * k + 2)

lemma validSplit_eq_true_iff (k : ℕ) (X m : List ℕ) :
    validSplit k X m = true ↔
      (ternaryPart X m 0).length ≤ k + 1 ∧
      1 ≤ (ternaryPart X m 1).length ∧ (ternaryPart X m 1).length ≤ 2 * k + 2 ∧
      1 ≤ (ternaryPart X m 2).length ∧ (ternaryPart X m 2).length ≤ 2 * k + 2 := by
  simp [validSplit, Bool.and_eq_true, and_assoc]

@[fun_prop]
lemma computableInPolyTime_validSplit :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × List ℕ => validSplit x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encList encNat)) (encList encUnary)) encBool := by
  unfold validSplit
  let encIn := encPair (encPair encUnary (encList encNat)) (encList encUnary)
  have hx := id' (encIn := encIn)
  have hk := hx.fst'.fst'
  have hp0 := (length_list encNat).comp
    (computableInPolyTime_ternaryPart.comp ((hx.fst'.snd'.prod hx.snd').prod (const 0)))
  have hp1 := (length_list encNat).comp
    (computableInPolyTime_ternaryPart.comp ((hx.fst'.snd'.prod hx.snd').prod (const 1)))
  have hp2 := (length_list encNat).comp
    (computableInPolyTime_ternaryPart.comp ((hx.fst'.snd'.prod hx.snd').prod (const 2)))
  have hk1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × List ℕ => x.1.1 + 1)
      encIn encUnary := by fun_prop
  have hk2 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × List ℕ => 2 * x.1.1 + 2)
      encIn encUnary := by fun_prop
  exact bool_and'
    (bool_and'
      (bool_and'
        (bool_and' (unary_le' hp0 hk1) (unary_le' (const 1) hp1))
        (unary_le' hp1 hk2))
      (unary_le' (const 1) hp2))
    (unary_le' hp2 hk2)

/-! ### Part 3: Encoded Rooted Tree Decompositions `RawRTD` -/

/-- Explicit list representation `(parents, bags)` of a rooted tree decomposition. -/
abbrev RawRTD : Type := List ℕ × List (List ℕ)

/-- Encoding of `RawRTD` with unary parent indices and binary bag vertices. -/
abbrev encRawRTD : RawRTD ↪ List Bool :=
  encPair (encList encUnary) (encList (encList encNat))

/-- `d = (parents, bags)` encodes a valid rooted tree decomposition of `G.induced` of width
at most `w`. -/
@[expose] def RawRTD.ValidFor (G : Graph) (w : ℕ) (d : RawRTD) : Prop :=
  1 ≤ d.2.length ∧
  d.1.length = d.2.length ∧
  d.1.getD 0 0 = 0 ∧
  (∀ i, 0 < i → i < d.2.length → d.1.getD i 0 < i) ∧
  (∀ B ∈ d.2, B.Nodup ∧ B.length ≤ w + 1 ∧ ∀ v ∈ B, v ∈ G.vertices) ∧
  (∀ v ∈ G.vertices, ∃ i < d.2.length, v ∈ d.2.getD i []) ∧
  (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v →
    ∃ i < d.2.length, u ∈ d.2.getD i [] ∧ v ∈ d.2.getD i []) ∧
  (∀ v ∈ G.vertices, ∀ i < d.2.length, ∀ j < d.2.length,
    v ∈ d.2.getD i [] → (i = 0 ∨ v ∉ d.2.getD (d.1.getD i 0) []) →
    v ∈ d.2.getD j [] → (j = 0 ∨ v ∉ d.2.getD (d.1.getD j 0) []) → i = j)

/-- Lift a list `B` of vertices all belonging to `G.vertices` into `List {v // v ∈ G.vertices}`. -/
def liftVertList (G : Graph) : (B : List ℕ) → (∀ v ∈ B, v ∈ G.vertices) →
    List {v // v ∈ G.vertices}
  | [], _ => []
  | v :: vs, h => ⟨v, h v List.mem_cons_self⟩ ::
      liftVertList G vs (fun w hw => h w (List.mem_cons_of_mem _ hw))

@[simp]
lemma mem_liftVertList {G : Graph} {B : List ℕ} (h : ∀ v ∈ B, v ∈ G.vertices)
    {u : {v // v ∈ G.vertices}} : u ∈ liftVertList G B h ↔ u.1 ∈ B := by
  induction B with
  | nil => simp [liftVertList]
  | cons v vs ih =>
    simp only [liftVertList, List.mem_cons, Subtype.ext_iff, ih]

lemma map_val_liftVertList {G : Graph} {B : List ℕ} (h : ∀ v ∈ B, v ∈ G.vertices) :
    (liftVertList G B h).map Subtype.val = B := by
  induction B with
  | nil => rfl
  | cons v vs ih => simp [liftVertList, ih]

lemma nodup_liftVertList {G : Graph} {B : List ℕ} (hB : B.Nodup) (h : ∀ v ∈ B, v ∈ G.vertices) :
    (liftVertList G B h).Nodup := by
  have : ((liftVertList G B h).map Subtype.val).Nodup := by rwa [map_val_liftVertList]
  exact this.of_map _

lemma getD_bag_spec {G : Graph} {w : ℕ} {d : RawRTD} (hd : RawRTD.ValidFor G w d)
    {i : ℕ} (hi : i < d.2.length) :
    (d.2.getD i []).Nodup ∧ (d.2.getD i []).length ≤ w + 1 ∧
      ∀ v ∈ d.2.getD i [], v ∈ G.vertices := by
  have hmem : d.2.getD i [] ∈ d.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  exact hd.2.2.2.2.1 _ hmem

/-- Ordered duplicate-free bags of a valid `RawRTD` on `G.induced`. -/
@[expose] def RawRTD.bagList {G : Graph} {w : ℕ} {d : RawRTD} (hd : RawRTD.ValidFor G w d)
    (i : Fin (d.2.length - 1 + 1)) : List {v // v ∈ G.vertices} :=
  liftVertList G (d.2.getD i.1 [])
    (getD_bag_spec hd (by have := hd.1; omega)).2.2

/-- Convert a valid `RawRTD` into a canonical `SimpleGraph.RootedTreeDecomposition` of
`G.induced`. -/
@[expose] def RawRTD.toRootedTreeDecomposition {G : Graph} {w : ℕ} {d : RawRTD}
    (hd : RawRTD.ValidFor G w d) :
    G.induced.RootedTreeDecomposition (d.2.length - 1) where
  parent i :=
    have hlen : d.2.length - 1 + 1 = d.2.length := Nat.sub_add_cancel hd.1
    ⟨d.1.getD i.1 0, by
      rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
      · rw [h0, hd.2.2.1]; omega
      · have := hd.2.2.2.1 i.1 hpos (by omega); omega⟩
  parent_zero := Fin.ext hd.2.2.1
  parent_lt i hi := by
    have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    exact hd.2.2.2.1 i.1 hpos (by have := hd.1; omega)
  bag i := (RawRTD.bagList hd i).toFinset
  exists_mem_bag u := by
    obtain ⟨i, hi, hmem⟩ := hd.2.2.2.2.2.1 u.1 u.2
    refine ⟨⟨i, by have := hd.1; omega⟩, List.mem_toFinset.mpr ?_⟩
    exact (mem_liftVertList _).mpr hmem
  exists_adj_mem_bag u v huv := by
    obtain ⟨i, hi, hu, hv⟩ := hd.2.2.2.2.2.2.1 u.1 u.2 v.1 v.2 huv
    refine ⟨⟨i, by have := hd.1; omega⟩, ?_, ?_⟩ <;>
      exact List.mem_toFinset.mpr ((mem_liftVertList _).mpr ‹_›)
  top_unique u i j hi hti hj htj := by
    have hlen : d.2.length - 1 + 1 = d.2.length := Nat.sub_add_cancel hd.1
    have hi' : u.1 ∈ d.2.getD i.1 [] := (mem_liftVertList _).mp (List.mem_toFinset.mp hi)
    have hj' : u.1 ∈ d.2.getD j.1 [] := (mem_liftVertList _).mp (List.mem_toFinset.mp hj)
    have hti' : i.1 = 0 ∨ u.1 ∉ d.2.getD (d.1.getD i.1 0) [] :=
      hti.imp (congrArg Fin.val) fun hn hm =>
        hn (List.mem_toFinset.mpr ((mem_liftVertList _).mpr hm))
    have htj' : j.1 = 0 ∨ u.1 ∉ d.2.getD (d.1.getD j.1 0) [] :=
      htj.imp (congrArg Fin.val) fun hn hm =>
        hn (List.mem_toFinset.mpr ((mem_liftVertList _).mpr hm))
    exact Fin.ext
      (hd.2.2.2.2.2.2.2 u.1 u.2 i.1 (by omega) j.1 (by omega) hi' hti' hj' htj')

lemma RawRTD.isBagOrder_bagList {G : Graph} {w : ℕ} {d : RawRTD}
    (hd : RawRTD.ValidFor G w d) :
    IsBagOrder (RawRTD.toRootedTreeDecomposition hd) (RawRTD.bagList hd) := fun i =>
  ⟨nodup_liftVertList (getD_bag_spec hd (by have := hd.1; omega)).1 _, rfl⟩

lemma RawRTD.length_bagList_le {G : Graph} {w : ℕ} {d : RawRTD}
    (hd : RawRTD.ValidFor G w d) (i : Fin (d.2.length - 1 + 1)) :
    (RawRTD.bagList hd i).length ≤ w + 1 := by
  have h1 : (RawRTD.bagList hd i).length = (d.2.getD i.1 []).length := by
    rw [← List.length_map (f := Subtype.val), RawRTD.bagList, map_val_liftVertList]
  rw [h1]
  exact (getD_bag_spec hd (by have := hd.1; omega)).2.1

end Papers.arxiv_1904_12503
