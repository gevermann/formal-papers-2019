module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_24.TreeOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 4): Base Single-Edge Tree Circuit (`edgeTreeRand`)

This module constructs the base randomized AC⁰ circuit `edgeTreeRand Δ n huv` computing the tree
representation $T(e, [u, v])$ of a single edge $e = \{u, v\} \in E(G)$ directly from the host
graph encoding `encodeHostGraph Δ n X`:

- Depth: `≤ 14`.
- Wire count: `≤ 100000 * (goodBound G n)^2 * (rLog n)^5 * (vertWordBits n + 1) * n^{Δ(e) + 3}`.
- Failure probability on every `goodBound G n`-good host graph `X`:
  `≤ 120 * (goodBound G n)^2 * (rLog n)^2 * n^2 * (1/2)^{rLog n}`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical bitvector encoding of a host graph `X : HostGraph G Δ n` into
`Fin (Fintype.card (EdgeSlot G Δ n)) → Bool`. -/
noncomputable def encodeHostGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (X : HostGraph G Δ n) :
    Fin (Fintype.card (EdgeSlot G Δ n)) → Bool :=
  fun idx => X ((Fintype.equivFin (EdgeSlot G Δ n)).symm idx)

/-- Canonical `EdgeSlot` associated to a single pattern edge `u ~ v` and host endpoints
`x ∈ V_u`, `y ∈ V_v`. -/
noncomputable def edgeSlotOfPair {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) {u v : V} (huv : G.Adj u v)
    (x : Fin (partSize Δ n u)) (y : Fin (partSize Δ n v)) : EdgeSlot G Δ n :=
  let e : Sym2 V := s(u, v)
  have heG : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
  have hfs := mk_edgeFst_edgeSnd e
  have hcases : (edgeFst e = u ∧ edgeSnd e = v) ∨ (edgeFst e = v ∧ edgeSnd e = u) :=
    Sym2.eq_iff.mp hfs
  if h1 : edgeFst e = u ∧ edgeSnd e = v then
    ⟨⟨e, heG⟩, (h1.1.symm ▸ x, h1.2.symm ▸ y)⟩
  else
    have h2 : edgeFst e = v ∧ edgeSnd e = u := hcases.resolve_left h1
    ⟨⟨e, heG⟩, (h2.1.symm ▸ y, h2.2.symm ▸ x)⟩

lemma extendsTo_singleEdge_iff_slot {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n) {u v : V} (huv : G.Adj u v)
    (x : Fin (partSize Δ n u)) (y : Fin (partSize Δ n v)) :
    ExtendsTo X (singleEdgeSubgraph G huv)
      (Function.update (Function.update (fun _ => none) u (some x)) v (some y)) ↔
    X (edgeSlotOfPair Δ n huv x y) = true := by
  let H := singleEdgeSubgraph G huv
  have huV : u ∈ H.verts := by simp [H]
  have hvV : v ∈ H.verts := by simp [H]
  have huv_ne : u ≠ v := huv.ne
  have hE : subgraphEdgesFinset H = {s(u, v)} := by
    ext e; simp [H, mem_subgraphEdgesFinset, singleEdgeSubgraph_edgeSet]
  have hslot_eq : ∀ (φ : SubAssignment Δ n H),
      φ ⟨u, mem_subgraphVertsFinset.mpr huV⟩ = x →
      φ ⟨v, mem_subgraphVertsFinset.mpr hvV⟩ = y →
      ∀ (he : s(u, v) ∈ subgraphEdgesFinset H),
        slotOf Δ n H φ ⟨s(u, v), he⟩ = edgeSlotOfPair Δ n huv x y := by
    intro φ hφu hφv he
    have hheq : ∀ {a b : V} (ha : a ∈ subgraphVertsFinset H) (hb : b ∈ subgraphVertsFinset H)
        (hab : a = b), HEq (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) := by
      rintro _ _ ha hb rfl; rfl
    have hcast_heq : ∀ {a b : V} (hab : a = b) (z : Fin (partSize Δ n b)),
        HEq (hab.symm ▸ z : Fin (partSize Δ n a)) z := by
      rintro _ _ rfl _; rfl
    have heG : (⟨s(u, v), he⟩ : subgraphEdgesFinset H).1 ∈ G.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr huv
    have hadj : H.Adj (edgeFst s(u, v)) (edgeSnd s(u, v)) := by
      have hm := mem_subgraphEdgesFinset.mp he
      rw [← mk_edgeFst_edgeSnd s(u, v), Subgraph.mem_edgeSet] at hm
      exact hm
    have hu : edgeFst (⟨s(u, v), he⟩ : subgraphEdgesFinset H).1 ∈ subgraphVertsFinset H :=
      mem_subgraphVertsFinset.mpr (H.edge_vert hadj)
    have hv : edgeSnd (⟨s(u, v), he⟩ : subgraphEdgesFinset H).1 ∈ subgraphVertsFinset H :=
      mem_subgraphVertsFinset.mpr (H.edge_vert hadj.symm)
    rw [slotOf_eq Δ n H φ ⟨s(u, v), he⟩ heG hu hv]
    unfold edgeSlotOfPair
    dsimp only
    split_ifs with h1
    · refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
      · exact eq_of_heq ((hheq _ (mem_subgraphVertsFinset.mpr huV) h1.1).trans
          ((heq_of_eq hφu).trans (hcast_heq h1.1 x).symm))
      · exact eq_of_heq ((hheq _ (mem_subgraphVertsFinset.mpr hvV) h1.2).trans
          ((heq_of_eq hφv).trans (hcast_heq h1.2 y).symm))
    · have h2 : edgeFst s(u, v) = v ∧ edgeSnd s(u, v) = u :=
        (Sym2.eq_iff.mp (mk_edgeFst_edgeSnd s(u, v))).resolve_left h1
      refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
      · exact eq_of_heq ((hheq _ (mem_subgraphVertsFinset.mpr hvV) h2.1).trans
          ((heq_of_eq hφv).trans (hcast_heq h2.1 y).symm))
      · exact eq_of_heq ((hheq _ (mem_subgraphVertsFinset.mpr huV) h2.2).trans
          ((heq_of_eq hφu).trans (hcast_heq h2.2 x).symm))
  constructor
  · rintro ⟨φ, hφ, hagree⟩
    rw [mem_subCopies_iff_slot] at hφ
    have hmem : s(u, v) ∈ subgraphEdgesFinset H := by rw [hE]; simp
    have hX := hφ ⟨s(u, v), hmem⟩
    have hφu : φ ⟨u, mem_subgraphVertsFinset.mpr huV⟩ = x :=
      hagree u huV x (by simp [Function.update_of_ne huv_ne])
    have hφv : φ ⟨v, mem_subgraphVertsFinset.mpr hvV⟩ = y :=
      hagree v hvV y (by simp)
    rwa [← hslot_eq φ hφu hφv hmem]
  · intro hX
    let φ : SubAssignment Δ n H := fun z =>
      if hz : z.1 = u then hz ▸ x
      else
        have hzv : z.1 = v := by
          have hm := mem_subgraphVertsFinset.mp z.2
          simp only [H, singleEdgeSubgraph_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          exact hm.resolve_left hz
        hzv ▸ y
    have hφu : φ ⟨u, mem_subgraphVertsFinset.mpr huV⟩ = x := by simp [φ]
    have hφv : φ ⟨v, mem_subgraphVertsFinset.mpr hvV⟩ = y := by simp [φ, huv_ne.symm]
    refine ⟨φ, (mem_subCopies_iff_slot X H φ).mpr fun e => ?_, fun z hz w hr => ?_⟩
    · have heq : e.1 = s(u, v) := by
        have hm := e.2
        simp only [hE, Finset.mem_singleton] at hm
        exact hm
      rcases e with ⟨e', he'⟩
      dsimp only at heq
      subst heq
      rw [hslot_eq φ hφu hφv he']
      exact hX
    · by_cases hzv : z = v
      · subst hzv; simp only [Function.update_self, Option.some.injEq] at hr; subst hr; exact hφv
      · rw [Function.update_of_ne hzv] at hr
        by_cases hzu : z = u
        · subst hzu; simp only [Function.update_self, Option.some.injEq] at hr; subst hr; exact hφu
        · rw [Function.update_of_ne hzu] at hr; cases hr

private lemma treeBits_pair (w a b : ℕ) :
    w + 1 + a * (w + 1 + b * (w + 1)) = treeBits w [a, b] := rfl

/-- Deterministic unhashed depth-2 tree circuit for a single edge `u ~ v`:
outputs a `TreeOK` tree of shape `[partSize Δ n u, partSize Δ n v]` containing all copies of
`singleEdgeSubgraph G huv` in `X`. Depth `≤ 2`, wire count `≤ 10 * n^2 * (w + 1)`. -/
noncomputable def edgeUnhashedCircuit {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) {u v : V} (huv : G.Adj u v) :
    AC0Circuit (Fintype.card (EdgeSlot G Δ n))
      (treeBits (vertWordBits n) [partSize Δ n u, partSize Δ n v]) :=
  let w := vertWordBits n
  let nu := partSize Δ n u
  let nv := partSize Δ n v
  let inp := Fintype.card (EdgeSlot G Δ n)
  let slotIdx (x : Fin nu) (y : Fin nv) : Fin inp :=
    Fintype.equivFin (EdgeSlot G Δ n) (edgeSlotOfPair Δ n huv x y)
  let leafC (x : Fin nu) (y : Fin nv) : AC0Circuit inp (w + 1) :=
    (maskBitsCircuit (w + 1)).comp
      ((Circuit.wiring Unbounded.signature fun _ : Fin 1 => slotIdx x y).append
        (constBitsCircuit inp (w + 1) (encodeNatWord w y.val)))
  let hasY (x : Fin nu) : AC0Circuit inp 1 := orCircuit fun y : Fin nv => slotIdx x y
  let subC (x : Fin nu) : AC0Circuit inp (w + 1 + nv * (w + 1)) :=
    let rootX : AC0Circuit inp (w + 1) :=
      (maskBitsCircuit (w + 1)).comp
        ((hasY x).append (constBitsCircuit inp (w + 1) (encodeNatWord w x.val)))
    rootX.append (stackCircuits (p := w + 1) (leafC x))
  let hasAny : AC0Circuit inp 1 :=
    orCircuit fun idx : Fin (nu * nv) =>
      let p := finProdFinEquiv.symm idx
      slotIdx p.1 p.2
  let rootC : AC0Circuit inp (w + 1) :=
    (maskBitsCircuit (w + 1)).comp
      (hasAny.append (constBitsCircuit inp (w + 1) (encodeNatWord w 0)))
  castCircuit rfl (treeBits_pair w nu nv)
    (rootC.append (stackCircuits (p := w + 1 + nv * (w + 1)) subC))

lemma depth_edgeUnhashedCircuit_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) {u v : V} (huv : G.Adj u v) :
    (edgeUnhashedCircuit Δ n huv).depth ≤ 2 := by
  dsimp only [edgeUnhashedCircuit]
  rw [depth_castCircuit]
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · refine (Circuit.depth_comp_le _ _).trans ?_
    refine (Nat.add_le_add (b := 1) (d := 1) (depth_maskBitsCircuit_le _) ?_).trans (by omega)
    exact (Circuit.depth_append_le _ _).trans
      (max_le (depth_orCircuit _).le (depth_constBitsCircuit_le _ _ _))
  · refine depth_stackCircuits_le _ fun x => ?_
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · refine (Circuit.depth_comp_le _ _).trans ?_
      refine (Nat.add_le_add (b := 1) (d := 1) (depth_maskBitsCircuit_le _) ?_).trans (by omega)
      exact (Circuit.depth_append_le _ _).trans
        (max_le (depth_orCircuit _).le (depth_constBitsCircuit_le _ _ _))
    · refine depth_stackCircuits_le _ fun y => ?_
      refine (Circuit.depth_comp_le _ _).trans ?_
      refine (Nat.add_le_add (b := 1) (d := 1) (depth_maskBitsCircuit_le _) ?_).trans (by omega)
      exact (Circuit.depth_append_le _ _).trans
        (max_le ((depth_wiring_eq_zero _).le.trans (by omega)) (depth_constBitsCircuit_le _ _ _))

lemma wireCount_edgeUnhashedCircuit_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {u v : V} (huv : G.Adj u v) :
    wireCount (edgeUnhashedCircuit Δ n huv) ≤ 10 * n ^ 2 * (vertWordBits n + 1) := by
  dsimp only [edgeUnhashedCircuit]
  rw [wireCount_castCircuit]
  simp only [wireCount_append, wireCount_comp, wireCount_maskBitsCircuit, wireCount_orCircuit,
    wireCount_constBitsCircuit, wireCount_stackCircuits, wireCount_wiring, add_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hnu : partSize Δ n u ≤ n := partSize_le_n Δ hn u
  have hnv : partSize Δ n v ≤ n := partSize_le_n Δ hn v
  have hnuv : partSize Δ n u * partSize Δ n v ≤ n ^ 2 :=
    (Nat.mul_le_mul hnu hnv).trans_eq (sq n).symm
  have hw1 : 1 ≤ vertWordBits n + 1 := by omega
  have h1 : partSize Δ n u * partSize Δ n v ≤ n ^ 2 * (vertWordBits n + 1) :=
    hnuv.trans (Nat.le_mul_of_pos_right _ hw1)
  have h2 : 2 * (vertWordBits n + 1) ≤ 2 * n ^ 2 * (vertWordBits n + 1) := by
    have : 1 ≤ n ^ 2 := by nlinarith
    nlinarith
  have h3 : partSize Δ n u * (partSize Δ n v + 2 * (vertWordBits n + 1) +
      partSize Δ n v * (2 * (vertWordBits n + 1))) ≤
      5 * n ^ 2 * (vertWordBits n + 1) := by
    have ha : partSize Δ n u * partSize Δ n v ≤ n ^ 2 * (vertWordBits n + 1) := h1
    have hb : partSize Δ n u * (2 * (vertWordBits n + 1)) ≤ 2 * n ^ 2 * (vertWordBits n + 1) := by
      have : partSize Δ n u ≤ n ^ 2 := hnu.trans (by nlinarith)
      nlinarith
    have hc : partSize Δ n u * (partSize Δ n v * (2 * (vertWordBits n + 1))) ≤
        2 * n ^ 2 * (vertWordBits n + 1) := by
      calc partSize Δ n u * (partSize Δ n v * (2 * (vertWordBits n + 1)))
          = (partSize Δ n u * partSize Δ n v) * (2 * (vertWordBits n + 1)) := by ring
        _ ≤ n ^ 2 * (2 * (vertWordBits n + 1)) := Nat.mul_le_mul_right _ hnuv
        _ = 2 * n ^ 2 * (vertWordBits n + 1) := by ring
    nlinarith
  linarith

lemma eval_edgeUnhashedCircuit_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {u v : V} (huv : G.Adj u v)
    (X : HostGraph G Δ n) :
    ValidSubtree X (singleEdgeSubgraph G huv) (vertWordBits n) (fun _ => none)
      [u, v] [partSize Δ n u, partSize Δ n v]
      (ac0Eval (edgeUnhashedCircuit Δ n huv) (encodeHostGraph Δ n X)) := by
  let w := vertWordBits n
  let nu := partSize Δ n u
  let nv := partSize Δ n v
  let t := ac0Eval (edgeUnhashedCircuit Δ n huv) (encodeHostGraph Δ n X)
  let H := singleEdgeSubgraph G huv
  have hroot_eq : ∀ c : Fin (w + 1), treeRootWord t c =
      (decide (∃ x : Fin nu, ∃ y : Fin nv,
        X (edgeSlotOfPair Δ n huv x y) = true) && encodeNatWord w 0 c) := by
    intro c
    change t (Fin.cast (treeBits_pair w nu nv) (Fin.castAdd (nu * (w + 1 + nv * (w + 1))) c)) = _
    dsimp only [t, edgeUnhashedCircuit]
    rw [eval_castCircuit]
    have hc_self : Fin.cast (treeBits_pair w nu nv).symm
        (Fin.cast (treeBits_pair w nu nv) (Fin.castAdd (nu * (w + 1 + nv * (w + 1))) c)) =
        Fin.castAdd (nu * (w + 1 + nv * (w + 1))) c := by
      ext; rfl
    rw [hc_self]
    rw [ac0Eval_eq]
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_comp, Circuit.eval_append]
    change ac0Eval (maskBitsCircuit (w + 1))
      (Fin.append (ac0Eval (orCircuit _) (encodeHostGraph Δ n X))
        (ac0Eval (constBitsCircuit _ _ _) (encodeHostGraph Δ n X))) c = _
    rw [show ac0Eval (orCircuit _) (encodeHostGraph Δ n X) =
        fun _ : Fin 1 => ac0Eval (orCircuit _) (encodeHostGraph Δ n X) 0 from
      funext fun idx => by rw [Fin.eq_zero idx],
      eval_maskBitsCircuit, eval_orCircuit, eval_constBitsCircuit]
    congr 1
    simp only [encodeHostGraph, Equiv.symm_apply_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨idx, hidx⟩; exact ⟨_, _, hidx⟩
    · rintro ⟨x, y, hxy⟩; exact ⟨finProdFinEquiv (x, y), by simpa using hxy⟩
  have hsub_root : ∀ (x : Fin nu) (c : Fin (w + 1)),
      treeRootWord (treeChild t x) c =
        (decide (∃ y : Fin nv, X (edgeSlotOfPair Δ n huv x y) = true) &&
          encodeNatWord w x.val c) := by
    intro x c
    change t (Fin.cast (treeBits_pair w nu nv)
      (Fin.natAdd (w + 1) (finProdFinEquiv (x, Fin.castAdd (nv * (w + 1)) c)))) = _
    dsimp only [t, edgeUnhashedCircuit]
    rw [eval_castCircuit]
    have hc_self : Fin.cast (treeBits_pair w nu nv).symm (Fin.cast (treeBits_pair w nu nv)
        (Fin.natAdd (w + 1) (finProdFinEquiv (x, Fin.castAdd (nv * (w + 1)) c)))) =
        Fin.natAdd (w + 1) (finProdFinEquiv (x, Fin.castAdd (nv * (w + 1)) c)) := by
      ext; rfl
    rw [hc_self]
    rw [ac0Eval_eq]
    rw [Circuit.eval_append, Fin.append_right]
    change ac0Eval (stackCircuits (p := w + 1 + nv * (w + 1)) _) (encodeHostGraph Δ n X)
      (finProdFinEquiv (x, Fin.castAdd (nv * (w + 1)) c)) = _
    rw [eval_stackCircuits]
    rw [ac0Eval_eq]
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_comp, Circuit.eval_append]
    change ac0Eval (maskBitsCircuit (w + 1))
      (Fin.append (ac0Eval (orCircuit _) (encodeHostGraph Δ n X))
        (ac0Eval (constBitsCircuit _ _ _) (encodeHostGraph Δ n X))) c = _
    rw [show ac0Eval (orCircuit _) (encodeHostGraph Δ n X) =
        fun _ : Fin 1 => ac0Eval (orCircuit _) (encodeHostGraph Δ n X) 0 from
      funext fun idx => by rw [Fin.eq_zero idx],
      eval_maskBitsCircuit, eval_orCircuit, eval_constBitsCircuit]
    simp [encodeHostGraph]; rfl
  have hleaf_eq : ∀ (x : Fin nu) (y : Fin nv) (c : Fin (w + 1)),
      treeChild (treeChild t x) y c =
        (X (edgeSlotOfPair Δ n huv x y) && encodeNatWord w y.val c) := by
    intro x y c
    change t (Fin.cast (treeBits_pair w nu nv)
      (Fin.natAdd (w + 1) (finProdFinEquiv (x, Fin.natAdd (w + 1) (finProdFinEquiv (y, c)))))) = _
    dsimp only [t, edgeUnhashedCircuit]
    rw [eval_castCircuit]
    have hc_self : Fin.cast (treeBits_pair w nu nv).symm (Fin.cast (treeBits_pair w nu nv)
        (Fin.natAdd (w + 1) (finProdFinEquiv (x, Fin.natAdd (w + 1) (finProdFinEquiv (y, c)))))) =
        Fin.natAdd (w + 1) (finProdFinEquiv (x, Fin.natAdd (w + 1) (finProdFinEquiv (y, c)))) := by
      ext; rfl
    rw [hc_self]
    rw [ac0Eval_eq]
    rw [Circuit.eval_append, Fin.append_right]
    change ac0Eval (stackCircuits (p := w + 1 + nv * (w + 1)) _) (encodeHostGraph Δ n X)
      (finProdFinEquiv (x, Fin.natAdd (w + 1) (finProdFinEquiv (y, c)))) = _
    rw [eval_stackCircuits]
    rw [ac0Eval_eq]
    rw [Circuit.eval_append, Fin.append_right]
    change ac0Eval (stackCircuits (p := w + 1) _) (encodeHostGraph Δ n X)
      (finProdFinEquiv (y, c)) = _
    rw [eval_stackCircuits]
    rw [ac0Eval_eq]
    rw [Circuit.eval_comp, Circuit.eval_append]
    change ac0Eval (maskBitsCircuit (w + 1))
      (Fin.append (Circuit.eval (Circuit.wiring Unbounded.signature _)
          Unbounded.interpretation (encodeHostGraph Δ n X))
        (ac0Eval (constBitsCircuit _ _ _) (encodeHostGraph Δ n X))) c = _
    rw [show Circuit.eval (Circuit.wiring Unbounded.signature _)
          Unbounded.interpretation (encodeHostGraph Δ n X) =
        fun _ : Fin 1 => encodeHostGraph Δ n X (Fintype.equivFin (EdgeSlot G Δ n)
          (edgeSlotOfPair Δ n huv x y)) from
      funext fun idx => by rw [Circuit.eval_wiring]; rfl,
      eval_maskBitsCircuit, eval_constBitsCircuit]
    simp [encodeHostGraph]; rfl
  have hext_u : ∀ x : Fin (partSize Δ n u),
      ExtendsTo X H (Function.update (fun _ => none) u (some x)) ↔
        ∃ y : Fin (partSize Δ n v), X (edgeSlotOfPair Δ n huv x y) = true := by
    intro x
    constructor
    · rintro ⟨φ, hφ, hagree⟩
      have hvV : v ∈ H.verts := by simp [H]
      let y := φ ⟨v, mem_subgraphVertsFinset.mpr hvV⟩
      refine ⟨y, (extendsTo_singleEdge_iff_slot X huv x y).mp ⟨φ, hφ, fun z hz w' hr => ?_⟩⟩
      by_cases hzv : z = v
      · subst hzv; simp only [Function.update_self, Option.some.injEq] at hr; subst hr; rfl
      · rw [Function.update_of_ne hzv] at hr; exact hagree z hz w' hr
    · rintro ⟨y, hy⟩
      exact extendsTo_of_update (by simp [huv.ne.symm])
        ((extendsTo_singleEdge_iff_slot X huv x y).mpr hy)
  have hext_none : ExtendsTo X H (fun _ => none) ↔
      ∃ x : Fin (partSize Δ n u), ∃ y : Fin (partSize Δ n v),
        X (edgeSlotOfPair Δ n huv x y) = true := by
    constructor
    · rintro ⟨φ, hφ, _⟩
      have huV : u ∈ H.verts := by simp [H]
      let x := φ ⟨u, mem_subgraphVertsFinset.mpr huV⟩
      refine ⟨x, (hext_u x).mp ⟨φ, hφ, fun z hz w' hr => ?_⟩⟩
      by_cases hzu : z = u
      · subst hzu; simp only [Function.update_self, Option.some.injEq] at hr; subst hr; rfl
      · rw [Function.update_of_ne hzu] at hr; cases hr
    · rintro ⟨x, y, hxy⟩
      exact extendsTo_of_update rfl ((hext_u x).mpr ⟨y, hxy⟩)
  have hok_leaf : ∀ x y, WordOK (treeChild (treeChild t x) y) := by
    intro x y h0 c
    have h0' := hleaf_eq x y 0
    simp only [encodeNatWord_zero, Bool.and_true] at h0'
    rw [hleaf_eq x y c, ← h0', h0]; rfl
  have hok_sub : ∀ x, TreeOK w [partSize Δ n v] (treeChild t x) := by
    intro x
    refine ⟨fun h0 c => ?_, fun y => hok_leaf x y, fun h0 idx => ?_⟩
    · have h0' := hsub_root x 0
      simp only [encodeNatWord_zero, Bool.and_true] at h0'
      rw [hsub_root x c, ← h0', h0]; rfl
    · have h0' := hsub_root x 0
      simp only [encodeNatWord_zero, Bool.and_true] at h0'
      have hno : ∀ y, X (edgeSlotOfPair Δ n huv x y) = false := by
        intro y
        have hdf : decide (∃ y', X (edgeSlotOfPair Δ n huv x y') = true) = false :=
          h0'.symm.trans h0
        rw [decide_eq_false_iff_not] at hdf
        exact Bool.eq_false_iff.mpr fun h => hdf ⟨y, h⟩
      refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
      · change treeRootWord (treeChild t x) c = false
        rw [hsub_root x c, ← h0', h0]; rfl
      · obtain ⟨⟨y, c⟩, rfl⟩ := finProdFinEquiv.surjective p
        change treeChild (treeChild t x) y c = false
        rw [hleaf_eq x y c, hno y]; rfl
  have hok_t : TreeOK w [partSize Δ n u, partSize Δ n v] t := by
    refine ⟨fun h0 c => ?_, hok_sub, fun h0 idx => ?_⟩
    · have h0' := hroot_eq 0
      simp only [encodeNatWord_zero, Bool.and_true] at h0'
      rw [hroot_eq c, ← h0', h0]; rfl
    · have h0' := hroot_eq 0
      simp only [encodeNatWord_zero, Bool.and_true] at h0'
      have hno : ∀ x y, X (edgeSlotOfPair Δ n huv x y) = false := by
        intro x y
        have hdf : decide (∃ x' y', X (edgeSlotOfPair Δ n huv x' y') = true) = false :=
          h0'.symm.trans h0
        rw [decide_eq_false_iff_not] at hdf
        exact Bool.eq_false_iff.mpr fun h => hdf ⟨x, y, h⟩
      refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
      · change treeRootWord t c = false
        rw [hroot_eq c, ← h0', h0]; rfl
      · obtain ⟨⟨x, k⟩, rfl⟩ := finProdFinEquiv.surjective p
        change treeChild t x k = false
        refine (hok_sub x).2.2 ?_ k
        rw [hsub_root x 0, encodeNatWord_zero, Bool.and_true, decide_eq_false_iff_not]
        rintro ⟨y, hy⟩; rw [hno x y] at hy; exact Bool.noConfusion hy
  refine ⟨hok_t, ?_, ?_, ?_, ?_⟩
  · rw [hroot_eq 0, encodeNatWord_zero, Bool.and_true, decide_eq_true_iff, hext_none]
  · intro x hx
    have hx' : decide (∃ y, X (edgeSlotOfPair Δ n huv x y) = true) = true := by
      have h0 := hsub_root x 0
      simp only [encodeNatWord_zero, Bool.and_true] at h0
      exact h0.symm.trans hx
    refine ⟨x, funext fun c => by rw [hsub_root x c, hx', Bool.true_and], hok_sub x, ?_, ?_, ?_, ?_⟩
    · rw [hsub_root x 0, encodeNatWord_zero, Bool.and_true, decide_eq_true_iff, hext_u x]
    · intro y hy
      have hy' : X (edgeSlotOfPair Δ n huv x y) = true := by
        have h0 := hleaf_eq x y 0
        simp only [encodeNatWord_zero, Bool.and_true] at h0
        exact h0.symm.trans hy
      refine ⟨y, funext fun c => by
        change treeChild (treeChild t x) y c = encodeNatWord w y.val c
        rw [hleaf_eq x y c, hy', Bool.true_and], hok_leaf x y, ?_⟩
      change treeChild (treeChild t x) y ⟨0, treeBits_pos w []⟩ = true ↔ _
      rw [show (⟨0, treeBits_pos w []⟩ : Fin (treeBits w [])) = (0 : Fin (w + 1)) from rfl,
        hleaf_eq x y 0, encodeNatWord_zero, Bool.and_true, extendsTo_singleEdge_iff_slot]
    · intro y₁ y₂ hy₁ hy₂ hEq
      have h1' : X (edgeSlotOfPair Δ n huv x y₁) = true := by
        have h0 := hleaf_eq x y₁ 0; simp only [encodeNatWord_zero, Bool.and_true] at h0
        exact h0.symm.trans hy₁
      have h2' : X (edgeSlotOfPair Δ n huv x y₂) = true := by
        have h0 := hleaf_eq x y₂ 0; simp only [encodeNatWord_zero, Bool.and_true] at h0
        exact h0.symm.trans hy₂
      have henc : encodeNatWord w y₁.val = encodeNatWord w y₂.val := by
        funext c
        have hc := congrFun hEq c
        change treeChild (treeChild t x) y₁ c = treeChild (treeChild t x) y₂ c at hc
        simpa [hleaf_eq, h1', h2'] using hc
      exact Fin.ext (encodeNatWord_inj
        (partSize_lt_two_pow_vertWordBits Δ hn v y₁)
        (partSize_lt_two_pow_vertWordBits Δ hn v y₂) henc)
    · intro y hy
      have hy' : X (edgeSlotOfPair Δ n huv x y) = true :=
        (extendsTo_singleEdge_iff_slot X huv x y).mp hy
      have hb0 : treeChild (treeChild t x) y ⟨0, treeBits_pos w []⟩ = true := by
        rw [show (⟨0, treeBits_pos w []⟩ : Fin (treeBits w [])) = (0 : Fin (w + 1)) from rfl,
          hleaf_eq x y 0, hy', encodeNatWord_zero]; rfl
      refine ⟨y, hb0, funext fun c => ?_⟩
      change treeChild (treeChild t x) y c = encodeNatWord w y.val c
      rw [hleaf_eq x y c, hy', Bool.true_and]
  · intro x₁ x₂ hx₁ hx₂ hEq
    have h1' : decide (∃ y, X (edgeSlotOfPair Δ n huv x₁ y) = true) = true := by
      have h0 := hsub_root x₁ 0; simp only [encodeNatWord_zero, Bool.and_true] at h0
      exact h0.symm.trans hx₁
    have h2' : decide (∃ y, X (edgeSlotOfPair Δ n huv x₂ y) = true) = true := by
      have h0 := hsub_root x₂ 0; simp only [encodeNatWord_zero, Bool.and_true] at h0
      exact h0.symm.trans hx₂
    have henc : encodeNatWord w x₁.val = encodeNatWord w x₂.val := by
      funext c
      have hc := congrFun hEq c
      change treeRootWord (treeChild t x₁) c = treeRootWord (treeChild t x₂) c at hc
      rw [hsub_root x₁ c, hsub_root x₂ c, h1', h2', Bool.true_and, Bool.true_and] at hc
      exact hc
    exact Fin.ext (encodeNatWord_inj
      (partSize_lt_two_pow_vertWordBits Δ hn u x₁)
      (partSize_lt_two_pow_vertWordBits Δ hn u x₂) henc)
  · intro x hx
    have hx' : decide (∃ y, X (edgeSlotOfPair Δ n huv x y) = true) = true :=
      decide_eq_true ((hext_u x).mp hx)
    refine ⟨x, ?_, funext fun c => by rw [hsub_root x c, hx', Bool.true_and]⟩
    rw [← treeRootWord_bit0 (t := treeChild t x), hsub_root x 0, hx', encodeNatWord_zero]; rfl

/-- **Randomized AC⁰ circuit for a single edge `singleEdgeSubgraph G huv` (`π = [u, v]`)**:
1. Build unhashed depth-2 tree (`depth ≤ 2`, `wires ≤ 10 n^2 (w+1)`),
2. Hash level 0 (`partSize u → branchWidth 0`, `depth ≤ 6`),
3. Hash level 1 in parallel across all `branchWidth 0` children (`partSize v → branchWidth 1`,
   `depth ≤ 6`). -/
noncomputable def edgeTreeRand {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) {u v : V} (huv : G.Adj u v) :
    RandAC0 (Fintype.card (EdgeSlot G Δ n))
      (treeBits (vertWordBits n) (treeShape Δ n (singleEdgeSubgraph G huv) [u, v])) :=
  let w := vertWordBits n
  let H := singleEdgeSubgraph G huv
  let π : List V := [u, v]
  let m₀ := branchCap Δ n H π ⟨0, by simp [π]⟩
  let m₁ := branchCap Δ n H π ⟨1, by simp [π]⟩
  let r := rLog n
  have hm₀ : 0 < m₀ := one_le_branchCap Δ n H π ⟨0, by simp [π]⟩
  have hm₁ : 0 < m₁ := one_le_branchCap Δ n H π ⟨1, by simp [π]⟩
  have hr : 1 ≤ r := one_le_rLog n
  let s0 := RandAC0.det (edgeUnhashedCircuit Δ n huv)
  let s1 := RandAC0.hashChildren w (partSize Δ n u) m₀ r [partSize Δ n v] hm₀ hr
  let s2 := (RandAC0.hashChildren w (partSize Δ n v) m₁ r [] hm₁ hr).mapAtDepth
    w 1 [m₀ * hashBuckets r, partSize Δ n v] [m₁ * hashBuckets r]
  have hshape : [m₀ * hashBuckets r] ++ [m₁ * hashBuckets r] = treeShape Δ n H π := by
    rw [treeShape_eq]
    simp [branchWidth_eq, m₀, m₁, r, π, List.ofFn_succ]
  have hshape_bits : treeBits w (List.take 1 [m₀ * hashBuckets r, partSize Δ n v] ++
      [m₁ * hashBuckets r]) = treeBits w (treeShape Δ n H π) := by
    simp only [List.take_succ_cons, List.take_zero, hshape]
  (s2.comp (s1.comp s0)).cast rfl hshape_bits

lemma edgeTreeRand_depth_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) {u v : V} (huv : G.Adj u v)
    (ω : (edgeTreeRand Δ n huv).Ω) :
    ((edgeTreeRand Δ n huv).circ ω).depth ≤ 14 := by
  change (castCircuit rfl _ _).depth ≤ 14
  rw [depth_castCircuit]
  refine RandAC0.comp_depth_le _ _ (D₁ := 8) (D₂ := 6) ?_ ?_ ω
  · intro ω₁
    refine RandAC0.comp_depth_le _ _ (D₁ := 2) (D₂ := 6) ?_ ?_ ω₁
    · intro _; exact depth_edgeUnhashedCircuit_le Δ n huv
    · intro ω₂; exact RandAC0.hashChildren_depth_le _ _ _ _ _ _ _ ω₂
  · intro ω₂
    exact RandAC0.mapAtDepth_depth_le _ _ _ _ _
      (fun ω' => RandAC0.hashChildren_depth_le _ _ _ _ _ _ _ ω') ω₂

lemma edgeTreeRand_wireCount_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {u v : V} (huv : G.Adj u v)
    (ω : (edgeTreeRand Δ n huv).Ω) :
    (wireCount ((edgeTreeRand Δ n huv).circ ω) : ℝ) ≤
      (100000 : ℝ) * (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 5) *
        ((vertWordBits n + 1 : ℕ) : ℝ) * (n : ℝ) ^ (Δ.delta (singleEdgeSubgraph G huv) + 2) := by
  let w := vertWordBits n
  let H := singleEdgeSubgraph G huv
  let π : List V := [u, v]
  have hπ : IsVertOrdering H π := ⟨by simp [π, huv.ne], fun z => by simp [π, H]⟩
  let m₀ := branchCap Δ n H π ⟨0, by simp [π]⟩
  let m₁ := branchCap Δ n H π ⟨1, by simp [π]⟩
  let r := rLog n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast one_le_rLog n
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hw1 : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w + 1)
  have hΔ_nn : 0 ≤ Δ.delta H := Δ.delta_nonneg' H
  have hm₀_le : (m₀ : ℝ) ≤ 2 * goodBound G n * (n : ℝ) := by
    have h1 := branchCap_le_real Δ n hn hπ ⟨0, by simp [π]⟩
    have hφ1 := (lemma_6_12 Δ hπ ⟨0, by simp [π]⟩).2
    have hrp : (n : ℝ) ^ (phiExp Δ H π ⟨0, by simp [π]⟩) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hφ1).trans_eq (Real.rpow_one _)
    nlinarith
  have hm₀_delta : (m₀ : ℝ) ≤ 2 * goodBound G n * (n : ℝ) ^ (Δ.delta H) := by
    have h1 := branchCap_le_real Δ n hn hπ ⟨0, by simp [π]⟩
    have hφ : phiExp Δ H π ⟨0, by simp [π]⟩ ≤ Δ.delta H := by
      simpa using sum_phiExp_take_le Δ hπ 1 (by simp [π])
    have hrp : (n : ℝ) ^ (phiExp Δ H π ⟨0, by simp [π]⟩) ≤ (n : ℝ) ^ (Δ.delta H) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hφ
    nlinarith
  have hm₁_le : (m₁ : ℝ) ≤ 2 * goodBound G n * (n : ℝ) := by
    have h1 := branchCap_le_real Δ n hn hπ ⟨1, by simp [π]⟩
    have hφ1 := (lemma_6_12 Δ hπ ⟨1, by simp [π]⟩).2
    have hrp : (n : ℝ) ^ (phiExp Δ H π ⟨1, by simp [π]⟩) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hφ1).trans_eq (Real.rpow_one _)
    nlinarith
  have hnu : (partSize Δ n u : ℝ) ≤ (n : ℝ) := by exact_mod_cast partSize_le_n Δ hn u
  have hnv : (partSize Δ n v : ℝ) ≤ (n : ℝ) := by exact_mod_cast partSize_le_n Δ hn v
  have hwc_nat :
      wireCount ((edgeTreeRand Δ n huv).circ ω) ≤
        10 * n ^ 2 * (w + 1) +
        200 * r ^ 3 * (partSize Δ n u + m₀) *
          (partSize Δ n u + ((w + 1) + partSize Δ n v * (w + 1)) + 1) +
        (m₀ * hashBuckets r) *
          (200 * r ^ 3 * (partSize Δ n v + m₁) * (partSize Δ n v + (w + 1) + 1)) := by
    change wireCount (castCircuit rfl _ _) ≤ _
    rw [wireCount_castCircuit]
    refine RandAC0.comp_wireCount_le
      ((RandAC0.hashChildren w (partSize Δ n v) m₁ r [] (one_le_branchCap _ _ _ _ _)
        (one_le_rLog n)).mapAtDepth w 1 [m₀ * hashBuckets r, partSize Δ n v] [m₁ * hashBuckets r])
      ((RandAC0.hashChildren w (partSize Δ n u) m₀ r [partSize Δ n v]
        (one_le_branchCap _ _ _ _ _) (one_le_rLog n)).comp
          (RandAC0.det (edgeUnhashedCircuit Δ n huv)))
      (W₁ := 10 * n ^ 2 * (w + 1) +
        200 * r ^ 3 * (partSize Δ n u + m₀) *
          (partSize Δ n u + ((w + 1) + partSize Δ n v * (w + 1)) + 1))
      (W₂ := (m₀ * hashBuckets r) *
        (200 * r ^ 3 * (partSize Δ n v + m₁) * (partSize Δ n v + (w + 1) + 1)))
      (fun ω₁ => RandAC0.comp_wireCount_le _ _
        (fun _ => wireCount_edgeUnhashedCircuit_le Δ n hn huv)
        (fun ω₂ => by
          have h := RandAC0.hashChildren_wireCount_le w (partSize Δ n u) m₀ r [partSize Δ n v]
            (one_le_branchCap _ _ _ _ _) (one_le_rLog n) ω₂
          simpa using h) ω₁)
      (fun ω₂ => by
        have h := RandAC0.mapAtDepth_wireCount_le w 1 [m₀ * hashBuckets r, partSize Δ n v]
          [m₁ * hashBuckets r] _
          (fun ω' => RandAC0.hashChildren_wireCount_le w (partSize Δ n v) m₁ r []
            (one_le_branchCap _ _ _ _ _) (one_le_rLog n) ω') ω₂
        simpa using h) ω
  have hwcR : (wireCount ((edgeTreeRand Δ n huv).circ ω) : ℝ) ≤
      10 * (n : ℝ) ^ 2 * ((w + 1 : ℕ) : ℝ) +
      200 * (r : ℝ) ^ 3 * ((partSize Δ n u : ℝ) + (m₀ : ℝ)) *
        ((partSize Δ n u : ℝ) +
          (((w + 1 : ℕ) : ℝ) + (partSize Δ n v : ℝ) * ((w + 1 : ℕ) : ℝ)) + 1) +
      ((m₀ : ℝ) * (8 * (r : ℝ) ^ 2)) *
        (200 * (r : ℝ) ^ 3 * ((partSize Δ n v : ℝ) + (m₁ : ℝ)) *
          ((partSize Δ n v : ℝ) + ((w + 1 : ℕ) : ℝ) + 1)) := by
    have h0 := (Nat.cast_le (α := ℝ)).mpr hwc_nat
    rw [hashBuckets_eq] at h0
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h0
  have h1 : (partSize Δ n u : ℝ) + (m₀ : ℝ) ≤ 3 * goodBound G n * (n : ℝ) := by nlinarith
  have h2 : (partSize Δ n u : ℝ) +
      (((w + 1 : ℕ) : ℝ) + (partSize Δ n v : ℝ) * ((w + 1 : ℕ) : ℝ)) + 1 ≤
      4 * ((w + 1 : ℕ) : ℝ) * (n : ℝ) := by nlinarith
  have h3 : (partSize Δ n v : ℝ) + (m₁ : ℝ) ≤ 3 * goodBound G n * (n : ℝ) := by nlinarith
  have h4 : (partSize Δ n v : ℝ) + ((w + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((w + 1 : ℕ) : ℝ) * (n : ℝ) := by
    nlinarith
  have hr5 : (1 : ℝ) ≤ (r : ℝ) ^ 5 := one_le_pow₀ hr1
  have hr35 : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 5 := by
    calc (r : ℝ) ^ 3 = (r : ℝ) ^ 3 * 1 := by ring
      _ ≤ (r : ℝ) ^ 3 * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1) (by positivity)
      _ = (r : ℝ) ^ 5 := by ring
  have hgb2 : (1 : ℝ) ≤ (goodBound G n) ^ 2 := one_le_pow₀ hgb1
  have hgb12 : goodBound G n ≤ (goodBound G n) ^ 2 := by
    calc goodBound G n = goodBound G n * 1 := by ring
      _ ≤ goodBound G n * goodBound G n := mul_le_mul_of_nonneg_left hgb1 (by positivity)
      _ = (goodBound G n) ^ 2 := by ring
  have hn2_delta : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (Δ.delta H + 2) := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have hmul_pow : (n : ℝ) ^ (Δ.delta H) * (n : ℝ) ^ 2 = (n : ℝ) ^ (Δ.delta H + 2) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
  have htermA : 10 * (n : ℝ) ^ 2 * ((w + 1 : ℕ) : ℝ) ≤
      10 * (goodBound G n) ^ 2 * (r : ℝ) ^ 5 * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ (Δ.delta H + 2) := by
    have hprod : (1 : ℝ) ≤ (goodBound G n) ^ 2 * (r : ℝ) ^ 5 :=
      one_le_mul_of_one_le_of_one_le hgb2 hr5
    calc 10 * (n : ℝ) ^ 2 * ((w + 1 : ℕ) : ℝ)
        = 10 * 1 * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by ring
      _ ≤ 10 * ((goodBound G n) ^ 2 * (r : ℝ) ^ 5) * ((w + 1 : ℕ) : ℝ) *
            (n : ℝ) ^ (Δ.delta H + 2) := by gcongr
      _ = _ := by ring
  have htermB : 200 * (r : ℝ) ^ 3 * ((partSize Δ n u : ℝ) + (m₀ : ℝ)) *
        ((partSize Δ n u : ℝ) +
          (((w + 1 : ℕ) : ℝ) + (partSize Δ n v : ℝ) * ((w + 1 : ℕ) : ℝ)) + 1) ≤
      2400 * (goodBound G n) ^ 2 * (r : ℝ) ^ 5 * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ (Δ.delta H + 2) := by
    have hprod1 : ((partSize Δ n u : ℝ) + (m₀ : ℝ)) *
        ((partSize Δ n u : ℝ) +
          (((w + 1 : ℕ) : ℝ) + (partSize Δ n v : ℝ) * ((w + 1 : ℕ) : ℝ)) + 1) ≤
        12 * goodBound G n * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
      calc ((partSize Δ n u : ℝ) + (m₀ : ℝ)) * _
          ≤ (3 * goodBound G n * (n : ℝ)) * (4 * ((w + 1 : ℕ) : ℝ) * (n : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 12 * goodBound G n * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by ring
    calc 200 * (r : ℝ) ^ 3 * ((partSize Δ n u : ℝ) + (m₀ : ℝ)) * _
        = 200 * (r : ℝ) ^ 3 * (((partSize Δ n u : ℝ) + (m₀ : ℝ)) * _) := by ring
      _ ≤ 200 * (r : ℝ) ^ 5 * (12 * goodBound G n * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr35 (by norm_num)) hprod1
            (by positivity) (by positivity)
      _ ≤ 200 * (r : ℝ) ^ 5 *
            (12 * (goodBound G n) ^ 2 * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ (Δ.delta H + 2)) := by
          gcongr
      _ = 2400 * (goodBound G n) ^ 2 * (r : ℝ) ^ 5 * ((w + 1 : ℕ) : ℝ) *
            (n : ℝ) ^ (Δ.delta H + 2) := by ring
  have htermC : ((m₀ : ℝ) * (8 * (r : ℝ) ^ 2)) *
        (200 * (r : ℝ) ^ 3 * ((partSize Δ n v : ℝ) + (m₁ : ℝ)) *
          ((partSize Δ n v : ℝ) + ((w + 1 : ℕ) : ℝ) + 1)) ≤
      28800 * (goodBound G n) ^ 2 * (r : ℝ) ^ 5 * ((w + 1 : ℕ) : ℝ) *
        (n : ℝ) ^ (Δ.delta H + 2) := by
    have hprod2 : ((partSize Δ n v : ℝ) + (m₁ : ℝ)) *
        ((partSize Δ n v : ℝ) + ((w + 1 : ℕ) : ℝ) + 1) ≤
        9 * goodBound G n * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
      calc ((partSize Δ n v : ℝ) + (m₁ : ℝ)) * _
          ≤ (3 * goodBound G n * (n : ℝ)) * (3 * ((w + 1 : ℕ) : ℝ) * (n : ℝ)) :=
            mul_le_mul h3 h4 (by positivity) (by positivity)
        _ = 9 * goodBound G n * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by ring
    calc ((m₀ : ℝ) * (8 * (r : ℝ) ^ 2)) *
          (200 * (r : ℝ) ^ 3 * ((partSize Δ n v : ℝ) + (m₁ : ℝ)) *
            ((partSize Δ n v : ℝ) + ((w + 1 : ℕ) : ℝ) + 1))
        = 1600 * (r : ℝ) ^ 5 * ((m₀ : ℝ) * (((partSize Δ n v : ℝ) + (m₁ : ℝ)) * _)) := by ring
      _ ≤ 1600 * (r : ℝ) ^ 5 * ((2 * goodBound G n * (n : ℝ) ^ (Δ.delta H)) *
            (9 * goodBound G n * ((w + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hm₀_delta hprod2 (by positivity) (by positivity))
            (by positivity)
      _ = 28800 * (goodBound G n) ^ 2 * (r : ℝ) ^ 5 * ((w + 1 : ℕ) : ℝ) *
            ((n : ℝ) ^ (Δ.delta H) * (n : ℝ) ^ 2) := by ring
      _ = 28800 * (goodBound G n) ^ 2 * (r : ℝ) ^ 5 * ((w + 1 : ℕ) : ℝ) *
            (n : ℝ) ^ (Δ.delta H + 2) := by rw [hmul_pow]
  have hnn : (0 : ℝ) ≤ (goodBound G n) ^ 2 * (r : ℝ) ^ 5 * ((w + 1 : ℕ) : ℝ) *
      (n : ℝ) ^ (Δ.delta H + 2) := by positivity
  linarith

/-- Failure probability of `edgeTreeRand` on any `goodBound G n`-good host graph `X` is at most
`120 * (goodBound G n)^2 * (rLog n)^2 * n^2 * (1/2)^{rLog n}`. -/
theorem edgeTreeRand_failProb_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {u v : V} (huv : G.Adj u v)
    (X : HostGraph G Δ n) (hGood : IsGoodGraph Δ n (goodBound G n) X) :
    (edgeTreeRand Δ n huv).failProb (encodeHostGraph Δ n X)
      (ValidTree X (singleEdgeSubgraph G huv) [u, v]) ≤
    (120 : ℝ) * (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 2) * (n : ℝ) ^ 2 *
      (1 / 2 : ℝ) ^ (rLog n) := by
  classical
  let w := vertWordBits n
  let H := singleEdgeSubgraph G huv
  let π : List V := [u, v]
  have hπ : IsVertOrdering H π := ⟨by simp [π, huv.ne], fun z => by simp [π, H]⟩
  let m₀ := branchCap Δ n H π ⟨0, by simp [π]⟩
  let m₁ := branchCap Δ n H π ⟨1, by simp [π]⟩
  let r := rLog n
  have hm₀ : 0 < m₀ := one_le_branchCap Δ n H π ⟨0, by simp [π]⟩
  have hm₁ : 0 < m₁ := one_le_branchCap Δ n H π ⟨1, by simp [π]⟩
  have hr : 1 ≤ r := one_le_rLog n
  let s0 := RandAC0.det (edgeUnhashedCircuit Δ n huv)
  let s1 := RandAC0.hashChildren w (partSize Δ n u) m₀ r [partSize Δ n v] hm₀ hr
  let s2 := (RandAC0.hashChildren w (partSize Δ n v) m₁ r [] hm₁ hr).mapAtDepth
    w 1 [m₀ * hashBuckets r, partSize Δ n v] [m₁ * hashBuckets r]
  have hshape : List.take 1 [m₀ * hashBuckets r, partSize Δ n v] ++ [m₁ * hashBuckets r] =
      treeShape Δ n H π := by
    rw [treeShape_eq]
    simp [branchWidth_eq, m₀, m₁, r, π, List.ofFn_succ]
  have hcast :
      (edgeTreeRand Δ n huv).failProb (encodeHostGraph Δ n X) (ValidTree X H π) =
      (s2.comp (s1.comp s0)).failProb (encodeHostGraph Δ n X)
        (ValidSubtree X H w (fun _ => none) π
          (List.take 1 [m₀ * hashBuckets r, partSize Δ n v] ++ [m₁ * hashBuckets r])) := by
    have htr : ∀ (sh₁ sh₂ : List ℕ) (hsh : sh₁ = sh₂) (u : Fin (treeBits w sh₁) → Bool),
        ValidSubtree X H w (fun _ => none) π sh₂
          (fun idx => u (Fin.cast (congrArg (treeBits w) hsh).symm idx)) ↔
        ValidSubtree X H w (fun _ => none) π sh₁ u := by
      rintro sh₁ _ rfl u; rfl
    change ∑ ω, (if ValidTree X H π (ac0Eval (castCircuit rfl (congrArg (treeBits w) hshape)
        ((s2.comp (s1.comp s0)).circ ω)) (encodeHostGraph Δ n X)) then (0 : ℝ)
        else ((s2.comp (s1.comp s0)).μ ω).toReal) = _
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : ValidTree X H π (ac0Eval (castCircuit rfl (congrArg (treeBits w) hshape)
        ((s2.comp (s1.comp s0)).circ ω)) (encodeHostGraph Δ n X)) ↔
        ValidSubtree X H w (fun _ => none) π
          (List.take 1 [m₀ * hashBuckets r, partSize Δ n v] ++ [m₁ * hashBuckets r])
          (ac0Eval ((s2.comp (s1.comp s0)).circ ω) (encodeHostGraph Δ n X)) := by
      rw [validTree_iff]
      have hce : ac0Eval (castCircuit rfl (congrArg (treeBits w) hshape)
          ((s2.comp (s1.comp s0)).circ ω)) (encodeHostGraph Δ n X) =
          fun idx => ac0Eval ((s2.comp (s1.comp s0)).circ ω) (encodeHostGraph Δ n X)
            (Fin.cast (congrArg (treeBits w) hshape).symm idx) := by
        funext idx; rw [eval_castCircuit]; rfl
      rw [hce]
      exact htr _ _ hshape _
    rw [if_congr hiff rfl rfl]
  rw [hcast]
  have h0_err : s0.failProb (encodeHostGraph Δ n X)
      (ValidSubtree X H w (fun _ => none) π [partSize Δ n u, partSize Δ n v]) ≤ 0 :=
    (RandAC0.det_failProb _ _ _ (eval_edgeUnhashedCircuit_valid Δ n hn huv X)).le
  have h1_err : ∀ y, ValidSubtree X H w (fun _ => none) π [partSize Δ n u, partSize Δ n v] y →
      s1.failProb y (ValidSubtree X H w (fun _ => none) π [m₀ * hashBuckets r, partSize Δ n v]) ≤
        3 * (m₀ : ℝ) * (1 / 2 : ℝ) ^ r := by
    intro y hy
    have hcard : (Finset.univ.filter fun i : Fin (partSize Δ n u) =>
        treeChild y i ⟨0, treeBits_pos w [partSize Δ n v]⟩ = true).card ≤ m₀ :=
      (validSubtree_card_children_le hy).trans
        (card_extending_le_branchCap hGood hπ (d := 0) (by simp [π]) (fun z => by simp))
    refine (RandAC0.failProb_mono s1 y fun t' ht' => ?_).trans
      (RandAC0.hashChildren_failProb_le hm₀ hr y hy.1 hcard)
    rcases ht' with ⟨hok', hroot, loc, _, hval, hsurj⟩
    exact validSubtree_of_hashChildren hy hok' hroot loc hval hsurj
  have h2_err : ∀ y,
      ValidSubtree X H w (fun _ => none) π [m₀ * hashBuckets r, partSize Δ n v] y →
      s2.failProb y (ValidSubtree X H w (fun _ => none) π
        (List.take 1 [m₀ * hashBuckets r, partSize Δ n v] ++ [m₁ * hashBuckets r])) ≤
        ((m₀ * hashBuckets r : ℕ) : ℝ) * (3 * (m₁ : ℝ) * (1 / 2 : ℝ) ^ r) := by
    intro y hy
    have hmap := RandAC0.mapAtDepth_validSubtree_failProb_le
      (X := X) (H := H) (w := w) (d := 1)
      (bs := [m₀ * hashBuckets r, partSize Δ n v]) (bsOut := [m₁ * hashBuckets r])
      (rem := [u, v]) (remOut := [v]) (by simp) (by simp)
      (RandAC0.hashChildren w (partSize Δ n v) m₁ r [] hm₁ hr)
      (RandAC0.hashChildren_allFalse w (partSize Δ n v) m₁ r [] hm₁ hr)
      (ε := 3 * (m₁ : ℝ) * (1 / 2 : ℝ) ^ r) (by positivity) hy
      (fun ρ' sub hsupp hsub => by
        have hcard : (Finset.univ.filter fun i : Fin (partSize Δ n v) =>
            treeChild sub i ⟨0, treeBits_pos w []⟩ = true).card ≤ m₁ :=
          (validSubtree_card_children_le hsub).trans
            (card_extending_le_branchCap hGood hπ (d := 1) (by simp [π])
              (fun z => by simpa [π] using hsupp z))
        refine (RandAC0.failProb_mono _ sub fun out hout => ?_).trans
          (RandAC0.hashChildren_failProb_le hm₁ hr sub hsub.1 hcard)
        rcases hout with ⟨hok', hroot, loc, _, hval, hsurj⟩
        exact ⟨hroot, validSubtree_of_hashChildren hsub hok' hroot loc hval hsurj⟩)
    refine (RandAC0.failProb_mono s2 y
      (Q₁ := fun out =>
        treeRootWord out = treeRootWord y ∧
        ValidSubtree X H w (fun _ => none) π
          (List.take 1 [m₀ * hashBuckets r, partSize Δ n v] ++ [m₁ * hashBuckets r]) out)
      fun out hout => hout.2).trans ?_
    simpa [List.take, List.prod_cons, List.prod_nil] using hmap
  have h01 : (s1.comp s0).failProb (encodeHostGraph Δ n X)
      (ValidSubtree X H w (fun _ => none) π [m₀ * hashBuckets r, partSize Δ n v]) ≤
      0 + 3 * (m₀ : ℝ) * (1 / 2 : ℝ) ^ r :=
    RandAC0.comp_failProb_le s1 s0 _ _ _ (by positivity) h0_err h1_err
  have h012 : (s2.comp (s1.comp s0)).failProb (encodeHostGraph Δ n X)
      (ValidSubtree X H w (fun _ => none) π
        (List.take 1 [m₀ * hashBuckets r, partSize Δ n v] ++ [m₁ * hashBuckets r])) ≤
      (0 + 3 * (m₀ : ℝ) * (1 / 2 : ℝ) ^ r) +
        ((m₀ * hashBuckets r : ℕ) : ℝ) * (3 * (m₁ : ℝ) * (1 / 2 : ℝ) ^ r) :=
    RandAC0.comp_failProb_le s2 (s1.comp s0) _ _ _ (by positivity) h01 h2_err
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hm₀_le : (m₀ : ℝ) ≤ 2 * goodBound G n * (n : ℝ) := by
    have h1 := branchCap_le_real Δ n hn hπ ⟨0, by simp [π]⟩
    have hφ1 := (lemma_6_12 Δ hπ ⟨0, by simp [π]⟩).2
    have hrp : (n : ℝ) ^ (phiExp Δ H π ⟨0, by simp [π]⟩) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hφ1).trans_eq (Real.rpow_one _)
    nlinarith
  have hm₁_le : (m₁ : ℝ) ≤ 2 * goodBound G n * (n : ℝ) := by
    have h1 := branchCap_le_real Δ n hn hπ ⟨1, by simp [π]⟩
    have hφ1 := (lemma_6_12 Δ hπ ⟨1, by simp [π]⟩).2
    have hrp : (n : ℝ) ^ (phiExp Δ H π ⟨1, by simp [π]⟩) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hφ1).trans_eq (Real.rpow_one _)
    nlinarith
  have hcoeff : 3 * (m₀ : ℝ) + ((m₀ * hashBuckets r : ℕ) : ℝ) * (3 * (m₁ : ℝ)) ≤
      120 * (goodBound G n) ^ 2 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    rw [hashBuckets_eq]
    push_cast
    have h1 : (m₀ : ℝ) ≤ 2 * (goodBound G n) ^ 2 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      have hgb2 : goodBound G n ≤ (goodBound G n) ^ 2 := by nlinarith
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc (m₀ : ℝ) ≤ 2 * goodBound G n * (n : ℝ) := hm₀_le
        _ ≤ 2 * (goodBound G n) ^ 2 * (n : ℝ) ^ 2 := by nlinarith
        _ ≤ 2 * (goodBound G n) ^ 2 * (n : ℝ) ^ 2 * (r : ℝ) ^ 2 :=
            le_mul_of_one_le_right (by positivity) hr2
        _ = 2 * (goodBound G n) ^ 2 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    have h2 : (m₀ : ℝ) * (m₁ : ℝ) ≤ 4 * (goodBound G n) ^ 2 * (n : ℝ) ^ 2 := by
      have hm := mul_le_mul hm₀_le hm₁_le (Nat.cast_nonneg _) (by positivity)
      linarith
    have hr2_nn : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
    have h3 : (m₀ : ℝ) * (8 * (r : ℝ) ^ 2) * (3 * (m₁ : ℝ)) =
        24 * (r : ℝ) ^ 2 * ((m₀ : ℝ) * (m₁ : ℝ)) := by ring
    nlinarith
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  calc (s2.comp (s1.comp s0)).failProb (encodeHostGraph Δ n X) _
      ≤ (3 * (m₀ : ℝ) + ((m₀ * hashBuckets r : ℕ) : ℝ) * (3 * (m₁ : ℝ))) * (1 / 2 : ℝ) ^ r := by
        linarith
    _ ≤ (120 * (goodBound G n) ^ 2 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hcoeff hpow_nn
    _ = _ := by ring

end

end Papers.lipics_ipec_2019_24
