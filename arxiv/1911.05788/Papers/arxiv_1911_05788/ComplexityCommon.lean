module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixie Yu, Kai Zhou, P. Jeffrey Brantingham,
   Yevgeniy Vorobeychik, "Computing Equilibria in Binary Networked Public Goods Games",
   arXiv:1911.05788, https://arxiv.org/abs/1911.05788. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Shared Complexity Utilities for BNPG NP-Completeness Reductions

Common finite integer externality tables, loop-free edge-list adjacency predicates, independent-set
helpers, and their polynomial-time computability certificates shared by the Theorem 3.1
(`HeteroComplexity.lean`) and Theorem 4.1 (`HomoComplexity.lean`) NP-completeness proofs for
*Computing Equilibria in Binary Networked Public Goods Games* (`arXiv:1911.05788`).

## Main definitions

* `Papers.arxiv_1911_05788.isNonDecreasing`: Boolean monotonicity check on an integer table.
* `Papers.arxiv_1911_05788.evalTable`: evaluation of an integer externality table clamped at its
  last entry.
* `Papers.arxiv_1911_05788.edgeAdjBool`: symmetric loop-free adjacency test on an edge list.
* `Papers.arxiv_1911_05788.graphIndexEdges`: `Fin n`-indexed edge list extracted from
  `Cslib.Complexity.Graph.distinctVertices`.

## Main results

* `Papers.arxiv_1911_05788.evalTable_mono`: non-decreasing tables yield monotone real
  externalities.
* `Papers.arxiv_1911_05788.exists_maximal_indepSet_superset`: every independent set in a finite
  simple graph extends to a maximal independent set.
* `Papers.arxiv_1911_05788.mem_IndependentSet_iff_fin`: `Fin`-indexed characterization of
  `Cslib.Complexity.IndependentSet`.
* `Papers.arxiv_1911_05788.computableInPolyTime_isNonDecreasing`,
  `Papers.arxiv_1911_05788.computableInPolyTime_evalTable`,
  `Papers.arxiv_1911_05788.computableInPolyTime_edgeAdjBool`,
  `Papers.arxiv_1911_05788.computableInPolyTime_graphIndexEdges`: polynomial-time certificates.
-/

public section

namespace Papers.arxiv_1911_05788

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Helper relating `List.getD` to `List.getElem` within bounds. -/
private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Check whether an integer table `tbl` is non-decreasing (`tbl[i] ≤ tbl[i + 1]`). -/
def isNonDecreasing (tbl : List ℤ) : Bool :=
  (tbl.zip tbl.tail).all fun p ↦ decide (p.1 ≤ p.2)

/-- Evaluate an integer externality table `tbl` at count `m`, clamping at the last entry (and
returning `0` on the empty table). -/
def evalTable (tbl : List ℤ) (m : ℕ) : ℤ :=
  if tbl.isEmpty then 0 else tbl.getD (min m (tbl.length - 1)) 0

/-- Symmetric loop-free adjacency test on a list of undirected edges over `ℕ`. -/
def edgeAdjBool (edges : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  decide (i ≠ j) && (decide ((i, j) ∈ edges) || decide ((j, i) ∈ edges))

/-- Unfolding lemma for `isNonDecreasing`. -/
theorem isNonDecreasing_eq (tbl : List ℤ) :
    isNonDecreasing tbl = (tbl.zip tbl.tail).all fun p ↦ decide (p.1 ≤ p.2) := by
  rfl

/-- Unfolding lemma for `evalTable`. -/
theorem evalTable_eq (tbl : List ℤ) (m : ℕ) :
    evalTable tbl m = if tbl.isEmpty then 0 else tbl.getD (min m (tbl.length - 1)) 0 := by
  rfl

/-- Unfolding lemma for `edgeAdjBool`. -/
theorem edgeAdjBool_eq (edges : List (ℕ × ℕ)) (i j : ℕ) :
    edgeAdjBool edges i j =
      (decide (i ≠ j) && (decide ((i, j) ∈ edges) || decide ((j, i) ∈ edges))) := by
  rfl

private theorem isNonDecreasing_getElem_le {tbl : List ℤ} (h : isNonDecreasing tbl = true) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < tbl.length),
      tbl[i]'(Nat.lt_of_le_of_lt hij hj) ≤ tbl[j] := by
  induction tbl with
  | nil => intro i j _ hj; cases hj
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro i j hij hj
      have hi : i = 0 := by simp at hj; omega
      have hj0 : j = 0 := by simp at hj; omega
      subst hi; subst hj0; exact le_rfl
    | cons b tail =>
      simp only [isNonDecreasing, List.tail_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq] at h
      have hrest : isNonDecreasing (b :: tail) = true := h.2
      intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => exact le_rfl
        | succ j' =>
          have hj' : j' < (b :: tail).length := by simpa using hj
          exact h.1.trans (ih hrest (Nat.zero_le j') hj')
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < (b :: tail).length := by simpa using hj
          exact ih hrest (Nat.le_of_succ_le_succ hij) hj'

/-- A non-decreasing integer table defines a monotone real-valued externality function. -/
theorem evalTable_mono {tbl : List ℤ} (h : isNonDecreasing tbl = true) :
    Monotone fun m ↦ (evalTable tbl m : ℝ) := by
  intro m₁ m₂ hm
  simp only [evalTable]
  by_cases hemp : tbl.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < tbl.length := by
      cases tbl with
      | nil => simp at hemp
      | cons _ _ => simp
    have hi : min m₁ (tbl.length - 1) < tbl.length := by omega
    have hj : min m₂ (tbl.length - 1) < tbl.length := by omega
    rw [list_getD_eq_getElem _ _ hi, list_getD_eq_getElem _ _ hj]
    exact_mod_cast isNonDecreasing_getElem_le h (by omega) hj

/-- Evaluating `evalTable` at an in-bounds index returns the corresponding table entry. -/
theorem evalTable_eq_getElem {tbl : List ℤ} {m : ℕ} (hm : m < tbl.length) :
    evalTable tbl m = tbl[m] := by
  have hne : tbl.isEmpty = false := by
    cases tbl with
    | nil => cases hm
    | cons _ _ => rfl
  simp only [evalTable, hne, Bool.false_eq_true, ↓reduceIte]
  have hmin : min m (tbl.length - 1) = m := by omega
  rw [hmin, list_getD_eq_getElem _ _ hm]

/-- Evaluating `evalTable` at or beyond the last index clamps to the last entry. -/
theorem evalTable_eq_last {tbl : List ℤ} {m : ℕ} (hne : tbl ≠ []) (hm : tbl.length - 1 ≤ m) :
    evalTable tbl m = tbl[tbl.length - 1]'(by
      cases tbl with
      | nil => exact absurd rfl hne
      | cons _ _ => simp) := by
  have hemp : tbl.isEmpty = false := by
    cases tbl with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hpos : 0 < tbl.length := by
    cases tbl with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  simp only [evalTable, hemp, Bool.false_eq_true, ↓reduceIte]
  have hmin : min m (tbl.length - 1) = tbl.length - 1 := by omega
  rw [hmin, list_getD_eq_getElem _ _ (by omega)]

/-- Symmetry of `edgeAdjBool`. -/
theorem edgeAdjBool_symm (edges : List (ℕ × ℕ)) (i j : ℕ) :
    edgeAdjBool edges i j = true → edgeAdjBool edges j i = true := by
  simp only [edgeAdjBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rintro ⟨hne, h | h⟩
  · exact ⟨hne.symm, Or.inr h⟩
  · exact ⟨hne.symm, Or.inl h⟩

/-- Irreflexivity of `edgeAdjBool`. -/
theorem edgeAdjBool_irrefl (edges : List (ℕ × ℕ)) (i : ℕ) :
    edgeAdjBool edges i i ≠ true := by
  simp [edgeAdjBool]

/-- Counting a Boolean predicate on `List.range n` equals the `Finset` cardinality over `Fin n`. -/
theorem countP_range_eq_card_filter_fin (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = (Finset.univ.filter fun j : Fin n ↦ p j.val = true).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.range n).filter p).Nodup := List.nodup_range.filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun k hk ↦ ⟨k, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
    exact hk.1⟩) ?_ ?_ ?_
  · intro k hk
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
    simp [hk.2]
  · intro a _ b _ h
    exact congrArg Fin.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.val, by simp [List.mem_range, j.isLt, hj], rfl⟩

/-- Any independent set in a finite simple graph extends to a maximal independent set. -/
theorem exists_maximal_indepSet_superset {V : Type*} [Finite V]
    (H : SimpleGraph V) {S₀ : Finset V} (hS₀ : H.IsIndepSet (S₀ : Set V)) :
    ∃ S : Finset V, S₀ ⊆ S ∧ H.IsIndepSet (S : Set V) ∧
      ∀ v : V, v ∉ S → ∃ u ∈ S, H.Adj v u := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let fam : Finset (Finset V) :=
    Finset.univ.filter fun T ↦ S₀ ⊆ T ∧ H.IsIndepSet (T : Set V)
  have hne : fam.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hS₀⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image fam Finset.card hne
  have hSprop := (Finset.mem_filter.mp hSmem).2
  refine ⟨S, hSprop.1, hSprop.2, fun v hv ↦ ?_⟩
  by_contra hno
  push Not at hno
  let S' := insert v S
  have hS'sub : S₀ ⊆ S' := hSprop.1.trans (Finset.subset_insert v S)
  have hS'ind : H.IsIndepSet (S' : Set V) := by
    intro a ha b hb hab
    simp only [S', Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hno b hb
    · exact fun hadj ↦ hno a ha hadj.symm
    · exact hSprop.2 ha hb hab
  have hS'mem : S' ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'sub, hS'ind⟩
  have hle := hSmax S' hS'mem
  have hcard : S'.card = S.card + 1 := Finset.card_insert_of_notMem hv
  omega

/-- Equivalent `Fin`-indexed characterization of `Cslib.Complexity.IndependentSet`. -/
theorem mem_IndependentSet_iff_fin (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔
      ∃ S : Finset (Fin x.graph.distinctVertices.length),
        S.card = x.m ∧
        (S : Set (Fin x.graph.distinctVertices.length)).Pairwise fun i j ↦
          ¬x.graph.toSimpleGraph.Adj (x.graph.distinctVertices.getD i.val 0)
            (x.graph.distinctVertices.getD j.val 0) := by
  constructor
  · intro hx
    obtain ⟨T, hTind, hTcard⟩ := hx
    let e := x.graph.vertexEquiv
    let S : Finset (Fin x.graph.distinctVertices.length) := T.map e.symm.toEmbedding
    refine ⟨S, by simp [S, hTcard], ?_⟩
    intro i hi j hj hij
    simp only [S, Finset.coe_map, Set.mem_image, Equiv.coe_toEmbedding] at hi hj
    obtain ⟨u, hu, rfl⟩ := hi
    obtain ⟨v, hv, rfl⟩ := hj
    have huv : u ≠ v := fun h ↦ hij (by rw [h])
    have hadj : ¬x.graph.induced.Adj u v := hTind hu hv huv
    rw [Graph.induced_adj] at hadj
    rwa [← Graph.vertexEquiv_apply, ← Graph.vertexEquiv_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  · rintro ⟨S, hcard, hpair⟩
    let e := x.graph.vertexEquiv
    let T : Finset {v // v ∈ x.graph.vertices} := S.map e.toEmbedding
    refine ⟨T, ?_, by simp [T, hcard]⟩
    intro u hu v hv huv
    simp only [T, Finset.coe_map, Set.mem_image, Equiv.coe_toEmbedding] at hu hv
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, rfl⟩ := hv
    have hij : i ≠ j := fun h ↦ huv (by rw [h])
    rw [Graph.induced_adj, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
    exact hpair hi hj hij

/-- Build the `Fin n`-indexed edge list of `G` on `G.distinctVertices`. -/
def graphIndexEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ G.adjBool (V.getD i 0) (V.getD j 0)).map fun j ↦ (i, j)

/-- Membership characterization for `graphIndexEdges`. -/
theorem mem_graphIndexEdges_iff (G : Graph) (a b : ℕ) :
    (a, b) ∈ graphIndexEdges G ↔
      a < G.distinctVertices.length ∧ b < G.distinctVertices.length ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0) := by
  simp only [graphIndexEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hadj⟩, rfl, rfl⟩
    exact ⟨hi, hj, hadj⟩
  · rintro ⟨ha, hb, hadj⟩
    exact ⟨a, ha, b, ⟨hb, hadj⟩, rfl, rfl⟩

attribute [local irreducible] encIntBin encNat encUnary encBool encBits encPair encList

/-- Checking `isNonDecreasing` on an integer list is polynomial-time. -/
theorem computableInPolyTime_isNonDecreasing :
    ComputableInPolyTime isNonDecreasing (encList encIntBin) encBool := by
  unfold isNonDecreasing
  have hzip : ComputableInPolyTime (fun tbl : List ℤ ↦ tbl.zip tbl.tail)
      (encList encIntBin) (encList (encPair encIntBin encIntBin)) :=
    (ComputableInPolyTime.zip encIntBin encIntBin).comp
      (id'.prod (listTail encIntBin))
  exact allWithInput hzip
    (intBin_le.comp (snd (encList encIntBin) (encPair encIntBin encIntBin)))

/-- Evaluating `evalTable` at a unary index is polynomial-time. -/
theorem computableInPolyTime_evalTable :
    ComputableInPolyTime (fun p : List ℤ × ℕ ↦ evalTable p.1 p.2)
      (encPair (encList encIntBin) encUnary) encIntBin := by
  unfold evalTable
  have htbl : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ p.1)
      (encPair (encList encIntBin) encUnary) (encList encIntBin) := fst _ _
  have hm : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ p.2)
      (encPair (encList encIntBin) encUnary) encUnary := snd _ _
  have hemp : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ p.1.isEmpty)
      (encPair (encList encIntBin) encUnary) encBool := (listIsEmpty' encIntBin).comp htbl
  have hlen : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ p.1.length)
      (encPair (encList encIntBin) encUnary) encUnary := (length_list encIntBin).comp htbl
  have hidx : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ min p.2 (p.1.length - 1))
      (encPair (encList encIntBin) encUnary) encUnary :=
    unary_min.comp (hm.prod (unary_sub' hlen (const 1)))
  exact ite' hemp (const (0 : ℤ)) (listGetDWithInput htbl hidx 0)

/-- Testing `edgeAdjBool` at unary indices against a binary-encoded edge list is polynomial-time. -/
theorem computableInPolyTime_edgeAdjBool {γ : Type} {encIn : γ ↪ List Bool}
    {edges : γ → List (ℕ × ℕ)} {i j : γ → ℕ}
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encNat encNat)))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x ↦ edgeAdjBool (edges x) (i x) (j x)) encIn encBool := by
  unfold edgeAdjBool
  have hiB : ComputableInPolyTime i encIn encNat := unary_to_binary.comp hi
  have hjB : ComputableInPolyTime j encIn encNat := unary_to_binary.comp hj
  have hne : ComputableInPolyTime (fun x ↦ decide (i x ≠ j x)) encIn encBool :=
    decide_ne hiB hjB
  have h1 : ComputableInPolyTime (fun x ↦ decide ((i x, j x) ∈ edges x)) encIn encBool :=
    decide_mem hedges (hiB.prod hjB)
  have h2 : ComputableInPolyTime (fun x ↦ decide ((j x, i x) ∈ edges x)) encIn encBool :=
    decide_mem hedges (hjB.prod hiB)
  exact bool_and' hne (bool_or' h1 h2)

/-- Extracting `graphIndexEdges` from a `Cslib.Complexity.Graph` is polynomial-time. -/
theorem computableInPolyTime_graphIndexEdges :
    ComputableInPolyTime graphIndexEdges encGraph (encList (encPair encNat encNat)) := by
  unfold graphIndexEdges
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  have hrange : ComputableInPolyTime (fun G : Graph ↦ List.range G.distinctVertices.length)
      encGraph (encList encUnary) := range.comp hn
  refine flatMapWithInput hrange ?_
  have hG : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1) (encPair encGraph encUnary) encGraph :=
    fst _ _
  have hi : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) (encPair encGraph encUnary) encUnary :=
    snd _ _
  have hrange' : ComputableInPolyTime (fun p : Graph × ℕ ↦ List.range p.1.distinctVertices.length)
      (encPair encGraph encUnary) (encList encUnary) := hrange.comp hG
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).filter fun j ↦
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) (encList encUnary) := by
    refine filterWithInput hrange' ?_
    have hqG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encGraph encUnary) encUnary) encGraph := hG.comp (fst _ _)
    have hqV : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices)
        (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := hV.comp hqG
    have hqi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := hi.comp (fst _ _)
    have hqj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := snd _ _
    exact Graph.computableInPolyTime_adjBool_comp hqG
      (listGetDWithInput hqV hqi 0) (listGetDWithInput hqV hqj 0)
  refine mapWithInput hfilt ?_
  have hqiB : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    unary_to_binary.comp (hi.comp (fst _ _))
  have hqjB : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  exact hqiB.prod hqjB

end Papers.arxiv_1911_05788
