module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kazimirow, "On some estimates for
   Erd\"os-R\`enyi random graph", arXiv:1904.01263, https://arxiv.org/abs/1904.01263. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LabeledConnected
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_1904_01263.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 2: Basic Relations for Labeled Graph Counts, Connectivity, and SG-Functions

Formalizes Section 2 (*Basical Relations*, `main.tex:149-330`) of Nikolay Kazimirow,
*On some estimates for Erdős–Rényi random graph* (`arXiv:1904.01263v1`):

1. **Rooted component decomposition for $A_{n,k,s}$ (`mul_graphCount_succ`)** and the rooted
   component probability identity (`mul_componentProbPoly_succ`).
2. **Lemma 6 (Eq. (10), `main.tex:284-289`)**: recurrence for $\mathsf{P}\{\nu_n = s\}$
   (`componentProbPoly_recurrence`, `componentProb_recurrence`).
3. **Lemma 5 (Eq. (8), `main.tex:262-266`) and Eq. (9) (`main.tex:274`)**:
   convolution identity (`sum_choose_mul_connectedProbPoly`, `sum_choose_mul_connectedProb`) and
   Harary–Palmer connectivity recurrence (`connectedProbPoly_recurrence`,
   `connectedProb_recurrence`).
4. **Eq. (7) (`main.tex:243`) and Lemma 3 (`main.tex:230-234`)**:
   $B_s = \frac{1}{s!} B^s$ (`sgBs_eq_div_factorial_mul_sgB_pow`), $A = e^B$
   (`sgA_eq_exp_subst_sgB`), and $A' = A B'$ (`derivative_sgA_eq_sgA_mul_derivative_sgB`).
5. **Lemma 1 (Eq. (2), `main.tex:151-157`) and Lemma 2 (Eq. (3), `main.tex:176-180`)**:
   multinomial expansion of $A_{n,k,s}$ in terms of $B_{n_i,k_i}$
   (`factorial_mul_graphCount_eq_sum`, `graphCount_eq_sum_connectedGraphCount`),
   bivariate series identity Eq. (4) (`bivarAs_eq_div_factorial_mul_bivarB_pow`),
   exponential formula $A(x,y) = e^{B(x,y)}$ (`bivarA_eq_exp_subst_bivarB`), and binomial edge
   expansion (`bivarA_eq_mk_one_add_pow`).
6. **Lemma 7 (Eqs. (11)–(12), `main.tex:310-317`)**: exact expansion of $p_{n+1}$ from
   $B' = e^{B(x/q) - B(x)}$ (`connectedProbPoly_succ_eq_sum_piAntidiag`,
   `connectedProb_succ_eq_sum_piAntidiag`), counterexample to the literal printed Eq. (11)
   at $n = 3, p = 1/2$ (`not_connectedProb_succ_written_three_half`), and the lower bound
   $p_{n+1} \ge (1 - q^n) p_n$ (`connectedProbPoly_succ_ge`, `connectedProb_succ_ge`).
-/

public section

namespace Papers.arxiv_1904_01263

open MeasureTheory ProbabilityTheory SimpleGraph Polynomial
open scoped BigOperators Nat

/-! ### 1. Rooted Component Decomposition for $A_{n,k,s}$ -/

private noncomputable def rootedTupleGraph {V : Type*} [Fintype V]
    (x : Σ S : Finset V,
      {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} × SimpleGraph {w : V // w ∉ S}) :
    SimpleGraph V :=
  ((rootedSimpleGraphEquiv V).symm x).2

private lemma mem_fst_iff_reachable_rootedTupleGraph {V : Type*} [Fintype V]
    (x : Σ S : Finset V,
      {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} × SimpleGraph {w : V // w ∉ S})
    (w : V) :
    w ∈ x.1 ↔ (rootedTupleGraph x).Reachable x.2.1.1 w := by
  have h := mem_rootedSimpleGraphEquiv_fst_iff x.2.1.1 w (rootedTupleGraph x)
  have hsymm : (rootedSimpleGraphEquiv V).symm x = (x.2.1.1, rootedTupleGraph x) :=
    Prod.ext rfl rfl
  rw [← hsymm, Equiv.apply_symm_apply] at h
  exact h

private lemma rootedTupleGraph_walk_not_mem {V : Type*} [Fintype V]
    (x : Σ S : Finset V,
      {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} × SimpleGraph {w : V // w ∉ S})
    {a b : V} (p : (rootedTupleGraph x).Walk a b) (ha : a ∉ x.1) :
    ∃ hb : b ∉ x.1, x.2.2.2.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact ⟨ha, Reachable.refl _⟩
  | @cons u v w hadj _ ih =>
    rw [rootedTupleGraph, rootedSimpleGraphEquiv_symm_apply_snd_adj] at hadj
    rcases hadj with ⟨hu, _, _⟩ | ⟨_, hv, hadj₂⟩
    · exact (ha hu).elim
    · obtain ⟨hw, hr⟩ := ih hv
      exact ⟨hw, ( Adj.reachable hadj₂ ).trans hr⟩

private lemma rootedTupleGraph_reachable_compl_iff {V : Type*} [Fintype V]
    (x : Σ S : Finset V,
      {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} × SimpleGraph {w : V // w ∉ S})
    (u w : {w : V // w ∉ x.1}) :
    (rootedTupleGraph x).Reachable u.1 w.1 ↔ x.2.2.2.Reachable u w := by
  refine ⟨fun ⟨p⟩ ↦ (rootedTupleGraph_walk_not_mem x p u.2).2, fun ⟨p⟩ ↦ ?_⟩
  let f : x.2.2.2 →g rootedTupleGraph x :=
    { toFun := Subtype.val
      map_rel' := fun {a b} h ↦ by
        rw [rootedTupleGraph, rootedSimpleGraphEquiv_symm_apply_snd_adj]
        exact Or.inr ⟨a.2, b.2, h⟩ }
  exact ⟨p.map f⟩

private lemma natCard_connectedComponent_rootedTupleGraph {V : Type*} [Fintype V]
    (x : Σ S : Finset V,
      {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} × SimpleGraph {w : V // w ∉ S}) :
    Nat.card (rootedTupleGraph x).ConnectedComponent =
      Nat.card x.2.2.2.ConnectedComponent + 1 := by
  classical
  let f : Option x.2.2.2.ConnectedComponent → (rootedTupleGraph x).ConnectedComponent
    | none => (rootedTupleGraph x).connectedComponentMk x.2.1.1
    | some c =>
        Quot.lift (fun u : {w : V // w ∉ x.1} ↦ (rootedTupleGraph x).connectedComponentMk u.1)
          (fun u w h ↦ ConnectedComponent.sound
            ((rootedTupleGraph_reachable_compl_iff x u w).mpr h)) c
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (_ | c₁) (_ | c₂) h
      · rfl
      · induction c₂ using ConnectedComponent.ind with
        | h u =>
          have hr : (rootedTupleGraph x).Reachable x.2.1.1 u.1 := ConnectedComponent.exact h
          exact (u.2 ((mem_fst_iff_reachable_rootedTupleGraph x u.1).mpr hr)).elim
      · induction c₁ using ConnectedComponent.ind with
        | h u =>
          have hr : (rootedTupleGraph x).Reachable x.2.1.1 u.1 := ConnectedComponent.exact h.symm
          exact (u.2 ((mem_fst_iff_reachable_rootedTupleGraph x u.1).mpr hr)).elim
      · induction c₁ using ConnectedComponent.ind with
        | h u =>
          induction c₂ using ConnectedComponent.ind with
          | h w =>
            have hr : (rootedTupleGraph x).Reachable u.1 w.1 := ConnectedComponent.exact h
            exact congrArg some (ConnectedComponent.sound
              ((rootedTupleGraph_reachable_compl_iff x u w).mp hr))
    · intro c
      induction c using ConnectedComponent.ind with
      | h u =>
        by_cases hu : u ∈ x.1
        · refine ⟨none, ConnectedComponent.sound ?_⟩
          exact (mem_fst_iff_reachable_rootedTupleGraph x u).mp hu
        · exact ⟨some (x.2.2.2.connectedComponentMk ⟨u, hu⟩), rfl⟩
  rw [← (Nat.card_congr (Equiv.ofBijective f hf_bij)), Nat.card_eq_fintype_card,
    Fintype.card_option, ← Nat.card_eq_fintype_card]

private lemma natCard_edgeSet_rootedTupleGraph {V : Type*} [Fintype V]
    (x : Σ S : Finset V,
      {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} × SimpleGraph {w : V // w ∉ S}) :
    Nat.card (rootedTupleGraph x).edgeSet =
      Nat.card x.2.2.1.1.edgeSet + Nat.card x.2.2.2.edgeSet := by
  let f : x.2.2.1.1.edgeSet ⊕ x.2.2.2.edgeSet → (rootedTupleGraph x).edgeSet
    | Sum.inl ⟨e, he⟩ =>
        ⟨Sym2.map Subtype.val e, by
          induction e using Sym2.ind with
          | _ a b =>
            change (rootedTupleGraph x).Adj a.1 b.1
            rw [rootedTupleGraph, rootedSimpleGraphEquiv_symm_apply_snd_adj]
            exact Or.inl ⟨a.2, b.2, he⟩⟩
    | Sum.inr ⟨e, he⟩ =>
        ⟨Sym2.map Subtype.val e, by
          induction e using Sym2.ind with
          | _ a b =>
            change (rootedTupleGraph x).Adj a.1 b.1
            rw [rootedTupleGraph, rootedSimpleGraphEquiv_symm_apply_snd_adj]
            exact Or.inr ⟨a.2, b.2, he⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (⟨e₁, h₁⟩ | ⟨e₁, h₁⟩) (⟨e₂, h₂⟩ | ⟨e₂, h₂⟩) h
      · have heq : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ := congrArg Subtype.val h
        exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective Subtype.val_injective heq))
      · induction e₁ using Sym2.ind with
        | _ a b =>
          induction e₂ using Sym2.ind with
          | _ c d =>
            have heq : s(a.1, b.1) = s(c.1, d.1) := congrArg Subtype.val h
            rcases Sym2.eq_iff.mp heq with ⟨hac, _⟩ | ⟨had, _⟩
            · exact (c.2 (hac ▸ a.2)).elim
            · exact (d.2 (had ▸ a.2)).elim
      · induction e₁ using Sym2.ind with
        | _ a b =>
          induction e₂ using Sym2.ind with
          | _ c d =>
            have heq : s(a.1, b.1) = s(c.1, d.1) := congrArg Subtype.val h
            rcases Sym2.eq_iff.mp heq with ⟨hac, _⟩ | ⟨had, _⟩
            · exact (a.2 (hac.symm ▸ c.2)).elim
            · exact (a.2 (had.symm ▸ d.2)).elim
      · have heq : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ := congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (Sym2.map.injective Subtype.val_injective heq))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u w =>
        rw [mem_edgeSet, rootedTupleGraph, rootedSimpleGraphEquiv_symm_apply_snd_adj] at he
        rcases he with ⟨hu, hw, hadj₁⟩ | ⟨hu, hw, hadj₂⟩
        · exact ⟨Sum.inl ⟨s(⟨u, hu⟩, ⟨w, hw⟩), hadj₁⟩, rfl⟩
        · exact ⟨Sum.inr ⟨s(⟨u, hu⟩, ⟨w, hw⟩), hadj₂⟩, rfl⟩
  rw [← (Nat.card_congr (Equiv.ofBijective f hf_bij)), Nat.card_sum]

private lemma natCard_edgeSet_map {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    Nat.card (G.map e.toEmbedding).edgeSet = Nat.card G.edgeSet := by
  refine Nat.card_congr
    { toFun := fun ⟨ed, hed⟩ ↦ ⟨Sym2.map e.symm ed, by
        induction ed using Sym2.ind with | _ u w =>
          change G.Adj (e.symm u) (e.symm w)
          exact (Iso.map e G).map_adj_iff.mp (by simpa [Iso.map] using hed)⟩
      invFun := fun ⟨ed, hed⟩ ↦ ⟨Sym2.map e ed, by
        induction ed using Sym2.ind with | _ u w =>
          change (G.map e.toEmbedding).Adj (e u) (e w)
          exact (Iso.map e G).map_adj_iff.mpr hed⟩
      left_inv := fun ⟨ed, _⟩ ↦ Subtype.ext (by induction ed using Sym2.ind with | _ u w => simp)
      right_inv := fun ⟨ed, _⟩ ↦ Subtype.ext (by induction ed using Sym2.ind with | _ u w => simp) }

private lemma natCard_connectedComponent_map {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    Nat.card (G.map e.toEmbedding).ConnectedComponent = Nat.card G.ConnectedComponent := by
  let iso : G ≃g G.map e.toEmbedding := Iso.map e G
  refine Nat.card_congr
    { toFun := Quot.lift (fun w ↦ G.connectedComponentMk (e.symm w))
        (fun _ _ ⟨p⟩ ↦ ConnectedComponent.sound ⟨p.map iso.symm.toHom⟩)
      invFun := Quot.lift (fun v ↦ (G.map e.toEmbedding).connectedComponentMk (e v))
        (fun _ _ ⟨p⟩ ↦ ConnectedComponent.sound ⟨p.map iso.toHom⟩)
      left_inv := ConnectedComponent.ind fun w ↦
        congrArg (G.map e.toEmbedding).connectedComponentMk (e.apply_symm_apply w)
      right_inv := ConnectedComponent.ind fun v ↦
        congrArg G.connectedComponentMk (e.symm_apply_apply v) }

private lemma natCard_connected_edges_eq_connectedGraphCount (V : Type*) [Fintype V] (j : ℕ) :
    Nat.card {H : SimpleGraph V // H.Connected ∧ Nat.card H.edgeSet = j} =
      connectedGraphCount (Fintype.card V) j := by
  classical
  let e := Fintype.equivFin V
  rw [connectedGraphCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨H, hc, he⟩ ↦ ⟨H.map e.toEmbedding, (Iso.map e H).connected_iff.mp hc, by
        rw [edgeCount_def, natCard_edgeSet_map, he]⟩
      invFun := fun ⟨G, hc, he⟩ ↦ ⟨G.map e.symm.toEmbedding,
        (Iso.map e.symm G).connected_iff.mp hc, by rw [natCard_edgeSet_map, ← edgeCount_def, he]⟩
      left_inv := fun ⟨H, _, _⟩ ↦ Subtype.ext (by ext u v; simp)
      right_inv := fun ⟨G, _, _⟩ ↦ Subtype.ext (by ext u v; simp) }

private lemma natCard_edges_components_eq_graphCount (V : Type*) [Fintype V] (k s : ℕ) :
    Nat.card {H : SimpleGraph V // Nat.card H.edgeSet = k ∧ Nat.card H.ConnectedComponent = s} =
      graphCount (Fintype.card V) k s := by
  classical
  let e := Fintype.equivFin V
  rw [graphCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨H, he, hc⟩ ↦ ⟨H.map e.toEmbedding,
        by rw [edgeCount_def, natCard_edgeSet_map, he],
        by rw [componentCount_def, natCard_connectedComponent_map, hc]⟩
      invFun := fun ⟨G, he, hc⟩ ↦ ⟨G.map e.symm.toEmbedding,
        by rw [natCard_edgeSet_map, ← edgeCount_def, he],
        by rw [natCard_connectedComponent_map, ← componentCount_def, hc]⟩
      left_inv := fun ⟨H, _, _⟩ ↦ Subtype.ext (by ext u v; simp)
      right_inv := fun ⟨G, _, _⟩ ↦ Subtype.ext (by ext u v; simp) }

/-- Rooted connected-component recurrence for $A_{n,k,s+1}$: decomposing a rooted graph
$(v, G)$ with $k$ edges and $s + 1$ components into the connected component of $v$ (with $m$
vertices and $j$ edges) and the complement graph (with $n - m$ vertices, $k - j$ edges, and $s$
components). -/
theorem mul_graphCount_succ (n k s : ℕ) :
    n * graphCount n k (s + 1) =
      ∑ m ∈ Finset.range (n + 1), n.choose m * m *
        ∑ j ∈ Finset.range (k + 1), connectedGraphCount m j * graphCount (n - m) (k - j) s := by
  classical
  let LHS := {p : Fin n × SimpleGraph (Fin n) //
    edgeCount p.2 = k ∧ componentCount p.2 = s + 1}
  let RHS := {x : Σ S : Finset (Fin n),
      {v : Fin n // v ∈ S} × {H : SimpleGraph S // H.Connected} ×
        SimpleGraph {w : Fin n // w ∉ S} //
    Nat.card x.2.2.1.1.edgeSet + Nat.card x.2.2.2.edgeSet = k ∧
      Nat.card x.2.2.2.ConnectedComponent = s}
  have hlhs : Nat.card LHS = n * graphCount n k (s + 1) := by
    have hcard_fin : n = Nat.card (Fin n) := by simp
    nth_rw 1 [hcard_fin]
    rw [graphCount_def, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨v, g⟩, hg⟩ ↦ (v, ⟨g, hg⟩)
        invFun := fun ⟨v, ⟨g, hg⟩⟩ ↦ ⟨(v, g), hg⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hbij : Nat.card LHS = Nat.card RHS := by
    refine Nat.card_congr
      { toFun := fun ⟨p, he, hc⟩ ↦ ⟨rootedSimpleGraphEquiv (Fin n) p, ?_⟩
        invFun := fun ⟨x, he, hc⟩ ↦ ⟨(rootedSimpleGraphEquiv (Fin n)).symm x, ?_⟩
        left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ p)
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ x) }
    · have h1 := natCard_edgeSet_rootedTupleGraph (rootedSimpleGraphEquiv (Fin n) p)
      have h2 := natCard_connectedComponent_rootedTupleGraph (rootedSimpleGraphEquiv (Fin n) p)
      simp only [rootedTupleGraph, Equiv.symm_apply_apply] at h1 h2
      rw [edgeCount_def] at he; rw [componentCount_def] at hc; omega
    · have h1 := natCard_edgeSet_rootedTupleGraph x
      have h2 := natCard_connectedComponent_rootedTupleGraph x
      dsimp only [rootedTupleGraph] at h1 h2
      rw [edgeCount_def, componentCount_def]
      exact ⟨h1.trans he, h2.trans (by rw [hc])⟩
  have hrhs : Nat.card RHS =
      ∑ S : Finset (Fin n), S.card *
        ∑ j ∈ Finset.range (k + 1),
          connectedGraphCount S.card j * graphCount (n - S.card) (k - j) s := by
    let Fiber (S : Finset (Fin n)) (j : ℕ) :=
      {v : Fin n // v ∈ S} ×
        {H : SimpleGraph S // H.Connected ∧ Nat.card H.edgeSet = j} ×
        {H₂ : SimpleGraph {w : Fin n // w ∉ S} //
          Nat.card H₂.edgeSet = k - j ∧ Nat.card H₂.ConnectedComponent = s}
    have heq1 : Nat.card RHS = Nat.card (Σ S : Finset (Fin n), Σ j : Fin (k + 1), Fiber S j.1) := by
      refine Nat.card_congr
        { toFun := fun ⟨⟨S, v, H₁, H₂⟩, he, hc⟩ ↦
            have h1 : Nat.card H₁.1.edgeSet + Nat.card H₂.edgeSet = k := he
            ⟨S, ⟨Nat.card H₁.1.edgeSet, by omega⟩, v,
              ⟨H₁.1, H₁.2, rfl⟩, ⟨H₂, by dsimp only; omega, hc⟩⟩
          invFun := fun ⟨S, ⟨j, hj⟩, v, ⟨H₁, hc₁, he₁⟩, ⟨H₂, he₂, hc₂⟩⟩ ↦
            ⟨⟨S, v, ⟨H₁, hc₁⟩, H₂⟩, by change Nat.card H₁.edgeSet + Nat.card H₂.edgeSet = k; omega,
              hc₂⟩
          left_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩, _, ⟨_, _, rfl⟩, ⟨_, _, _⟩⟩ ↦ rfl }
    rw [heq1, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun j ↦ Fintype.card (Fiber S j)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_eq_nat_card, natCard_connected_edges_eq_connectedGraphCount, Fintype.card_coe,
      Fintype.card_eq_nat_card, natCard_edges_components_eq_graphCount]
    have hcompl : Fintype.card {w : Fin n // w ∉ S} = n - S.card := by
      have hcard_c : Fintype.card {w : Fin n // w ∉ S} = Sᶜ.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_compl.mpr hw⟩
            invFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_compl.mp hw⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [hcard_c, Finset.card_compl, Fintype.card_fin]
    rw [hcompl]
  have hgroup :
      (∑ S : Finset (Fin n), S.card *
        ∑ j ∈ Finset.range (k + 1),
          connectedGraphCount S.card j * graphCount (n - S.card) (k - j) s) =
      ∑ m ∈ Finset.range (n + 1), n.choose m * m *
        ∑ j ∈ Finset.range (k + 1), connectedGraphCount m j * graphCount (n - m) (k - j) s := by
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        S.card ∈ Finset.range (n + 1) := fun S _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfilt : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = m) =
        (Finset.univ : Finset (Fin n)).powersetCard m := by ext S; simp [Finset.mem_powersetCard]
    have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = m),
          S.card * ∑ j ∈ Finset.range (k + 1),
            connectedGraphCount S.card j * graphCount (n - S.card) (k - j) s =
        ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = m),
          m * ∑ j ∈ Finset.range (k + 1),
            connectedGraphCount m j * graphCount (n - m) (k - j) s :=
      Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, hfilt, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, mul_assoc]
  rw [← hlhs, hbij, hrhs, hgroup]

/-! ### 2. Rooted Component Probability Identity and Lemma 6 (Eq. (10)) -/

private lemma two_mul_choose_two_add' (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
  rw [h2]
  cases m with
  | zero => rfl
  | succ d =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma choose_two_split' {n k : ℕ} (hk : k ≤ n) :
    n.choose 2 = k.choose 2 + (n - k).choose 2 + k * (n - k) := by
  set b := n - k
  have hnk : n = k + b := (Nat.add_sub_of_le hk).symm
  rw [hnk]
  have h1 := two_mul_choose_two_add' (k + b)
  have h2 := two_mul_choose_two_add' k
  have h3 := two_mul_choose_two_add' b
  have hsq : (k + b) * (k + b) = k * k + b * b + 2 * (k * b) := by ring
  omega

private lemma sum_range_mul_sum_range_eq {R : Type*} [CommSemiring R] {A B C : ℕ}
    (hC : A + B ≤ C) (f g : ℕ → R) (hf : ∀ j > A, f j = 0) (hg : ∀ i > B, g i = 0) :
    (∑ j ∈ Finset.range (A + 1), f j) * (∑ i ∈ Finset.range (B + 1), g i) =
      ∑ k ∈ Finset.range (C + 1), ∑ j ∈ Finset.range (k + 1), f j * g (k - j) := by
  have hf_ext : ∑ j ∈ Finset.range (A + 1), f j = ∑ j ∈ Finset.range (C + 1), f j :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun j hj₁ hj₂ ↦
      hf j (by simp only [Finset.mem_range, not_lt] at hj₂; omega)
  rw [hf_ext, Finset.sum_mul]
  have hg_ext : ∀ j ∈ Finset.range (C + 1),
      f j * ∑ i ∈ Finset.range (B + 1), g i =
        ∑ i ∈ Finset.range (C - j + 1), f j * g i := by
    intro j hj
    rw [Finset.mul_sum]
    by_cases hjA : j ≤ A
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi₂ ↦ ?_
      rw [hg i (by simp only [Finset.mem_range, not_lt] at hi₂; omega), mul_zero]
    · have hfj : f j = 0 := hf j (by omega)
      simp [hfj]
  rw [Finset.sum_congr rfl hg_ext]
  have hs1 : ∑ j ∈ Finset.range (C + 1), ∑ i ∈ Finset.range (C - j + 1), f j * g i =
      ∑ p ∈ (Finset.range (C + 1)).sigma (fun j ↦ Finset.range (C - j + 1)), f p.1 * g p.2 :=
    (Finset.sum_sigma (Finset.range (C + 1)) (fun j ↦ Finset.range (C - j + 1))
      (fun p ↦ f p.1 * g p.2)).symm
  have hs2 : ∑ k ∈ Finset.range (C + 1), ∑ j ∈ Finset.range (k + 1), f j * g (k - j) =
      ∑ q ∈ (Finset.range (C + 1)).sigma (fun k ↦ Finset.range (k + 1)),
        f q.2 * g (q.1 - q.2) :=
    (Finset.sum_sigma (Finset.range (C + 1)) (fun k ↦ Finset.range (k + 1))
      (fun q ↦ f q.2 * g (q.1 - q.2))).symm
  rw [hs1, hs2]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun p₁ _ p₂ _ h ↦ by
      have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := (Sigma.mk.inj_iff.mp h).1
      have h2 : p₁.1 = p₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact Sigma.ext h2 (heq_of_eq (by omega)))
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.2, q.1 - q.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
        Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩)
    (fun p _ ↦ by dsimp; rw [Nat.add_sub_cancel_left])

/-- Rooted connected-component identity for $\mathsf{P}\{\nu_n = s + 1\}$:
$n \mathsf{P}\{\nu_n = s + 1\} = \sum_{m=0}^n \binom{n}{m} q^{m(n-m)} (m p_m)
\mathsf{P}\{\nu_{n-m} = s\}$. -/
theorem mul_componentProbPoly_succ (n s : ℕ) (q : ℝ) :
    (n : ℝ) * componentProbPoly n (s + 1) q =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * q ^ (m * (n - m)) *
        ((m : ℝ) * connectedProbPoly m q) * componentProbPoly (n - m) s q := by
  rw [componentProbPoly_def, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n.choose 2 + 1),
      (n : ℝ) * ((graphCount n k (s + 1) : ℝ) * (1 - q) ^ k * q ^ (n.choose 2 - k)) =
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (m : ℝ) *
          (∑ j ∈ Finset.range (k + 1),
            (connectedGraphCount m j : ℝ) * (graphCount (n - m) (k - j) s : ℝ)) *
          (1 - q) ^ k * q ^ (n.choose 2 - k) := by
    intro k _
    have hmul : (n : ℝ) * (graphCount n k (s + 1) : ℝ) =
        ((n * graphCount n k (s + 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [← mul_assoc, ← mul_assoc, hmul, mul_graphCount_succ]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsplit := choose_two_split' hle
  let f : ℕ → ℝ := fun j ↦ (connectedGraphCount m j : ℝ) * (1 - q) ^ j * q ^ (m.choose 2 - j)
  let g : ℕ → ℝ := fun i ↦
    (graphCount (n - m) i s : ℝ) * (1 - q) ^ i * q ^ ((n - m).choose 2 - i)
  have hf : ∀ j > m.choose 2, f j = 0 := fun j hj ↦ by
    simp [f, connectedGraphCount_of_gt_edges hj]
  have hg : ∀ i > (n - m).choose 2, g i = 0 := fun i hi ↦ by
    simp [g, graphCount_of_gt_edges hi]
  have hconv := sum_range_mul_sum_range_eq (C := n.choose 2) (by omega) f g hf hg
  have hfg : ∀ k ∈ Finset.range (n.choose 2 + 1),
      (n.choose m : ℝ) * (m : ℝ) *
          (∑ j ∈ Finset.range (k + 1),
            (connectedGraphCount m j : ℝ) * (graphCount (n - m) (k - j) s : ℝ)) *
          (1 - q) ^ k * q ^ (n.choose 2 - k) =
        (n.choose m : ℝ) * (m : ℝ) * q ^ (m * (n - m)) *
          ∑ j ∈ Finset.range (k + 1), f j * g (k - j) := by
    intro k _
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj_le : j ≤ m.choose 2
    · by_cases hi_le : k - j ≤ (n - m).choose 2
      · have hpow1 : (1 - q) ^ k = (1 - q) ^ j * (1 - q) ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjk]
        have hexp2 : n.choose 2 - k =
            m * (n - m) + (m.choose 2 - j) + ((n - m).choose 2 - (k - j)) := by omega
        dsimp [f, g]
        rw [hpow1, hexp2, pow_add, pow_add]
        ring
      · have h0 : graphCount (n - m) (k - j) s = 0 :=
          graphCount_of_gt_edges (by omega)
        simp [f, g, h0]
    · have h0 : connectedGraphCount m j = 0 :=
        connectedGraphCount_of_gt_edges (by omega)
      simp [f, g, h0]
  rw [Finset.sum_congr rfl hfg, ← Finset.mul_sum, ← hconv, ← connectedProbPoly_def,
    ← componentProbPoly_def]
  ring

private lemma choose_mul_sub_eq {n k : ℕ} (hk : k ≤ n) :
    (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hgt : k - 1 < k := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  · have hn_pos : 1 ≤ n := by omega
    have hnat : n.choose (n - k) * (n - k) = n * (n - 1).choose k := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - k)
      have hsub1 : n - 1 + 1 = n := by omega
      have hsub2 : n - 1 - k + 1 = n - k := by omega
      rw [hsub1, hsub2, Nat.choose_symm (by omega : k ≤ n - 1)] at h1
      exact h1.symm
    exact_mod_cast hnat

/-- **Lemma 6** (Eq. (10), `main.tex:284-289`), polynomial-in-$q$ form:
$\mathsf{P}\{\nu_n = s\} = \sum_{k=s-1}^{n-1} \binom{n-1}{k} \mathsf{P}\{\nu_k = s-1\}
p_{n-k} q^{k(n-k)}$ for $n \ge s > 1$. -/
theorem componentProbPoly_recurrence {n s : ℕ} (hs : 1 < s) (hns : s ≤ n) (q : ℝ) :
    componentProbPoly n s q =
      ∑ k ∈ Finset.Icc (s - 1) (n - 1),
        ((n - 1).choose k : ℝ) * componentProbPoly k (s - 1) q *
          connectedProbPoly (n - k) q * q ^ (k * (n - k)) := by
  have hs1 : s - 1 + 1 = s := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := mul_componentProbPoly_succ n (s - 1) q
  rw [hs1, ← Finset.sum_range_reflect] at hrec
  simp only [Nat.add_sub_cancel] at hrec
  have hsub : Finset.Icc (s - 1) (n - 1) ⊆ Finset.range (n + 1) := fun k hk ↦ by
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.Icc (s - 1) (n - 1) →
      (n.choose (n - k) : ℝ) * q ^ ((n - k) * (n - (n - k))) *
        (((n - k : ℕ) : ℝ) * connectedProbPoly (n - k) q) *
        componentProbPoly (n - (n - k)) (s - 1) q = 0 := by
    intro k hk hnot
    simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hk hnot
    have hnk : n - (n - k) = k := by omega
    rcases hnot with hlt | hgt
    · rw [hnk, componentProbPoly_of_gt hlt, mul_zero]
    · have hkn : k = n := by omega
      subst hkn
      simp
  rw [← Finset.sum_subset hsub hzero] at hrec
  have hcongr : ∑ k ∈ Finset.Icc (s - 1) (n - 1),
        (n.choose (n - k) : ℝ) * q ^ ((n - k) * (n - (n - k))) *
          (((n - k : ℕ) : ℝ) * connectedProbPoly (n - k) q) *
          componentProbPoly (n - (n - k)) (s - 1) q =
      (n : ℝ) * ∑ k ∈ Finset.Icc (s - 1) (n - 1),
        ((n - 1).choose k : ℝ) * componentProbPoly k (s - 1) q *
          connectedProbPoly (n - k) q * q ^ (k * (n - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := by simp only [Finset.mem_Icc] at hk; omega
    have hnk : n - (n - k) = k := Nat.sub_sub_self hk_le
    have hch := choose_mul_sub_eq hk_le
    rw [hnk, mul_comm (n - k) k]
    calc (n.choose (n - k) : ℝ) * q ^ (k * (n - k)) *
            (((n - k : ℕ) : ℝ) * connectedProbPoly (n - k) q) *
            componentProbPoly k (s - 1) q
        = ((n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ)) * componentProbPoly k (s - 1) q *
            connectedProbPoly (n - k) q * q ^ (k * (n - k)) := by ring
      _ = (n : ℝ) * (((n - 1).choose k : ℝ) * componentProbPoly k (s - 1) q *
            connectedProbPoly (n - k) q * q ^ (k * (n - k))) := by rw [hch]; ring
  rw [hcongr] at hrec
  exact mul_left_cancel₀ hn_ne hrec

/-- **Lemma 6** (Eq. (10), `main.tex:284-289`), probability form on $G(n, p)$:
$\mathsf{P}\{\nu_n = s\} = \sum_{k=s-1}^{n-1} \binom{n-1}{k} \mathsf{P}\{\nu_k = s-1\}
p_{n-k} (1 - p)^{k(n-k)}$ for $n \ge s > 1$. -/
theorem componentProb_recurrence {n s : ℕ} (hs : 1 < s) (hns : s ≤ n) (p : unitInterval) :
    componentProb n s p =
      ∑ k ∈ Finset.Icc (s - 1) (n - 1),
        ((n - 1).choose k : ℝ) * componentProb k (s - 1) p *
          connectedProb (n - k) p * (1 - (p : ℝ)) ^ (k * (n - k)) := by
  simp_rw [componentProb_eq_componentProbPoly, connectedProb_eq_connectedProbPoly]
  exact componentProbPoly_recurrence hs hns (1 - (p : ℝ))

/-! ### 3. Lemma 5 (Eq. (8)) and Eq. (9) -/

/-- Eq. (9) (`main.tex:274`), polynomial-in-$q$ form:
$n = \sum_{k=0}^n \binom{n}{k} q^{k(n-k)} k p_k$. -/
theorem sum_choose_mul_connectedProbPoly (n : ℕ) (q : ℝ) :
    (n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * q ^ (k * (n - k)) * (k : ℝ) * connectedProbPoly k q := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlhs : ∑ s ∈ Finset.range n, (n : ℝ) * componentProbPoly n (s + 1) q = (n : ℝ) := by
      rw [← Finset.mul_sum]
      have hsum := sum_componentProbPoly n q
      rw [Finset.sum_range_succ', componentProbPoly_zero_right_of_ne hn, add_zero] at hsum
      rw [hsum, mul_one]
    rw [← hlhs]
    simp_rw [mul_componentProbPoly_succ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [← Finset.mul_sum]
      have hle : n - k + 1 ≤ n := by
        have := Finset.mem_range.mp hk
        omega
      have hsub : ∑ s ∈ Finset.range (n - k + 1), componentProbPoly (n - k) s q =
          ∑ s ∈ Finset.range n, componentProbPoly (n - k) s q :=
        Finset.sum_subset (Finset.range_mono hle) fun s _ hs2 ↦
          componentProbPoly_of_gt (by simp only [Finset.mem_range, not_lt] at hs2; omega) q
      rw [← hsub, sum_componentProbPoly, mul_one, ← mul_assoc]

/-- Eq. (9) (`main.tex:274`), probability form on $G(n, p)$:
$n = \sum_{k=0}^n \binom{n}{k} (1 - p)^{k(n-k)} k p_k$. -/
theorem sum_choose_mul_connectedProb (n : ℕ) (p : unitInterval) :
    (n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (k * (n - k)) * (k : ℝ) * connectedProb k p := by
  simp_rw [connectedProb_eq_connectedProbPoly]
  exact sum_choose_mul_connectedProbPoly n (1 - (p : ℝ))

/-- **Lemma 5** (Eq. (8), `main.tex:262-266`), polynomial-in-$q$ form:
$p_n = 1 - \sum_{k=1}^{n-1} \binom{n-1}{k} q^{k(n-k)} p_{n-k}$ for $n \ge 1$. -/
theorem connectedProbPoly_recurrence {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    connectedProbPoly n q =
      1 - ∑ k ∈ Finset.Icc 1 (n - 1),
        ((n - 1).choose k : ℝ) * q ^ (k * (n - k)) * connectedProbPoly (n - k) q := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := sum_choose_mul_connectedProbPoly n q
  rw [← Finset.sum_range_reflect] at hsum
  simp only [Nat.add_sub_cancel] at hsum
  rw [Finset.sum_range_succ'] at hsum
  simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, Nat.sub_self, mul_zero,
    pow_zero, one_mul] at hsum
  have hrange : ∑ k ∈ Finset.range n,
        (n.choose (n - (k + 1)) : ℝ) * q ^ ((n - (k + 1)) * (n - (n - (k + 1)))) *
          ((n - (k + 1) : ℕ) : ℝ) * connectedProbPoly (n - (k + 1)) q =
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
        ((n - 1).choose k : ℝ) * q ^ (k * (n - k)) * connectedProbPoly (n - k) q := by
    have hn_eq : n = n - 1 + 1 := by omega
    nth_rw 1 [hn_eq]
    rw [Finset.sum_range_succ]
    rw [← hn_eq]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        exact ⟨k - 1, by omega, by omega⟩)
      (fun m hm ↦ ?_)
    have hm_le : m + 1 ≤ n := by simp only [Finset.mem_range] at hm; omega
    have hnk : n - (n - (m + 1)) = m + 1 := Nat.sub_sub_self hm_le
    have hch := choose_mul_sub_eq hm_le
    rw [hnk, mul_comm (n - (m + 1)) (m + 1)]
    calc (n.choose (n - (m + 1)) : ℝ) * q ^ ((m + 1) * (n - (m + 1))) *
            ((n - (m + 1) : ℕ) : ℝ) * connectedProbPoly (n - (m + 1)) q
        = ((n.choose (n - (m + 1)) : ℝ) * ((n - (m + 1) : ℕ) : ℝ)) *
            q ^ ((m + 1) * (n - (m + 1))) * connectedProbPoly (n - (m + 1)) q := by ring
      _ = (n : ℝ) * (((n - 1).choose (m + 1) : ℝ) * q ^ ((m + 1) * (n - (m + 1))) *
            connectedProbPoly (n - (m + 1)) q) := by rw [hch]; ring
  rw [hrange] at hsum
  have h1 : (n : ℝ) * (connectedProbPoly n q +
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((n - 1).choose k : ℝ) * q ^ (k * (n - k)) * connectedProbPoly (n - k) q) =
      (n : ℝ) * 1 := by linarith
  have h2 := mul_left_cancel₀ hn_ne h1
  linarith

/-- **Lemma 5** (Eq. (8), `main.tex:262-266`), probability form on $G(n, p)$:
$p_n = 1 - \sum_{k=1}^{n-1} \binom{n-1}{k} (1 - p)^{k(n-k)} p_{n-k}$ for $n \ge 1$. -/
theorem connectedProb_recurrence {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    connectedProb n p =
      1 - ∑ k ∈ Finset.Icc 1 (n - 1),
        ((n - 1).choose k : ℝ) * (1 - (p : ℝ)) ^ (k * (n - k)) * connectedProb (n - k) p := by
  simp_rw [connectedProb_eq_connectedProbPoly]
  exact connectedProbPoly_recurrence hn (1 - (p : ℝ))

/-! ### 4. Eq. (7) and Lemma 3 ($A = e^B$) -/

private lemma eq_of_X_mul_eq {F G : PowerSeries ℝ}
    (h : PowerSeries.X * F = PowerSeries.X * G) : F = G := by
  ext n
  simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) h

private lemma derivative_C_mul (c : ℝ) (F : PowerSeries ℝ) :
    PowerSeries.derivative (PowerSeries.C c * F) =
      PowerSeries.C c * PowerSeries.derivative F := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  ring

private lemma sgBs_zero (q : ℝ) : sgBs 0 q = 1 := by
  ext (_ | n)
  · simp [sgBs_def]
  · simp [sgBs_def, componentProbPoly_zero_right_of_ne (Nat.succ_ne_zero n)]

private lemma constantCoeff_sgBs_succ (s : ℕ) (q : ℝ) :
    PowerSeries.constantCoeff (sgBs (s + 1) q) = 0 := by
  simp [sgBs_def, componentProbPoly_zero_of_ne (Nat.succ_ne_zero s)]

private lemma derivative_sgBs_succ (s : ℕ) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.derivative (sgBs (s + 1) q) = PowerSeries.derivative (sgB q) * sgBs s q := by
  apply eq_of_X_mul_eq
  rw [sgBs_def, sgBs_def, sgB_def, X_mul_derivative_sgSeries, ← mul_assoc,
    X_mul_derivative_sgSeries, sgSeries_mul hq]
  congr 1
  ext n
  rw [mul_componentProbPoly_succ, sgConv_def]

/-- Eq. (7) (`main.tex:243`): $B_s = \frac{1}{s!} B^s$ for $q \ne 0$. -/
theorem sgBs_eq_div_factorial_mul_sgB_pow (s : ℕ) {q : ℝ} (hq : q ≠ 0) :
    sgBs s q = PowerSeries.C (1 / (s.factorial : ℝ)) * (sgB q) ^ s := by
  induction s with
  | zero =>
    rw [sgBs_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, mul_one]
  | succ s ih =>
    apply PowerSeries.derivative.ext
    · rw [derivative_sgBs_succ s hq, ih, derivative_C_mul, PowerSeries.derivative_pow,
        Nat.add_sub_cancel]
      have hcast : ((s + 1 : ℕ) : PowerSeries ℝ) = PowerSeries.C ((s + 1 : ℕ) : ℝ) :=
        (map_natCast PowerSeries.C (s + 1)).symm
      have hfac : (1 / ((s + 1).factorial : ℝ)) * ((s + 1 : ℕ) : ℝ) =
          1 / (s.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hs1 : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
        have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        field_simp [hs1, hsf]
      rw [hcast]
      calc PowerSeries.derivative (sgB q) *
              (PowerSeries.C (1 / (s.factorial : ℝ)) * (sgB q) ^ s)
          = (PowerSeries.C (1 / ((s + 1).factorial : ℝ)) *
              PowerSeries.C ((s + 1 : ℕ) : ℝ)) * (sgB q) ^ s *
              PowerSeries.derivative (sgB q) := by
            rw [← map_mul, hfac]
            ring
        _ = PowerSeries.C (1 / ((s + 1).factorial : ℝ)) *
              (PowerSeries.C ((s + 1 : ℕ) : ℝ) * (sgB q) ^ s *
                PowerSeries.derivative (sgB q)) := by ring
    · rw [constantCoeff_sgBs_succ, map_mul, PowerSeries.constantCoeff_C, map_pow,
        constantCoeff_sgB, zero_pow (Nat.succ_ne_zero s), mul_zero]

/-- **Lemma 3** (`main.tex:230-234`): $A = e^B$ as formal power series for
$q \ne 0$. -/
theorem sgA_eq_exp_subst_sgB {q : ℝ} (hq : q ≠ 0) :
    sgA q = (PowerSeries.exp ℝ).subst (sgB q) := by
  ext n
  rw [PowerSeries.coeff_subst' (hasSubst_sgB q)]
  have hterm : ∀ s : ℕ,
      PowerSeries.coeff s (PowerSeries.exp ℝ) • PowerSeries.coeff n ((sgB q) ^ s) =
        PowerSeries.coeff n (sgBs s q) := fun s ↦ by
    rw [sgBs_eq_div_factorial_mul_sgB_pow s hq, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp]
    simp [smul_eq_mul]
  simp_rw [hterm]
  have hsupp : (Function.support fun s ↦ PowerSeries.coeff n (sgBs s q)) ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro s hs
    rw [Function.mem_support] at hs
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    exact hs (by simp [sgBs_def, componentProbPoly_of_gt (by omega : n < s)])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [sgBs_def, sgA_def, coeff_sgSeries, ← Finset.sum_div, sum_componentProbPoly]

/-- Formal $x$-derivative identity $A' = A B'$ (`main.tex:269-270`) for $q \ne 0$. -/
theorem derivative_sgA_eq_sgA_mul_derivative_sgB {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.derivative (sgA q) = sgA q * PowerSeries.derivative (sgB q) := by
  conv_lhs => rw [sgA_eq_exp_subst_sgB hq]
  rw [PowerSeries.derivative_subst (hasSubst_sgB q), PowerSeries.derivative_exp,
    ← sgA_eq_exp_subst_sgB hq]

/-! ### 5. Lemma 1 (Eq. (2)) and Lemma 2 (Eq. (3): $A(x,y) = e^{B(x,y)}$) -/

private lemma sum_piAntidiag_fin_succ {M : Type*} [AddCommMonoid M] (s n : ℕ)
    (F : (Fin (s + 1) → ℕ) → M) :
    ∑ v ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n, F v =
      ∑ m ∈ Finset.range (n + 1),
        ∑ w ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (n - m),
          F (Fin.cons m w) := by
  rw [(Finset.sum_sigma (Finset.range (n + 1))
    (fun m ↦ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (n - m))
    (fun p ↦ F (Fin.cons p.1 p.2))).symm]
  refine Finset.sum_bij (fun v _ ↦ ⟨v 0, Fin.tail v⟩)
    (fun v hv ↦ by
      rw [Finset.mem_piAntidiag] at hv
      have hsum := hv.1; rw [Fin.sum_univ_succ] at hsum
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag,
        Finset.mem_univ, implies_true, and_true]
      exact ⟨by omega, by change ∑ i : Fin s, v i.succ = n - v 0; omega⟩)
    (fun v₁ _ v₂ _ h ↦ by
      rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂,
        (Sigma.mk.inj_iff.mp h).1, eq_of_heq (Sigma.mk.inj_iff.mp h).2])
    (fun ⟨m, w⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hp
      refine ⟨Fin.cons m w, ?_, by simp⟩
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      change m + Finset.univ.sum w = n
      rw [hp.2.1, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hp.1)])
    (fun v _ ↦ by dsimp; rw [Fin.cons_self_tail])

private lemma multinomial_fin_cons (s m : ℕ) (w : Fin s → ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin (s + 1))) (Fin.cons m w) =
      (m + ∑ i : Fin s, w i).choose m *
        Nat.multinomial (Finset.univ : Finset (Fin s)) w := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos Finset.univ (Fin.cons m w))
  have h1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (s + 1))) (Fin.cons m w)
  have h2 := Nat.multinomial_spec (Finset.univ : Finset (Fin s)) w
  have hch := Nat.add_choose_mul_factorial_mul_factorial m (∑ i : Fin s, w i)
  rw [← Nat.choose_symm_add] at hch
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h1 ⊢
  calc (m ! * ∏ i : Fin s, (w i)!) *
          Nat.multinomial (Finset.univ : Finset (Fin (s + 1))) (Fin.cons m w)
      = (m + ∑ i : Fin s, w i)! := h1
    _ = (m + ∑ i : Fin s, w i).choose m * m ! * (∑ i : Fin s, w i)! := hch.symm
    _ = (m + ∑ i : Fin s, w i).choose m * m ! *
          ((∏ i : Fin s, (w i)!) * Nat.multinomial Finset.univ w) := by rw [← h2]
    _ = (m ! * ∏ i : Fin s, (w i)!) *
          ((m + ∑ i : Fin s, w i).choose m * Nat.multinomial Finset.univ w) := by ring

private lemma multinomial_comp_equiv {d : ℕ} (σ : Fin d ≃ Fin d) (v : Fin d → ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin d)) (v ∘ σ) =
      Nat.multinomial (Finset.univ : Finset (Fin d)) v := by
  simp only [Nat.multinomial, Function.comp_apply,
    Equiv.sum_comp σ v, Equiv.prod_comp σ (fun i ↦ (v i)!)]

private lemma sum_piAntidiag_comp_equiv {M : Type*} [AddCommMonoid M] {d : ℕ}
    (σ : Fin d ≃ Fin d) (n : ℕ) (F : (Fin d → ℕ) → M) :
    ∑ v ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) n, F (v ∘ σ) =
      ∑ v ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) n, F v :=
  Finset.sum_bij (fun v _ ↦ v ∘ σ)
    (fun v hv ↦ by
      rw [Finset.mem_piAntidiag] at hv ⊢
      exact ⟨(Equiv.sum_comp σ v).trans hv.1, fun _ _ ↦ Finset.mem_univ _⟩)
    (fun v₁ _ v₂ _ h ↦ by ext i; simpa using congrFun h (σ.symm i))
    (fun w hw ↦ ⟨w ∘ σ.symm, by
      rw [Finset.mem_piAntidiag] at hw ⊢
      exact ⟨(Equiv.sum_comp σ.symm w).trans hw.1, fun _ _ ↦ Finset.mem_univ _⟩,
      by ext i; simp⟩)
    (fun _ _ ↦ rfl)

/-- **Lemma 1** (Eq. (2), `main.tex:151-157`), natural-number multinomial form:
$s! A_{n,k,s} = \sum_{n_1+\dots+n_s=n} \sum_{k_1+\dots+k_s=k} \binom{n}{n_1,\dots,n_s}
\prod_{i=1}^s B_{n_i, k_i}$. -/
theorem factorial_mul_graphCount_eq_sum (n k s : ℕ) :
    s.factorial * graphCount n k s =
      ∑ n_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n,
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k,
          Nat.multinomial Finset.univ n_vec *
            ∏ i : Fin s, connectedGraphCount (n_vec i) (k_vec i) := by
  induction s generalizing n k with
  | zero =>
    have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [Nat.factorial_zero, one_mul, graphCount_zero_of_ne (Or.inl hk), hempty]
        simp [Finset.piAntidiag_empty_of_ne_zero hk]
    · rw [Nat.factorial_zero, one_mul, graphCount_zero_right_of_ne hn, hempty]
      simp [Finset.piAntidiag_empty_of_ne_zero hn]
  | succ s ih =>
    let W (n_vec k_vec : Fin (s + 1) → ℕ) : ℕ :=
      Nat.multinomial Finset.univ n_vec *
        ∏ j : Fin (s + 1), connectedGraphCount (n_vec j) (k_vec j)
    have hcoord0 :
        n * (s.factorial * graphCount n k (s + 1)) =
          ∑ n_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n,
            ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) k,
              n_vec 0 * W n_vec k_vec := by
      rw [← mul_left_comm, mul_graphCount_succ, Finset.mul_sum, sum_piAntidiag_fin_succ s n]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp_rw [sum_piAntidiag_fin_succ s k]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h_ih : s.factorial *
          (n.choose m * m * (connectedGraphCount m j * graphCount (n - m) (k - j) s)) =
        n.choose m * m * connectedGraphCount m j *
          (s.factorial * graphCount (n - m) (k - j) s) := by ring
      rw [h_ih, ih (n - m) (k - j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n_tail hn_tail ↦ ?_
      rw [Finset.mem_piAntidiag] at hn_tail
      have hsum_n : m + ∑ i : Fin s, n_tail i = n := by
        change m + Finset.univ.sum n_tail = n
        rw [hn_tail.1, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k_tail _ ↦ ?_
      dsimp only [W]
      rw [multinomial_fin_cons, hsum_n, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
      simp only [Fin.cons_succ]; ring
    have hcoord : ∀ i : Fin (s + 1),
        n * (s.factorial * graphCount n k (s + 1)) =
          ∑ n_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n,
            ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) k,
              n_vec i * W n_vec k_vec := fun i ↦ by
      rw [hcoord0]
      let σ := Equiv.swap (0 : Fin (s + 1)) i
      rw [← sum_piAntidiag_comp_equiv σ n]
      refine Finset.sum_congr rfl fun n_vec _ ↦ ?_
      rw [← sum_piAntidiag_comp_equiv σ k]
      refine Finset.sum_congr rfl fun k_vec _ ↦ ?_
      have h0 : (n_vec ∘ σ) 0 = n_vec i := by simp [σ]
      have hW : W (n_vec ∘ σ) (k_vec ∘ σ) = W n_vec k_vec := by
        dsimp [W]; rw [multinomial_comp_equiv σ n_vec,
          Equiv.prod_comp σ (fun j ↦ connectedGraphCount (n_vec j) (k_vec j))]
      rw [h0, hW]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [graphCount_zero_of_ne (Or.inr (Nat.succ_ne_zero s)), mul_zero]; symm
      refine Finset.sum_eq_zero fun n_vec hn_vec ↦ Finset.sum_eq_zero fun k_vec _ ↦ ?_
      rw [Finset.mem_piAntidiag] at hn_vec
      have hn0 : n_vec 0 = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans hn_vec.1.le)
      rw [Fin.prod_univ_succ, hn0, connectedGraphCount_zero, zero_mul, mul_zero]
    · have hsum_i := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin (s + 1)))) ↦
        hcoord i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_i
      have hrhs_sum :
          (∑ i : Fin (s + 1),
            ∑ n_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n,
              ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) k,
                n_vec i * W n_vec k_vec) =
          n * ∑ n_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n,
            ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) k,
              W n_vec k_vec := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n_vec hn_vec ↦ ?_
        rw [Finset.mem_piAntidiag] at hn_vec; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k_vec _ ↦ by rw [← Finset.sum_mul, hn_vec.1]
      have hfinal : n * ((s + 1).factorial * graphCount n k (s + 1)) =
          n * ∑ n_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n,
            ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) k,
              W n_vec k_vec := by
        calc n * ((s + 1).factorial * graphCount n k (s + 1))
            = (s + 1) * (n * (s.factorial * graphCount n k (s + 1))) := by
              rw [Nat.factorial_succ]; ring
          _ = _ := hsum_i.trans hrhs_sum
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) hfinal

/-- **Lemma 1** (Eq. (2), `main.tex:151-157`), real quotient form:
if $(n, k, s) \ne (0, 0, 0)$, then
$A_{n,k,s} = \sum_{n_1+\dots+n_s=n} \sum_{k_1+\dots+k_s=k} \frac{n!}{s!}
\frac{B_{n_1,k_1} \cdots B_{n_s,k_s}}{n_1! \cdots n_s!}$. -/
theorem graphCount_eq_sum_connectedGraphCount {n k s : ℕ}
    (h : ¬ (n = 0 ∧ k = 0 ∧ s = 0)) :
    (graphCount n k s : ℝ) =
      ∑ n_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n,
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k,
          ((n.factorial : ℝ) / (s.factorial : ℝ)) *
            ((∏ i : Fin s, (connectedGraphCount (n_vec i) (k_vec i) : ℝ)) /
              (∏ i : Fin s, ((n_vec i).factorial : ℝ))) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rcases eq_or_ne n 0 with rfl | hn
    · have hk : k ≠ 0 := fun hk0 ↦ h ⟨rfl, hk0, rfl⟩
      rw [graphCount_zero_of_ne (Or.inl hk), hempty]
      simp [Finset.piAntidiag_empty_of_ne_zero hk]
    · rw [graphCount_zero_right_of_ne hn, hempty]
      simp [Finset.piAntidiag_empty_of_ne_zero hn]
  · have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hnat : ((s.factorial * graphCount n k s : ℕ) : ℝ) =
        ((∑ n_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n,
          ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k,
            Nat.multinomial Finset.univ n_vec *
              ∏ i : Fin s, connectedGraphCount (n_vec i) (k_vec i) : ℕ) : ℝ) := by
      exact_mod_cast factorial_mul_graphCount_eq_sum n k s
    push_cast at hnat
    apply mul_left_cancel₀ hsf
    rw [hnat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n_vec hn_vec ↦ ?_
    rw [Finset.mem_piAntidiag] at hn_vec
    have hspec : (∏ i : Fin s, ((n_vec i).factorial : ℝ)) *
        (Nat.multinomial Finset.univ n_vec : ℝ) = (n.factorial : ℝ) := by
      have h1 := Nat.multinomial_spec (Finset.univ : Finset (Fin s)) n_vec
      rw [hn_vec.1] at h1
      exact_mod_cast h1
    have hprod_ne : (∏ i : Fin s, ((n_vec i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k_vec _ ↦ ?_
    rw [← hspec]
    field_simp [hsf, hprod_ne]

private lemma bivarAs_zero (y : ℝ) : bivarAs 0 y = 1 := by
  ext (_ | n)
  · simp [bivarAs_def]
  · simp [bivarAs_def, graphCount_zero_right_of_ne (Nat.succ_ne_zero n)]

private lemma constantCoeff_bivarAs_succ (s : ℕ) (y : ℝ) :
    PowerSeries.constantCoeff (bivarAs (s + 1) y) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, bivarAs_def, PowerSeries.coeff_mk]
  simp [graphCount_zero_of_ne (Or.inr (Nat.succ_ne_zero s))]

private lemma X_mul_derivative_mk_div_factorial (r : ℕ → ℝ) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.mk fun n ↦ r n / (n.factorial : ℝ)) =
      PowerSeries.mk fun n ↦ (n : ℝ) * r n / (n.factorial : ℝ) := by
  ext (_ | n)
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    push_cast; ring

private lemma derivative_bivarAs_succ (s : ℕ) (y : ℝ) :
    PowerSeries.derivative (bivarAs (s + 1) y) =
      PowerSeries.derivative (bivarB y) * bivarAs s y := by
  apply eq_of_X_mul_eq
  rw [bivarAs_def, bivarAs_def, bivarB_def, X_mul_derivative_mk_div_factorial, ← mul_assoc,
    X_mul_derivative_mk_div_factorial]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hnum : (n : ℝ) * (∑ k ∈ Finset.range (n.choose 2 + 1),
        (graphCount n k (s + 1) : ℝ) * y ^ k) =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (m : ℝ) *
        (∑ j ∈ Finset.range (m.choose 2 + 1), (connectedGraphCount m j : ℝ) * y ^ j) *
        (∑ i ∈ Finset.range ((n - m).choose 2 + 1), (graphCount (n - m) i s : ℝ) * y ^ i) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (n.choose 2 + 1),
        (n : ℝ) * ((graphCount n k (s + 1) : ℝ) * y ^ k) =
          ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (m : ℝ) *
            ∑ j ∈ Finset.range (k + 1),
              ((connectedGraphCount m j : ℝ) * y ^ j) *
                ((graphCount (n - m) (k - j) s : ℝ) * y ^ (k - j)) := by
      intro k _
      have hmul : (n : ℝ) * (graphCount n k (s + 1) : ℝ) =
          ((n * graphCount n k (s + 1) : ℕ) : ℝ) := by push_cast; rfl
      rw [← mul_assoc, hmul, mul_graphCount_succ]
      push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : y ^ k = y ^ j * y ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
      rw [hpow]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsplit := choose_two_split' hle
    let f : ℕ → ℝ := fun j ↦ (connectedGraphCount m j : ℝ) * y ^ j
    let g : ℕ → ℝ := fun i ↦ (graphCount (n - m) i s : ℝ) * y ^ i
    have hf : ∀ j > m.choose 2, f j = 0 := fun j hj ↦ by
      simp [f, connectedGraphCount_of_gt_edges hj]
    have hg : ∀ i > (n - m).choose 2, g i = 0 := fun i hi ↦ by
      simp [g, graphCount_of_gt_edges hi]
    have hconv := sum_range_mul_sum_range_eq (C := n.choose 2) (by omega) f g hf hg
    rw [← Finset.mul_sum, ← hconv]; ring
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hch : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfnm : ((n - m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hchm : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [← hch]; field_simp [hfm, hfnm, hchm]

/-- Eq. (4) (`main.tex:190`):
$\sum_{n,k} \frac{A_{n,k,s}}{n!} x^n y^k = \frac{1}{s!} B(x,y)^s$. -/
theorem bivarAs_eq_div_factorial_mul_bivarB_pow (s : ℕ) (y : ℝ) :
    bivarAs s y = PowerSeries.C (1 / (s.factorial : ℝ)) * (bivarB y) ^ s := by
  induction s with
  | zero =>
    rw [bivarAs_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, mul_one]
  | succ s ih =>
    apply PowerSeries.derivative.ext
    · rw [derivative_bivarAs_succ s y, ih, derivative_C_mul, PowerSeries.derivative_pow,
        Nat.add_sub_cancel]
      have hcast : ((s + 1 : ℕ) : PowerSeries ℝ) = PowerSeries.C ((s + 1 : ℕ) : ℝ) :=
        (map_natCast PowerSeries.C (s + 1)).symm
      have hfac : (1 / ((s + 1).factorial : ℝ)) * ((s + 1 : ℕ) : ℝ) =
          1 / (s.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hs1 : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
        have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        field_simp [hs1, hsf]
      rw [hcast]
      calc PowerSeries.derivative (bivarB y) *
              (PowerSeries.C (1 / (s.factorial : ℝ)) * (bivarB y) ^ s)
          = (PowerSeries.C (1 / ((s + 1).factorial : ℝ)) *
              PowerSeries.C ((s + 1 : ℕ) : ℝ)) * (bivarB y) ^ s *
              PowerSeries.derivative (bivarB y) := by rw [← map_mul, hfac]; ring
        _ = PowerSeries.C (1 / ((s + 1).factorial : ℝ)) *
              (PowerSeries.C ((s + 1 : ℕ) : ℝ) * (bivarB y) ^ s *
                PowerSeries.derivative (bivarB y)) := by ring
    · rw [constantCoeff_bivarAs_succ, map_mul, PowerSeries.constantCoeff_C, map_pow,
        constantCoeff_bivarB, zero_pow (Nat.succ_ne_zero s), mul_zero]

/-- **Lemma 2** (Eq. (3), `main.tex:176-180`): $A(x, y) = e^{B(x, y)}$. -/
theorem bivarA_eq_exp_subst_bivarB (y : ℝ) :
    bivarA y = (PowerSeries.exp ℝ).subst (bivarB y) := by
  ext n
  rw [PowerSeries.coeff_subst' (hasSubst_bivarB y)]
  have hterm : ∀ s : ℕ,
      PowerSeries.coeff s (PowerSeries.exp ℝ) • PowerSeries.coeff n ((bivarB y) ^ s) =
        PowerSeries.coeff n (bivarAs s y) := fun s ↦ by
    rw [bivarAs_eq_div_factorial_mul_bivarB_pow s y, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_exp]
    simp [smul_eq_mul]
  simp_rw [hterm]
  have hsupp : (Function.support fun s ↦ PowerSeries.coeff n (bivarAs s y)) ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro s hs
    rw [Function.mem_support] at hs; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    exact hs (by simp [bivarAs_def, graphCount_of_gt_components (by omega : n < s)])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [bivarAs_def, bivarA_def, PowerSeries.coeff_mk, ← Finset.sum_div]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← edgeGraphCount_eq_sum_graphCount]

/-- Binomial edge expansion of $A(x, y)$ (`main.tex:210`):
$A(x, y) = \sum_{n=0}^\infty (1 + y)^{\binom{n}{2}} \frac{x^n}{n!}$. -/
theorem bivarA_eq_mk_one_add_pow (y : ℝ) :
    bivarA y = PowerSeries.mk fun n ↦ (1 + y) ^ n.choose 2 / (n.factorial : ℝ) := by
  ext n
  rw [bivarA_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  congr 1; rw [add_comm 1 y, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [edgeGraphCount_eq_choose, one_pow, mul_one, mul_comm (y ^ k)]

/-! ### 6. Lemma 7 (Eqs. (11)–(12)) and Counterexample to the Literal Printed Form -/

private lemma eq_of_derivative_eq_mul {F G H : PowerSeries ℝ}
    (hF : PowerSeries.derivative F = F * H)
    (hG : PowerSeries.derivative G = G * H)
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    · have hFn := congrArg (PowerSeries.coeff n) hF
      have hGn := congrArg (PowerSeries.coeff n) hG
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hFn hGn
      have hsum :
          ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 H =
          ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 H :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [Finset.mem_antidiagonal] at hp
          rw [ih p.1 (by omega)]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hn1 (hFn.trans (hsum.trans hGn.symm))

private lemma constantCoeff_rescale_eq (a : ℝ) (f : PowerSeries ℝ) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma derivative_rescale (a : ℝ) (f : PowerSeries ℝ) :
    PowerSeries.derivative (PowerSeries.rescale a f) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.derivative f) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    pow_succ']
  ring

private lemma derivative_sgB_eq_exp_subst {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.derivative (sgB q) =
      (PowerSeries.exp ℝ).subst (PowerSeries.rescale (1 / q) (sgB q) - sgB q) := by
  let D : PowerSeries ℝ := PowerSeries.rescale (1 / q) (sgB q) - sgB q
  have hD0 : PowerSeries.constantCoeff D = 0 := by
    simp [D, constantCoeff_rescale_eq]
  have hsD : PowerSeries.HasSubst D := PowerSeries.HasSubst.of_constantCoeff_zero' hD0
  have hderivA : PowerSeries.derivative (sgA q) = PowerSeries.rescale (1 / q) (sgA q) := by
    rw [sgA_def, derivative_sgSeries hq]
    ext n
    rw [PowerSeries.coeff_rescale, coeff_sgSeries, coeff_sgSeries, one_div, ← inv_pow,
      div_eq_mul_inv]
    ring
  let H : PowerSeries ℝ := PowerSeries.derivative (PowerSeries.rescale (1 / q) (sgB q))
  have hFG : sgA q * (PowerSeries.exp ℝ).subst D = PowerSeries.rescale (1 / q) (sgA q) := by
    refine eq_of_derivative_eq_mul (H := H) ?_ ?_ ?_
    · rw [Derivation.leibniz, PowerSeries.derivative_subst hsD, PowerSeries.derivative_exp,
        derivative_sgA_eq_sgA_mul_derivative_sgB hq]
      simp only [smul_eq_mul]
      have hD_add : PowerSeries.derivative D + PowerSeries.derivative (sgB q) = H := by
        rw [← map_add, sub_add_cancel]
      rw [← hD_add]; ring
    · rw [derivative_rescale, derivative_sgA_eq_sgA_mul_derivative_sgB hq, map_mul]
      dsimp only [H]
      rw [derivative_rescale]; ring
    · rw [map_mul, constantCoeff_rescale_eq, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_subst' hsD,
        finsum_eq_single _ 0 (fun d hd ↦ by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hD0, zero_pow hd, smul_zero])]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hunit : IsUnit (sgA q) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [sgA_def])
  apply hunit.mul_right_inj.mp
  rw [hFG, ← hderivA, derivative_sgA_eq_sgA_mul_derivative_sgB hq]

private lemma coeff_pow_eq_sum_piAntidiag (f : PowerSeries ℝ) (s n : ℕ) :
    PowerSeries.coeff n (f ^ s) =
      ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n,
        ∏ i : Fin s, PowerSeries.coeff (k_vec i) f := by
  induction s generalizing n with
  | zero =>
    have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [pow_zero, PowerSeries.coeff_one, hempty]
      simp [hn, Finset.piAntidiag_empty_of_ne_zero hn]
  | succ s ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_piAntidiag_fin_succ]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ih (n - m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

private lemma sum_choose_two_le_choose_two_sum {s : ℕ} (k_vec : Fin s → ℕ) :
    ∑ i : Fin s, (k_vec i).choose 2 ≤ (∑ i : Fin s, k_vec i).choose 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hsplit := choose_two_split' (Nat.le_add_right (k_vec 0) (∑ i : Fin s, k_vec i.succ))
    rw [Nat.add_sub_cancel_left] at hsplit
    have hle := ih (fun i ↦ k_vec i.succ); omega

@[fun_prop]
private lemma continuous_connectedProbPoly (m : ℕ) : Continuous (connectedProbPoly m) := by
  have : connectedProbPoly m = fun q ↦ ∑ k ∈ Finset.range (m.choose 2 + 1),
      (connectedGraphCount m k : ℝ) * (1 - q) ^ k * q ^ (m.choose 2 - k) := by
    ext q; exact connectedProbPoly_def m q
  rw [this]; fun_prop

private lemma eq_zero_of_continuous_of_eq_of_ne_zero {F G : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ q : ℝ, q ≠ 0 → F q = G q) :
    F 0 = G 0 :=
  tendsto_nhds_unique (hF.continuousAt.continuousWithinAt (s := {0}ᶜ))
    ((hG.continuousAt.continuousWithinAt (s := {0}ᶜ)).congr'
      (eventually_nhdsWithin_of_forall fun q hq ↦ (h q (Set.mem_compl_singleton_iff.mp hq)).symm))

/-- **Lemma 7, Part 1** (repaired Eq. (11), `main.tex:311-313, 318-329`), polynomial-in-$q$
form: for all $n \ge 1$, extracting $[x^n]$ from $B' = e^{B(x/q) - B(x)}$ gives
$p_{n+1} = \sum_{s=1}^n \sum_{k_1+\dots+k_s=n} \frac{n!}{s! k_1!\cdots k_s!}
\left(\prod_{i=1}^s (1 - q^{k_i}) p_{k_i}\right) q^{\binom{n}{2} - \sum_{i=1}^s \binom{k_i}{2}}$. -/
theorem connectedProbPoly_succ_eq_sum_piAntidiag {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    connectedProbPoly (n + 1) q =
      ∑ s ∈ Finset.Icc 1 n,
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n,
          ((n.factorial : ℝ) / ((s.factorial : ℝ) * ∏ i : Fin s, ((k_vec i).factorial : ℝ))) *
            (∏ i : Fin s, (1 - q ^ (k_vec i)) * connectedProbPoly (k_vec i) q) *
              q ^ (n.choose 2 - ∑ i : Fin s, (k_vec i).choose 2) := by
  have hne : ∀ q' : ℝ, q' ≠ 0 →
      connectedProbPoly (n + 1) q' =
        ∑ s ∈ Finset.Icc 1 n,
          ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n,
            ((n.factorial : ℝ) / ((s.factorial : ℝ) * ∏ i : Fin s, ((k_vec i).factorial : ℝ))) *
              (∏ i : Fin s, (1 - q' ^ (k_vec i)) * connectedProbPoly (k_vec i) q') *
                q' ^ (n.choose 2 - ∑ i : Fin s, (k_vec i).choose 2) := by
    intro q' hq
    let D : PowerSeries ℝ := PowerSeries.rescale (1 / q') (sgB q') - sgB q'
    have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, constantCoeff_rescale_eq]
    have hcoeffD : ∀ k : ℕ, PowerSeries.coeff k D =
        (1 - q' ^ k) * connectedProbPoly k q' / ((k.factorial : ℝ) * q' ^ (k.choose 2 + k)) := by
      intro k; dsimp [D]
      rw [map_sub, PowerSeries.coeff_rescale, sgB_def, coeff_sgSeries, pow_add]
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hqk1 : q' ^ k.choose 2 ≠ 0 := pow_ne_zero _ hq
      have hqk2 : q' ^ k ≠ 0 := pow_ne_zero _ hq
      rw [one_div, inv_pow]; field_simp [hfk, hqk1, hqk2]
    have hD_zero : PowerSeries.coeff 0 D = 0 := by
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hD0
    have hpow_zero : ∀ s : ℕ, s ∉ Finset.Icc 1 n → PowerSeries.coeff n (D ^ s) = 0 := by
      intro s hs; rw [coeff_pow_eq_sum_piAntidiag]
      refine Finset.sum_eq_zero fun k_vec hk_vec ↦ ?_
      rw [Finset.mem_piAntidiag] at hk_vec
      have hsum_k : ∑ i : Fin s, k_vec i = n := hk_vec.1
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs0 | hsn
      · have hs_eq : s = 0 := by omega
        subst hs_eq; have h0 : ∑ i : Fin 0, k_vec i = 0 := rfl; omega
      · have hex : ∃ i : Fin s, k_vec i = 0 := by
          by_contra hall; simp only [not_exists] at hall
          have hge : s ≤ ∑ i : Fin s, k_vec i := by
            calc s = ∑ _i : Fin s, 1 := by simp
              _ ≤ ∑ i : Fin s, k_vec i :=
                  Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (hall i)
          omega
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hD_zero])
    have hEq : PowerSeries.coeff n (PowerSeries.derivative (sgB q')) =
        PowerSeries.coeff n ((PowerSeries.exp ℝ).subst D) :=
      congrArg (PowerSeries.coeff n) (derivative_sgB_eq_exp_subst hq)
    rw [sgB_def, derivative_sgSeries hq, coeff_sgSeries,
      PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hD0)] at hEq
    have hsupp : (Function.support fun s : ℕ ↦
        PowerSeries.coeff s (PowerSeries.exp ℝ) • PowerSeries.coeff n (D ^ s)) ⊆
        (Finset.Icc 1 n : Set ℕ) := by
      intro s hs; rw [Function.mem_support] at hs; rw [Finset.mem_coe]
      by_contra hnot; exact hs (by rw [hpow_zero s hnot, smul_zero])
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hEq
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hqn : q' ^ n ≠ 0 := pow_ne_zero _ hq
    have hqc : q' ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq
    have hlhs : connectedProbPoly (n + 1) q' =
        (n.factorial : ℝ) * q' ^ (n.choose 2 + n) *
          (connectedProbPoly (n + 1) q' / q' ^ n / ((n.factorial : ℝ) * q' ^ n.choose 2)) := by
      rw [pow_add]; field_simp [hfn, hqn, hqc]
    rw [hlhs, hEq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, smul_eq_mul,
      coeff_pow_eq_sum_piAntidiag, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k_vec hk_vec ↦ ?_
    rw [Finset.mem_piAntidiag] at hk_vec
    simp_rw [hcoeffD]
    have hden_prod :
        (∏ i : Fin s, ((k_vec i).factorial : ℝ) * q' ^ ((k_vec i).choose 2 + k_vec i)) =
          (∏ i : Fin s, ((k_vec i).factorial : ℝ)) *
            q' ^ ((∑ i : Fin s, (k_vec i).choose 2) + n) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hk_vec.1]
    have hle_ch : ∑ i : Fin s, (k_vec i).choose 2 ≤ n.choose 2 := by
      rw [← hk_vec.1]; exact sum_choose_two_le_choose_two_sum k_vec
    have hq_split : q' ^ (n.choose 2 + n) =
        q' ^ (n.choose 2 - ∑ i : Fin s, (k_vec i).choose 2) *
          q' ^ ((∑ i : Fin s, (k_vec i).choose 2) + n) := by
      rw [← pow_add, ← add_assoc, Nat.sub_add_cancel hle_ch]
    have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hprodf : (∏ i : Fin s, ((k_vec i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq_den : q' ^ ((∑ i : Fin s, (k_vec i).choose 2) + n) ≠ 0 := pow_ne_zero _ hq
    rw [Finset.prod_div_distrib, hden_prod, hq_split]; field_simp [hsf, hprodf, hq_den]
  rcases eq_or_ne q 0 with rfl | hq
  · exact eq_zero_of_continuous_of_eq_of_ne_zero (by fun_prop) (by fun_prop) hne
  · exact hne q hq

/-- **Lemma 7, Part 1** (repaired Eq. (11), `main.tex:311-313, 318-329`), probability form
on $G(n, p)$ for $n \ge 1$. -/
theorem connectedProb_succ_eq_sum_piAntidiag {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    connectedProb (n + 1) p =
      ∑ s ∈ Finset.Icc 1 n,
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n,
          ((n.factorial : ℝ) / ((s.factorial : ℝ) * ∏ i : Fin s, ((k_vec i).factorial : ℝ))) *
            (∏ i : Fin s, (1 - (1 - (p : ℝ)) ^ (k_vec i)) * connectedProb (k_vec i) p) *
              (1 - (p : ℝ)) ^ (n.choose 2 - ∑ i : Fin s, (k_vec i).choose 2) := by
  simp_rw [connectedProb_eq_connectedProbPoly]
  exact connectedProbPoly_succ_eq_sum_piAntidiag hn (1 - (p : ℝ))

private lemma connectedProbPoly_two (q : ℝ) : connectedProbPoly 2 q = 1 - q := by
  have h := connectedProbPoly_recurrence (n := 2) (by decide) q
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [hIcc, Finset.sum_singleton] at h; norm_num at h; linarith

private lemma connectedProbPoly_three (q : ℝ) :
    connectedProbPoly 3 q = 1 - 2 * q ^ 2 * (1 - q) - q ^ 2 := by
  have h := connectedProbPoly_recurrence (n := 3) (by decide) q
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), connectedProbPoly_two, connectedProbPoly_one] at h
  norm_num at h; linarith

private lemma connectedProbPoly_four_half : connectedProbPoly 4 (1 / 2 : ℝ) = 19 / 32 := by
  have h := connectedProbPoly_recurrence (n := 4) (by decide) (1 / 2 : ℝ)
  have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
  have hins : ({1, 2, 3} : Finset ℕ) = insert 1 ({2, 3} : Finset ℕ) := rfl
  rw [hIcc, hins, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    connectedProbPoly_three, connectedProbPoly_two, connectedProbPoly_one] at h
  norm_num at h; exact h

private lemma componentProbPoly_two_two (q : ℝ) : componentProbPoly 2 2 q = q := by
  have h := componentProbPoly_recurrence (n := 2) (s := 2) (by decide) (by decide) q
  have hIcc : Finset.Icc (2 - 1) (2 - 1) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, ← connectedProbPoly_eq_componentProbPoly_one] at h
  norm_num at h; linarith

private lemma componentProbPoly_three_two_half : componentProbPoly 3 2 (1 / 2 : ℝ) = 3 / 8 := by
  have h := componentProbPoly_recurrence (n := 3) (s := 2) (by decide) (by decide) (1 / 2 : ℝ)
  have hIcc : Finset.Icc (2 - 1) (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), ← connectedProbPoly_eq_componentProbPoly_one,
    ← connectedProbPoly_eq_componentProbPoly_one, connectedProbPoly_two,
    connectedProbPoly_one] at h
  norm_num at h; exact h

private lemma componentProbPoly_three_three_half : componentProbPoly 3 3 (1 / 2 : ℝ) = 1 / 8 := by
  have h := componentProbPoly_recurrence (n := 3) (s := 3) (by decide) (by decide) (1 / 2 : ℝ)
  have hIcc : Finset.Icc (3 - 1) (3 - 1) = {2} := by decide
  rw [hIcc, Finset.sum_singleton, componentProbPoly_two_two, connectedProbPoly_one] at h
  norm_num at h; exact h

/-- Counterexample showing that the literal printed Eq. (11) (`main.tex:312`, which writes
$\mathsf{P}\{\nu_n = s\}$ inside the inner sum over $(k_1, \dots, k_s)$ instead of the component
weights $p_{k_1} \cdots p_{k_s} q^{\binom{n}{2} - \sum \binom{k_i}{2}}$) is false at $n = 3$ and
$p = 1/2$: the LHS is $p_4 = 19/32$, whereas the literal printed RHS evaluates to $7/8$. -/
theorem not_connectedProb_succ_written_three_half :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let q : ℝ := 1 - (p : ℝ)
    connectedProb 4 p ≠
      ∑ s ∈ Finset.Icc 1 3,
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) 3,
          (((3 : ℕ).factorial : ℝ) /
            ((s.factorial : ℝ) * ∏ i : Fin s, ((k_vec i).factorial : ℝ))) *
            (∏ i : Fin s, (1 - q ^ (k_vec i))) * componentProb 3 s p := by
  dsimp only
  have hq : (1 : ℝ) - ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2 := by norm_num
  rw [connectedProb_eq_connectedProbPoly, hq, connectedProbPoly_four_half]
  simp_rw [componentProb_eq_componentProbPoly, hq]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hins : ({1, 2, 3} : Finset ℕ) = insert 1 ({2, 3} : Finset ℕ) := rfl
  rw [hIcc, hins, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [← connectedProbPoly_eq_componentProbPoly_one, connectedProbPoly_three,
    componentProbPoly_three_two_half, componentProbPoly_three_three_half]
  have hs1 :
      ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 1)) 3,
        (((3 : ℕ).factorial : ℝ) /
          (((1 : ℕ).factorial : ℝ) * ∏ i : Fin 1, ((k_vec i).factorial : ℝ))) *
          (∏ i : Fin 1, (1 - (1 / 2 : ℝ) ^ (k_vec i))) *
            (1 - 2 * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) - (1 / 2 : ℝ) ^ 2) = 7 / 16 := by
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ 3)]
    · simp only [Fin.prod_univ_one]; norm_num
    · intro k_vec hk_vec hne
      rw [Finset.mem_piAntidiag, Fin.sum_univ_one] at hk_vec
      exact (hne (by ext i; rw [Subsingleton.elim i 0, hk_vec.1])).elim
    · intro hnot
      exact (hnot (Finset.mem_piAntidiag.mpr ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩)).elim
  have hs2 :
      (3 / 16 : ℝ) <
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 3,
          (((3 : ℕ).factorial : ℝ) /
            (((2 : ℕ).factorial : ℝ) * ∏ i : Fin 2, ((k_vec i).factorial : ℝ))) *
            (∏ i : Fin 2, (1 - (1 / 2 : ℝ) ^ (k_vec i))) * (3 / 8) := by
    let v₀ : Fin 2 → ℕ := ![1, 2]
    have hv₀ : v₀ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 3 :=
      Finset.mem_piAntidiag.mpr ⟨by rw [Fin.sum_univ_two]; rfl, fun _ _ ↦ Finset.mem_univ _⟩
    have hnonneg : ∀ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 3,
        0 ≤ (((3 : ℕ).factorial : ℝ) /
          (((2 : ℕ).factorial : ℝ) * ∏ i : Fin 2, ((k_vec i).factorial : ℝ))) *
          (∏ i : Fin 2, (1 - (1 / 2 : ℝ) ^ (k_vec i))) * (3 / 8) := fun k_vec _ ↦
      mul_nonneg (mul_nonneg (div_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)))
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr
          (pow_le_one₀ (by norm_num) (by norm_num)))) (by norm_num)
    have hle := Finset.single_le_sum hnonneg hv₀
    have hv₀_val :
        (((3 : ℕ).factorial : ℝ) /
          (((2 : ℕ).factorial : ℝ) * ∏ i : Fin 2, ((v₀ i).factorial : ℝ))) *
          (∏ i : Fin 2, (1 - (1 / 2 : ℝ) ^ (v₀ i))) * (3 / 8) = 27 / 128 := by
      simp only [Fin.prod_univ_two, v₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    linarith
  have hs3 :
      0 ≤ ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 3,
        (((3 : ℕ).factorial : ℝ) /
          (((3 : ℕ).factorial : ℝ) * ∏ i : Fin 3, ((k_vec i).factorial : ℝ))) *
          (∏ i : Fin 3, (1 - (1 / 2 : ℝ) ^ (k_vec i))) * (1 / 8) :=
    Finset.sum_nonneg fun k_vec _ ↦
      mul_nonneg (mul_nonneg (div_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)))
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr
          (pow_le_one₀ (by norm_num) (by norm_num)))) (by norm_num)
  linarith

private lemma connectedProbPoly_nonneg (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ connectedProbPoly n q := by
  rw [connectedProbPoly_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hq1) _))
      (pow_nonneg hq0 _)

/-- **Lemma 7, Part 2** (Eq. (12), `main.tex:315`), polynomial-in-$q$ form:
$p_{n+1} \ge (1 - q^n) p_n$ for all $n \ge 0$ and $q \in [0, 1]$. -/
theorem connectedProbPoly_succ_ge (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 - q ^ n) * connectedProbPoly n q ≤ connectedProbPoly (n + 1) q := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [connectedProbPoly_succ_eq_sum_piAntidiag hn q]
    let inner (s : ℕ) (k_vec : Fin s → ℕ) : ℝ :=
      ((n.factorial : ℝ) / ((s.factorial : ℝ) * ∏ i : Fin s, ((k_vec i).factorial : ℝ))) *
        (∏ i : Fin s, (1 - q ^ (k_vec i)) * connectedProbPoly (k_vec i) q) *
          q ^ (n.choose 2 - ∑ i : Fin s, (k_vec i).choose 2)
    have hnonneg_inner : ∀ (s : ℕ) (k_vec : Fin s → ℕ), 0 ≤ inner s k_vec := fun s k_vec ↦
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)))
        (Finset.prod_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1))
          (connectedProbPoly_nonneg _ hq0 hq1))) (pow_nonneg hq0 _)
    have hs1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hle1 :
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 1)) n, inner 1 k_vec ≤
        ∑ s ∈ Finset.Icc 1 n,
          ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n, inner s k_vec :=
      Finset.single_le_sum (f := fun s ↦
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) n, inner s k_vec)
        (fun s _ ↦ Finset.sum_nonneg fun k_vec _ ↦ hnonneg_inner s k_vec) hs1_mem
    let v₀ : Fin 1 → ℕ := fun _ ↦ n
    have hv₀ : v₀ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 1)) n :=
      Finset.mem_piAntidiag.mpr ⟨by simp [v₀], fun _ _ ↦ Finset.mem_univ _⟩
    have hle2 : inner 1 v₀ ≤
        ∑ k_vec ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 1)) n, inner 1 k_vec :=
      Finset.single_le_sum (fun k_vec _ ↦ hnonneg_inner 1 k_vec) hv₀
    have hv₀_eq : inner 1 v₀ = (1 - q ^ n) * connectedProbPoly n q := by
      dsimp only [inner]
      simp only [Fin.prod_univ_one, Fin.sum_univ_one, v₀, Nat.factorial_one, Nat.cast_one,
        one_mul, Nat.sub_self, pow_zero, mul_one]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
    exact (hv₀_eq ▸ hle2).trans hle1

/-- **Lemma 7, Part 2** (Eq. (12), `main.tex:315`), probability form on $G(n, p)$:
$p_{n+1} \ge (1 - (1 - p)^n) p_n$ for all $n \ge 0$. -/
theorem connectedProb_succ_ge (n : ℕ) (p : unitInterval) :
    (1 - (1 - (p : ℝ)) ^ n) * connectedProb n p ≤ connectedProb (n + 1) p := by
  simp_rw [connectedProb_eq_connectedProbPoly]
  exact connectedProbPoly_succ_ge n (unitInterval.one_sub_nonneg p) (by have := p.2.1; linarith)

end Papers.arxiv_1904_01263
