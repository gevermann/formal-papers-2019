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

public import Papers.lipics_ipec_2019_24.KappaProperties

import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Embedding Parameter $\mathrm{emb}(G)$ and Proof that $\mathrm{emb}(G) =
O(\kappa(G))$

This module formalizes Section 4 and Theorem 1.5 of Rosenthal (IPEC 2019):

* **Example 4.2** (`emb_completeGraph`): `emb(K_k) = k / 2` for every `k ≥ 1`.
* **Lemma 4.3** (`kappa_blowup_le`): `κ(G^{(q)}) ≤ q · max(κ(G), 2)` for every finite nonempty
  graph `G` without isolated vertices and every `q ≥ 1`.
* **Theorem 1.5** (`emb_le_const_mul_max_kappa` and `emb_le_const_mul_kappa`):
  `emb(G) ≤ C · max(κ(G), 2)` for all graphs without isolated vertices, and `emb(G) ≤ 4 C · κ(G)`
  whenever `G` has at least one vertex of degree `≥ 2` (with explicit constant via
  `Cslib.RotationMap.expander`), plus the sharp boundary witness `K_2` where `emb(K_2) = 1` and
  `κ(K_2) = 0`.
-/

public section

namespace Papers.lipics_ipec_2019_24

open Finset SimpleGraph
open scoped BigOperators

/-! ### Example 4.2: $\mathrm{emb}(K_k) = k / 2$ -/

section CompleteGraphEmb

/-- If `H` is a minor of `G` on finite vertex sets, then `|V(H)| ≤ |V(G)|`. -/
theorem card_le_of_isMinor {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} (hminor : SimpleGraph.IsMinor H G) :
    Fintype.card V ≤ Fintype.card W := by
  obtain ⟨B, hB⟩ := hminor
  let f : V → W := fun u => (hB.nonempty u).choose
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hEq
    by_contra hne
    have h1 : f u₁ ∈ B u₁ := (hB.nonempty u₁).choose_spec
    have h2 : f u₁ ∈ B u₂ := hEq ▸ (hB.nonempty u₂).choose_spec
    exact Set.disjoint_left.mp (hB.disjoint hne) h1 h2
  exact Fintype.card_le_of_injective f hf_inj

/-- A graph on `2 m` vertices consisting of `m` disjoint edges (a perfect matching). -/
private def matchingGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := (u.val / 2 = v.val / 2) ∧ u ≠ v
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private instance matchingGraph_decidableRel (m : ℕ) : DecidableRel (matchingGraph m).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val / 2 = v.val / 2) ∧ u ≠ v))

private theorem matchingGraph_degree (m : ℕ) (v : Fin (2 * m)) :
    (matchingGraph m).degree v = 1 := by
  let mate : Fin (2 * m) :=
    if h : v.val % 2 = 0 then ⟨v.val + 1, by omega⟩ else ⟨v.val - 1, by omega⟩
  have hnbr : (matchingGraph m).neighborFinset v = {mate} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    change (v.val / 2 = u.val / 2 ∧ v ≠ u) ↔ u = mate
    rw [ne_eq, Fin.ext_iff, Fin.ext_iff]
    dsimp only [mate]
    split_ifs with h <;> dsimp only
    · constructor
      · rintro ⟨hdiv, hne⟩; have := v.isLt; have := u.isLt; omega
      · intro hu; refine ⟨by omega, fun hEq => by omega⟩
    · constructor
      · rintro ⟨hdiv, hne⟩; have := v.isLt; have := u.isLt; omega
      · intro hu; refine ⟨by omega, fun hEq => by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]

private theorem matchingGraph_card_edgeFinset (m : ℕ) :
    (matchingGraph m).edgeFinset.card = m := by
  have hhs := (matchingGraph m).sum_degrees_eq_twice_card_edges
  simp only [matchingGraph_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hhs
  omega

/-- **Example 4.2**: `emb(K_k) = k / 2` for every `k ≥ 1`. -/
theorem emb_completeGraph (k : ℕ) (hk : 1 ≤ k) :
    emb (⊤ : SimpleGraph (Fin k)) = (k : ℝ) / 2 := by
  have hadm : IsAdmissibleEmb (⊤ : SimpleGraph (Fin k)) ((k : ℝ) / 2) := by
    rw [isAdmissibleEmb_iff]
    refine ⟨by positivity, 1, fun n H _ hm hdeg => ?_⟩
    -- Every vertex of `H` has degree ≥ 1, so `n ≤ 2 * |E(H)|`.
    have hn_le : n ≤ 2 * H.edgeFinset.card := by
      have hhs := H.sum_degrees_eq_twice_card_edges
      have h1 : n ≤ ∑ v : Fin n, H.degree v := by
        calc n = ∑ _v : Fin n, 1 := by simp
          _ ≤ ∑ v : Fin n, H.degree v := Finset.sum_le_sum fun v _ => hdeg v
      omega
    -- Also `2 * |E(H)| ≤ k * ⌈|E(H)| / (k / 2)⌉₊`.
    have hq_ge : 2 * H.edgeFinset.card ≤ k * ⌈(H.edgeFinset.card : ℝ) / ((k : ℝ) / 2)⌉₊ := by
      have hceil : (H.edgeFinset.card : ℝ) / ((k : ℝ) / 2) ≤
          (⌈(H.edgeFinset.card : ℝ) / ((k : ℝ) / 2)⌉₊ : ℝ) := Nat.le_ceil _
      have hkpos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
      have hmul : (H.edgeFinset.card : ℝ) ≤
          ((k : ℝ) / 2) * (⌈(H.edgeFinset.card : ℝ) / ((k : ℝ) / 2)⌉₊ : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ hkpos).mp hceil
      have hR : (2 * H.edgeFinset.card : ℝ) ≤
          (k : ℝ) * (⌈(H.edgeFinset.card : ℝ) / ((k : ℝ) / 2)⌉₊ : ℝ) := by linarith
      exact_mod_cast hR
    have hcard : Fintype.card (Fin n) ≤
        Fintype.card (Fin k × Fin ⌈(H.edgeFinset.card : ℝ) / ((k : ℝ) / 2)⌉₊) := by
      simp only [Fintype.card_fin, Fintype.card_prod]
      omega
    obtain ⟨f, hf⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine SimpleGraph.IsMinor.of_injective_of_adj (f := f) hf fun u v huv => ?_
    simp only [blowup_adj, top_adj]
    refine ⟨hf.ne huv.ne, ?_⟩
    by_cases h1 : (f u).1 = (f v).1
    · exact Or.inl h1
    · exact Or.inr h1
  have hub : ∀ r : ℝ, IsAdmissibleEmb (⊤ : SimpleGraph (Fin k)) r → r ≤ (k : ℝ) / 2 := by
    intro r hr
    by_contra hgt
    push Not at hgt
    obtain ⟨hrpos, m₀, hm₀⟩ := isAdmissibleEmb_iff.mp hr
    have hdiff : 0 < 2 - (k : ℝ) / r := by
      have : (k : ℝ) / r < 2 := (div_lt_iff₀ hrpos).mpr (by linarith)
      linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((k : ℝ) / (2 - (k : ℝ) / r))
    let m := max (max m₀ 1) M
    have hm_ge : m₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hm_gt : (k : ℝ) / (2 - (k : ℝ) / r) < (m : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.mpr (le_max_right _ _))
    have hminor := hm₀ (2 * m) (matchingGraph m)
      (by rw [matchingGraph_card_edgeFinset]; exact hm_ge)
      (fun v => by rw [matchingGraph_degree]; omega)
    rw [matchingGraph_card_edgeFinset] at hminor
    have hcard := card_le_of_isMinor hminor
    simp only [Fintype.card_fin, Fintype.card_prod] at hcard
    have hceil_lt : (⌈(m : ℝ) / r⌉₊ : ℝ) < (m : ℝ) / r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hcardR : (2 * m : ℝ) ≤ (k : ℝ) * (⌈(m : ℝ) / r⌉₊ : ℝ) := by exact_mod_cast hcard
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstrict : (k : ℝ) * (⌈(m : ℝ) / r⌉₊ : ℝ) < (k : ℝ) * ((m : ℝ) / r + 1) :=
      mul_lt_mul_of_pos_left hceil_lt hkR
    have hlt2m : (k : ℝ) * ((m : ℝ) / r + 1) < 2 * (m : ℝ) := by
      have h1 : (k : ℝ) < (m : ℝ) * (2 - (k : ℝ) / r) := (div_lt_iff₀ hdiff).mp hm_gt
      have h2 : (k : ℝ) * ((m : ℝ) / r + 1) = (m : ℝ) * ((k : ℝ) / r) + (k : ℝ) := by ring
      linarith
    linarith
  rw [emb_def]
  exact le_antisymm (csSup_le ⟨(k : ℝ) / 2, hadm⟩ hub) (le_csSup ⟨(k : ℝ) / 2, hub⟩ hadm)

end CompleteGraphEmb

/-! ### Lemma 4.3: $\kappa(G^{(q)}) \le q \max(\kappa(G), 2)$ -/

section BlowupKappa

variable {V : Type*}

/-- The blow-up subgraph `liftSubgraph H ⊆ G^{(q)}` of a subgraph `H ⊆ G`: vertices `V(H) × Fin q`,
with all internal clique edges inside each `{u} × Fin q` (`u ∈ V(H)`) and all cross edges between
`{u} × Fin q` and `{v} × Fin q` for `H.Adj u v`. -/
def liftSubgraph {G : SimpleGraph V} (q : ℕ) (H : G.Subgraph) : (blowup G q).Subgraph where
  verts := {p : V × Fin q | p.1 ∈ H.verts}
  Adj x y := x ≠ y ∧ ((x.1 = y.1 ∧ x.1 ∈ H.verts) ∨ H.Adj x.1 y.1)
  adj_sub := by
    rintro ⟨u, i⟩ ⟨v, j⟩ ⟨hne, ⟨rfl, _⟩ | hadj⟩
    · rw [blowup_adj]; exact ⟨hne, Or.inl rfl⟩
    · rw [blowup_adj]; exact ⟨hne, Or.inr (H.adj_sub hadj)⟩
  edge_vert := by
    rintro ⟨u, i⟩ ⟨v, j⟩ ⟨_, ⟨_, hu⟩ | hadj⟩
    · exact hu
    · exact H.edge_vert hadj
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim (fun ⟨heq, hu⟩ => Or.inl ⟨heq.symm, heq ▸ hu⟩)
      (fun hadj => Or.inr hadj.symm)⟩⟩

theorem liftSubgraph_sup {G : SimpleGraph V} (q : ℕ) (A B : G.Subgraph) :
    liftSubgraph q (A ⊔ B) = liftSubgraph q A ⊔ liftSubgraph q B := by
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · ext p; simp [liftSubgraph]
  · funext x y
    apply propext
    simp only [liftSubgraph, Subgraph.sup_adj, Subgraph.verts_sup, Set.mem_union]
    tauto

theorem liftSubgraph_top {G : SimpleGraph V} (q : ℕ) :
    liftSubgraph q (⊤ : G.Subgraph) = ⊤ := by
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · ext p; simp [liftSubgraph]
  · funext x y
    apply propext
    simp [liftSubgraph, blowup_adj]

/-- The `q`-clique subgraph on `{u} × Fin q` inside `G^{(q)}`. -/
def clusterSubgraph (G : SimpleGraph V) (q : ℕ) (u : V) : (blowup G q).Subgraph :=
  liftSubgraph q (singleVertSubgraph G u)

variable [Fintype V]

/-- Building any nonempty-edge-set subgraph `K` of a host graph `B` by adding edges one by one
gives a weak sequence ending at `K` whose every entry is a subgraph of `K`. -/
private theorem exists_edge_build_seq {W : Type*} [Fintype W] {B : SimpleGraph W}
    (K : B.Subgraph) (hE : (subgraphEdgesFinset K).Nonempty)
    (hnoiso : ∀ w ∈ K.verts, ∃ w', K.Adj w w') :
    ∃ L : List B.Subgraph,
      L.getLast? = some K ∧
      (∀ J ∈ L, J ≤ K) ∧
      ∀ i : Fin L.length,
        (∃ (x y : W) (h : B.Adj x y), L[i] = singleEdgeSubgraph B h) ∨
        (∃ j₁ j₂ : Fin L.length, j₁ < i ∧ j₂ < i ∧ L[i] = L[j₁] ⊔ L[j₂]) := by
  classical
  have build : ∀ (E : Finset (Sym2 W)), E.Nonempty → (∀ e ∈ E, e ∈ K.edgeSet) →
      ∃ L : List B.Subgraph,
        (∃ Jlast, L.getLast? = some Jlast ∧
          Jlast.edgeSet = (E : Set (Sym2 W)) ∧
          Jlast.verts = {w | ∃ e ∈ E, w ∈ e}) ∧
        (∀ J ∈ L, J ≤ K) ∧
        ∀ i : Fin L.length,
          (∃ (x y : W) (h : B.Adj x y), L[i] = singleEdgeSubgraph B h) ∨
          (∃ j₁ j₂ : Fin L.length, j₁ < i ∧ j₂ < i ∧ L[i] = L[j₁] ⊔ L[j₂]) := by
    intro E
    induction E using Finset.induction with
    | empty => intro hne; simp at hne
    | @insert e E' _ ih =>
      intro _ hsub
      have heK : e ∈ K.edgeSet := hsub e (Finset.mem_insert_self e E')
      obtain ⟨x, y, hexy⟩ : ∃ x y, e = s(x, y) :=
        ⟨(Quot.out e).1, (Quot.out e).2, (Quot.out_eq e).symm⟩
      have hKxy : K.Adj x y := by rwa [hexy, Subgraph.mem_edgeSet] at heK
      have hBxy : B.Adj x y := K.adj_sub hKxy
      let He := singleEdgeSubgraph B hBxy
      have hHe_le : He ≤ K := by
        refine ⟨?_, ?_⟩
        · intro z hz
          rw [show He.verts = {x, y} from singleEdgeSubgraph_verts B hBxy] at hz
          rcases hz with rfl | rfl
          · exact K.edge_vert hKxy
          · exact K.edge_vert hKxy.symm
        · intro a b hab
          rw [singleEdgeSubgraph_adj] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hKxy
          · exact hKxy.symm
      have hHe_edges : He.edgeSet = {e} := by rw [hexy]; exact singleEdgeSubgraph_edgeSet B hBxy
      have hHe_verts : He.verts = {w | w ∈ e} := by
        ext w; rw [hexy, singleEdgeSubgraph_verts]; simp [Sym2.mem_iff]
      rcases E'.eq_empty_or_nonempty with rfl | hE'ne
      · refine ⟨[He], ⟨He, rfl, by simpa using hHe_edges, by ext w; simp [hHe_verts]⟩,
          fun J hJ => by simp only [List.mem_singleton] at hJ; exact hJ ▸ hHe_le,
          fun i => Or.inl ⟨x, y, hBxy, by simp [He]⟩⟩
      · obtain ⟨L', ⟨J', hlast', hE'e, hE'v⟩, hle', hL'⟩ :=
          ih hE'ne (fun f hf => hsub f (Finset.mem_insert_of_mem hf))
        have hL'ne : L' ≠ [] := by intro h; rw [h] at hlast'; simp at hlast'
        have hpos : 0 < L'.length := List.length_pos_of_ne_nil hL'ne
        have hlen1 : L'.length - 1 < L'.length := Nat.sub_lt hpos Nat.one_pos
        have hJ'_idx : L'[L'.length - 1]'hlen1 = J' := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlen1] at hlast'
          exact Option.some.inj hlast'
        have hJ'_le : J' ≤ K := hle' J' (List.mem_of_getLast? hlast')
        let L := L' ++ [He, J' ⊔ He]
        refine ⟨L, ⟨J' ⊔ He, by simp [L], ?_, ?_⟩, ?_, fun i => ?_⟩
        · ext f
          simp only [Subgraph.edgeSet_sup, Set.mem_union, hE'e, hHe_edges, Finset.coe_insert,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
          tauto
        · ext w
          simp only [Subgraph.verts_sup, Set.mem_union, hE'v, hHe_verts, Set.mem_ofPred_eq,
            Finset.mem_insert]
          constructor
          · rintro (⟨f, hf, hw⟩ | hw)
            · exact ⟨f, Or.inr hf, hw⟩
            · exact ⟨e, Or.inl rfl, hw⟩
          · rintro ⟨f, rfl | hf, hw⟩
            · exact Or.inr hw
            · exact Or.inl ⟨f, hf, hw⟩
        · intro J hJ
          simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hJ
          rcases hJ with hJ | rfl | rfl
          · exact hle' J hJ
          · exact hHe_le
          · exact sup_le hJ'_le hHe_le
        · by_cases hi : i.val < L'.length
          · rcases hL' ⟨i.val, hi⟩ with ⟨a, b, hab, h⟩ | ⟨j₁, j₂, hj₁, hj₂, h⟩
            · exact Or.inl ⟨a, b, hab, by simpa [L, List.getElem_append_left hi] using h⟩
            · refine Or.inr ⟨⟨j₁.val, by simp [L]; omega⟩, ⟨j₂.val, by simp [L]; omega⟩,
                hj₁, hj₂, ?_⟩
              simpa [L, List.getElem_append_left hi, List.getElem_append_left j₁.isLt,
                List.getElem_append_left j₂.isLt] using h
          · by_cases hi2 : i.val = L'.length
            · exact Or.inl ⟨x, y, hBxy, by simp [L, hi2, He]⟩
            · have hi3 : i.val = L'.length + 1 := by
                have := i.isLt; simp [L] at this; omega
              refine Or.inr ⟨⟨L'.length - 1, by simp [L]; omega⟩, ⟨L'.length, by simp [L]⟩,
                by change L'.length - 1 < i.val; omega, by change L'.length < i.val; omega, ?_⟩
              simp [L, hi3, List.getElem_append_left hlen1, hJ'_idx]
  obtain ⟨L, ⟨Jlast, hlast, hJe, hJv⟩, hle, hstep⟩ :=
    build (subgraphEdgesFinset K) hE (fun e he => mem_subgraphEdgesFinset.mp he)
  have hJK : Jlast = K := by
    refine SimpleGraph.Subgraph.ext ?_ ?_
    · ext w
      simp only [hJv, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, he, hw⟩
        rw [mem_subgraphEdgesFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact K.edge_vert he
          · exact K.edge_vert he.symm
      · intro hw
        obtain ⟨w', hww'⟩ := hnoiso w hw
        exact ⟨s(w, w'), mem_subgraphEdgesFinset.mpr hww', Sym2.mem_mk_left w w'⟩
    · funext a b
      apply propext
      have := Set.ext_iff.mp hJe s(a, b)
      simpa [Subgraph.mem_edgeSet, mem_subgraphEdgesFinset] using this
  rw [hJK] at hlast
  exact ⟨L, hlast, hle, hstep⟩

/-- **Lemma 4.3**: for any nonempty finite graph `G` without isolated vertices and any `q ≥ 1`,
`κ(G^{(q)}) ≤ q · max(κ(G), 2)`. -/
theorem kappa_blowup_le (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hnoiso : ∀ v : V, 0 < G.degree v) (q : ℕ) (hq : 1 ≤ q) :
    kappa (blowup G q) ≤ (q : ℝ) * max (kappa G) 2 := by
  classical
  have hneG : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hnoiso; ⟨S, hS⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  apply kappa_le_of_forall
  intro Δ
  -- Collapse each `q`-clique cluster `{u} × Fin q` to a single vertex `u` of `G`, scaled by `1/q`.
  let α' : V → ℝ := fun u => Δ.delta (clusterSubgraph G q u) / (q : ℝ)
  let crossSum (u v : V) : ℝ := ∑ i : Fin q, ∑ j : Fin q, Δ.β s((u, i), (v, j))
  have hcross_symm : ∀ u v : V, crossSum u v = crossSum v u := by
    intro u v
    unfold crossSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Sym2.eq_swap]
  let β' : Sym2 V → ℝ := Sym2.lift ⟨fun u v => if G.Adj u v then crossSum u v / (q : ℝ) else 0,
    fun u v => by
      by_cases h : G.Adj u v
      · simp [h, h.symm, hcross_symm u v]
      · have h' : ¬ G.Adj v u := fun hv => h hv.symm
        simp [h, h']⟩
  have hβ'_mk : ∀ u v : V, β' s(u, v) = if G.Adj u v then crossSum u v / (q : ℝ) else 0 :=
    fun _ _ => rfl
  -- Exact identity: `Δ(liftSubgraph q H) = q * (alphaSum α' H - betaSum β' H)` for every `H ⊆ G`!
  have hlift_delta : ∀ H : G.Subgraph,
      Δ.delta (liftSubgraph q H) = (q : ℝ) * (alphaSum α' H - betaSum β' H) := by
    intro H
    -- Split vertices of `liftSubgraph q H` as `V(H) × Fin q`.
    have hα_lift : alphaSum Δ.α (liftSubgraph q H) =
        ∑ u ∈ subgraphVertsFinset H, alphaSum Δ.α (clusterSubgraph G q u) := by
      rw [alphaSum_def]
      have hverts : subgraphVertsFinset (liftSubgraph q H) =
          subgraphVertsFinset H ×ˢ (Finset.univ : Finset (Fin q)) := by
        ext ⟨u, i⟩; simp [liftSubgraph]
      rw [hverts, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [alphaSum_def]
      have hc : subgraphVertsFinset (clusterSubgraph G q u) =
          Finset.univ.image (fun i : Fin q => (u, i)) := by
        ext ⟨w, i⟩
        simp only [mem_subgraphVertsFinset, clusterSubgraph, liftSubgraph, singleVertSubgraph_verts,
          Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_image, Finset.mem_univ, true_and,
          Prod.mk.injEq]
        exact ⟨fun h => ⟨i, h.symm, rfl⟩, fun ⟨j, hw, _⟩ => hw.symm⟩
      rw [hc, Finset.sum_image (fun i₁ _ i₂ _ h => (Prod.mk.inj h).2)]
    -- Split edges of `liftSubgraph q H` into intra-cluster edges and cross edges.
    have hβ_lift : betaSum Δ.β (liftSubgraph q H) =
        (∑ u ∈ subgraphVertsFinset H, betaSum Δ.β (clusterSubgraph G q u)) +
        ∑ e ∈ subgraphEdgesFinset H, (q : ℝ) * β' e := by
      rw [betaSum_def]
      let intra := (subgraphVertsFinset H).biUnion
        (fun u => subgraphEdgesFinset (clusterSubgraph G q u))
      let crossOf (e : Sym2 V) : Finset (Sym2 (V × Fin q)) :=
        (subgraphEdgesFinset (liftSubgraph q H)).filter (fun f => Sym2.map Prod.fst f = e)
      let cross := (subgraphEdgesFinset H).biUnion crossOf
      have hdisj : Disjoint intra cross := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        obtain ⟨u, _, hfu⟩ := Finset.mem_biUnion.mp hf1
        obtain ⟨e, he, hfe⟩ := Finset.mem_biUnion.mp hf2
        rw [mem_subgraphEdgesFinset] at hfu he
        have hmap := (Finset.mem_filter.mp hfe).2
        induction f using Sym2.ind with
        | _ x y =>
          have hxy : x.1 = y.1 := by
            rcases hfu.2 with ⟨heq, _⟩ | hadj
            · exact heq
            · exact ((singleVertSubgraph_adj G u x.1 y.1).mp hadj).elim
          change s(x.1, y.1) = e at hmap
          rw [hxy] at hmap
          rw [← hmap] at he
          exact (H.adj_sub he).ne rfl
      have hunion : subgraphEdgesFinset (liftSubgraph q H) = intra ∪ cross := by
        ext f
        simp only [Finset.mem_union]
        constructor
        · intro hf
          rw [mem_subgraphEdgesFinset] at hf
          induction f using Sym2.ind with
          | _ x y =>
            rcases hf.2 with ⟨heq, hx⟩ | hadj
            · left
              refine Finset.mem_biUnion.mpr ⟨x.1, mem_subgraphVertsFinset.mpr hx, ?_⟩
              rw [mem_subgraphEdgesFinset]
              exact ⟨hf.1, Or.inl ⟨heq, by simp [singleVertSubgraph_verts]⟩⟩
            · right
              refine Finset.mem_biUnion.mpr ⟨s(x.1, y.1), mem_subgraphEdgesFinset.mpr hadj, ?_⟩
              exact Finset.mem_filter.mpr ⟨mem_subgraphEdgesFinset.mpr hf, rfl⟩
        · rintro (hf | hf)
          · obtain ⟨u, hu, hfu⟩ := Finset.mem_biUnion.mp hf
            rw [mem_subgraphVertsFinset] at hu
            rw [mem_subgraphEdgesFinset] at hfu ⊢
            induction f using Sym2.ind with
            | _ x y =>
              rcases hfu.2 with ⟨heq, hx⟩ | hadj
              · rw [singleVertSubgraph_verts, Set.mem_singleton_iff] at hx
                exact ⟨hfu.1, Or.inl ⟨heq, hx.symm ▸ hu⟩⟩
              · exact ((singleVertSubgraph_adj G u x.1 y.1).mp hadj).elim
          · obtain ⟨e, _, hfe⟩ := Finset.mem_biUnion.mp hf
            exact (Finset.mem_filter.mp hfe).1
      have hpw_intra : ((subgraphVertsFinset H) : Set V).PairwiseDisjoint
          (fun u => subgraphEdgesFinset (clusterSubgraph G q u)) := by
        intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f h1 h2
        rw [mem_subgraphEdgesFinset] at h1 h2
        induction f using Sym2.ind with
        | _ x y =>
          have hx1 : x.1 = u₁ := by
            rcases h1.2 with ⟨_, hx⟩ | h
            · simpa [singleVertSubgraph_verts] using hx
            · exact ((singleVertSubgraph_adj G u₁ x.1 y.1).mp h).elim
          have hx2 : x.1 = u₂ := by
            rcases h2.2 with ⟨_, hx⟩ | h
            · simpa [singleVertSubgraph_verts] using hx
            · exact ((singleVertSubgraph_adj G u₂ x.1 y.1).mp h).elim
          exact hne (hx1.symm.trans hx2)
      have hpw_cross : ((subgraphEdgesFinset H) : Set (Sym2 V)).PairwiseDisjoint crossOf := by
        intro e₁ _ e₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hunion, Finset.sum_union hdisj, Finset.sum_biUnion hpw_intra,
        Finset.sum_biUnion hpw_cross]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => (betaSum_def Δ.β _).symm
      · refine Finset.sum_congr rfl fun e he => ?_
        rw [mem_subgraphEdgesFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          have hHuv : H.Adj u v := he
          have hGuv : G.Adj u v := H.adj_sub hHuv
          have huv_ne : u ≠ v := hGuv.ne
          rw [hβ'_mk]
          simp only [hGuv, ↓reduceIte]
          rw [mul_div_cancel₀ _ hqpos.ne']
          unfold crossSum
          rw [← Finset.sum_product']
          symm
          refine Finset.sum_nbij (fun p : Fin q × Fin q => s((u, p.1), (v, p.2))) ?_ ?_ ?_ ?_
          · rintro ⟨i, j⟩ _
            refine Finset.mem_filter.mpr ⟨mem_subgraphEdgesFinset.mpr ?_, rfl⟩
            exact ⟨fun h => huv_ne (Prod.mk.inj h).1, Or.inr hHuv⟩
          · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
            · exact (huv_ne (Prod.mk.inj h1).1).elim
          · intro f hf
            obtain ⟨hfH, hfmap⟩ := Finset.mem_filter.mp hf
            induction f using Sym2.ind with
            | _ x y =>
              change s(x.1, y.1) = s(u, v) at hfmap
              rw [Sym2.eq_iff] at hfmap
              rcases hfmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · refine ⟨(x.2, y.2), Finset.mem_univ _, ?_⟩
                exact congrArg₂ (fun a b => s(a, b)) (Prod.ext hx.symm rfl) (Prod.ext hy.symm rfl)
              · refine ⟨(y.2, x.2), Finset.mem_univ _, ?_⟩
                rw [Sym2.eq_swap]
                exact congrArg₂ (fun a b => s(a, b)) (Prod.ext hy.symm rfl) (Prod.ext hx.symm rfl)
          · rintro ⟨i, j⟩ _; rfl
    rw [ThresholdWeighting.delta_def, hα_lift, hβ_lift]
    have hα' : (q : ℝ) * alphaSum α' H =
        ∑ u ∈ subgraphVertsFinset H, Δ.delta (clusterSubgraph G q u) := by
      rw [alphaSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [α']
      exact mul_div_cancel₀ _ hqpos.ne'
    have hβ' : (q : ℝ) * betaSum β' H = ∑ e ∈ subgraphEdgesFinset H, (q : ℝ) * β' e := by
      rw [betaSum_def, Finset.mul_sum]
    have hcl : ∑ u ∈ subgraphVertsFinset H, Δ.delta (clusterSubgraph G q u) =
        (∑ u ∈ subgraphVertsFinset H, alphaSum Δ.α (clusterSubgraph G q u)) -
        (∑ u ∈ subgraphVertsFinset H, betaSum Δ.β (clusterSubgraph G q u)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => Δ.delta_def _
    linarith
  -- Construct `Δ' : ThresholdWeighting G`.
  let Δ' : ThresholdWeighting G :=
    ThresholdWeighting.mkOfDeltaNonneg α' β'
      (fun e he => by
        induction e using Sym2.ind with
        | _ u v => rw [hβ'_mk]; simp [show ¬ G.Adj u v from he])
      (fun u => by
        dsimp only [α']
        rw [div_le_one hqpos]
        have hvc : (subgraphVertsFinset (clusterSubgraph G q u)).card = q := by
          have hc : subgraphVertsFinset (clusterSubgraph G q u) =
              Finset.univ.image (fun i : Fin q => (u, i)) := by
            ext ⟨w, i⟩
            simp only [mem_subgraphVertsFinset, clusterSubgraph, liftSubgraph,
              singleVertSubgraph_verts, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_image,
              Finset.mem_univ, true_and, Prod.mk.injEq]
            exact ⟨fun h => ⟨i, h.symm, rfl⟩, fun ⟨j, hw, _⟩ => hw.symm⟩
          rw [hc, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_fin]
        calc Δ.delta (clusterSubgraph G q u)
            ≤ (subgraphVertsFinset (clusterSubgraph G q u)).card := Δ.delta_le_card_verts _
          _ = (q : ℝ) := by exact_mod_cast hvc)
      (fun e => by
        induction e using Sym2.ind with
        | _ u v =>
          rw [hβ'_mk]
          split_ifs
          · exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
              Δ.β_nonneg _) hqpos.le
          · exact le_rfl)
      (fun H => by
        have h := hlift_delta H
        have hnn := Δ.delta_nonneg' (liftSubgraph q H)
        nlinarith)
      (by
        have h := hlift_delta ⊤
        rw [liftSubgraph_top, Δ.delta_top_eq] at h
        nlinarith)
  -- Pick an optimal union sequence `S` for `(G, Δ')` and lift it to a weak union sequence for
  -- `G^{(q)}`.
  obtain ⟨S, hS, hSeq⟩ := exists_optimal_unionSeq G Δ' hneG
  have hSweak := isWeakUnionSeq_iff.mp (isUnionSeq_iff.mp hS).2
  have hM0 : 0 ≤ (q : ℝ) * max (kappa G) 2 := by
    have : (0 : ℝ) ≤ max (kappa G) 2 := le_trans (by norm_num) (le_max_right _ _)
    positivity
  have hbuild_prefix : ∀ (k : ℕ) (hkS : k ≤ S.length),
      ∃ L : List (blowup G q).Subgraph,
        (∀ j : Fin k, liftSubgraph q (S[j.val]'(lt_of_lt_of_le j.isLt hkS)) ∈ L) ∧
        (∀ J ∈ L, Δ.delta J ≤ (q : ℝ) * max (kappa G) 2) ∧
        (∀ i : Fin L.length,
          (∃ (x y : V × Fin q) (h : (blowup G q).Adj x y), L[i] =
            singleEdgeSubgraph (blowup G q) h) ∨
          (∃ j₁ j₂ : Fin L.length, j₁ < i ∧ j₂ < i ∧ L[i] = L[j₁] ⊔ L[j₂])) ∧
        (∀ hk : 0 < k, L.getLast? =
          some (liftSubgraph q (S[k - 1]'(by omega)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], fun j => j.elim0, fun _ h => by simp at h, fun i => i.elim0, fun h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨L, hmem, hcost, hstep, _⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin S.length := ⟨k, hk⟩
      rcases hSweak.2 idx with ⟨u, v, huv, hedge⟩ | ⟨j₁, j₂, hj₁, hj₂, hunion⟩
      · -- `S[k]` is a single edge `u ~ v`; `liftSubgraph q S[k]` has `2 * q` vertices!
        let K := liftSubgraph q S[idx]
        have hK_edges : (subgraphEdgesFinset K).Nonempty := by
          let i0 : Fin q := ⟨0, by omega⟩
          refine ⟨s((u, i0), (v, i0)), mem_subgraphEdgesFinset.mpr ?_⟩
          change K.Adj (u, i0) (v, i0)
          simp [K, liftSubgraph, hedge, singleEdgeSubgraph_adj, huv.ne]
        have hK_noiso : ∀ w ∈ K.verts, ∃ w', K.Adj w w' := by
          rintro ⟨a, i⟩ ha
          simp only [K, liftSubgraph, hedge, singleEdgeSubgraph_verts, Set.mem_ofPred_eq,
            Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · refine ⟨(v, i), ?_⟩
            simp [K, liftSubgraph, hedge, singleEdgeSubgraph_adj, huv.ne]
          · refine ⟨(u, i), ?_⟩
            simp [K, liftSubgraph, hedge, singleEdgeSubgraph_adj, huv.ne.symm]
        obtain ⟨E_L, hEL_last, hEL_le, hEL_step⟩ := exists_edge_build_seq K hK_edges hK_noiso
        have hEL_ne : E_L ≠ [] := by intro h; rw [h] at hEL_last; simp at hEL_last
        have hK_card : (subgraphVertsFinset K).card = 2 * q := by
          have hv : subgraphVertsFinset K =
              ({u, v} : Finset V) ×ˢ (Finset.univ : Finset (Fin q)) := by
            ext ⟨a, i⟩
            simp [K, liftSubgraph, hedge]
          rw [hv, Finset.card_product, Finset.card_pair huv.ne, Finset.card_univ, Fintype.card_fin]
        refine ⟨L ++ E_L, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hjk : j.val < k
          · exact List.mem_append_left _ (hmem ⟨j.val, hjk⟩)
          · have hjeq : j.val = k := by omega
            refine List.mem_append_right _ ?_
            have hKmem : K ∈ E_L := List.mem_of_getLast? hEL_last
            simpa [K, idx, hjeq] using hKmem
        · intro J hJ
          rcases List.mem_append.mp hJ with hJL | hJEL
          · exact hcost J hJL
          · have hJleK : J ≤ K := hEL_le J hJEL
            have hvc : (subgraphVertsFinset J).card ≤ 2 * q := by
              rw [← hK_card]
              exact Finset.card_le_card fun w hw =>
                mem_subgraphVertsFinset.mpr (hJleK.1 (mem_subgraphVertsFinset.mp hw))
            calc Δ.delta J
                ≤ (subgraphVertsFinset J).card := Δ.delta_le_card_verts J
              _ ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast hvc
              _ = (q : ℝ) * 2 := by push_cast; ring
              _ ≤ (q : ℝ) * max (kappa G) 2 :=
                  mul_le_mul_of_nonneg_left (le_max_right _ _) hqpos.le
        · intro i
          by_cases hi : i.val < L.length
          · rcases hstep ⟨i.val, hi⟩ with ⟨x, y, hxy, h⟩ | ⟨a₁, a₂, ha₁, ha₂, h⟩
            · exact Or.inl ⟨x, y, hxy, by simpa [List.getElem_append_left hi] using h⟩
            · refine Or.inr ⟨⟨a₁.val, by simp; omega⟩, ⟨a₂.val, by simp; omega⟩, ha₁, ha₂, ?_⟩
              simpa [List.getElem_append_left hi, List.getElem_append_left a₁.isLt,
                List.getElem_append_left a₂.isLt] using h
          · have hi2 : i.val - L.length < E_L.length := by
              have := i.isLt; simp at this; omega
            rcases hEL_step ⟨i.val - L.length, hi2⟩ with ⟨x, y, hxy, h⟩ | ⟨a₁, a₂, ha₁, ha₂, h⟩
            · exact Or.inl ⟨x, y, hxy, by
                simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using h⟩
            · refine Or.inr ⟨⟨L.length + a₁.val, by simp⟩,
                ⟨L.length + a₂.val, by simp⟩,
                by change L.length + a₁.val < i.val; change a₁.val < i.val - L.length at ha₁; omega,
                by change L.length + a₂.val < i.val; change a₂.val < i.val - L.length at ha₂; omega,
                ?_⟩
              have hge1 : L.length ≤ L.length + a₁.val := Nat.le_add_right _ _
              have hge2 : L.length ≤ L.length + a₂.val := Nat.le_add_right _ _
              simpa [List.getElem_append_right (Nat.le_of_not_lt hi),
                List.getElem_append_right hge1, List.getElem_append_right hge2] using h
        · intro _
          rw [List.getLast?_append_of_ne_nil _ hEL_ne]
          simpa [K, idx] using hEL_last
      · -- `S[k] = S[j₁] ⊔ S[j₂]` with `j₁, j₂ < k`: append `liftSubgraph q S[k]`!
        let K := liftSubgraph q S[idx]
        have h1mem : liftSubgraph q S[j₁] ∈ L := hmem ⟨j₁.val, hj₁⟩
        have h2mem : liftSubgraph q S[j₂] ∈ L := hmem ⟨j₂.val, hj₂⟩
        obtain ⟨a₁, ha₁_lt, ha₁_eq⟩ := List.mem_iff_getElem.mp h1mem
        obtain ⟨a₂, ha₂_lt, ha₂_eq⟩ := List.mem_iff_getElem.mp h2mem
        refine ⟨L ++ [K], ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hjk : j.val < k
          · exact List.mem_append_left _ (hmem ⟨j.val, hjk⟩)
          · have hjeq : j.val = k := by omega
            refine List.mem_append_right _ ?_
            simp [K, idx, hjeq]
        · intro J hJ
          rcases List.mem_append.mp hJ with hJL | hJK
          · exact hcost J hJL
          · simp only [List.mem_singleton] at hJK; subst hJK
            have hKdelta : Δ.delta K = (q : ℝ) * Δ'.delta S[idx] := by
              rw [ThresholdWeighting.mkOfDeltaNonneg_delta]
              exact hlift_delta S[idx]
            rw [hKdelta]
            have hle1 : Δ'.delta S[idx] ≤ seqCost Δ' S :=
              delta_le_seqCost Δ' (List.getElem_mem idx.isLt)
            rw [hSeq] at hle1
            have hle2 : kappaDelta G Δ' ≤ kappa G := kappaDelta_le_kappa G Δ' hneG
            exact mul_le_mul_of_nonneg_left ((hle1.trans hle2).trans (le_max_left _ _)) hqpos.le
        · intro i
          by_cases hi : i.val < L.length
          · rcases hstep ⟨i.val, hi⟩ with ⟨x, y, hxy, h⟩ | ⟨b₁, b₂, hb₁, hb₂, h⟩
            · exact Or.inl ⟨x, y, hxy, by simpa [List.getElem_append_left hi] using h⟩
            · refine Or.inr ⟨⟨b₁.val, by simp⟩, ⟨b₂.val, by simp⟩, hb₁, hb₂, ?_⟩
              simpa [List.getElem_append_left hi, List.getElem_append_left b₁.isLt,
                List.getElem_append_left b₂.isLt] using h
          · have hi_eq : i.val = L.length := by have := i.isLt; simp at this; omega
            refine Or.inr ⟨⟨a₁, by simp; omega⟩, ⟨a₂, by simp; omega⟩,
              by change a₁ < i.val; omega, by change a₂ < i.val; omega, ?_⟩
            simp only [Fin.getElem_fin, List.getElem_append_left ha₁_lt,
              List.getElem_append_left ha₂_lt, ha₁_eq, ha₂_eq, hi_eq,
              List.getElem_concat_length]
            change liftSubgraph q S[idx] = liftSubgraph q S[j₁] ⊔ liftSubgraph q S[j₂]
            rw [hunion, liftSubgraph_sup]
        · intro _
          simp [K, idx]
  obtain ⟨L, _, hLcost, hLstep, hLlast⟩ := hbuild_prefix S.length le_rfl
  have hSpos : 0 < S.length := by
    have hne : S ≠ [] := by
      intro h
      have hl := hSweak.1
      rw [h] at hl
      simp at hl
    exact List.length_pos_of_ne_nil hne
  have hSlast_eq : S[S.length - 1]'(Nat.sub_lt hSpos Nat.one_pos) = ⊤ := by
    have hl := hSweak.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hSpos Nat.one_pos)] at hl
    exact Option.some.inj hl
  have hLweak : IsWeakUnionSeq (blowup G q) L := by
    rw [isWeakUnionSeq_iff]
    refine ⟨?_, hLstep⟩
    rw [hLlast hSpos, hSlast_eq, liftSubgraph_top]
  exact (kappaDelta_le_of_weak Δ hLweak).trans ((seqCost_le_iff Δ L hM0).mpr hLcost)

end BlowupKappa

/-! ### Theorem 1.5: $\mathrm{emb}(G) = O(\kappa(G))$ via `Cslib.RotationMap.expander` -/

section EmbBound

/-- For any `n ≥ 3`, the simple graph underlying `Cslib.RotationMap.expander (Fin n)` is a
connected bounded-degree expander with `deg ≤ 120`, `n - 1 ≤ |E| ≤ 60 * n`, and
`κ(H_n) ≥ |E(H_n)| / 15552000000`. -/
private theorem exists_expander_with_kappa_ge (n : ℕ) (hn : 3 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      (∀ v : Fin n, 0 < H.degree v) ∧
      n - 1 ≤ H.edgeFinset.card ∧
      (H.edgeFinset.card : ℝ) / 15552000000 ≤ kappa H := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let R := Cslib.RotationMap.expander (Fin n)
  let H : SimpleGraph (Fin n) := R.toSimpleGraph
  have hexpR : (1 : ℝ) / 6000 ≤ R.edgeExpansion :=
    Cslib.RotationMap.le_edgeExpansion_expander (Fin n)
  have hconn : H.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    by_contra hnr
    let C : Finset (Fin n) := Finset.univ.filter fun w => H.Reachable u w
    have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩
    have hvC : v ∉ C := fun hv => hnr (Finset.mem_filter.mp hv).2
    have hCne : C.Nonempty := ⟨u, huC⟩
    have hCcne : Cᶜ.Nonempty := ⟨v, Finset.mem_compl.mpr hvC⟩
    have hno_inter : ∀ S : Finset (Fin n), (∀ a ∈ S, ∀ b ∈ Sᶜ, ¬ H.Adj a b) →
        R.interedges S Sᶜ = ∅ := by
      intro S hno
      ext ⟨a, i⟩
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      rw [Cslib.RotationMap.mem_interedges] at hp
      have hne : a ≠ R.neighbor a i := fun hEq => (Finset.mem_compl.mp hp.2) (hEq ▸ hp.1)
      exact hno a hp.1 (R.neighbor a i) hp.2 ⟨hne, i, rfl⟩
    have hnoC : ∀ a ∈ C, ∀ b ∈ Cᶜ, ¬ H.Adj a b := fun a ha b hb hadj =>
      Finset.mem_compl.mp hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
    have hnoCc : ∀ a ∈ Cᶜ, ∀ b ∈ (Cᶜ)ᶜ, ¬ H.Adj a b := fun a ha b hb hadj => by
      rw [compl_compl] at hb
      exact hnoC b hb a ha hadj.symm
    by_cases hle : 2 * C.card ≤ n
    · have hcut := R.edgeExpansion_mul_card_le (S := C) (by simpa using hle)
      rw [hno_inter C hnoC, Finset.card_empty, Nat.cast_zero] at hcut
      have hpos : (0 : ℝ) < R.edgeExpansion * (C.card : ℝ) :=
        mul_pos (by linarith) (Nat.cast_pos.mpr hCne.card_pos)
      linarith
    · have hle' : 2 * (Cᶜ).card ≤ n := by
        have := Finset.card_add_card_compl C
        simp only [Fintype.card_fin] at this; omega
      have hcut := R.edgeExpansion_mul_card_le (S := Cᶜ) (by simpa using hle')
      rw [hno_inter Cᶜ hnoCc, Finset.card_empty, Nat.cast_zero] at hcut
      have hpos : (0 : ℝ) < R.edgeExpansion * ((Cᶜ).card : ℝ) :=
        mul_pos (by linarith) (Nat.cast_pos.mpr hCcne.card_pos)
      linarith
  have hdeg_pos : ∀ v : Fin n, 0 < H.degree v := fun v => by
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ u _ hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  have hdeg_le : ∀ v : Fin n, H.degree v ≤ 120 := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : H.neighborFinset v ⊆ Finset.univ.image (fun i : Fin 120 => R.neighbor v i) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, i, hi⟩ := hw
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    calc (H.neighborFinset v).card
        ≤ (Finset.univ.image (fun i : Fin 120 => R.neighbor v i)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 120)).card := Finset.card_image_le
      _ = 120 := Finset.card_fin 120
  have hmaxdeg_le : H.maxDegree ≤ 120 :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ hdeg_le
  -- Connectedness implies `n - 1 ≤ |E(H)|` (take a spanning tree!).
  have hedge_ge : n - 1 ≤ H.edgeFinset.card := by
    obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
    have ht := hTtree.card_edgeFinset
    simp only [Fintype.card_fin] at ht
    have hsub : T.edgeFinset ⊆ H.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hTle he
    have hle := Finset.card_le_card hsub
    omega
  -- Max degree `≤ 120` implies `|E(H)| ≤ 60 * n`.
  have hedge_le : H.edgeFinset.card ≤ 60 * n := by
    have hhs := H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin n, H.degree v ≤ 120 * n := by
      calc ∑ v : Fin n, H.degree v
          ≤ ∑ _v : Fin n, 120 := Finset.sum_le_sum fun v _ => hdeg_le v
        _ = 120 * n := by simp [mul_comm]
    omega
  -- Edge expansion of `H`: each simple interedge `(u, w)` is hit by at most `120` multigraph edges.
  have hhexpH : (1 : ℝ) / 720000 ≤ edgeExpansion H := by
    apply le_edgeExpansion_of_forall H (by simp; omega)
    intro S hS1 hS2
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hSpos]
    have hRcut : R.edgeExpansion * (S.card : ℝ) ≤ ((R.interedges S Sᶜ).card : ℝ) :=
      R.edgeExpansion_mul_card_le (by simpa using hS2)
    -- Map `R.interedges S Sᶜ` to `H.interedges S Sᶜ` via `(u, i) ↦ (u, R.neighbor u i)`;
    -- each fiber has size at most `120` (since `i : Fin 120`).
    have hfib : (R.interedges S Sᶜ).card ≤ 120 * (H.interedges S Sᶜ).card := by
      let f : Fin n × Fin 120 → Fin n × Fin n := fun p => (p.1, R.neighbor p.1 p.2)
      have hmaps : ∀ p ∈ R.interedges S Sᶜ, f p ∈ H.interedges S Sᶜ := by
        rintro ⟨u, i⟩ hp
        rw [Cslib.RotationMap.mem_interedges] at hp
        have hne : u ≠ R.neighbor u i := fun hEq =>
          (Finset.mem_compl.mp hp.2) (hEq ▸ hp.1)
        exact H.mk_mem_interedges_iff.mpr ⟨hp.1, hp.2, hne, i, rfl⟩
      calc (R.interedges S Sᶜ).card
          = ∑ q ∈ H.interedges S Sᶜ, ((R.interedges S Sᶜ).filter (fun p => f p = q)).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ _q ∈ H.interedges S Sᶜ, 120 := by
            refine Finset.sum_le_sum fun ⟨u, w⟩ _ => ?_
            have hsub : (R.interedges S Sᶜ).filter (fun p => f p = (u, w)) ⊆
                Finset.univ.image (fun i : Fin 120 => (u, i)) := by
              rintro ⟨u', i⟩ hp
              have hEq := (Finset.mem_filter.mp hp).2
              simp only [f, Prod.mk.injEq] at hEq
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext hEq.1.symm rfl⟩
            calc ((R.interedges S Sᶜ).filter (fun p => f p = (u, w))).card
                ≤ (Finset.univ.image (fun i : Fin 120 => (u, i))).card := Finset.card_le_card hsub
              _ ≤ (Finset.univ : Finset (Fin 120)).card := Finset.card_image_le
              _ = 120 := Finset.card_fin 120
        _ = 120 * (H.interedges S Sᶜ).card := by simp [mul_comm]
    have hfibR : ((R.interedges S Sᶜ).card : ℝ) ≤ 120 * ((H.interedges S Sᶜ).card : ℝ) := by
      exact_mod_cast hfib
    nlinarith
  have hkappa_ge := (kappa_theta_card_of_expander H (by simp; omega) hdeg_pos hmaxdeg_le
    (by positivity) hhexpH).1
  simp only [Fintype.card_fin] at hkappa_ge
  have hedge_leR : (H.edgeFinset.card : ℝ) ≤ 60 * (n : ℝ) := by exact_mod_cast hedge_le
  refine ⟨H, inferInstance, hdeg_pos, hedge_ge, ?_⟩
  linarith

/-- **Theorem 1.5 (general form)**: for every finite nonempty graph `G` without isolated vertices,
`emb(G) ≤ 31104000000 · max(κ(G), 2)`. -/
theorem emb_le_const_mul_max_kappa {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnoiso : ∀ v : V, 0 < G.degree v) :
    emb G ≤ 31104000000 * max (kappa G) 2 := by
  classical
  have hM0 : 0 ≤ 31104000000 * max (kappa G) 2 := by
    have : (0 : ℝ) ≤ max (kappa G) 2 := le_trans (by norm_num) (le_max_right _ _)
    positivity
  rw [emb_def]
  by_cases hne : ({r : ℝ | IsAdmissibleEmb G r}).Nonempty
  · apply csSup_le hne
    intro r hr
    obtain ⟨hrpos, m₀, hm₀⟩ := isAdmissibleEmb_iff.mp hr
    let n := max 3 (max (m₀ + 1) (⌈r⌉₊ + 2))
    have hn3 : 3 ≤ n := le_max_left _ _
    obtain ⟨H, hdec, hHdeg, hHedge_ge, hHkappa⟩ := exists_expander_with_kappa_ge n hn3
    let _ : DecidableRel H.Adj := hdec
    have hm_ge_m0 : m₀ ≤ H.edgeFinset.card := by
      have : m₀ + 1 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hm_ge_r : r ≤ (H.edgeFinset.card : ℝ) := by
      have h1 : ⌈r⌉₊ + 2 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 : ⌈r⌉₊ ≤ H.edgeFinset.card := by omega
      exact (Nat.le_ceil r).trans (Nat.cast_le.mpr h2)
    have hm_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := lt_of_lt_of_le hrpos hm_ge_r
    let q := ⌈(H.edgeFinset.card : ℝ) / r⌉₊
    have hq_ge1 : 1 ≤ q := by
      have h1 : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) / r := (one_le_div hrpos).mpr hm_ge_r
      have := h1.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hq_le : (q : ℝ) ≤ 2 * (H.edgeFinset.card : ℝ) / r := by
      have h1 : (q : ℝ) < (H.edgeFinset.card : ℝ) / r + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) / r := (one_le_div hrpos).mpr hm_ge_r
      have h3 : 2 * (H.edgeFinset.card : ℝ) / r = 2 * ((H.edgeFinset.card : ℝ) / r) := by ring
      linarith
    have hminor : SimpleGraph.IsMinor H (blowup G q) := hm₀ n H hm_ge_m0 hHdeg
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (V × Fin q) := ⟨(Classical.arbitrary V, ⟨0, by omega⟩)⟩
    have hblow_noiso : ∀ p : V × Fin q, 0 < (blowup G q).degree p := fun ⟨u, i⟩ => by
      have hdeg := hnoiso u
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg ⊢
      obtain ⟨v, hv⟩ := hdeg
      have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      refine ⟨(v, i), (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_⟩
      rw [blowup_adj]
      exact ⟨fun h => huv.ne (Prod.mk.inj h).1, Or.inr huv⟩
    have hk_mono : kappa H ≤ kappa (blowup G q) :=
      kappa_le_of_isMinor hHdeg hblow_noiso hminor
    have hk_blow : kappa (blowup G q) ≤ (q : ℝ) * max (kappa G) 2 :=
      kappa_blowup_le G hnoiso q hq_ge1
    have hmax_nn : 0 ≤ max (kappa G) 2 := le_trans (by norm_num) (le_max_right _ _)
    have hchain : (H.edgeFinset.card : ℝ) / 15552000000 ≤
        (2 * (H.edgeFinset.card : ℝ) / r) * max (kappa G) 2 :=
      hHkappa.trans (hk_mono.trans (hk_blow.trans (mul_le_mul_of_nonneg_right hq_le hmax_nn)))
    have hmul : (H.edgeFinset.card : ℝ) * r ≤
        (H.edgeFinset.card : ℝ) * (31104000000 * max (kappa G) 2) := by
      have h1 : (H.edgeFinset.card : ℝ) / 15552000000 ≤
          (2 * (H.edgeFinset.card : ℝ) * max (kappa G) 2) / r := by
        convert hchain using 1; ring
      have h2 : (H.edgeFinset.card : ℝ) / 15552000000 * r ≤
          2 * (H.edgeFinset.card : ℝ) * max (kappa G) 2 := (le_div_iff₀ hrpos).mp h1
      linarith
    exact le_of_mul_le_mul_left hmul hm_pos
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne, hM0]

/-- Any graph without isolated vertices having at least one vertex of degree `≥ 2` satisfies
`1 / 2 ≤ κ(G)`. -/
theorem half_le_kappa_of_exists_degree_ge_two {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnoiso : ∀ v : V, 0 < G.degree v)
    (hdeg2 : ∃ v : V, 2 ≤ G.degree v) :
    (1 : ℝ) / 2 ≤ kappa G := by
  have hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hnoiso; ⟨S, hS⟩
  let Δ₀ := uniformWalkWeighting G hnoiso
  refine le_trans ?_ (kappaDelta_le_kappa G Δ₀ hne)
  apply le_kappaDelta_of_forall hne
  intro S hS
  have hSweak := isWeakUnionSeq_iff.mp (isUnionSeq_iff.mp hS).2
  obtain ⟨v₀, hv₀⟩ := hdeg2
  have hnbr : (G.neighborFinset v₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := v₀)
    rw [he, Finset.card_empty] at this
    omega
  obtain ⟨w₀, hw₀⟩ := hnbr
  have hvw : G.Adj v₀ w₀ := (SimpleGraph.mem_neighborFinset _ _ _).mp hw₀
  have hedge_in : singleEdgeSubgraph G hvw ∈ S := by
    have htop_mem : (⊤ : G.Subgraph) ∈ S := List.mem_of_getLast? hSweak.1
    obtain ⟨n, hn, hntop⟩ := List.mem_iff_getElem.mp htop_mem
    have haux : ∀ (k : ℕ) (hk : k < S.length), s(v₀, w₀) ∈ S[k].edgeSet →
        singleEdgeSubgraph G hvw ∈ S := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk hmem
        rcases hSweak.2 ⟨k, hk⟩ with ⟨a, b, hab, hedge⟩ | ⟨j₁, j₂, hj₁, hj₂, hunion⟩
        · simp only [Fin.getElem_fin] at hedge
          rw [hedge, singleEdgeSubgraph_edgeSet, Set.mem_singleton_iff] at hmem
          have hse : singleEdgeSubgraph G hvw = singleEdgeSubgraph G hab := by
            refine Subgraph.ext (Set.ext fun x => ?_) (funext fun x => funext fun y => propext ?_)
            · simp only [singleEdgeSubgraph_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
              rw [Sym2.eq_iff] at hmem
              rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
            · simp only [singleEdgeSubgraph_adj]
              rw [Sym2.eq_iff] at hmem
              rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          rw [hse, ← hedge]
          exact List.getElem_mem hk
        · simp only [Fin.getElem_fin] at hunion
          rw [hunion, Subgraph.edgeSet_sup, Set.mem_union] at hmem
          rcases hmem with h1 | h2
          · exact ih j₁.val hj₁ j₁.isLt h1
          · exact ih j₂.val hj₂ j₂.isLt h2
    exact haux n hn (by rw [hntop, Subgraph.edgeSet_top]; exact hvw)
  refine le_trans ?_ (delta_le_seqCost Δ₀ hedge_in)
  -- Compute `Δ₀(singleEdgeSubgraph G hvw) = 2 - (1/deg v₀ + 1/deg w₀) ≥ 2 - (1/2 + 1) = 1/2`.
  classical
  rw [ThresholdWeighting.delta_def, alphaSum_def, betaSum_def]
  have hvset : subgraphVertsFinset (singleEdgeSubgraph G hvw) = {v₀, w₀} := by
    ext x; simp
  have heset : subgraphEdgesFinset (singleEdgeSubgraph G hvw) = {s(v₀, w₀)} := by
    ext e; simp [singleEdgeSubgraph_edgeSet]
  rw [hvset, heset, Finset.sum_pair hvw.ne, Finset.sum_singleton,
    uniformWalkWeighting_α, uniformWalkWeighting_α, uniformWalkWeighting_β_of_adj G hnoiso hvw]
  have hdv : (2 : ℝ) ≤ (G.degree v₀ : ℝ) := by exact_mod_cast hv₀
  have hdw : (1 : ℝ) ≤ (G.degree w₀ : ℝ) := by exact_mod_cast (hnoiso w₀)
  have h1 : (1 : ℝ) / (G.degree v₀ : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hdv
  have h2 : (1 : ℝ) / (G.degree w₀ : ℝ) ≤ 1 := by
    simpa using one_div_le_one_div_of_le zero_lt_one hdw
  linarith

/-- **Theorem 1.5 ($\mathrm{emb}(G) = O(\kappa(G))$)**: for every finite nonempty graph `G`
without isolated vertices having at least one vertex of degree `≥ 2`,
`emb(G) ≤ 124416000000 · κ(G)`. -/
theorem emb_le_const_mul_kappa {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnoiso : ∀ v : V, 0 < G.degree v)
    (hdeg2 : ∃ v : V, 2 ≤ G.degree v) :
    emb G ≤ 124416000000 * kappa G := by
  have h1 := emb_le_const_mul_max_kappa G hnoiso
  have h2 := half_le_kappa_of_exists_degree_ge_two G hnoiso hdeg2
  have hmax : max (kappa G) 2 ≤ 4 * kappa G := max_le (by linarith) (by linarith)
  linarith

/-- Boundary witness for Theorem 1.5: for `G = K_2`, `emb(K_2) = 1` whereas `κ(K_2) = 0`, showing
that `max(κ(G), 2)` (or a vertex of degree `≥ 2`) is necessary for a multiplicative bound. -/
theorem emb_top_fin_two_and_kappa_zero :
    emb (⊤ : SimpleGraph (Fin 2)) = 1 ∧ kappa (⊤ : SimpleGraph (Fin 2)) = 0 := by
  refine ⟨?_, kappa_top_fin_two_eq_zero.1⟩
  have h := emb_completeGraph 2 (by omega)
  norm_num at h
  exact h

end EmbBound

end Papers.lipics_ipec_2019_24
