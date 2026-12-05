module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Bonini, Conor Carroll, Uyen Dinh,
   Sydney Dye, Joshua Frederick, Erin Pearse, "Condensed Ricci Curvature of Complete and Strongly
   Regular Graphs", arXiv:1907.06733 (arXiv:1907.06733v1; Involve 13 (2020) 559-576, DOI
   https://doi.org/10.2140/involve.2020.13.559), https://arxiv.org/abs/1907.06733v1. Original paper
   copyright (c) 2019 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06733.Berge

import Mathlib.Combinatorics.Hall.Basic

/-!
# Alternating Reachability Counting and Hall's Marriage Theorem

Formalization of alternating-path reachability sets $A_S(T)$, the bipartite adjacency-closure and
counting lemmas for alternating paths with respect to a maximum matching, and Hall's marriage
theorem for bipartite edge matchings from Section 4 and Subsection 4.1 of Bonini, Carroll, Dinh,
Dye, Frederick, and Pearse, *Condensed Ricci Curvature of Complete and Strongly Regular Graphs*
(`arXiv:1907.06733v1`, `CompleteSRGraphRicci.tex`), verified under
standard Lean axioms.

## Main declarations

- **Alternating reachability and counting**:
  `Papers.arxiv_1907_06733.altReachable`,
  `Papers.arxiv_1907_06733.mem_altReachable`,
  `Papers.arxiv_1907_06733.altReachable_subset`,
  `Papers.arxiv_1907_06733.mem_altReachable_of_adj_of_mem_altReachable`,
  `Papers.arxiv_1907_06733.card_altReachable_self_add_card_eq`,
  `Papers.arxiv_1907_06733.card_altReachable_self_eq`.
- **Hall's marriage theorem for bipartite edge matchings**:
  `Papers.arxiv_1907_06733.exists_isMatchingSet_covering_iff_hall`,
  `Papers.arxiv_1907_06733.exists_isPerfectEdgeMatchingBetween_of_hall`.

## Source correspondence

- `CompleteSRGraphRicci.tex`:
  - Section 4 (, , ,
    lines 369–400).
  - Subsection 4.1 (, , lines 493–502).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open Finset SimpleGraph
open scoped BigOperators

/-! ### 1. Alternating Reachability and Counting Lemmas -/

section AlternatingReachability

variable {V : Type*}

/-- The finset of vertices in `T` reachable from some vertex in `S` via an `M`-alternating path
in `H`. -/
noncomputable def altReachable (H : SimpleGraph V) (M : Finset (Sym2 V))
    (S T : Finset V) : Finset V := by
  classical exact T.filter fun w ↦ ∃ u ∈ S, ∃ p : H.Walk u w, IsAlternatingPath M p

@[simp, grind =] theorem mem_altReachable {H : SimpleGraph V} {M : Finset (Sym2 V)}
    {S T : Finset V} {w : V} :
    w ∈ altReachable H M S T ↔ w ∈ T ∧ ∃ u ∈ S, ∃ p : H.Walk u w, IsAlternatingPath M p := by
  classical simp [altReachable]

theorem altReachable_subset {H : SimpleGraph V} {M : Finset (Sym2 V)} {S T : Finset V} :
    altReachable H M S T ⊆ T := fun _ hw ↦ (mem_altReachable.mp hw).1

private lemma walk_parity_bipartite {H : SimpleGraph V} {S T : Finset V} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) {u v : V} (p : H.Walk u v) :
    (u ∈ S → (Even p.length ∧ v ∈ S) ∨ (Odd p.length ∧ v ∈ T)) ∧
    (u ∈ T → (Even p.length ∧ v ∈ T) ∨ (Odd p.length ∧ v ∈ S)) := by
  induction p with
  | nil => exact ⟨fun h ↦ .inl ⟨⟨0, rfl⟩, h⟩, fun h ↦ .inl ⟨⟨0, rfl⟩, h⟩⟩
  | @cons a b _ hab _ ih =>
    constructor
    · intro ha
      have hb : b ∈ T := (hbip a b hab).elim (·.2)
        (fun h ↦ (Finset.disjoint_left.mp hdisj ha h.1).elim)
      rcases ih.2 hb with ⟨⟨k, _⟩, hcT⟩ | ⟨⟨k, _⟩, hcS⟩
      · exact .inr ⟨⟨k, by simp; omega⟩, hcT⟩
      · exact .inl ⟨⟨k + 1, by simp; omega⟩, hcS⟩
    · intro ha
      have hb : b ∈ S := (hbip a b hab).elim
        (fun h ↦ (Finset.disjoint_right.mp hdisj ha h.1).elim) (·.2)
      rcases ih.1 hb with ⟨⟨k, _⟩, hcS⟩ | ⟨⟨k, _⟩, hcT⟩
      · exact .inr ⟨⟨k, by simp; omega⟩, hcS⟩
      · exact .inl ⟨⟨k + 1, by simp; omega⟩, hcT⟩

private lemma walk_even_length_of_mem_left {H : SimpleGraph V} {S T : Finset V}
    (hdisj : Disjoint S T) (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    {u v : V} (p : H.Walk u v) (hu : u ∈ S) (hv : v ∈ S) : Even p.length := by
  rcases (walk_parity_bipartite hdisj hbip p).1 hu with ⟨h, _⟩ | ⟨_, hvT⟩
  · exact h
  · exact (Finset.disjoint_left.mp hdisj hv hvT).elim

private lemma walk_odd_length_of_mem_left_right {H : SimpleGraph V} {S T : Finset V}
    (hdisj : Disjoint S T) (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    {u v : V} (p : H.Walk u v) (hu : u ∈ S) (hv : v ∈ T) : Odd p.length := by
  rcases (walk_parity_bipartite hdisj hbip p).1 hu with ⟨_, hvS⟩ | ⟨h, _⟩
  · exact (Finset.disjoint_right.mp hdisj hv hvS).elim
  · exact h

/-- In a bipartite graph with parts `S` and `T` and a maximum matching `M`, any vertex `w ∈ T`
adjacent to a vertex `v ∈ altReachable H M S S` also belongs to `altReachable H M S T`. -/
theorem mem_altReachable_of_adj_of_mem_altReachable {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : IsMaxEdgeMatching H M) {v w : V}
    (hv : v ∈ altReachable H M S S) (hw : w ∈ T) (hadj : H.Adj v w) :
    w ∈ altReachable H M S T := by
  classical
  obtain ⟨hvS, u, huS, p, hp⟩ := mem_altReachable.mp hv
  refine mem_altReachable.mpr ⟨hw, u, huS, ?_⟩
  by_cases hwsup : w ∈ p.support
  · exact ⟨p.takeUntil w hwsup, hp.takeUntil hwsup⟩
  · exact ⟨p.concat hadj, hp.concat_of_even_length hM.isMatchingSet hadj hwsup
      (walk_even_length_of_mem_left hdisj hbip p huS hvS)⟩

private lemma altReachable_partner_notMem_support {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T) (hM : H.IsMatchingSet (M : Set (Sym2 V)))
    {u v w : V} {p : H.Walk u v} (hp : IsAlternatingPath M p)
    (hodd : Odd p.length) (hwS : w ∈ S) (hvT : v ∈ T) (hvw : s(v, w) ∈ M) :
    w ∉ p.support := by
  intro hwsup
  obtain ⟨j, hjw, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hwsup
  by_cases hj0 : j = 0
  · exact hp.not_matched_start ⟨s(v, w), hvw,
      (by rw [← hjw, hj0, Walk.getVert_zero] : w = u) ▸ Sym2.mem_mk_right v w⟩
  · by_cases hjp : j = p.length
    · exact Finset.disjoint_left.mp hdisj hwS
        ((by rw [← hjw, hjp, Walk.getVert_length] : w = v) ▸ hvT)
    · have h0j : 0 < j := Nat.pos_of_ne_zero hj0
      have hjp' : j < p.length := lt_of_le_of_ne hjle hjp
      have hlt_j : j < p.edges.length := by rw [p.length_edges]; omega
      have hlt_j1 : j - 1 < p.edges.length := by rw [p.length_edges]; omega
      have halt := hp.step (j - 1) (by rw [p.length_edges]; omega)
      have hidx : j - 1 + 1 = j := by omega
      simp only [hidx] at halt
      have heven_last : Even (p.edges.length - 1) := by
        rw [p.length_edges]; rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hlast_notM := hp.even_edge_notMem (by rw [p.length_edges]; omega) heven_last
      by_cases hj_M : p.edges[j]'hlt_j ∈ M
      · have heq := eq_of_mem_of_isMatchingSet hM hvw hj_M (Sym2.mem_mk_right v w)
          (hjw ▸ (mem_getElem_edges_iff_of_isPath hp.isPath hlt_j hjle).mpr (Or.inl rfl))
        have hvmem : p.getVert p.length ∈ p.edges[j]'hlt_j := by
          simp [Walk.getVert_length, ← heq]
        rcases (mem_getElem_edges_iff_of_isPath hp.isPath hlt_j (le_refl p.length)).mp hvmem with
          h1 | h2
        · omega
        · have hjlast : j = p.length - 1 := by omega
          exact hlast_notM (by simpa [p.length_edges, hjlast] using hj_M)
      · have heq := eq_of_mem_of_isMatchingSet hM hvw (halt.not_left.mp hj_M)
          (Sym2.mem_mk_right v w)
          (hjw ▸ (mem_getElem_edges_iff_of_isPath hp.isPath hlt_j1 hjle).mpr (Or.inr hidx.symm))
        have hvmem : p.getVert p.length ∈ p.edges[j - 1]'hlt_j1 := by
          simp [Walk.getVert_length, ← heq]
        rcases (mem_getElem_edges_iff_of_isPath hp.isPath hlt_j1 (le_refl p.length)).mp hvmem with
          h1 | h2 <;> omega

/-- Additive counting identity for alternating reachability in a bipartite graph with maximum
matching `M`: `(altReachable H M S S).card + M.card = (altReachable H M S T).card + S.card`. -/
theorem card_altReachable_self_add_card_eq {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : IsMaxEdgeMatching H M) :
    (altReachable H M S S).card + M.card = (altReachable H M S T).card + S.card := by
  classical
  have hno_aug := hM.not_exists_augmentingPath
  have hMi := hM.isMatchingSet
  have hT_matched : ∀ v ∈ altReachable H M S T, ∃ e ∈ M, v ∈ e := fun v hv ↦ by
    obtain ⟨hvT, u, huS, p, hp⟩ := mem_altReachable.mp hv
    have hodd := walk_odd_length_of_mem_left_right hdisj hbip p huS hvT
    by_contra hnot
    exact hno_aug ⟨u, v, p, (isAugmentingPath_def M p).mpr ⟨hp, hnot⟩,
      Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hodd)⟩
  let matchedS : Finset V := S.filter fun v ↦ ∃ e ∈ M, v ∈ e
  have hcard_inter :
      (altReachable H M S T).card = (altReachable H M S S ∩ matchedS).card := by
    refine Finset.card_bij
      (fun v hv ↦ (existsUnique_partner_of_isMatchingSet hMi (hT_matched v hv)).choose) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvT, u, huS, p, hp⟩ := mem_altReachable.mp hv
      have hodd := walk_odd_length_of_mem_left_right hdisj hbip p huS hvT
      have huniq := existsUnique_partner_of_isMatchingSet hMi (hT_matched v hv)
      have hvw : s(v, huniq.choose) ∈ M := huniq.choose_spec.1
      have hadj : H.Adj v huniq.choose := adj_of_mem_of_isMatchingSet hMi hvw
      have hwS : huniq.choose ∈ S := (hbip v huniq.choose hadj).elim
        (fun h ↦ (Finset.disjoint_right.mp hdisj hvT h.1).elim) (·.2)
      have hw_not := altReachable_partner_notMem_support hdisj hMi hp hodd hwS hvT hvw
      exact Finset.mem_inter.mpr ⟨mem_altReachable.mpr ⟨hwS, u, huS, p.concat hadj,
          hp.concat_of_odd_length hadj hw_not hodd hvw⟩,
        Finset.mem_filter.mpr ⟨hwS, s(v, huniq.choose), hvw, Sym2.mem_mk_right _ _⟩⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (existsUnique_partner_of_isMatchingSet hMi (hT_matched v₁ hv₁)).choose_spec.1
      have h2 := (existsUnique_partner_of_isMatchingSet hMi (hT_matched v₂ hv₂)).choose_spec.1
      rw [← heq] at h2
      exact eq_of_mk_mem_of_isMatchingSet hMi (Sym2.eq_swap ▸ h1) (Sym2.eq_swap ▸ h2)
    · intro w hw
      obtain ⟨hw_alt, hw_mat⟩ := Finset.mem_inter.mp hw
      obtain ⟨hwS, u, huS, p, hp⟩ := mem_altReachable.mp hw_alt
      have hne : u ≠ w := fun h ↦ hp.not_matched_start (h ▸ (Finset.mem_filter.mp hw_mat).2)
      have hpos : 0 < p.length := Nat.pos_of_ne_zero (fun h ↦ hne (Walk.eq_of_length_eq_zero h))
      have heven := walk_even_length_of_mem_left hdisj hbip p huS hwS
      have hlt : p.edges.length - 1 < p.edges.length := by rw [p.length_edges]; omega
      have hodd1 : Odd (p.edges.length - 1) := by
        rw [p.length_edges]; rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hedge : p.edges[p.edges.length - 1]'hlt = s(p.penultimate, w) := by
        have h1 : p.length - 1 + 1 = p.length := by omega
        rw [p.getElem_edges hlt]; simp [Walk.penultimate, p.length_edges, h1]
      have hvw : s(p.penultimate, w) ∈ M := hedge ▸ hp.odd_edge_mem hlt hodd1
      have hvT : p.penultimate ∈ T :=
        (hbip p.penultimate w (adj_of_mem_of_isMatchingSet hMi hvw)).elim
          (fun h ↦ (Finset.disjoint_left.mp hdisj hwS h.2).elim) (·.1)
      have hv_sup : p.penultimate ∈ p.support := p.getVert_mem_support (p.length - 1)
      have hv_alt : p.penultimate ∈ altReachable H M S T :=
        mem_altReachable.mpr ⟨hvT, u, huS, p.takeUntil p.penultimate hv_sup, hp.takeUntil hv_sup⟩
      have huniq_pen := existsUnique_partner_of_isMatchingSet hMi (hT_matched p.penultimate hv_alt)
      exact ⟨p.penultimate, hv_alt,
        eq_of_mk_mem_of_isMatchingSet hMi huniq_pen.choose_spec.1 hvw⟩
  have hS_unmatched_sub : S \ matchedS ⊆ altReachable H M S S := fun s hs ↦ by
    obtain ⟨hsS, hsnot⟩ := Finset.mem_sdiff.mp hs
    exact mem_altReachable.mpr ⟨hsS, s, hsS, Walk.nil,
      IsAlternatingPath.nil fun h ↦ hsnot (Finset.mem_filter.mpr ⟨hsS, h⟩)⟩
  have hsplit : (altReachable H M S S).card =
      (altReachable H M S S ∩ matchedS).card + (S \ matchedS).card := by
    have hdisj_parts : Disjoint (altReachable H M S S ∩ matchedS) (S \ matchedS) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hUnion : altReachable H M S S = (altReachable H M S S ∩ matchedS) ∪ (S \ matchedS) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun hx ↦ if hxM : x ∈ matchedS then .inl ⟨hx, hxM⟩
          else .inr ⟨altReachable_subset hx, hxM⟩,
        fun h ↦ h.elim (·.1) (fun hx ↦ hS_unmatched_sub (Finset.mem_sdiff.mpr hx))⟩
    conv_lhs => rw [hUnion]
    exact Finset.card_union_of_disjoint hdisj_parts
  have hS_split : (S \ matchedS).card + M.card = S.card := by
    rw [← card_filter_matched_left_eq hdisj hbip hMi]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

/-- Counting identity for alternating reachability in a bipartite graph with maximum matching
`M`. -/
theorem card_altReachable_self_eq {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : IsMaxEdgeMatching H M) :
    (altReachable H M S S).card = (altReachable H M S T).card + (S.card - M.card) := by
  have hadd := card_altReachable_self_add_card_eq hdisj hbip hM
  have hle := card_le_left_of_isMatchingSet hdisj hbip hM.isMatchingSet; omega

end AlternatingReachability

/-! ### 2. Hall's Marriage Theorem -/

section Hall

variable {V : Type*}

/-- **Hall's marriage theorem**: a bipartite graph `H` on disjoint parts `S` and `T` admits an
edge matching covering `S` if and only if every `W ⊆ S` satisfies
`W.card ≤ (bipartiteNeighbors H T W).card`. -/
theorem exists_isMatchingSet_covering_iff_hall {H : SimpleGraph V} {S T : Finset V}
    (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    (∃ M : Finset (Sym2 V), H.IsMatchingSet (M : Set (Sym2 V)) ∧ ∀ s ∈ S, ∃ e ∈ M, s ∈ e) ↔
      (∀ W ⊆ S, W.card ≤ (bipartiteNeighbors H T W).card) := by
  classical
  constructor
  · rintro ⟨M, hM, hcov⟩ W hWS
    obtain ⟨f, hf⟩ := exists_equiv_matched_of_isMatchingSet hdisj hbip hM
    have hmS : (S.filter fun v ↦ ∃ e ∈ M, v ∈ e) = S := by
      ext s; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hcov s
    refine Finset.card_le_card_of_injOn (fun w ↦
        if hw : w ∈ S then (f ⟨w, by rw [hmS]; exact hw⟩).1 else w) ?_ ?_
    · intro w hw; have hwS : w ∈ S := hWS hw; simp only [hwS, ↓reduceDIte]
      exact mem_bipartiteNeighbors.mpr
        ⟨(Finset.mem_filter.mp (f ⟨w, by rw [hmS]; exact hwS⟩).2).1, w, hw,
          (adj_of_mem_of_isMatchingSet hM (hf ⟨w, by rw [hmS]; exact hwS⟩)).symm⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hw₁S : w₁ ∈ S := hWS hw₁; have hw₂S : w₂ ∈ S := hWS hw₂
      simp only [hw₁S, hw₂S, ↓reduceDIte] at heq
      exact congrArg Subtype.val (f.injective (Subtype.ext heq))
  · intro hhall
    let t : S → Finset V := fun x ↦ T.filter (H.Adj x.1 ·)
    have hbi : ∀ s : Finset S, s.card ≤ (s.biUnion t).card := fun s ↦ by
      let W : Finset V := s.image Subtype.val
      have hW_sub : W ⊆ S := fun _ hx ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
      have hbi_eq : s.biUnion t = bipartiteNeighbors H T W := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_bipartiteNeighbors, t, W,
          Finset.mem_image]
        exact ⟨fun ⟨x, hx, hvT, hadj⟩ ↦ ⟨hvT, x.1, ⟨x, hx, rfl⟩, hadj.symm⟩,
          fun ⟨hvT, _, ⟨x, hx, rfl⟩, hadj⟩ ↦ ⟨x, hx, hvT, hadj.symm⟩⟩
      rw [← Finset.card_image_of_injective s Subtype.coe_injective, hbi_eq]
      exact hhall W hW_sub
    obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hbi
    refine ⟨S.attach.image fun x ↦ s(x.1, f x),
      (isMatchingSet_coe_iff H _).mpr ⟨fun e he ↦ ?_, fun v e₁ he₁ e₂ he₂ hv₁ hv₂ ↦ ?_⟩,
      fun s hs ↦ ⟨s(s, f ⟨s, hs⟩),
        Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach S _, rfl⟩, Sym2.mem_mk_left _ _⟩⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp (hf_mem x)).2
    · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have hf₁T := (Finset.mem_filter.mp (hf_mem x₁)).1
      have hf₂T := (Finset.mem_filter.mp (hf_mem x₂)).1
      by_cases hvS : v ∈ S
      · have h1 : v = x₁.1 := (Sym2.mem_iff.mp hv₁).elim id
          (fun h ↦ (Finset.disjoint_left.mp hdisj hvS (h ▸ hf₁T)).elim)
        have h2 : v = x₂.1 := (Sym2.mem_iff.mp hv₂).elim id
          (fun h ↦ (Finset.disjoint_left.mp hdisj hvS (h ▸ hf₂T)).elim)
        rw [Subtype.ext (h1.symm.trans h2)]
      · have h1 : v = f x₁ := (Sym2.mem_iff.mp hv₁).elim (fun h ↦ (hvS (h ▸ x₁.2)).elim) id
        have h2 : v = f x₂ := (Sym2.mem_iff.mp hv₂).elim (fun h ↦ (hvS (h ▸ x₂.2)).elim) id
        rw [hf_inj (h1.symm.trans h2)]

/-- When a bipartite graph `H` on disjoint parts `S` and `T` of equal cardinality satisfies Hall's
condition, `H` admits a perfect edge matching between `S` and `T`, which is also a maximum edge
matching of cardinality `S.card`. -/
theorem exists_isPerfectEdgeMatchingBetween_of_hall {H : SimpleGraph V} {S T : Finset V}
    (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hcard : S.card = T.card)
    (hhall : ∀ W ⊆ S, W.card ≤ (bipartiteNeighbors H T W).card) :
    ∃ M : Finset (Sym2 V),
      IsPerfectEdgeMatchingBetween H S T M ∧ IsMaxEdgeMatching H M ∧ M.card = S.card := by
  classical
  obtain ⟨M, hM, hcovS⟩ := (exists_isMatchingSet_covering_iff_hall hdisj hbip).mpr hhall
  have hM_card : M.card = S.card := by
    have h1 := card_filter_matched_left_eq hdisj hbip hM
    have hfilt : (S.filter fun v ↦ ∃ e ∈ M, v ∈ e) = S := by
      ext s; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hcovS s
    rw [hfilt] at h1; exact h1.symm
  have hcovT : ∀ t ∈ T, ∃ e ∈ M, t ∈ e := by
    have hmT_card : (T.filter fun v ↦ ∃ e ∈ M, v ∈ e).card = T.card := by
      rw [card_filter_matched_right_eq hdisj hbip hM, hM_card, hcard]
    have hfilt : (T.filter fun v ↦ ∃ e ∈ M, v ∈ e) = T :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hmT_card.ge
    intro t ht; rw [← hfilt] at ht; exact (Finset.mem_filter.mp ht).2
  have hM_bip : (H.between (S : Set V) (T : Set V)).IsMatchingSet (M : Set (Sym2 V)) := by
    rwa [between_coe_eq_self hbip]
  refine ⟨M, (isPerfectEdgeMatchingBetween_def H S T M).mpr ⟨hdisj, hM_bip, hcovS, hcovT⟩,
    (isMaxEdgeMatching_def H M).mpr ⟨hM, fun M' hM' ↦ ?_⟩, hM_card⟩
  rw [hM_card]; exact card_le_left_of_isMatchingSet hdisj hbip hM'

end Hall

end Papers.arxiv_1907_06733
