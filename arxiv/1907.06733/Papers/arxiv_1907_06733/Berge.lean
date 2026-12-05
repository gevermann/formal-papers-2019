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

public import Papers.arxiv_1907_06733.EdgeMatching

/-!
# Berge's Lemma for Finite Edge Matchings

Formalization of Berge's lemma characterizing maximum edge matchings on undirected simple graphs by
the absence of nontrivial augmenting paths, as used in Section 4 of Bonini, Carroll, Dinh, Dye,
Frederick, and Pearse, *Condensed Ricci Curvature of Complete and Strongly Regular Graphs*
(`arXiv:1907.06733v1`, `CompleteSRGraphRicci.tex`), verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1907_06733.isMatchingSet_symmDiff_of_isPath`: symmetric difference of an edge
  matching with an alternating path preserves the matching property.
- `Papers.arxiv_1907_06733.IsMaxEdgeMatching.not_exists_augmentingPath`: a maximum edge matching
  admits no nontrivial augmenting path.
- `Papers.arxiv_1907_06733.isMaxEdgeMatching_iff_no_nontrivial_augmentingPath`: Berge's lemma
  characterizing maximum edge matchings via absence of nontrivial augmenting paths.

## Source correspondence

- `CompleteSRGraphRicci.tex`:
  - Section 4 (, , lines 365–367).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open Finset SimpleGraph
open scoped BigOperators symmDiff

/-! ### Berge's Lemma via Symmetric Difference Along Alternating Paths -/

section Berge

variable {V : Type*}

private lemma mem_edges_iff_getVert_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {j : ℕ} (hj : j ≤ p.length) {e : Sym2 V} (he : e ∈ p.edges)
    (hje : p.getVert j ∈ e) :
    (j = 0 ∧ e = s(p.getVert 0, p.getVert 1)) ∨
    (0 < j ∧ j < p.length ∧
      (e = s(p.getVert (j - 1), p.getVert j) ∨ e = s(p.getVert j, p.getVert (j + 1)))) ∨
    (j = p.length ∧ 0 < p.length ∧ e = s(p.getVert (p.length - 1), p.getVert p.length)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hip : i < p.length := p.length_edges ▸ hi
  have hmem := (mem_getElem_edges_iff_of_isPath hp hi hj).mp hje
  rw [p.getElem_edges hi]
  rcases hmem with rfl | rfl
  · by_cases hj0 : j = 0
    · exact Or.inl ⟨hj0, by subst hj0; rfl⟩
    · exact Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hj0, hip, Or.inr rfl⟩)
  · by_cases hjp : i + 1 = p.length
    · have hi1 : i = p.length - 1 := by omega
      exact Or.inr (Or.inr ⟨hjp, by omega, by rw [hi1]; congr 2; omega⟩)
    · exact Or.inr (Or.inl ⟨Nat.succ_pos i, by omega, Or.inl (by simp)⟩)

private lemma card_filter_alt_list_aux [DecidableEq V] {M : Finset (Sym2 V)} (l : List (Sym2 V))
    (hl : l.Nodup) (hhead : ∀ h : l ≠ [], l.head h ∉ M)
    (hstep : ∀ i : ℕ, (hi : i + 1 < l.length) → (l[i + 1] ∈ M ↔ l[i] ∉ M)) :
    (Even l.length → (l.toFinset.filter (· ∉ M)).card = (l.toFinset.filter (· ∈ M)).card) ∧
    (∀ h : l ≠ [], l.getLast h ∉ M →
      (l.toFinset.filter (· ∈ M)).card < (l.toFinset.filter (· ∉ M)).card) := by
  match l with
  | [] => exact ⟨fun _ ↦ by simp, fun h _ ↦ (h rfl).elim⟩
  | [a] =>
    have ha : a ∉ M := hhead (List.cons_ne_nil _ _)
    exact ⟨fun h ↦ absurd h (by simp), fun _ _ ↦ by simp [Finset.filter_singleton, ha]⟩
  | a :: b :: s =>
    have ha : a ∉ M := hhead (List.cons_ne_nil _ _)
    have hb : b ∈ M := (hstep 0 (by simp)).mpr ha
    have hnd := List.nodup_cons.mp hl; have hnd' := List.nodup_cons.mp hnd.2
    have hhead_s : ∀ hs : s ≠ [], s.head hs ∉ M := fun hs ↦ by
      cases s with
      | nil => exact (hs rfl).elim
      | cons _ _ => exact fun hcm ↦ (hstep 1 (by simp)).mp (by simpa using hcm) hb
    have ih := card_filter_alt_list_aux s hnd'.2 hhead_s
      (fun i hi ↦ hstep (i + 2) (by simp only [List.length_cons] at hi ⊢; omega))
    have h_in : (a :: b :: s).toFinset.filter (· ∈ M) = insert b (s.toFinset.filter (· ∈ M)) := by
      ext e; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ (ha (h ▸ h2)).elim)
          (fun h ↦ h.elim .inl fun hs ↦ .inr ⟨hs, h2⟩),
        fun h ↦ h.elim (fun h ↦ ⟨.inr (.inl h), h ▸ hb⟩) fun ⟨hs, h2⟩ ↦ ⟨.inr (.inr hs), h2⟩⟩
    have h_out : (a :: b :: s).toFinset.filter (· ∉ M) = insert a (s.toFinset.filter (· ∉ M)) := by
      ext e; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim .inl (fun h ↦ h.elim (fun h' ↦ (h2 (h' ▸ hb)).elim)
          fun hs ↦ .inr ⟨hs, h2⟩),
        fun h ↦ h.elim (fun h ↦ ⟨.inl h, h ▸ ha⟩) fun ⟨hs, h2⟩ ↦ ⟨.inr (.inr hs), h2⟩⟩
    rw [h_in, h_out, Finset.card_insert_of_notMem (fun h ↦ hnd'.1
        (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)),
      Finset.card_insert_of_notMem (fun h ↦ hnd.1 (List.mem_cons_of_mem b
        (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))]
    refine ⟨fun hev ↦ ?_, fun _ hlast ↦ ?_⟩
    · have hev_s : Even s.length := by
        simp only [List.length_cons] at hev; rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [ih.1 hev_s]
    · cases s with
      | nil => exact ((show b ∉ M from hlast) hb).elim
      | cons _ _ => exact Nat.add_lt_add_right (ih.2 (List.cons_ne_nil _ _) hlast) 1

/-- Taking the symmetric difference of an edge matching `M` with the edge set of a nontrivial
`M`-alternating simple path `p` whose endpoints are either `M`-unmatched or incident to an
`M`-edge of `p` yields an edge matching. -/
theorem isMatchingSet_symmDiff_of_isPath [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hpos : 0 < p.length) (halt : IsAlternatingWalk M p)
    (hu : ¬ (∃ e ∈ M, u ∈ e) ∨ p.edges[0]'(by rw [p.length_edges]; exact hpos) ∈ M)
    (hv : ¬ (∃ e ∈ M, v ∈ e) ∨
      p.edges[p.edges.length - 1]'(by rw [p.length_edges]; omega) ∈ M) :
    G.IsMatchingSet ((M ∆ p.edges.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) := by
  have h0lt : 0 < p.edges.length := by rw [p.length_edges]; exact hpos
  have hlast_lt : p.edges.length - 1 < p.edges.length := Nat.sub_lt h0lt Nat.zero_lt_one
  rw [isMatchingSet_coe_iff]
  refine ⟨fun e he ↦ (Finset.mem_symmDiff.mp he).elim
      (fun h ↦ mem_edgeSet_of_isMatchingSet hM h.1)
      (fun h ↦ p.edges_subset_edgeSet (List.mem_toFinset.mp h.1)),
    fun x e₁ he₁ e₂ he₂ hx₁ hx₂ ↦ ?_⟩
  by_cases hxsup : x ∈ p.support
  · obtain ⟨j, hjx, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hxsup; subst hjx
    have h_end (hxM : ¬ (∃ e ∈ M, p.getVert j ∈ e) ∨
        ∃ e_rm ∈ M, e_rm ∈ p.edges ∧ p.getVert j ∈ e_rm)
        (e₀ : Sym2 V) (he₀ : ∀ e ∈ p.edges, p.getVert j ∈ e → e = e₀) : e₁ = e₂ := by
      have memP (e) (he : e ∈ M ∆ p.edges.toFinset) (hx : p.getVert j ∈ e) : e ∈ p.edges := by
        rcases Finset.mem_symmDiff.mp he with ⟨heM, henotP⟩ | ⟨heP, _⟩
        · rcases hxM with hnot | ⟨e_rm, hrmM, hrmP, hjrm⟩
          · exact (hnot ⟨e, heM, hx⟩).elim
          · exact (henotP (List.mem_toFinset.mpr
              (eq_of_mem_of_isMatchingSet hM heM hrmM hx hjrm ▸ hrmP))).elim
        · exact List.mem_toFinset.mp heP
      exact (he₀ e₁ (memP e₁ he₁ hx₁) hx₁).trans (he₀ e₂ (memP e₂ he₂ hx₂) hx₂).symm
    by_cases hj0 : j = 0
    · have h0_mem : p.getVert j ∈ p.edges[0]'h0lt := by
        rw [hj0, p.getElem_edges h0lt]; exact Sym2.mem_mk_left _ _
      refine h_end (hu.elim (fun h ↦ .inl (by simpa [hj0] using h))
          (fun h ↦ .inr ⟨_, h, List.getElem_mem h0lt, h0_mem⟩))
        s(p.getVert 0, p.getVert 1) fun e he hje ↦ ?_
      rcases mem_edges_iff_getVert_of_isPath hp hjle he hje with ⟨_, rfl⟩ | _ | _ <;>
        first | rfl | omega
    · by_cases hjp : j = p.length
      · have hlast_mem : p.getVert j ∈ p.edges[p.edges.length - 1]'hlast_lt := by
          rw [hjp]; exact (mem_getElem_edges_iff_of_isPath hp hlast_lt (le_refl _)).mpr
            (Or.inr (by rw [p.length_edges]; omega))
        refine h_end (hv.elim (fun h ↦ .inl (by simpa [hjp, Walk.getVert_length] using h))
            (fun h ↦ .inr ⟨_, h, List.getElem_mem hlast_lt, hlast_mem⟩))
          s(p.getVert (p.length - 1), p.getVert p.length) fun e he hje ↦ ?_
        rcases mem_edges_iff_getVert_of_isPath hp hjle he hje with _ | _ | ⟨_, _, rfl⟩ <;>
          first | rfl | omega
      · have h0j : 0 < j := Nat.pos_of_ne_zero hj0
        have hjp' : j < p.length := lt_of_le_of_ne hjle hjp
        have hlt_j : j < p.edges.length := by rw [p.length_edges]; omega
        have hlt_j1 : j - 1 < p.edges.length := by rw [p.length_edges]; omega
        have hstep := (isAlternatingWalk_def M p).mp halt (j - 1) (by rw [p.length_edges]; omega)
        have hidx : j - 1 + 1 = j := by omega
        simp only [hidx] at hstep
        let ej := p.edges[j]'hlt_j; let ej1 := p.edges[j - 1]'hlt_j1
        let eIn := if ej1 ∈ M then ej1 else ej; let eOut := if ej1 ∈ M then ej else ej1
        have heIn_mem : eIn ∈ M := by
          dsimp only [eIn]; split_ifs with h <;> [exact h; exact hstep.mpr h]
        have heIn_P : eIn ∈ p.edges := by dsimp only [eIn]; split_ifs <;> exact List.getElem_mem _
        have hx_in : p.getVert j ∈ eIn := by
          dsimp only [eIn]; split_ifs
          · exact (mem_getElem_edges_iff_of_isPath hp hlt_j1 hjle).mpr (Or.inr hidx.symm)
          · exact (mem_getElem_edges_iff_of_isPath hp hlt_j hjle).mpr (Or.inl rfl)
        have hed_eq (e) (he : e ∈ M ∆ p.edges.toFinset) (hxe : p.getVert j ∈ e) : e = eOut := by
          rcases Finset.mem_symmDiff.mp he with ⟨heM, henotP⟩ | ⟨heP, henotM⟩
          · exact (henotP (List.mem_toFinset.mpr
              (eq_of_mem_of_isMatchingSet hM heM heIn_mem hxe hx_in ▸ heIn_P))).elim
          · rcases mem_edges_iff_getVert_of_isPath hp hjle (List.mem_toFinset.mp heP) hxe with
              ⟨_, _⟩ | ⟨_, _, hcase | hcase⟩ | ⟨_, _⟩
            · omega
            · have h1 : ej1 = s(p.getVert (j - 1), p.getVert j) := by
                dsimp only [ej1]; rw [p.getElem_edges hlt_j1, hidx]
              have h_e : e = ej1 := hcase.trans h1.symm
              dsimp only [eOut]; split_ifs with hm
              · exact (henotM (h_e ▸ hm)).elim
              · exact h_e
            · have h_e : e = ej := hcase.trans (p.getElem_edges hlt_j).symm
              dsimp only [eOut]; split_ifs with hm
              · exact h_e
              · exact (henotM (h_e ▸ hstep.mpr hm)).elim
            · omega
        exact (hed_eq e₁ he₁ hx₁).trans (hed_eq e₂ he₂ hx₂).symm
  · have hnotP (e : Sym2 V) (he : e ∈ p.edges.toFinset) : x ∉ e := fun hxe ↦
      hxsup (p.mem_support_of_mem_edges (List.mem_toFinset.mp he) hxe)
    rcases Finset.mem_symmDiff.mp he₁ with ⟨h1M, _⟩ | ⟨h1P, _⟩
    · rcases Finset.mem_symmDiff.mp he₂ with ⟨h2M, _⟩ | ⟨h2P, _⟩
      · exact eq_of_mem_of_isMatchingSet hM h1M h2M hx₁ hx₂
      · exact (hnotP e₂ h2P hx₂).elim
    · exact (hnotP e₁ h1P hx₁).elim

private lemma card_symmDiff_filter [DecidableEq V] (M P : Finset (Sym2 V)) :
    (M ∆ P).card + (P.filter (· ∈ M)).card = M.card + (P.filter (· ∉ M)).card := by
  have hM_split : (M \ P.filter (· ∈ M)).card + (P.filter (· ∈ M)).card = M.card :=
    Finset.card_sdiff_add_card_eq_card (fun _ he ↦ (Finset.mem_filter.mp he).2)
  have hdisj : Disjoint (M \ P.filter (· ∈ M)) (P.filter (· ∉ M)) := Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hEq : M ∆ P = (M \ P.filter (· ∈ M)) ∪ (P.filter (· ∉ M)) := by
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [hEq, Finset.card_union_of_disjoint hdisj]; omega

private lemma card_symmDiff_sdiff_lt [DecidableEq V] (M M' P : Finset (Sym2 V))
    (hP : P ⊆ M ∆ M') (hne : P.Nonempty) : (M ∆ (M' ∆ P)).card < (M ∆ M').card := by
  have hEq : M ∆ (M' ∆ P) = (M ∆ M') \ P := by
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    by_cases heP : e ∈ P
    · have h := hP heP; simp only [Finset.mem_symmDiff] at h; tauto
    · tauto
  have hpos : 0 < (M ∆ M' ∩ P).card := Finset.card_pos.mpr
    ⟨hne.choose, Finset.mem_inter.mpr ⟨hP hne.choose_spec, hne.choose_spec⟩⟩
  have := Finset.card_sdiff_add_card_inter (M ∆ M') P; rw [hEq]; omega

/-- A maximum edge matching admits no nontrivial augmenting path. -/
theorem IsMaxEdgeMatching.not_exists_augmentingPath {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching G M) :
    ¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingPath M p ∧ 0 < p.length := by
  classical
  rintro ⟨u, v, p, hp, hpos⟩; have ha := hp.isAlternatingPath
  have hpos' : 0 < p.edges.length := by rwa [p.length_edges]
  have hlt : p.edges.length - 1 < p.edges.length := Nat.sub_lt hpos' Nat.zero_lt_one
  have hM' := isMatchingSet_symmDiff_of_isPath hM.isMatchingSet ha.isPath hpos
    ha.isAlternatingWalk (.inl ha.not_matched_start) (.inl hp.not_matched_end)
  have hPend : p.edges.getLast (Walk.edges_eq_nil.not.mpr (Walk.not_nil_iff_lt_length.mpr hpos))
      ∉ M := by
    rw [List.getLast_eq_getElem]; intro hmem
    have h1 : p.length - 1 + 1 = p.length := by omega
    have hedge : p.edges[p.edges.length - 1]'hlt = s(p.penultimate, v) := by
      rw [p.getElem_edges hlt]; simp [Walk.penultimate, p.length_edges, h1]
    exact hp.not_matched_end ⟨_, hmem, hedge ▸ Sym2.mem_mk_right p.penultimate v⟩
  have hPin_lt := (card_filter_alt_list_aux p.edges ha.isPath.edges_nodup
    (fun h ↦ by rw [List.head_eq_getElem h]; exact ha.first_edge_notMem hpos')
    ha.step).2
    (Walk.edges_eq_nil.not.mpr (Walk.not_nil_iff_lt_length.mpr hpos)) hPend
  have hcard := card_symmDiff_filter M p.edges.toFinset; have hle := hM.card_le hM'; omega

private lemma exists_unmatched_left_of_lt [DecidableEq V]
    {G : SimpleGraph V} {M M' : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hM' : G.IsMatchingSet (M' : Set (Sym2 V))) (hlt : M.card < M'.card) :
    ∃ u₀ u₁ : V, s(u₀, u₁) ∈ M' \ M ∧ ¬ (∃ e ∈ M, u₀ ∈ e) := by
  classical
  let E₁ := M \ M'; let E₂ := M' \ M
  have hE1_lt_E2 : E₁.card < E₂.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := M) (s₂ := M'))
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := M) (s₂ := M'))
    have he1 : M \ (M ∩ M') = E₁ := by ext e; simp [E₁]
    have he2 : M' \ (M ∩ M') = E₂ := by ext e; simp [E₂]
    rw [he1] at h1; rw [he2] at h2; omega
  let S_V := (E₁ ∪ E₂).biUnion (fun e ↦ ({e.out.1, e.out.2} : Finset V))
  have hS_V : ∀ {e}, e ∈ E₁ ∪ E₂ → ∀ x ∈ e, x ∈ S_V := fun {e} he x hx ↦
    Finset.mem_biUnion.mpr ⟨e, he, by
      have hx' : x ∈ s(e.out.1, e.out.2) := by simpa [Sym2.mk_fst_out_snd_out] using hx
      simpa [Sym2.mem_iff] using hx'⟩
  have htwo (N : Finset (Sym2 V)) (hN : G.IsMatchingSet (N : Set (Sym2 V)))
      (hsub : N ⊆ E₁ ∪ E₂) : (S_V.filter fun v ↦ ∃ e ∈ N, v ∈ e).card = 2 * N.card := by
    have hEq : (S_V.filter fun v ↦ ∃ e ∈ N, v ∈ e) =
        N.biUnion (fun e ↦ S_V.filter (· ∈ e)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨hv, e, he, hve⟩ ↦ ⟨e, he, hv, hve⟩, fun ⟨e, he, hv, hve⟩ ↦ ⟨hv, e, he, hve⟩⟩
    rw [hEq, Finset.card_biUnion]
    · calc ∑ e ∈ N, (S_V.filter (· ∈ e)).card = ∑ _ ∈ N, 2 := Finset.sum_congr rfl fun e he ↦ by
            rcases e with ⟨a, b⟩
            have hpair : S_V.filter (· ∈ s(a, b)) = ({a, b} : Finset V) := by
              ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                Finset.mem_singleton]
              exact ⟨(·.2), fun h ↦ ⟨h.elim (· ▸ hS_V (hsub he) a (Sym2.mem_mk_left _ _))
                (· ▸ hS_V (hsub he) b (Sym2.mem_mk_right _ _)), h⟩⟩
            rw [hpair, Finset.card_pair (ne_of_mem_of_isMatchingSet hN he)]
        _ = 2 * N.card := by simp [mul_comm]
    · exact fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
        hne (eq_of_mem_of_isMatchingSet hN he₁ he₂
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hV_lt : (S_V.filter fun v ↦ ∃ e ∈ E₁, v ∈ e).card <
      (S_V.filter fun v ↦ ∃ e ∈ E₂, v ∈ e).card := by
    rw [htwo E₁ (isMatchingSet_coe_subset hM Finset.sdiff_subset) Finset.subset_union_left,
      htwo E₂ (isMatchingSet_coe_subset hM' Finset.sdiff_subset) Finset.subset_union_right]
    exact Nat.mul_lt_mul_of_pos_left hE1_lt_E2 Nat.zero_lt_two
  have hnot_sub : ¬ ((S_V.filter fun v ↦ ∃ e ∈ E₂, v ∈ e) ⊆
      (S_V.filter fun v ↦ ∃ e ∈ E₁, v ∈ e)) :=
    fun hsub ↦ by have := Finset.card_le_card hsub; omega
  obtain ⟨u₀, hu₀_2, hu₀_not1⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨hu₀_SV, hu₀_E2⟩ := Finset.mem_filter.mp hu₀_2
  obtain ⟨u₁, hu₁_E2⟩ := exists_mk_mem_iff_exists_mem.mp hu₀_E2
  refine ⟨u₀, u₁, hu₁_E2, fun ⟨e, heM, hu₀e⟩ ↦ ?_⟩
  by_cases heM' : e ∈ M'
  · have heq := eq_of_mem_of_isMatchingSet hM' heM' (Finset.mem_sdiff.mp hu₁_E2).1 hu₀e
      (Sym2.mem_mk_left _ _)
    exact (Finset.mem_sdiff.mp hu₁_E2).2 (heq ▸ heM)
  · exact hu₀_not1 (Finset.mem_filter.mpr
      ⟨hu₀_SV, e, Finset.mem_sdiff.mpr ⟨heM, heM'⟩, hu₀e⟩)

private lemma exists_longest_altWalk_in_diff
    {G D : SimpleGraph V} {M : Finset (Sym2 V)} {S_V : Finset V}
    (hDle : D ≤ G) (hD_SV : ∀ {x y : V}, D.Adj x y → x ∈ S_V)
    {u₀ u₁ : V} (hadj01 : D.Adj u₀ u₁) (hu₀_notM : ¬ (∃ e ∈ M, u₀ ∈ e)) :
    ∃ (v : V) (p : D.Walk u₀ v), p.IsPath ∧ 0 < p.length ∧
      IsAlternatingPath M (p.mapLe hDle) ∧
      ∀ (v' : V) (p' : D.Walk u₀ v'), p'.IsPath → 0 < p'.length →
        IsAlternatingPath M (p'.mapLe hDle) → p'.length ≤ p.length := by
  classical
  let GoodLen (n : ℕ) : Prop :=
    ∃ (v : V) (p : D.Walk u₀ v), p.IsPath ∧ 0 < p.length ∧ p.length = n ∧
      IsAlternatingPath M (p.mapLe hDle)
  have hgood_1 : GoodLen 1 := ⟨u₁, hadj01.toWalk, Walk.IsPath.of_adj hadj01, by simp, by simp,
    IsAlternatingPath.of_adj (hDle hadj01) hu₀_notM⟩
  have hgood_le : ∀ n, GoodLen n → n ≤ S_V.card := by
    rintro n ⟨v, p, hp, hpos, rfl, _⟩
    have hwalk_adj : ∀ {u w : V} (q : D.Walk u w), 0 < q.length → ∀ x ∈ q.support,
        ∃ y, D.Adj x y := fun {u w} q hq x hx ↦ by
      induction q with
      | nil => simp at hq
      | @cons a b _ hab q' ih =>
        cases hx with
        | head => exact ⟨b, hab⟩
        | tail _ hx' =>
          cases q' with
          | nil => cases hx' with | head => exact ⟨a, hab.symm⟩ | tail _ h => cases h
          | cons _ _ => exact ih (by simp) hx'
    have hsub : p.support.toFinset ⊆ S_V := fun x hx ↦
      hD_SV (hwalk_adj p hpos x (List.mem_toFinset.mp hx)).choose_spec
    have hlen : p.support.toFinset.card = p.support.length :=
      List.toFinset_card_of_nodup hp.support_nodup
    rw [p.length_support] at hlen; have := Finset.card_le_card hsub; omega
  let lens := (Finset.range (S_V.card + 1)).filter GoodLen
  obtain ⟨_, hnmax_mem, hnmax_ge⟩ := Finset.exists_max_image lens id ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hgood_le 1 hgood_1)), hgood_1⟩⟩
  obtain ⟨v, p, hp, hpos, rfl, hpAlt⟩ := (Finset.mem_filter.mp hnmax_mem).2
  exact ⟨v, p, hp, hpos, hpAlt, fun v' p' hp' hpos' hpA' ↦ hnmax_ge p'.length
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hgood_le _ ⟨v', p', hp', hpos', rfl, hpA'⟩)),
      ⟨v', p', hp', hpos', rfl, hpA'⟩⟩)⟩

private lemma altWalk_notMem_support_of_inc {D : SimpleGraph V} {u₀ v : V} {p : D.Walk u₀ v}
    (hp : p.IsPath) (hpos : 0 < p.length) {N : Finset (Sym2 V)}
    (hNM : D.IsMatchingSet (N : Set (Sym2 V)))
    (hN0 : ∀ {w}, s(v, w) ∈ N → w = u₀ → False)
    (h_int : ∀ {j} (_ : 0 < j) (_ : j < p.length),
      ∃ e ∈ p.edges, e ∈ N ∧ p.getVert j ∈ e ∧
        (e = s(p.getVert (j - 1), p.getVert j) ∨ e = s(p.getVert j, p.getVert (j + 1))))
    (h_last : p.edges[p.edges.length - 1]'(by
      rw [p.length_edges]; exact Nat.sub_lt hpos Nat.zero_lt_one) ∉ N)
    {w : V} (hvw : s(v, w) ∈ N) : w ∉ p.support := by
  intro hwsup
  obtain ⟨j, hjw, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hwsup
  by_cases hj0 : j = 0
  · exact hN0 hvw (by rw [← hjw, hj0, Walk.getVert_zero])
  · by_cases hjp : j = p.length
    · exact ne_of_mem_of_isMatchingSet hNM hvw (by rw [← hjw, hjp, Walk.getVert_length])
    · obtain ⟨e, _, heN, hje, he_eq⟩ := h_int (Nat.pos_of_ne_zero hj0) (lt_of_le_of_ne hjle hjp)
      have heq := eq_of_mem_of_isMatchingSet hNM hvw heN (Sym2.mem_mk_right _ _) (hjw ▸ hje)
      have hvmem : p.getVert p.length ∈ e := by simp [Walk.getVert_length, ← heq]
      rcases he_eq with hpre | hpost
      · rw [hpre, Sym2.mem_iff] at hvmem
        rcases hvmem with h1 | h2
        · exact absurd (hp.getVert_injOn (by simp) (by simp; omega) h1) (by omega)
        · exact absurd (hp.getVert_injOn (by simp) (by simp; omega) h2) (by omega)
      · rw [hpost, Sym2.mem_iff] at hvmem
        rcases hvmem with h1 | h2
        · exact absurd (hp.getVert_injOn (by simp) (by simp; omega) h1) (by omega)
        · have hjp1 := hp.getVert_injOn (by simp) (by simp; omega) h2
          have hlast_lt : p.edges.length - 1 < p.edges.length := by
            rw [p.length_edges]; exact Nat.sub_lt hpos Nat.zero_lt_one
          have hlen_e : e = p.edges[p.edges.length - 1]'hlast_lt := by
            have hlen : p.edges.length = p.length := p.length_edges
            rw [p.getElem_edges hlast_lt, hpost, hlen]; congr 2 <;> omega
          exact h_last (hlen_e ▸ heN)

private lemma altWalk_end_unmatched_of_no_next [DecidableEq V] {G : SimpleGraph V}
    {M₁ M₂ : Finset (Sym2 V)} (hM₁ : G.IsMatchingSet (M₁ : Set (Sym2 V)))
    (hM₂ : G.IsMatchingSet (M₂ : Set (Sym2 V)))
    {u₀ v : V} {p : G.Walk u₀ v} (hp : p.IsPath) (hpos : 0 < p.length)
    (hlast : p.edges[p.edges.length - 1]'(by
      rw [p.length_edges]; exact Nat.sub_lt hpos Nat.zero_lt_one) ∈ M₂ \ M₁)
    (hno : ∀ w, s(v, w) ∉ M₁ \ M₂) : ¬ (∃ e ∈ M₁, v ∈ e) := by
  rintro ⟨e, heM₁, hve⟩
  by_cases heM₂ : e ∈ M₂
  · have hlt : p.edges.length - 1 < p.edges.length := by
      rw [p.length_edges]; exact Nat.sub_lt hpos Nat.zero_lt_one
    have hv_last : v ∈ p.edges[p.edges.length - 1]'hlt := by
      simpa [Walk.getVert_length] using (mem_getElem_edges_iff_of_isPath hp hlt (le_refl _)).mpr
        (Or.inr (by rw [p.length_edges]; omega))
    have heq := eq_of_mem_of_isMatchingSet hM₂ heM₂ (Finset.mem_sdiff.mp hlast).1 hve hv_last
    exact (Finset.mem_sdiff.mp hlast).2 (heq ▸ heM₁)
  · rcases exists_mk_mem_iff_exists_mem.mp ⟨e, heM₁, hve⟩ with ⟨w, hvw⟩
    exact hno w (Finset.mem_sdiff.mpr ⟨hvw, fun h ↦ heM₂
      ((eq_of_mem_of_isMatchingSet hM₁ heM₁ hvw hve (Sym2.mem_mk_left _ _)) ▸ h)⟩)

private lemma altWalk_card_symmDiff_eq [DecidableEq V] {G : SimpleGraph V}
    {M M' : Finset (Sym2 V)} {u₀ v : V} {p : G.Walk u₀ v} (hp : p.IsPath)
    (hpAlt : IsAlternatingPath M p) (heven : Even p.length) (hpos : 0 < p.length)
    (hP_sub : p.edges.toFinset ⊆ M ∆ M') : (M' ∆ p.edges.toFinset).card = M'.card := by
  have heq := (card_filter_alt_list_aux p.edges hp.edges_nodup
    (fun he ↦ by rw [List.head_eq_getElem he]; exact hpAlt.first_edge_notMem (by simpa using hpos))
    hpAlt.step).1 (by simpa [p.length_edges] using heven)
  have hPin : p.edges.toFinset.filter (· ∈ M') = p.edges.toFinset.filter (· ∉ M) := by
    ext e; simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun ⟨he, hm'⟩ ↦ ⟨he, fun hm ↦ (Finset.mem_symmDiff.mp
        (hP_sub (List.mem_toFinset.mpr he))).elim (·.2 hm') (·.2 hm)⟩,
      fun ⟨he, hnm⟩ ↦ ⟨he, (Finset.mem_symmDiff.mp
        (hP_sub (List.mem_toFinset.mpr he))).elim (fun h ↦ (hnm h.1).elim) (·.1)⟩⟩
  have hPout : p.edges.toFinset.filter (· ∉ M') = p.edges.toFinset.filter (· ∈ M) := by
    ext e; simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun ⟨he, hnm'⟩ ↦ ⟨he, (Finset.mem_symmDiff.mp
        (hP_sub (List.mem_toFinset.mpr he))).elim (·.1) (fun h ↦ (hnm' h.1).elim)⟩,
      fun ⟨he, hm⟩ ↦ ⟨he, fun hm' ↦ (Finset.mem_symmDiff.mp
        (hP_sub (List.mem_toFinset.mpr he))).elim (·.2 hm') (·.2 hm)⟩⟩
  have hcs := card_symmDiff_filter M' p.edges.toFinset
  rw [hPin, hPout, heq] at hcs; omega

private lemma exists_augmentingPath_of_isMatchingSet_lt_aux
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    ∀ (k : ℕ) (M' : Finset (Sym2 V)), G.IsMatchingSet (M' : Set (Sym2 V)) → M.card < M'.card →
      (by classical exact (M ∆ M').card) = k →
      ∃ (u v : V) (p : G.Walk u v), IsAugmentingPath M p ∧ 0 < p.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    classical
    intro M' hM' hlt hk
    obtain ⟨u₀, u₁, hu₁_E2, hu₀_notM⟩ := exists_unmatched_left_of_lt hM hM' hlt
    let E₁ := M \ M'; let E₂ := M' \ M
    let D : SimpleGraph V := {
      Adj x y := s(x, y) ∈ E₁ ∨ s(x, y) ∈ E₂
      symm.symm _ _ h := by simpa [Sym2.eq_swap] using h
      loopless.irrefl x h := h.elim
        (fun h1 ↦ ne_of_mem_of_isMatchingSet hM (Finset.mem_sdiff.mp h1).1 rfl)
        (fun h2 ↦ ne_of_mem_of_isMatchingSet hM' (Finset.mem_sdiff.mp h2).1 rfl) }
    have hDle : D ≤ G := fun _ _ h ↦ h.elim
      (fun h1 ↦ adj_of_mem_of_isMatchingSet hM (Finset.mem_sdiff.mp h1).1)
      (fun h2 ↦ adj_of_mem_of_isMatchingSet hM' (Finset.mem_sdiff.mp h2).1)
    have hE1m : D.IsMatchingSet (E₁ : Set (Sym2 V)) := (isMatchingSet_coe_iff D E₁).mpr
      ⟨fun e he ↦ by rcases e with ⟨x, y⟩; exact Or.inl he, fun _ _ h₁ _ h₂ ↦
        eq_of_mem_of_isMatchingSet hM (Finset.mem_sdiff.mp h₁).1 (Finset.mem_sdiff.mp h₂).1⟩
    have hE2m : D.IsMatchingSet (E₂ : Set (Sym2 V)) := (isMatchingSet_coe_iff D E₂).mpr
      ⟨fun e he ↦ by rcases e with ⟨x, y⟩; exact Or.inr he, fun _ _ h₁ _ h₂ ↦
        eq_of_mem_of_isMatchingSet hM' (Finset.mem_sdiff.mp h₁).1 (Finset.mem_sdiff.mp h₂).1⟩
    let S_V := (E₁ ∪ E₂).biUnion (fun e ↦ ({e.out.1, e.out.2} : Finset V))
    have hD_SV : ∀ {x y : V}, D.Adj x y → x ∈ S_V := fun {x y} hxy ↦
      Finset.mem_biUnion.mpr ⟨s(x, y), Finset.mem_union.mpr hxy, by
        have hx' : x ∈ s(s(x, y).out.1, s(x, y).out.2) := by simp [Sym2.mk_fst_out_snd_out]
        simpa [Sym2.mem_iff] using hx'⟩
    obtain ⟨v, p, hp, hpos, hpAlt, hpmax⟩ :=
      exists_longest_altWalk_in_diff hDle hD_SV (Or.inr hu₁_E2) hu₀_notM
    have hp_E : ∀ {i : ℕ} (hi : i < p.edges.length),
        (p.edges[i] ∈ M → p.edges[i] ∈ E₁) ∧ (p.edges[i] ∉ M → p.edges[i] ∈ E₂) := by
      intro i hi; rcases he : p.edges[i] with ⟨a, b⟩
      rcases p.adj_of_mem_edges (he ▸ List.getElem_mem hi) with h1 | h2
      · exact ⟨fun _ ↦ h1, fun hn ↦ (hn (Finset.mem_sdiff.mp h1).1).elim⟩
      · exact ⟨fun hm ↦ ((Finset.mem_sdiff.mp h2).2 hm).elim, fun _ ↦ h2⟩
    have hp_alt : ∀ {i : ℕ} (hi : i < p.edges.length), p.edges[i] ∈ M ↔ Odd i :=
      fun hi ↦ by simpa using hpAlt.getElem_mem_iff_odd (by simpa using hi)
    have h0lt : 0 < p.edges.length := by rw [p.length_edges]; exact hpos
    have hlast_lt : p.edges.length - 1 < p.edges.length := Nat.sub_lt h0lt Nat.zero_lt_one
    have h_int_E (N : Finset (Sym2 V)) (hN : ∀ {i} (hi : i < p.edges.length),
        (i % 2 = if N = E₁ then 1 else 0) → p.edges[i] ∈ N) {j : ℕ} (h0j : 0 < j)
        (hjp : j < p.length) :
        ∃ e ∈ p.edges, e ∈ N ∧ p.getVert j ∈ e ∧
          (e = s(p.getVert (j - 1), p.getVert j) ∨ e = s(p.getVert j, p.getVert (j + 1))) := by
      have hlt_j : j < p.edges.length := by rw [p.length_edges]; omega
      have hlt_j1 : j - 1 < p.edges.length := by rw [p.length_edges]; omega
      have hjle : j ≤ p.length := le_of_lt hjp; have hidx : j - 1 + 1 = j := by omega
      by_cases hpar : j % 2 = (if N = E₁ then 1 else 0)
      · exact ⟨p.edges[j]'hlt_j, List.getElem_mem hlt_j, hN hlt_j hpar,
          (mem_getElem_edges_iff_of_isPath hp hlt_j hjle).mpr (Or.inl rfl),
          Or.inr (p.getElem_edges hlt_j)⟩
      · exact ⟨p.edges[j - 1]'hlt_j1, List.getElem_mem hlt_j1,
          hN hlt_j1 (by split_ifs at hpar ⊢ <;> omega),
          (mem_getElem_edges_iff_of_isPath hp hlt_j1 hjle).mpr (Or.inr hidx.symm),
          Or.inl (by rw [p.getElem_edges hlt_j1, hidx])⟩
    have h_E1_mod : ∀ {i} (hi : i < p.edges.length), i % 2 = 1 → p.edges[i] ∈ E₁ :=
      fun hi h ↦ (hp_E hi).1 ((hp_alt hi).mpr (Nat.odd_iff.mpr h))
    have h_E2_mod : ∀ {i} (hi : i < p.edges.length), i % 2 = 0 → p.edges[i] ∈ E₂ :=
      fun hi h ↦ (hp_E hi).2 ((hp_alt hi).not.mpr (Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr h)))
    by_cases hodd_len : Odd p.length
    · have hv_no_E1 : ∀ w, s(v, w) ∉ E₁ := fun w hvw ↦ by
        have hlast_notM : p.edges[p.edges.length - 1]'hlast_lt ∉ M := by
          rw [hp_alt hlast_lt, Nat.not_odd_iff_even, p.length_edges]
          rcases hodd_len with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hw_not := altWalk_notMem_support_of_inc hp hpos hE1m
          (fun {w'} hvw' hwu0 ↦ hu₀_notM
            ⟨s(v, w'), (Finset.mem_sdiff.mp hvw').1, hwu0 ▸ Sym2.mem_mk_right _ _⟩)
          (fun h0j hjp ↦ h_int_E E₁ (fun hi h ↦ h_E1_mod hi (by simpa using h)) h0j hjp)
          (fun h ↦ hlast_notM (Finset.mem_sdiff.mp h).1) hvw
        have hadjD : D.Adj v w := Or.inl hvw
        have hmap : (p.concat hadjD).mapLe hDle = (p.mapLe hDle).concat (hDle hadjD) := by
          rw [Walk.concat_eq_append, Walk.mapLe_append]; rfl
        have hle := hpmax w (p.concat hadjD) (hp.concat hw_not hadjD) (by simp)
          (hmap ▸ hpAlt.concat_of_odd_length (hDle hadjD) (by simpa using hw_not)
            (by simpa using hodd_len) (Finset.mem_sdiff.mp hvw).1)
        simp at hle
      have hlast_E2 : p.edges[p.edges.length - 1]'hlast_lt ∈ E₂ :=
        h_E2_mod hlast_lt (by rw [p.length_edges]; rcases hodd_len with ⟨k, hk⟩; omega)
      exact ⟨u₀, v, p.mapLe hDle, (isAugmentingPath_def M (p.mapLe hDle)).mpr
        ⟨hpAlt, altWalk_end_unmatched_of_no_next hM hM' (hp.mapLe hDle)
          (by simpa using hpos) (by simpa [E₂] using hlast_E2) hv_no_E1⟩,
        by simpa using hpos⟩
    · rw [Nat.not_odd_iff_even] at hodd_len
      have hv_no_E2 : ∀ w, s(v, w) ∉ E₂ := fun w hvw ↦ by
        have hlast_M : p.edges[p.edges.length - 1]'hlast_lt ∈ M := (hp_alt hlast_lt).mpr
          (by rw [p.length_edges]; rcases hodd_len with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
        have hw_not := altWalk_notMem_support_of_inc hp hpos hE2m (fun {w'} hvw' hwu0 ↦ by
          have h0_mk : p.edges[0]'h0lt = s(u₀, p.getVert 1) := by
            simpa [Walk.getVert_zero] using p.getElem_edges h0lt
          have hv1 := eq_of_mk_mem_of_isMatchingSet hE2m
            (hwu0 ▸ Sym2.eq_swap ▸ hvw') (h0_mk ▸ h_E2_mod h0lt rfl)
          have hlen1 := hp.getVert_injOn (le_refl p.length) hpos
            (by simpa [Walk.getVert_length] using hv1)
          rw [hlen1] at hodd_len; exact (by decide : ¬ Even 1) hodd_len)
          (fun h0j hjp ↦ h_int_E E₂ (fun hi h ↦ h_E2_mod hi
            (by by_cases heq : E₂ = E₁ <;> simp_all [E₁, E₂])) h0j hjp)
          (fun h ↦ (Finset.mem_sdiff.mp h).2 hlast_M) hvw
        have hadjD : D.Adj v w := Or.inr hvw
        have hmap : (p.concat hadjD).mapLe hDle = (p.mapLe hDle).concat (hDle hadjD) := by
          rw [Walk.concat_eq_append, Walk.mapLe_append]; rfl
        have hle := hpmax w (p.concat hadjD) (hp.concat hw_not hadjD) (by simp)
          (hmap ▸ hpAlt.concat_of_even_length hM (hDle hadjD) (by simpa using hw_not)
            (by simpa using hodd_len))
        simp at hle
      have hlast_E1 : p.edges[p.edges.length - 1]'hlast_lt ∈ E₁ :=
        h_E1_mod hlast_lt (by rw [p.length_edges]; rcases hodd_len with ⟨k, hk⟩; omega)
      have hv_notM' := altWalk_end_unmatched_of_no_next hM' hM (hp.mapLe hDle)
        (by simpa using hpos) (by simpa [E₁] using hlast_E1) hv_no_E2
      have hp_M'_alt : ∀ i : ℕ, (hi : i + 1 < p.edges.length) →
          (p.edges[i + 1] ∈ M' ↔ p.edges[i] ∉ M') := fun i hi ↦ by
        have hm_eq : ∀ {j} (hj : j < p.edges.length), p.edges[j] ∈ M' ↔ p.edges[j] ∉ M :=
          fun hj ↦ ⟨fun hm' hm ↦ (Finset.mem_sdiff.mp ((hp_E hj).1 hm)).2 hm',
            fun hnm ↦ (Finset.mem_sdiff.mp ((hp_E hj).2 hnm)).1⟩
        rw [hm_eq hi, hm_eq (Nat.lt_of_succ_lt hi)]
        simpa using (hpAlt.step i (by simpa using hi)).not
      let M'' := M' ∆ p.edges.toFinset
      have hM'' : G.IsMatchingSet (M'' : Set (Sym2 V)) := by
        have h0_M' : p.edges[0]'h0lt ∈ M' := (Finset.mem_sdiff.mp (h_E2_mod h0lt rfl)).1
        simpa [M'', Walk.edges_mapLe_eq_edges] using isMatchingSet_symmDiff_of_isPath hM'
          (hp.mapLe hDle) (by simpa using hpos)
          ((isAlternatingWalk_def M' (p.mapLe hDle)).mpr (by simpa using hp_M'_alt))
          (Or.inr (by simpa using h0_M')) (Or.inl hv_notM')
      have hP_sub : p.edges.toFinset ⊆ M ∆ M' := fun e he ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
        by_cases hm : p.edges[i] ∈ M
        · exact Finset.mem_symmDiff.mpr (Or.inl ⟨hm, (Finset.mem_sdiff.mp ((hp_E hi).1 hm)).2⟩)
        · exact Finset.mem_symmDiff.mpr (Or.inr ⟨(Finset.mem_sdiff.mp ((hp_E hi).2 hm)).1, hm⟩)
      have hcard_eq : M''.card = M'.card := by
        simpa [M'', Walk.edges_mapLe_eq_edges] using altWalk_card_symmDiff_eq (hp.mapLe hDle)
          hpAlt (by simpa using hodd_len) (by simpa using hpos) (by simpa using hP_sub)
      have hsymm_lt : (M ∆ M'').card < k := hk ▸ card_symmDiff_sdiff_lt M M' p.edges.toFinset
        hP_sub ⟨p.edges[0]'h0lt, List.mem_toFinset.mpr (List.getElem_mem h0lt)⟩
      exact ih (M ∆ M'').card hsymm_lt M'' hM'' (hcard_eq ▸ hlt) rfl

/-- **Berge's lemma**: an edge matching `M` of a simple graph `G` is a maximum edge matching
if and only if `G` contains no nontrivial `M`-augmenting path. -/
theorem isMaxEdgeMatching_iff_no_nontrivial_augmentingPath
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    IsMaxEdgeMatching G M ↔
      ¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingPath M p ∧ 0 < p.length := by
  classical
  exact ⟨IsMaxEdgeMatching.not_exists_augmentingPath, fun hno ↦
    (isMaxEdgeMatching_def G M).mpr ⟨hM, fun M' hM' ↦ by
      by_contra! hlt
      exact hno
        (exists_augmentingPath_of_isMatchingSet_lt_aux hM (M ∆ M').card M' hM' hlt rfl)⟩⟩

end Berge

end Papers.arxiv_1907_06733
