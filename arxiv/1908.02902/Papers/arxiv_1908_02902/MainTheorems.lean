module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Hompe, "Proof of the
   Caccetta–Häggkvist conjecture for digraphs with small independence number", arXiv:1908.02902v4
   (submitted 2019-08-07, revised 2022-02-22), https://arxiv.org/abs/1908.02902, DOI:
   https://doi.org/10.1016/j.disc.2020.112125 (Discrete Mathematics 343(12):112125, 2020).
   Original paper copyright (c) 2019 Patrick Hompe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.BipartiteCycle
public import Papers.arxiv_1908_02902.LayerLemma

/-!
# Main Theorems: Girth Bounds `2α`, `2α - 1`, and the Caccetta–Häggkvist Conjecture

Formalization of Section 2 (Theorem 2.1, Theorem 2.2, Theorem 2.3) and the equivalence with
Conjecture 1.1 of Patrick Hompe's *Proof of the Caccetta–Häggkvist conjecture for digraphs with
small independence number* (`arXiv:1908.02902v4`, `main.tex`):

1. **The `2α(G) d` bound (Theorem 2.1)**:
   `Papers.arxiv_1908_02902.egirth_le_two_mul_indepNum`: every finite digraph `D` with minimum
   outdegree at least `d ≥ 1` and `Fintype.card V ≤ 2 * D.indepNum * d` satisfies
   `D.egirth ≤ (2 * D.indepNum : ℕ)`.
2. **The `(2α(G) - 1) d` bound (Theorem 2.2)**:
   `Papers.arxiv_1908_02902.egirth_le_two_mul_indepNum_sub_one`: every finite digraph `D` with
   minimum outdegree at least `d ≥ 1` and `Fintype.card V ≤ (2 * D.indepNum - 1) * d` satisfies
   `D.egirth ≤ (2 * D.indepNum - 1 : ℕ)`.
3. **Hompe's main Caccetta–Häggkvist theorem (Theorem 2.3 & Conjecture 1.1)**:
   - `Papers.arxiv_1908_02902.egirth_le_of_two_mul_indepNum_le_add_one` and
     `Papers.arxiv_1908_02902.egirth_le_of_indepNum_le_add_one_div_two`: outdegree/digirth bounds
     whenever `D.indepNum ≤ (k + 1) / 2`.
   - `Papers.arxiv_1908_02902.hasDirectedCycleOfLengthLe_of_indepNum_le_add_one_div_two` and
     `Papers.arxiv_1908_02902.caccettaHaggkvist_of_indepNum_le_add_one_div_two`: canonical
     `Digraph.HasMinOutDegreeRatio` and `Digraph.HasDirectedCycleOfLengthLe` theorems matching
     `Digraph.CaccettaHaggkvistConjectureAt`.
   - `Papers.arxiv_1908_02902.conjectureCH_iff_caccettaHaggkvistConjecture`: equivalence between
     Hompe's Conjecture 1.1 formulation and `Digraph.CaccettaHaggkvistConjecture`.
4. **Joint `α = 3` intended-domain witnesses**:
   explicit realizations on the directed `6`-cycle `Fin 6` (exactness `egirth = 2α = 6` and
   joint satisfiability of `layerLemma`, `egirth_le_two_mul_indepNum`, and Theorem 2.3) and on a
   `5`-vertex oriented digraph `Fin 5` (`α = 3`, `Fintype.card (Fin 5) = 5 = (2α - 1)d`,
   `egirth = 4 ≤ 5`, jointly satisfying `egirth_le_two_mul_indepNum_sub_one` and Theorem 2.3).

## Main declarations

- `Papers.arxiv_1908_02902.egirth_le_two_mul_indepNum`
- `Papers.arxiv_1908_02902.egirth_le_two_mul_indepNum_sub_one`
- `Papers.arxiv_1908_02902.egirth_le_of_two_mul_indepNum_le_add_one`
- `Papers.arxiv_1908_02902.egirth_le_of_indepNum_le_add_one_div_two`
- `Papers.arxiv_1908_02902.hasDirectedCycleOfLengthLe_of_indepNum_le_add_one_div_two`
- `Papers.arxiv_1908_02902.caccettaHaggkvist_of_indepNum_le_add_one_div_two`
- `Papers.arxiv_1908_02902.conjectureCH_iff_caccettaHaggkvistConjecture`
- `Papers.arxiv_1908_02902.exists_fin_six_joint_two_mul_indepNum_witness`
- `Papers.arxiv_1908_02902.exists_fin_five_joint_two_mul_indepNum_sub_one_witness`

## Source correspondence

- `arXiv:1908.02902v4` (`main.tex`):
  - Conjecture 1.1 (lines 80–82): `conjectureCH_iff_caccettaHaggkvistConjecture`.
  - Theorem 2.1 (lines 115–117): `egirth_le_two_mul_indepNum`.
  - Theorem 2.2 (lines 123–125): `egirth_le_two_mul_indepNum_sub_one`.
  - Theorem 2.3 (lines 132–134): `egirth_le_of_two_mul_indepNum_le_add_one`,
    `egirth_le_of_indepNum_le_add_one_div_two`,
    `hasDirectedCycleOfLengthLe_of_indepNum_le_add_one_div_two`,
    `caccettaHaggkvist_of_indepNum_le_add_one_div_two`.
-/

public section

namespace Papers.arxiv_1908_02902

open Digraph Finset Function

section Helpers
variable {V : Type*}

private lemma nonempty_of_one_le_minOutDegree [Fintype V] {D : Digraph V}
    (hd : 1 ≤ D.minOutDegree) : Nonempty V := by
  by_contra hne
  have hemp : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : D.minOutDegree = 0 := by
    rw [minOutDegree_def, Set.range_eq_empty_iff.mpr hemp, Nat.sInf_empty]
  omega

private lemma exists_outDegree_eq_minOutDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, D.outDegree v = D.minOutDegree := by
  rw [minOutDegree_def]
  exact Nat.sInf_mem (Set.range_nonempty D.outDegree)

private lemma egirth_le_one_of_not_isLoopless {D : Digraph V} (h : ¬ D.IsLoopless) :
    D.egirth ≤ (1 : ℕ∞) := by
  by_contra hgt
  have h2 : 2 ≤ D.egirth := by
    have hlt : (1 : ℕ∞) < D.egirth := lt_of_not_ge hgt
    simpa [one_add_one_eq_two] using Order.add_one_le_of_lt hlt
  exact h (isLoopless_of_two_le_egirth h2)

private lemma egirth_le_two_of_not_isOriented {D : Digraph V} (h : ¬ D.IsOriented) :
    D.egirth ≤ (2 : ℕ∞) := by
  by_contra hgt
  have h3 : 3 ≤ D.egirth := by
    have hlt : (2 : ℕ∞) < D.egirth := lt_of_not_ge hgt
    have hsum : (2 : ℕ∞) + 1 = 3 := by decide
    exact (Order.add_one_le_of_lt hlt).trans_eq' hsum.symm
  exact h (isOriented_of_three_le_egirth h3)

private lemma egirth_le_three_of_cycle3 {D : Digraph V} {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a) : D.egirth ≤ (3 : ℕ∞) := by
  have hac : D.edist a c ≤ 2 :=
    (D.edist_triangle a b c).trans
      ((add_le_add (edist_le_of_adj hab) (edist_le_of_adj hbc)).trans_eq (by decide))
  exact egirth_le_of_edist_adj_edist hac hca (by simp : D.edist a a ≤ (0 : ℕ))

private lemma egirth_le_two_mul_of_indepNum_eq_one [Fintype V] {D : Digraph V}
    (hα : D.indepNum = 1) {d : ℕ} (hd : 1 ≤ d) (hd_min : d ≤ D.minOutDegree)
    (hcard : Fintype.card V ≤ 2 * D.indepNum * d) : D.egirth ≤ (2 * D.indepNum : ℕ) := by
  rw [hα] at hcard ⊢
  by_cases hor : D.IsOriented
  · have hT : D.IsTournament :=
      isTournament_iff_isOriented_and_indepNum_le_one.mpr ⟨hor, hα.le⟩
    have : Nonempty V := nonempty_of_one_le_minOutDegree (hd.trans hd_min)
    let n : ℕ := Fintype.card V
    have hn_pos : 1 ≤ n := Fintype.card_pos
    have h2arc_upper : 2 * D.arcCount = n * (n - 1) := by
      have hsum : ∑ v : V, (D.outDegree v + D.inDegree v) = ∑ _v : V, (n - 1) :=
        Finset.sum_congr rfl fun v _ ↦ hT.outDegree_add_inDegree v
      rw [Finset.sum_add_distrib, sum_outDegree_eq_arcCount, sum_inDegree_eq_arcCount] at hsum
      simpa [n, two_mul] using hsum
    have h2arc_lower : 2 * (n * d) ≤ 2 * D.arcCount := by
      have hsum_ge : n * d ≤ D.arcCount := by
        calc
          n * d = ∑ _v : V, d := by simp [n]
          _ ≤ ∑ v : V, D.outDegree v :=
            Finset.sum_le_sum fun v _ ↦ hd_min.trans (D.minOutDegree_le v)
          _ = D.arcCount := D.sum_outDegree_eq_arcCount
      exact Nat.mul_le_mul_left 2 hsum_ge
    have hn_sq_le : n * n ≤ n * (n - 1) := by
      calc
        n * n ≤ n * (2 * d) := Nat.mul_le_mul_left n (by simpa [n] using hcard)
        _ = 2 * (n * d) := by ring
        _ ≤ 2 * D.arcCount := h2arc_lower
        _ = n * (n - 1) := h2arc_upper
    have hn_lt : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) hn_pos
    omega
  · simpa using egirth_le_two_of_not_isOriented hor

private lemma exists_isSink_induce_of_stable_of_four_le_egirth [Finite V] {D : Digraph V}
    (hor : D.IsOriented) (hg4 : 4 ≤ D.egirth) {T S : Set V} (hS_ne : S.Nonempty)
    (hT_ind : D.IsSimpleIndepSet T) (hT_stab : D.IsStableBetween T S)
    (hT_card : D.indepNum - 1 ≤ T.ncard) :
    (D.induce S).IsTournament ∧ (D.induce S).IsAcyclic ∧
      ∃ s ∈ S, (∀ x ∈ S, ¬ D.Adj s x) ∧ (∀ x ∈ S, x ≠ s → D.Adj x s) := by
  classical
  have hind : (D.induce S).indepNum ≤ 1 := by
    have hle := hT_stab.indepNum_induce_le_sub hT_ind
    omega
  have hT : (D.induce S).IsTournament := hor.isTournament_induce_of_indepNum_le_one hind
  have hgS : 4 ≤ (D.induce S).egirth := hg4.trans (D.egirth_le_egirth_induce S)
  have hacyc : (D.induce S).IsAcyclic := hT.isAcyclic_of_four_le_egirth hgS
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨⟨s, hs⟩, hsink⟩ := hacyc.exists_isSink
  refine ⟨hT, hacyc, s, hs, fun x hx hsx ↦ hsink ⟨x, hx⟩ (induce_adj.mpr hsx), fun x hx hne ↦ ?_⟩
  have hneS : (⟨x, hx⟩ : S) ≠ ⟨s, hs⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
  exact induce_adj.mp ((hT.adj_or_adj hneS).resolve_right (hsink ⟨x, hx⟩))

private lemma exists_layer_nodes_of_layerLemma [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {d : ℕ} (hd : 1 ≤ d) (hd_min : D.minOutDegree = d)
    (hα : 3 ≤ D.indepNum) (hg : 2 * D.indepNum ≤ D.egirth) {v : V} (hv : D.outDegree v = d) :
    (∃ u : ℕ → V, ∀ k < D.indepNum - 1,
      u k ∈ layerCompl D v (2 * k + 1) ∧
        D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1)) ∧
      (2 * D.indepNum - 2) * d + 1 ≤ (layerCompl D v (2 * D.indepNum - 3))ᶜ.ncard := by
  classical
  obtain ⟨huniq, hcompl⟩ := layerLemma hloop hd hd_min hα hg hv
  have hex : ∀ k : ℕ, ∃ x : V, k < D.indepNum - 1 →
      x ∈ layerCompl D v (2 * k + 1) ∧
        D.outNeighborSet x ⊆ D.reverse.distLayer v (2 * k + 1) := by
    intro k
    by_cases hk : k < D.indepNum - 1
    · obtain ⟨x, ⟨hxS, hx_out⟩, -⟩ :=
        huniq (2 * k + 1) ⟨k, rfl⟩ (by omega) (by omega)
      rw [distLayer_one_eq_outNeighborSet hloop] at hx_out
      exact ⟨x, fun _ ↦ ⟨hxS, hx_out⟩⟩
    · exact ⟨v, fun h ↦ absurd h hk⟩
  let u : ℕ → V := fun k ↦ Classical.choose (hex k)
  exact ⟨⟨u, fun k hk ↦ Classical.choose_spec (hex k) hk⟩, hcompl⟩

private lemma exists_large_index_outNeighbor_of_chain [Fintype V] {D : Digraph V} {S : Set V}
    (l : List S) (hl_mem : ∀ x : S, x ∈ l) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {u_d : V}
    (hu_deg : d₀ ≤ D.outDegree u_d) (hu_out : D.outNeighborSet u_d ⊆ S) :
    ∃ k : Fin l.length, d₀ ≤ k.val + 1 ∧ D.Adj u_d (l[k.val]).1 := by
  classical
  by_contra hno
  push Not at hno
  let I : Finset (Fin l.length) := Finset.univ.filter fun i ↦ i.val + 1 < d₀
  have hI_card : #I ≤ d₀ - 1 := by
    let f : I ↪ Fin (d₀ - 1) :=
      ⟨fun i ↦ ⟨i.1.val, by have := (Finset.mem_filter.mp i.2).2; omega⟩,
        fun a b hab ↦ by
          have hval := congrArg Fin.val hab
          dsimp only at hval
          exact Subtype.ext (Fin.ext hval)⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have hsub : D.outNeighborSet u_d ⊆ ((I.image fun i ↦ (l[i.val]).1 : Finset V) : Set V) := by
    intro w hw
    obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.getElem_of_mem (hl_mem ⟨w, hu_out hw⟩)
    have hk_lt_d₀ : k_nat + 1 < d₀ :=
      Nat.lt_of_not_ge fun hge ↦ hno ⟨k_nat, hk_lt⟩ hge ((congrArg Subtype.val hk_eq).symm ▸ hw)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨k_nat, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt_d₀⟩,
        congrArg Subtype.val hk_eq⟩)
  have hle : d₀ ≤ ((I.image fun i ↦ (l[i.val]).1 : Finset V) : Set V).ncard := by
    calc
      d₀ ≤ D.outDegree u_d := hu_deg
      _ = (D.outNeighborSet u_d).ncard := D.outDegree_eq_ncard u_d
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard_img : ((I.image fun i ↦ (l[i.val]).1 : Finset V) : Set V).ncard ≤ d₀ - 1 := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans hI_card
  omega

private lemma exists_outNeighbor_notMem_of_chain [Fintype V] {D : Digraph V} (hor : D.IsOriented)
    {S : Set V} (l : List S) (hl_mem : ∀ x : S, x ∈ l)
    (hl_get_adj : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i < j → D.Adj (l[i]).1 (l[j]).1)
    {d₀ : ℕ} (hl_le : l.length ≤ 2 * d₀ - 1) (k : Fin l.length) (hk_ge : d₀ ≤ k.val + 1)
    (hw_deg : d₀ ≤ D.outDegree (l[k.val]).1) :
    ∃ z : V, D.Adj (l[k.val]).1 z ∧ z ∉ S := by
  classical
  let w_k := (l[k.val]).1
  let J : Finset (Fin l.length) := Finset.univ.filter fun j ↦ k.val < j.val
  have hJ_card : #J ≤ d₀ - 1 := by
    let f : J ↪ Fin (d₀ - 1) :=
      ⟨fun j ↦ ⟨j.1.val - (k.val + 1), by
          have hj : k.val < j.1.val := (Finset.mem_filter.mp j.2).2
          have hjlt : j.1.val < l.length := j.1.isLt
          omega⟩,
        fun a b hab ↦ by
          have ha : k.val < a.1.val := (Finset.mem_filter.mp a.2).2
          have hb : k.val < b.1.val := (Finset.mem_filter.mp b.2).2
          have hval := congrArg Fin.val hab
          dsimp only at hval
          exact Subtype.ext (Fin.ext (by omega))⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have hsub : D.outNeighborSet w_k ∩ S ⊆
      ((J.image fun j ↦ (l[j.val]).1 : Finset V) : Set V) := by
    intro z ⟨hz_out, hzS⟩
    obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem (hl_mem ⟨z, hzS⟩)
    have hz_adj : D.Adj (l[k.val]).1 (l[j_nat]).1 := (congrArg Subtype.val hj_eq).symm ▸ hz_out
    have hkj : k.val < j_nat := by
      rcases lt_trichotomy k.val j_nat with hlt | heq | hgt
      · exact hlt
      · have hz_eq : (l[j_nat]).1 = (l[k.val]).1 := by congr 2; exact heq.symm
        exact (hor.isLoopless (l[k.val]).1 (hz_eq ▸ hz_adj)).elim
      · exact (hor.not_adj_symm (hl_get_adj hj_lt k.isLt hgt) hz_adj).elim
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨j_nat, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩,
        congrArg Subtype.val hj_eq⟩)
  have hlt : (D.outNeighborSet w_k ∩ S).ncard < d₀ := by
    have hk_pos : 0 < d₀ := by omega
    calc
      (D.outNeighborSet w_k ∩ S).ncard ≤
          ((J.image fun j ↦ (l[j.val]).1 : Finset V) : Set V).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ #J := by rw [Set.ncard_coe_finset]; exact Finset.card_image_le
      _ ≤ d₀ - 1 := hJ_card
      _ < d₀ := Nat.sub_lt hk_pos zero_lt_one
  by_contra hno
  push Not at hno
  have hinter : D.outNeighborSet w_k ∩ S = D.outNeighborSet w_k := Set.inter_eq_left.mpr hno
  have hle : d₀ ≤ (D.outNeighborSet w_k ∩ S).ncard := by
    rw [hinter, ← D.outDegree_eq_ncard w_k]
    exact hw_deg
  omega

private lemma egirth_le_two_mul_of_three_le_indepNum [Fintype V] {D : Digraph V}
    (hα : 3 ≤ D.indepNum) {d : ℕ} (hd : 1 ≤ d) (hd_min : d ≤ D.minOutDegree)
    (hcard : Fintype.card V ≤ 2 * D.indepNum * d) : D.egirth ≤ (2 * D.indepNum : ℕ) := by
  classical
  by_contra hlt
  have hg_lt : ((2 * D.indepNum : ℕ) : ℕ∞) < D.egirth := lt_of_not_ge hlt
  have hg : ((2 * D.indepNum : ℕ) : ℕ∞) ≤ D.egirth := hg_lt.le
  have h4_le_2α : ((4 : ℕ) : ℕ∞) ≤ ((2 * D.indepNum : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  have hg4 : 4 ≤ D.egirth := h4_le_2α.trans hg
  have hor : D.IsOriented := isOriented_of_three_le_egirth (hg4.trans' (by decide))
  have hloop : D.IsLoopless := hor.isLoopless
  have hd_pos : 1 ≤ D.minOutDegree := hd.trans hd_min
  have : Nonempty V := nonempty_of_one_le_minOutDegree hd_pos
  obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree D
  set d₀ : ℕ := D.minOutDegree
  have hcard₀ : Fintype.card V ≤ 2 * D.indepNum * d₀ :=
    hcard.trans (Nat.mul_le_mul_left _ hd_min)
  obtain ⟨⟨u, hu⟩, hcompl_ge⟩ :=
    exists_layer_nodes_of_layerLemma hloop hd_pos rfl hα hg hv
  let p : ℕ := 2 * D.indepNum - 3
  let S_p : Set V := layerCompl D v p
  have hp_eq : 2 * (D.indepNum - 2) + 1 = p := by omega
  have hSp_card : S_p.ncard ≤ 2 * d₀ - 1 := by
    have hsplit : S_p.ncard + S_pᶜ.ncard = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S_p
    have hcompl_ge' : (2 * D.indepNum - 2) * d₀ + 1 ≤ S_pᶜ.ncard := hcompl_ge
    have hmul : 2 * D.indepNum * d₀ = (2 * D.indepNum - 2) * d₀ + 2 * d₀ := by
      calc
        2 * D.indepNum * d₀ = ((2 * D.indepNum - 2) + 2) * d₀ := by congr 1; omega
        _ = (2 * D.indepNum - 2) * d₀ + 2 * d₀ := add_mul _ _ _
    omega
  have hSp_ne : S_p.Nonempty :=
    layerCompl_nonempty_of_outDegree_eq hloop hd_pos le_rfl hα hg hv le_rfl
  obtain ⟨hH_ind, hH_card⟩ :=
    isSimpleIndepSet_insert_layerNodes hloop hd_pos (m := D.indepNum - 2) u
      (fun k hk ↦ hu k (by omega))
  have hH_stab := isStableBetween_insert_layerNodes_layerCompl hloop hd_pos (m := D.indepNum - 2) u
    (fun k hk ↦ hu k (by omega))
  rw [hp_eq] at hH_stab
  obtain ⟨hTS, -, -, -⟩ := exists_isSink_induce_of_stable_of_four_le_egirth hor hg4 hSp_ne
    hH_ind hH_stab (by omega)
  have htransS : IsTrans S_p (D.induce S_p).Adj :=
    isTrans_of_isTournament_of_four_le_egirth hTS (hg4.trans (D.egirth_le_egirth_induce S_p))
  obtain ⟨l, -, hl_mem, hl_len, hl_chain⟩ := hTS.exists_hamiltonian_chain
  have hl_get_adj : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j →
      D.Adj (l[i]).1 (l[j]).1 := fun {i j} hi hj hij ↦
    induce_adj.mp ((List.pairwise_iff_getElem.mp hl_chain.pairwise) i j hi hj hij)
  have hl_len_le : l.length ≤ 2 * d₀ - 1 := by
    have heq : l.length = S_p.ncard := by
      rw [hl_len, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  let A : Set V := D.distLayer v 1
  have hA_card : A.ncard = d₀ := by
    dsimp only [A]
    rw [distLayer_one_eq_outNeighborSet hloop, ← D.outDegree_eq_ncard v, hv]
  have hA_ne : A.Nonempty := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
  let J : Set V := u '' (Finset.range (D.indepNum - 1) : Set ℕ)
  obtain ⟨hJ_ins_ind, hJ_ins_card⟩ := isSimpleIndepSet_insert_layerNodes hloop hd_pos
    (m := D.indepNum - 1) u (fun k hk ↦ hu k hk)
  have hJ_ind : D.IsSimpleIndepSet J := hJ_ins_ind.subset (Set.subset_insert _ _)
  have hv_nmem_J : v ∉ J := by
    rintro ⟨k, hk, heq⟩
    exact ((mem_layerCompl_iff_edist_gt hloop).mp (hu k (Finset.mem_range.mp hk)).1).1 heq
  have hJ_card : J.ncard = D.indepNum - 1 := by
    have h := Set.ncard_insert_of_notMem hv_nmem_J (Set.toFinite J)
    have hJ_ins_card' : (insert v J).ncard = (D.indepNum - 1) + 1 := hJ_ins_card
    omega
  have hg_lt_J : ((2 * (D.indepNum - 1) + 2 : ℕ) : ℕ∞) < D.egirth := by
    have heq : 2 * (D.indepNum - 1) + 2 = 2 * D.indepNum := by omega
    rwa [heq]
  have hJ_stab := isStableBetween_layerNodes_distLayer_one hloop hd_pos (m := D.indepNum - 1) u
    (fun k hk ↦ hu k hk) hg_lt_J
  obtain ⟨-, -, u_d, hu_dA, hu_d_sink, hu_d_in⟩ :=
    exists_isSink_induce_of_stable_of_four_le_egirth hor hg4 hA_ne hJ_ind hJ_stab (by omega)
  have hu_d_out : D.outNeighborSet u_d ⊆ S_p := fun w hw ↦
    (outNeighborSet_distLayer_one_subset hloop hα hg hu_dA hw).resolve_left
      fun hwA ↦ hu_d_sink w hwA hw
  obtain ⟨k, hk_ge, h_ud_wk⟩ :=
    exists_large_index_outNeighbor_of_chain l hl_mem hd_pos (D.minOutDegree_le u_d) hu_d_out
  obtain ⟨z, hwz, hzS⟩ := exists_outNeighbor_notMem_of_chain hor l hl_mem hl_get_adj hl_len_le
    k hk_ge (D.minOutDegree_le (l[k.val]).1)
  have hvu_d : D.Adj v u_d := (mem_distLayer_one_iff hloop).mp hu_dA
  rw [mem_layerCompl_iff_edist_gt hloop] at hzS
  push Not at hzS
  by_cases hzv : z = v
  · subst hzv
    have h3 := egirth_le_three_of_cycle3 hvu_d h_ud_wk hwz
    exact not_le_of_gt (hg_lt.trans' (by exact_mod_cast show 3 < 2 * D.indepNum by omega)) h3
  · by_cases hvz : D.Adj v z
    · have hzA : z ∈ A := (mem_distLayer_one_iff hloop).mpr hvz
      have hne_ud : z ≠ u_d := by
        rintro rfl
        exact hor.not_adj_symm h_ud_wk hwz
      have h3 := egirth_le_three_of_cycle3 h_ud_wk hwz (hu_d_in z hzA hne_ud)
      exact not_le_of_gt (hg_lt.trans' (by exact_mod_cast show 3 < 2 * D.indepNum by omega)) h3
    · have hzv_le : D.edist z v ≤ ((p : ℕ) : ℕ∞) := hzS hzv hvz
      have hvw_le : D.edist v (l[k.val]).1 ≤ ((2 : ℕ) : ℕ∞) :=
        (D.edist_triangle v u_d (l[k.val]).1).trans
          ((add_le_add (edist_le_of_adj hvu_d) (edist_le_of_adj h_ud_wk)).trans_eq (by decide))
      have hcyc := egirth_le_of_edist_adj_edist hvw_le hwz hzv_le
      have hle_2α : ((2 + p + 1 : ℕ) : ℕ∞) ≤ ((2 * D.indepNum : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (by omega)
      exact not_le_of_gt hg_lt (hcyc.trans hle_2α)

end Helpers

section MainResults
variable {V : Type*}

/-- **Hompe's `2α(G) d` theorem (Theorem 2.1)**: every finite digraph `D` with minimum
outdegree at least `d ≥ 1` and `Fintype.card V ≤ 2 * D.indepNum * d` satisfies
`D.egirth ≤ (2 * D.indepNum : ℕ)`. -/
theorem egirth_le_two_mul_indepNum [Fintype V] {D : Digraph V} {d : ℕ} (hd : 1 ≤ d)
    (hd_min : d ≤ D.minOutDegree) (hcard : Fintype.card V ≤ 2 * D.indepNum * d) :
    D.egirth ≤ (2 * D.indepNum : ℕ) := by
  have hd_pos : 1 ≤ D.minOutDegree := hd.trans hd_min
  have : Nonempty V := nonempty_of_one_le_minOutDegree hd_pos
  have hα_pos : 1 ≤ D.indepNum := D.one_le_indepNum
  by_cases hloop : D.IsLoopless
  · rcases lt_trichotomy D.indepNum 2 with hlt | h2 | hgt
    · have h1 : D.indepNum = 1 := by omega
      exact egirth_le_two_mul_of_indepNum_eq_one h1 hd hd_min hcard
    · rw [h2] at hcard ⊢
      exact egirth_le_four_of_indepNum_le_two h2.le hd hd_min hcard
    · exact egirth_le_two_mul_of_three_le_indepNum hgt hd hd_min hcard
  · have h1 := egirth_le_one_of_not_isLoopless hloop
    exact h1.trans (Nat.cast_le.mpr (by omega))

/-- **Hompe's `(2α(G) - 1) d` theorem (Theorem 2.2)**: every finite digraph `D` with minimum
outdegree at least `d ≥ 1` and `Fintype.card V ≤ (2 * D.indepNum - 1) * d` satisfies
`D.egirth ≤ (2 * D.indepNum - 1 : ℕ)`. -/
theorem egirth_le_two_mul_indepNum_sub_one [Fintype V] {D : Digraph V} {d : ℕ} (hd : 1 ≤ d)
    (hd_min : d ≤ D.minOutDegree) (hcard : Fintype.card V ≤ (2 * D.indepNum - 1) * d) :
    D.egirth ≤ (2 * D.indepNum - 1 : ℕ) := by
  classical
  have hd_pos : 1 ≤ D.minOutDegree := hd.trans hd_min
  have : Nonempty V := nonempty_of_one_le_minOutDegree hd_pos
  have hα_pos : 1 ≤ D.indepNum := D.one_le_indepNum
  by_cases hloop : D.IsLoopless
  · rcases lt_trichotomy D.indepNum 2 with hlt | h2 | hgt
    · have h1 : D.indepNum = 1 := by omega
      rw [h1] at hcard
      obtain ⟨v⟩ := ‹Nonempty V›
      have hsub : D.outNeighborSet v ⊆ ((Finset.univ.erase v : Finset V) : Set V) := by
        intro w hw
        rw [Finset.mem_coe, Finset.mem_erase]
        refine ⟨fun heq ↦ ?_, Finset.mem_univ w⟩
        rw [mem_outNeighborSet_iff, heq] at hw
        exact hloop v hw
      have hle : d ≤ Fintype.card V - 1 := by
        calc
          d ≤ D.minOutDegree := hd_min
          _ ≤ D.outDegree v := D.minOutDegree_le v
          _ = (D.outNeighborSet v).ncard := D.outDegree_eq_ncard v
          _ ≤ ((Finset.univ.erase v : Finset V) : Set V).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = Fintype.card V - 1 := by rw [Set.ncard_coe_finset, Finset.card_erase_of_mem
            (Finset.mem_univ v), Finset.card_univ]
      omega
    · rw [h2] at hcard ⊢
      exact egirth_le_three_of_indepNum_le_two h2.le hd hd_min hcard
    · by_contra hlt_eg
      have hg : ((2 * D.indepNum : ℕ) : ℕ∞) ≤ D.egirth := by
        have hlt' : ((2 * D.indepNum - 1 : ℕ) : ℕ∞) < D.egirth := lt_of_not_ge hlt_eg
        have heq : ((2 * D.indepNum - 1 : ℕ) : ℕ∞) + 1 = ((2 * D.indepNum : ℕ) : ℕ∞) := by
          exact_mod_cast show (2 * D.indepNum - 1) + 1 = 2 * D.indepNum by omega
        exact (Order.add_one_le_of_lt hlt').trans_eq' heq
      obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree D
      set d₀ : ℕ := D.minOutDegree
      have hcard₀ : Fintype.card V ≤ (2 * D.indepNum - 1) * d₀ :=
        hcard.trans (Nat.mul_le_mul_left _ hd_min)
      obtain ⟨⟨u, hu⟩, hcompl_ge⟩ :=
        exists_layer_nodes_of_layerLemma hloop hd_pos rfl hgt hg hv
      let p : ℕ := 2 * D.indepNum - 3
      let S_p : Set V := layerCompl D v p
      let A : Set V := D.distLayer v 1
      have hA_card : A.ncard = d₀ := by
        dsimp only [A]
        rw [distLayer_one_eq_outNeighborSet hloop, ← D.outDegree_eq_ncard v, hv]
      have hA_ne : A.Nonempty := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
      have hg4 : ((2 * 1 + 2 : ℕ) : ℕ∞) < D.egirth := by
        have h4_lt : 4 < 2 * D.indepNum := by omega
        exact (Nat.cast_lt.mpr h4_lt).trans_le hg
      have hu0_stab : D.IsStableBetween (u '' (Finset.range 1 : Set ℕ)) A :=
        isStableBetween_layerNodes_distLayer_one hloop hd_pos u (fun k hk ↦ hu k (by omega)) hg4
      have hu0_eq : u '' (Finset.range 1 : Set ℕ) = {u 0} := by
        ext x; simp
      rw [hu0_eq] at hu0_stab
      have hA_ind_le : (D.induce A).indepNum ≤ D.indepNum - 1 := by
        have h := hu0_stab.indepNum_induce_le_sub (D.isSimpleIndepSet_singleton (u 0))
        simpa using h
      have hA_acyc : (D.induce A).IsAcyclic := isAcyclic_induce_of_two_mul_indepNum_le hg hA_ind_le
      have : Nonempty A := hA_ne.to_subtype
      obtain ⟨⟨u_sink, hu_sinkA⟩, hu_sink⟩ := hA_acyc.exists_isSink
      have hu_sink_out : D.outNeighborSet u_sink ⊆ S_p := fun w hw ↦
        (outNeighborSet_distLayer_one_subset hloop hgt hg hu_sinkA hw).resolve_left
          fun hwA ↦ hu_sink ⟨w, hwA⟩ (induce_adj.mpr hw)
      have hSp_ge : d₀ ≤ S_p.ncard := by
        calc
          d₀ ≤ D.minOutDegree := le_rfl
          _ ≤ D.outDegree u_sink := D.minOutDegree_le u_sink
          _ = (D.outNeighborSet u_sink).ncard := D.outDegree_eq_ncard u_sink
          _ ≤ S_p.ncard := Set.ncard_le_ncard hu_sink_out (Set.toFinite S_p)
      have hsplit : S_p.ncard + S_pᶜ.ncard = Fintype.card V := by
        simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S_p
      have hcompl_ge' : (2 * D.indepNum - 2) * d₀ + 1 ≤ S_pᶜ.ncard := hcompl_ge
      have hmul : (2 * D.indepNum - 2) * d₀ + d₀ = (2 * D.indepNum - 1) * d₀ := by
        calc
          (2 * D.indepNum - 2) * d₀ + d₀ = ((2 * D.indepNum - 2) + 1) * d₀ := by ring
          _ = (2 * D.indepNum - 1) * d₀ := by congr 1; omega
      omega
  · have h1 := egirth_le_one_of_not_isLoopless hloop
    exact h1.trans (Nat.cast_le.mpr (by omega))

/-- **Hompe's main theorem (Theorem 2.3, natural-number outdegree form)**: if a finite
digraph `D` satisfies `1 ≤ d ≤ D.minOutDegree`, `Fintype.card V ≤ k * d`, and
`2 * D.indepNum ≤ k + 1`, then `D.egirth ≤ (k : ℕ∞)`. -/
theorem egirth_le_of_two_mul_indepNum_le_add_one [Fintype V] {D : Digraph V} {d k : ℕ}
    (hd : 1 ≤ d) (hd_min : d ≤ D.minOutDegree) (hcard : Fintype.card V ≤ k * d)
    (hα : 2 * D.indepNum ≤ k + 1) : D.egirth ≤ (k : ℕ∞) := by
  have hd_pos : 1 ≤ D.minOutDegree := hd.trans hd_min
  have : Nonempty V := nonempty_of_one_le_minOutDegree hd_pos
  have h1_card : 1 ≤ Fintype.card V := Fintype.card_pos
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hcard
    omega
  rcases lt_trichotomy k (2 * D.indepNum) with hlt | rfl | hgt
  · have hk_eq : k = 2 * D.indepNum - 1 := by omega
    rw [hk_eq] at hcard ⊢
    exact egirth_le_two_mul_indepNum_sub_one hd hd_min hcard
  · exact egirth_le_two_mul_indepNum hd hd_min hcard
  · have hnot : ¬ D.IsAcyclic := fun hacyc ↦ by
      obtain ⟨s, hs⟩ := hacyc.exists_isSink
      have h0 : D.outDegree s = 0 := D.outDegree_eq_zero_iff.mpr hs
      have h1 : 1 ≤ D.outDegree s := hd_pos.trans (D.minOutDegree_le s)
      omega
    exact (girth_le_two_mul_indepNum_add_one hnot).trans
      (by exact_mod_cast show 2 * D.indepNum + 1 ≤ k by omega)

/-- **Hompe's main theorem (Theorem 2.3, rational outdegree form)**: if a finite
digraph `D` satisfies `1 ≤ d ≤ D.minOutDegree`, `Fintype.card V ≤ k * d`, and
`(D.indepNum : ℚ) ≤ (k + 1 : ℚ) / 2`, then `D.egirth ≤ (k : ℕ∞)`. -/
theorem egirth_le_of_indepNum_le_add_one_div_two [Fintype V] {D : Digraph V} {d k : ℕ}
    (hd : 1 ≤ d) (hd_min : d ≤ D.minOutDegree) (hcard : Fintype.card V ≤ k * d)
    (hα : (D.indepNum : ℚ) ≤ (k + 1 : ℚ) / 2) : D.egirth ≤ (k : ℕ∞) := by
  have hα_nat : 2 * D.indepNum ≤ k + 1 := by
    have hq : ((2 * D.indepNum : ℕ) : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by
      have h2 := (le_div_iff₀ (by norm_num : (0 : ℚ) < 2)).mp hα
      push_cast
      linarith
    exact Nat.cast_le.mp hq
  exact egirth_le_of_two_mul_indepNum_le_add_one hd hd_min hcard hα_nat

/-- **Caccetta–Häggkvist cycle theorem for `α(D) ≤ (k + 1) / 2` (Theorem 2.3)**:
every finite nonempty digraph `D` satisfying `D.HasMinOutDegreeRatio k` and
`(D.indepNum : ℚ) ≤ (k + 1 : ℚ) / 2` contains a directed cycle of length at most `k`. -/
theorem hasDirectedCycleOfLengthLe_of_indepNum_le_add_one_div_two [Fintype V] [Nonempty V]
    {D : Digraph V} {k : ℕ} (hdeg : D.HasMinOutDegreeRatio k)
    (hα : (D.indepNum : ℚ) ≤ (k + 1 : ℚ) / 2) :
    D.HasDirectedCycleOfLengthLe k := by
  obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree D
  have hcard : Fintype.card V ≤ k * D.minOutDegree := hv ▸ hdeg v
  have hd : 1 ≤ D.minOutDegree := by
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    by_contra h0
    have hzero : D.minOutDegree = 0 := by omega
    rw [hzero, mul_zero] at hcard
    omega
  exact egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mp
    (egirth_le_of_indepNum_le_add_one_div_two hd le_rfl hcard hα)

/-- **Hompe's Caccetta–Häggkvist theorem on `Fin n` (Theorem 2.3)**: for `1 ≤ n`, every
digraph `D : Digraph (Fin n)` with `D.HasMinOutDegreeRatio k` and
`(D.indepNum : ℚ) ≤ (k + 1 : ℚ) / 2` contains a directed cycle of length at most `k`. -/
theorem caccettaHaggkvist_of_indepNum_le_add_one_div_two {n k : ℕ} (hn : 1 ≤ n)
    (D : Digraph (Fin n)) (hdeg : D.HasMinOutDegreeRatio k)
    (hα : (D.indepNum : ℚ) ≤ (k + 1 : ℚ) / 2) :
    D.HasDirectedCycleOfLengthLe k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hasDirectedCycleOfLengthLe_of_indepNum_le_add_one_div_two hdeg hα

/-- **Equivalence with Conjecture 1.1**: Hompe's minimum-outdegree girth formulation of
the Caccetta–Häggkvist conjecture for loopless finite digraphs across any universe `Type u` is
equivalent to `Digraph.CaccettaHaggkvistConjecture`. -/
theorem conjectureCH_iff_caccettaHaggkvistConjecture.{u} :
    (∀ (V : Type u) [Fintype V] (D : Digraph V) (d k : ℕ),
      1 ≤ d → 1 ≤ k → Fintype.card V ≤ k * d → d ≤ D.minOutDegree →
      D.IsLoopless → D.egirth ≤ (k : ℕ∞)) ↔
    Digraph.CaccettaHaggkvistConjecture := by
  constructor
  · intro hCH n k hn hk D hloop hdeg
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let E : Digraph (ULift.{u} (Fin n)) := ⟨fun i j ↦ D.Adj (e i) (e j)⟩
    let φ : E.Iso D := ⟨e, fun {_ _} ↦ Iff.rfl⟩
    have : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0, hn⟩⟩⟩
    obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree E
    have hEdeg := (φ.hasMinOutDegreeRatio_iff.mpr hdeg) v
    have hcard : Fintype.card (ULift.{u} (Fin n)) ≤ k * E.minOutDegree := by
      simpa [hv] using hEdeg
    have hd : 1 ≤ E.minOutDegree := by
      have h1 : 1 ≤ Fintype.card (ULift.{u} (Fin n)) := Fintype.card_pos
      by_contra h0
      have hzero : E.minOutDegree = 0 := by omega
      rw [hzero, mul_zero] at hcard
      omega
    have heg := hCH (ULift.{u} (Fin n)) E E.minOutDegree k hd hk hcard le_rfl
      (φ.isLoopless_iff.mpr hloop)
    rw [← φ.egirth_eq] at heg
    exact egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mp heg
  · intro hCC V _ D d k hd hk hcard hd_min hloop
    have : Nonempty V := nonempty_of_one_le_minOutDegree (hd.trans hd_min)
    have hdeg : D.HasMinOutDegreeRatio k := fun v ↦
      hcard.trans (Nat.mul_le_mul_left k (hd_min.trans (D.minOutDegree_le v)))
    have hcyc := (caccettaHaggkvistConjectureAt_iff_fintype.{u}.mp (hCC (Fintype.card V) k))
      Fintype.card_pos hk V rfl D hloop hdeg
    exact egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr hcyc

end MainResults

section Witnesses

private lemma c6_walk_mod {u w : Fin 6}
    (p : TauCeti.ArrowWalk (⟨fun a b : Fin 6 ↦ b = a + 1⟩ : Digraph (Fin 6)).AdjHom u w) :
    w.val = (u.val + p.length) % 6 := by
  induction p with
  | nil => exact (Nat.mod_eq_of_lt u.isLt).symm
  | @cons x y q e ih =>
    have hy : y = x + 1 := e.down
    have h1 : (1 : Fin 6).val = 1 := rfl
    have hy_val : y.val = (x.val + 1) % 6 := by rw [hy, Fin.val_add, h1]
    change y.val = (u.val + (TauCeti.ArrowWalk.length q + 1)) % 6
    rw [hy_val, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- **Joint `α = 3` realization for Lemma 2.2, Theorem 2.1, and Theorem 2.3 on `Fin 6`**:
the directed `6`-cycle `0 → 1 → 2 → 3 → 4 → 5 → 0` is oriented, has `minOutDegree = 1`,
`outDegree 0 = 1`, `indepNum = 3`, `Fintype.card (Fin 6) = 6 ≤ 2 * 3 * 1`, `HasMinOutDegreeRatio 6`,
and attains exact equality `egirth = 6 = 2 * indepNum`. -/
theorem exists_fin_six_joint_two_mul_indepNum_witness :
    ∃ D : Digraph (Fin 6),
      D.IsLoopless ∧ D.IsOriented ∧ D.minOutDegree = 1 ∧ D.outDegree 0 = 1 ∧
      D.indepNum = 3 ∧ 2 * D.indepNum ≤ D.egirth ∧ D.HasMinOutDegreeRatio 6 ∧
      D.egirth = 6 ∧ D.HasDirectedCycleOfLengthLe 6 := by
  let D : Digraph (Fin 6) := ⟨fun u v ↦ v = u + 1⟩
  have hor : D.IsOriented := by
    rw [isOriented_iff]
    intro u v
    change v = u + 1 → ¬ u = v + 1
    fin_cases u <;> fin_cases v <;> decide
  have hall_deg : ∀ u : Fin 6, D.outDegree u = 1 := fun u ↦ by
    rw [outDegree_eq_card_filter]
    fin_cases u <;> decide
  have hd_min : D.minOutDegree = 1 :=
    le_antisymm ((D.minOutDegree_le 0).trans_eq (hall_deg 0))
      (le_minOutDegree_iff.mpr fun u ↦ (hall_deg u).ge)
  have hα : D.indepNum = 3 := by
    refine le_antisymm (indepNum_le_iff.mpr fun s hs ↦ ?_) ?_
    · rw [isSimpleIndepSet_iff] at hs
      have hstep : ∀ a : Fin 6,
          (if a ∈ s then 1 else 0) + (if a + 1 ∈ s then 1 else 0) ≤ 1 := by
        intro a
        by_cases ha : a ∈ s <;> by_cases ha1 : a + 1 ∈ s
        · have hne : a ≠ a + 1 := by fin_cases a <;> decide
          exact (hs ha ha1 hne rfl).elim
        · simp [ha, ha1]
        · simp [ha, ha1]
        · simp [ha, ha1]
      have hsum : ∑ a : Fin 6, ((if a ∈ s then 1 else 0) + (if a + 1 ∈ s then 1 else 0)) ≤ 6 :=
        (Finset.sum_le_sum fun a _ ↦ hstep a).trans_eq (by decide)
      have htwice :
          ∑ a : Fin 6, ((if a ∈ s then 1 else 0) + (if a + 1 ∈ s then 1 else 0)) = 2 * #s := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ a : Fin 6, if a ∈ s then 1 else 0) = #s := by simp
        have h2 : (∑ a : Fin 6, if a + 1 ∈ s then 1 else 0) = #s :=
          (Fintype.sum_equiv (Equiv.addRight (1 : Fin 6))
            (fun a ↦ if a + 1 ∈ s then 1 else 0)
            (fun a ↦ if a ∈ s then 1 else 0) fun _ ↦ rfl).trans h1
        rw [h1, h2, two_mul]
      omega
    · have h024 : D.IsSimpleIndepSet (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
        rw [isSimpleIndepSet_iff]
        intro a ha b hb _ hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          exact absurd hab (by decide)
      simpa using h024.card_le_indepNum
  have hdeg6 : D.HasMinOutDegreeRatio 6 := fun u ↦ by
    rw [Fintype.card_fin, hall_deg u]
  have heg : D.egirth = 6 := by
    refine le_antisymm ?_ (le_egirth_iff.mpr fun u c hc ↦ ?_)
    · have hle := egirth_le_two_mul_indepNum le_rfl hd_min.ge (by simp [hα])
      rwa [hα] at hle
    · have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
      have hu_lt := u.isLt
      have hmod := c6_walk_mod c
      exact_mod_cast show 6 ≤ c.length by omega
  have h2α_le : 2 * D.indepNum ≤ D.egirth := by rw [hα, heg]; rfl
  have hcyc : D.HasDirectedCycleOfLengthLe 6 :=
    caccettaHaggkvist_of_indepNum_le_add_one_div_two (by omega) D hdeg6 (by rw [hα]; norm_num)
  exact ⟨D, hor.isLoopless, hor, hd_min, hall_deg 0, hα, h2α_le, hdeg6, heg, hcyc⟩

/-- **Joint `α = 3` realization for Theorem 2.2 and Theorem 2.3 on `Fin 5`**:
the oriented digraph with arcs `0 → 1`, `1 → 2`, `2 → 3`, `3 → 4`, `4 → 1` satisfies
`D.IsOriented`, `D.minOutDegree = 1`, `D.indepNum = 3`,
`Fintype.card (Fin 5) = 5 = (2 * D.indepNum - 1) * 1`, `D.HasMinOutDegreeRatio 5`, and
`D.egirth = 4 ≤ 2 * D.indepNum - 1`. -/
theorem exists_fin_five_joint_two_mul_indepNum_sub_one_witness :
    ∃ D : Digraph (Fin 5),
      D.IsLoopless ∧ D.IsOriented ∧ D.minOutDegree = 1 ∧ D.indepNum = 3 ∧
      Fintype.card (Fin 5) = (2 * D.indepNum - 1) * 1 ∧ D.HasMinOutDegreeRatio 5 ∧
      D.egirth = 4 ∧ D.HasDirectedCycleOfLengthLe 5 := by
  let D : Digraph (Fin 5) := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 1)⟩
  have hor : D.IsOriented := by
    rw [isOriented_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hall_deg : ∀ u : Fin 5, D.outDegree u = 1 := fun u ↦ by
    rw [outDegree_eq_card_filter]
    fin_cases u <;> decide
  have hd_min : D.minOutDegree = 1 :=
    le_antisymm ((D.minOutDegree_le 0).trans_eq (hall_deg 0))
      (le_minOutDegree_iff.mpr fun u ↦ (hall_deg u).ge)
  have hα : D.indepNum = 3 := by
    refine le_antisymm (indepNum_le_iff.mpr fun s hs ↦ ?_) ?_
    · rw [isSimpleIndepSet_iff] at hs
      have h01 : #(s ∩ {0, 1}) ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
        · rfl
        · exact (hs ha.1 hb.1 (by decide) (by decide : D.Adj 0 1)).elim
        · exact (hs hb.1 ha.1 (by decide) (by decide : D.Adj 0 1)).elim
        · rfl
      have h23 : #(s ∩ {2, 3}) ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
        · rfl
        · exact (hs ha.1 hb.1 (by decide) (by decide : D.Adj 2 3)).elim
        · exact (hs hb.1 ha.1 (by decide) (by decide : D.Adj 2 3)).elim
        · rfl
      have h4 : #(s ∩ {4}) ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans_eq
        (Finset.card_singleton 4)
      have hunion : s = (s ∩ {0, 1}) ∪ (s ∩ {2, 3}) ∪ (s ∩ {4}) := by
        ext x
        fin_cases x <;> simp
      calc
        #s = #((s ∩ {0, 1}) ∪ (s ∩ {2, 3}) ∪ (s ∩ {4})) := by rw [← hunion]
        _ ≤ #(s ∩ {0, 1} ∪ s ∩ {2, 3}) + #(s ∩ {4}) := Finset.card_union_le _ _
        _ ≤ #(s ∩ {0, 1}) + #(s ∩ {2, 3}) + #(s ∩ {4}) := by
          gcongr; exact Finset.card_union_le _ _
        _ ≤ 1 + 1 + 1 := by omega
    · have h024 : D.IsSimpleIndepSet (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
        rw [isSimpleIndepSet_iff]
        intro a ha b hb _ hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          exact absurd hab (by decide)
      simpa using h024.card_le_indepNum
  have hdeg5 : D.HasMinOutDegreeRatio 5 := fun u ↦ by
    rw [Fintype.card_fin, hall_deg u]
  have heg : D.egirth = 4 := by
    refine le_antisymm ?_ (le_egirth_iff.mpr fun v c hc ↦ ?_)
    · let p : TauCeti.ArrowWalk D.AdjHom 1 1 :=
        ((((TauCeti.ArrowWalk.nil (1 : Fin 5)).cons ⟨(by decide : D.Adj 1 2)⟩).cons
          ⟨(by decide : D.Adj 2 3)⟩).cons ⟨(by decide : D.Adj 3 4)⟩).cons
            ⟨(by decide : D.Adj 4 1)⟩
      exact (egirth_le_length_of_closed_walk p (by decide)).trans_eq rfl
    · have h3 := hor.three_le_length_of_isCycle hc
      have hne3 : c.length ≠ 3 := by
        intro hlen
        cases c with
        | nil => simp at hlen
        | @cons x _ p₁ e₁ =>
          cases p₁ with
          | nil => simp at hlen
          | @cons y _ p₂ e₂ =>
            cases p₂ with
            | nil => simp at hlen
            | @cons z _ q e₃ =>
              have hq : TauCeti.ArrowWalk.length q = 0 := by
                change TauCeti.ArrowWalk.length q + 1 + 1 + 1 = 3 at hlen
                omega
              have hvz : v = z := @Quiver.Path.eq_of_length_zero (Fin 5) ⟨D.AdjHom⟩ v z q hq
              have hv1 : D.Adj v y := by rw [hvz]; exact e₃.down
              have h12 : D.Adj y x := e₂.down
              have h2v : D.Adj x v := e₁.down
              clear q e₃ e₂ e₁ hvz hlen hq hc h3
              rcases hv1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases h12 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                first | exact absurd h1 (by decide) | exact absurd h2v (by decide)
      exact_mod_cast show 4 ≤ c.length by omega
  have hcard_eq : Fintype.card (Fin 5) = (2 * D.indepNum - 1) * 1 := by simp [hα]
  have hcyc : D.HasDirectedCycleOfLengthLe 5 :=
    caccettaHaggkvist_of_indepNum_le_add_one_div_two (by omega) D hdeg5 (by rw [hα]; norm_num)
  exact ⟨D, hor.isLoopless, hor, hd_min, hα, hcard_eq, hdeg5, heg, hcyc⟩

end Witnesses

end Papers.arxiv_1908_02902
