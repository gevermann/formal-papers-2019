module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Aritra Banik, Sujoy
   Bhore, Martin Nöllenburg, "Geometric Planar Networks on Bichromatic Points",
   arXiv:1911.08924, https://arxiv.org/abs/1911.08924, DOI:
   https://doi.org/10.1016/j.tcs.2021.09.035. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_08924.SpanningTreeDefs
import Mathlib.Tactic.Linarith

/-!
# Section 3.2 Structural Observations for Non-Crossing Spanning Trees

This module formalizes the structural properties of minimum spanning trees and minimum 1-page
non-crossing spanning trees on collinear bichromatic points in Section 3.2 (`main.tex:374-393`):

- **Observation 1 (`main.tex:376-378`)**: `minBichromaticST_consecutive_chunks` and
  `minNonCrossingST_consecutive_chunks` — every edge of a minimum (crossing or 1-page
  non-crossing) bichromatic spanning tree connects consecutive monochromatic chunks `P_i` and
  `P_{i+1}`.
- **Observation 2 (`main.tex:382-384`)**:
  - `strict_nesting_counterexample_n3`: disproof of the literal strict-inequality claim on
    `R(0), B(1), B(2)` (where edges `(0, 1)` and `(0, 2)` share `p₁ = p₂ = 0`).
  - `minNonCrossingST_weak_nesting`: repaired weak-nesting property
    `(p₁ ≤ p₂ ∧ q₂ ≤ q₁) ∨ (p₂ ≤ p₁ ∧ q₁ ≤ q₂)` (strict when endpoints are disjoint).
- **Umbrella Decomposition**: `nonCrossingST_umbrella_decomp` — every consecutive-chunk 1-page
  non-crossing spanning tree has a unique outermost umbrella path `0 = s_0 < s_1 < ... < s_m = N-1`
  with `s_c ∈ P_c` enclosing all edges between `P_c` and `P_{c+1}`.
-/

namespace Papers.arxiv_1911_08924

public section

/-! ### Monochromatic chunk interval lemmas -/

theorem chunkId_lt_of_ne_color_of_lt {N : ℕ} {P : CollinearBichromatic N} {i j : Fin N}
    (hij : i < j) (hcol : P.color i ≠ P.color j) : P.chunkId i < P.chunkId j := by
  have hle : P.chunkId i ≤ P.chunkId j := P.chunkId_mono hij.le
  refine lt_of_le_of_ne hle fun heq => hcol ?_
  rw [P.color_eq_iff_chunkId_mod_two, heq]

theorem exists_chunkId_between {N : ℕ} (P : CollinearBichromatic N) {a b : Fin N}
    (hab : a ≤ b) {c : ℕ} (h1 : P.chunkId a ≤ c) (h2 : c ≤ P.chunkId b) :
    ∃ x : Fin N, a ≤ x ∧ x ≤ b ∧ P.chunkId x = c := by
  have haux : ∀ d (a b : Fin N), b.val - a.val = d → a ≤ b →
      P.chunkId a ≤ c → c ≤ P.chunkId b → ∃ x : Fin N, a ≤ x ∧ x ≤ b ∧ P.chunkId x = c := by
    intro d
    induction d with
    | zero =>
      intro a b hd _ ha hb
      have heq : a = b := Fin.ext (by omega)
      subst heq
      exact ⟨a, le_rfl, le_rfl, by omega⟩
    | succ d ih =>
      intro a b hd hab ha hb
      have hb_pos : 0 < b.val := by omega
      let b' : Fin N := ⟨b.val - 1, by omega⟩
      have hb'_succ : b'.val + 1 = b.val := by dsimp only [b']; omega
      have hstep : P.chunkId b = P.chunkId b' +
          if P.color b' = P.color b then 0 else 1 := by
        have h := P.chunkId_succ (k := b'.val) (by omega)
        have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin N) = b := Fin.ext hb'_succ
        simpa [hb_eq] using h
      by_cases hcb : c = P.chunkId b
      · exact ⟨b, hab, le_rfl, hcb.symm⟩
      · have hc_le : c ≤ P.chunkId b' := by
          split_ifs at hstep <;> omega
        have hab' : a ≤ b' := by change a.val ≤ b.val - 1; omega
        obtain ⟨x, hax, hxb', hxc⟩ := ih a b' (by dsimp only [b']; omega) hab' ha hc_le
        exact ⟨x, hax, le_trans hxb' (by change b.val - 1 ≤ b.val; omega), hxc⟩
  exact haux (b.val - a.val) a b rfl hab h1 h2

theorem hasBothColors_pos_and_chunkId_last {N : ℕ} {P : CollinearBichromatic N}
    (hboth : P.HasBothColors) :
    ∃ hN : 0 < N, 1 ≤ P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  have hb := P.hasBothColors_iff.mp hboth
  obtain ⟨r, hr⟩ := hb.1
  obtain ⟨b, hb'⟩ := hb.2
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) r.isLt
  refine ⟨hN, ?_⟩
  have hne : P.color r ≠ P.color b := by
    rw [P.mem_redFinset.mp hr, P.mem_blueFinset.mp hb']; decide
  have hlast_ge : ∀ x : Fin N, P.chunkId x ≤ P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
    fun x => P.chunkId_mono (by change x.val ≤ N - 1; omega)
  rcases lt_trichotomy r b with hlt | rfl | hgt
  · have := chunkId_lt_of_ne_color_of_lt hlt hne
    have := hlast_ge b
    omega
  · exact absurd rfl hne
  · have := chunkId_lt_of_ne_color_of_lt hgt hne.symm
    have := hlast_ge r
    omega

/-! ### General spanning-tree edge swap lemma -/

private theorem not_reachable_deleteEdges_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) {p q : V} (hpq : G.Adj p q) :
    ¬ (G.deleteEdges {s(p, q)}).Reachable q p := by
  classical
  intro hqp
  obtain ⟨w⟩ := hqp
  let wp := w.toPath
  have hpq_not : s(p, q) ∉ wp.val.edges := by
    intro hmem
    have hadj := wp.val.adj_of_mem_edges hmem
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
    exact hadj.2 rfl
  have hmap_path : (wp.val.mapLe (SimpleGraph.deleteEdges_le _)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [SimpleGraph.Walk.support_map]
  let p1 : G.Path q p := ⟨wp.val.mapLe (SimpleGraph.deleteEdges_le _), hmap_path⟩
  let p2 : G.Path q p := ⟨SimpleGraph.Walk.cons hpq.symm SimpleGraph.Walk.nil,
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hpq.ne'])⟩
  have heq : p1 = p2 := (hAcyc.subsingleton_path q p).elim p1 p2
  have hmem : s(p, q) ∈ p1.val.edges := by
    rw [heq]
    simp [p2, Sym2.eq_swap]
  have hmem' : s(p, q) ∈ wp.val.edges := by
    simpa [p1, SimpleGraph.Walk.edges_map] using hmem
  exact hpq_not hmem'

/-- Replacing an edge `s(p, q)` of a bichromatic spanning tree `T` with any bichromatic edge
`s(a, b)` crossing the fundamental cut `S = {x | (T \ {s(p, q)}).Reachable x p}` yields a new
bichromatic spanning tree `T'` whose weight changes by
`P.edgeWeight s(a, b) - P.edgeWeight s(p, q)`. -/
theorem tree_swap_edge {N : ℕ} {P : CollinearBichromatic N} {T : SimpleGraph (Fin N)}
    (hT : IsBichromaticSpanningTree P T) {p q a b : Fin N} (hpq : T.Adj p q)
    (hab_bip : P.bipartiteGraph.Adj a b)
    (hcross : CrossesCut {x : Fin N | (T.deleteEdges {s(p, q)}).Reachable x p} a b) :
    let T' := (T.deleteEdges {s(p, q)}) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
    IsBichromaticSpanningTree P T' ∧
      P.totalWeight T' + P.edgeWeight s(p, q) = P.totalWeight T + P.edgeWeight s(a, b) := by
  classical
  intro T'
  have hT_and := (isBichromaticSpanningTree_iff P T).mp hT
  let T₀ := T.deleteEdges {s(p, q)}
  let S : Set (Fin N) := {x | T₀.Reachable x p}
  have hpS : p ∈ S := SimpleGraph.Reachable.refl p
  have hqS : q ∉ S := not_reachable_deleteEdges_of_isAcyclic hT_and.2.isAcyclic hpq
  have hnot_adj_ab : ¬ T₀.Adj a b := by
    intro hadj
    rcases (crossesCut_iff S a b).mp hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hb (hadj.symm.reachable.trans ha)
    · exact ha (hadj.reachable.trans hb)
  have hdel_le : T₀ ≤ T' := le_sup_left
  have hT'_le : T' ≤ P.bipartiteGraph := by
    intro x y hxy
    simp only [T', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
      SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hT_and.1 h1
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_bip
      · exact hab_bip.symm
  have hT'_adj_ab : T'.Adj a b := Or.inr ⟨Set.mem_singleton _, hab_bip.ne⟩
  have hT'_reach_pq : T'.Reachable p q := by
    rcases (crossesCut_iff S a b).mp hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have hbq : T₀.Reachable b q := by
        rcases reach_deleteEdges_or hT_and.2.connected b (a := p) (b := q) with h | h
        · exact absurd h hb
        · exact h
      exact ((ha.mono hdel_le).symm.trans hT'_adj_ab.reachable).trans (hbq.mono hdel_le)
    · have haq : T₀.Reachable a q := by
        rcases reach_deleteEdges_or hT_and.2.connected a (a := p) (b := q) with h | h
        · exact absurd h ha
        · exact h
      exact ((hb.mono hdel_le).symm.trans hT'_adj_ab.symm.reachable).trans (haq.mono hdel_le)
  have hT'_conn : T'.Connected := by
    have : Nonempty (Fin N) := ⟨p⟩
    refine ⟨fun x y => ?_⟩
    have hxp : T'.Reachable x p := by
      rcases reach_deleteEdges_or hT_and.2.connected x (a := p) (b := q) with h | h
      · exact h.mono hdel_le
      · exact (h.mono hdel_le).trans hT'_reach_pq.symm
    have hyp : T'.Reachable y p := by
      rcases reach_deleteEdges_or hT_and.2.connected y (a := p) (b := q) with h | h
      · exact h.mono hdel_le
      · exact (h.mono hdel_le).trans hT'_reach_pq.symm
    exact hxp.trans hyp.symm
  have hT'_edges : T'.edgeFinset = insert s(a, b) (T.edgeFinset.erase s(p, q)) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, T', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, SimpleGraph.fromEdgeSet_adj]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩)
        · refine Or.inr ⟨h1, ?_⟩
          intro heq; subst heq
          rcases Sym2.eq_iff.mp h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact hab_bip.ne h
          · exact hab_bip.ne h.symm
        · exact Or.inl ⟨h2, h1⟩
  have hpq_in : s(p, q) ∈ T.edgeFinset := by rw [SimpleGraph.mem_edgeFinset]; exact hpq
  have hab_notin : s(a, b) ∉ T.edgeFinset.erase s(p, q) := by
    simp only [Finset.mem_erase, SimpleGraph.mem_edgeFinset, not_and]
    intro hne hT_ab
    exact hnot_adj_ab ((SimpleGraph.deleteEdges_adj ..).mpr ⟨hT_ab, hne⟩)
  have hT'_card_eq : T'.edgeFinset.card = T.edgeFinset.card := by
    rw [hT'_edges, Finset.card_insert_of_notMem hab_notin, Finset.card_erase_of_mem hpq_in]
    have hpos : 0 < T.edgeFinset.card := Finset.card_pos.mpr ⟨s(p, q), hpq_in⟩
    omega
  refine ⟨(isBichromaticSpanningTree_iff P T').mpr
    ⟨hT'_le, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT'_conn, ?_⟩⟩, ?_⟩
  · have hT_card := (SimpleGraph.isTree_iff_connected_and_card.mp hT_and.2).2
    have hc1 : Nat.card T'.edgeSet = T'.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hc2 : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    omega
  · rw [P.totalWeight_eq_sum T', P.totalWeight_eq_sum T, hT'_edges,
      Finset.sum_insert hab_notin, ← Finset.add_sum_erase _ _ hpq_in]
    linarith

/-- Non-crossing preservation for `tree_swap_edge`: if `T` is 1-page non-crossing and the new
edge `s(a, b)` does not interleave with any surviving edge of `T \ {s(p, q)}`, then the swapped
tree `T'` is also 1-page non-crossing. -/
theorem tree_swap_edge_noncrossing {N : ℕ} {P : CollinearBichromatic N} {T : SimpleGraph (Fin N)}
    (hnc : IsOnePageNonCrossing P T) {p q a b : Fin N}
    (hno_cross : ∀ ⦃u v : Fin N⦄, (T.deleteEdges {s(p, q)}).Adj u v → ¬ Interleaves u v a b) :
    IsOnePageNonCrossing P
      ((T.deleteEdges {s(p, q)}) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) := by
  rw [isOnePageNonCrossing_iff_not_interleaves] at hnc ⊢
  intro u v w x huv hwx
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff] at huv hwx
  have hinter_sym : ∀ {c d e f : Fin N}, Interleaves c d e f → Interleaves e f c d :=
    fun h => h.elim Or.inr Or.inl
  have hinter_swap : ∀ {c d e f : Fin N}, s(c, d) = s(a, b) → Interleaves c d e f →
      Interleaves a b e f := by
    intro c d e f hsym h
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact interleaves_comm_left.mp h
  rcases huv with ⟨h1, hne1⟩ | ⟨hsym1, _⟩ <;> rcases hwx with ⟨h2, hne2⟩ | ⟨hsym2, _⟩
  · exact hnc h1 h2
  · intro hi
    exact hno_cross ((SimpleGraph.deleteEdges_adj ..).mpr ⟨h1, hne1⟩)
      (hinter_sym (hinter_swap hsym2 (hinter_sym hi)))
  · intro hi
    exact hno_cross ((SimpleGraph.deleteEdges_adj ..).mpr ⟨h2, hne2⟩)
      (hinter_sym (hinter_swap hsym1 hi))
  · intro hi
    have hi' := hinter_swap hsym1 hi
    have hi'' := hinter_swap hsym2 (hinter_sym hi')
    exact not_interleaves_self _ _ hi''

/-! ### Section 3.2 Observation 1 (`main.tex:376-378`): consecutive chunks -/

/-- **Section 3.2 Observation 1 (crossing MST version, `main.tex:376-378`)**: Every edge `(p, q)`
in a minimum-weight bichromatic spanning tree connects consecutive monochromatic chunks. -/
theorem minBichromaticST_consecutive_chunks {N : ℕ} {P : CollinearBichromatic N}
    {T : SimpleGraph (Fin N)} (hmin : IsMinBichromaticSpanningTree P T) {p q : Fin N}
    (hpq : T.Adj p q) :
    P.chunkId q = P.chunkId p + 1 ∨ P.chunkId p = P.chunkId q + 1 := by
  have hmin' := (isMinBichromaticSpanningTree_iff P T).mp hmin
  have hT := (isBichromaticSpanningTree_iff P T).mp hmin'.1
  have haux : ∀ u v : Fin N, T.Adj u v → u < v → P.chunkId v = P.chunkId u + 1 := by
    intro u v huv hlt
    have hcol : P.color u ≠ P.color v := (P.bipartiteGraph_adj u v).mp (hT.1 huv)
    have hclt : P.chunkId u < P.chunkId v := chunkId_lt_of_ne_color_of_lt hlt hcol
    by_contra hne
    have hge2 : P.chunkId u + 2 ≤ P.chunkId v := by omega
    obtain ⟨r, hur, hrv, hcr⟩ := exists_chunkId_between P hlt.le
      (by omega : P.chunkId u ≤ P.chunkId u + 1) (by omega : P.chunkId u + 1 ≤ P.chunkId v)
    obtain ⟨s, hrs, hsv, hcs⟩ := exists_chunkId_between P hrv
      (by omega : P.chunkId r ≤ P.chunkId u + 2) (by omega : P.chunkId u + 2 ≤ P.chunkId v)
    have hcol_ur : P.color u ≠ P.color r := by
      intro h; rw [P.color_eq_iff_chunkId_mod_two, hcr] at h; omega
    have hcol_rs : P.color r ≠ P.color s := by
      intro h; rw [P.color_eq_iff_chunkId_mod_two, hcr, hcs] at h; omega
    have hcol_sv : P.color s ≠ P.color v := by
      intro h
      have hus : P.color u = P.color s := by rw [P.color_eq_iff_chunkId_mod_two, hcs]; omega
      exact hcol (hus.trans h)
    have hur_lt : u < r := lt_of_le_of_ne hur fun heq => hcol_ur (by rw [heq])
    have hrs_lt : r < s := lt_of_le_of_ne hrs fun heq => hcol_rs (by rw [heq])
    have hsv_lt : s < v := lt_of_le_of_ne hsv fun heq => hcol_sv (by rw [heq])
    let S : Set (Fin N) := {x | (T.deleteEdges {s(u, v)}).Reachable x u}
    have huS : u ∈ S := SimpleGraph.Reachable.refl u
    have hvS : v ∉ S := not_reachable_deleteEdges_of_isAcyclic hT.2.isAcyclic huv
    have hex : ∃ a b : Fin N, P.bipartiteGraph.Adj a b ∧ CrossesCut S a b ∧
        P.edgeWeight s(a, b) < P.edgeWeight s(u, v) := by
      by_cases hrS : r ∈ S
      · by_cases hsS : s ∈ S
        · refine ⟨s, v, (P.bipartiteGraph_adj s v).mpr hcol_sv,
            (crossesCut_iff S s v).mpr (Or.inl ⟨hsS, hvS⟩), ?_⟩
          rw [P.edgeWeight_of_le hsv_lt.le, P.edgeWeight_of_le hlt.le]
          linarith [P.coord_strictMono (lt_trans hur_lt hrs_lt)]
        · refine ⟨r, s, (P.bipartiteGraph_adj r s).mpr hcol_rs,
            (crossesCut_iff S r s).mpr (Or.inl ⟨hrS, hsS⟩), ?_⟩
          rw [P.edgeWeight_of_le hrs_lt.le, P.edgeWeight_of_le hlt.le]
          linarith [P.coord_strictMono hur_lt, P.coord_strictMono hsv_lt]
      · refine ⟨u, r, (P.bipartiteGraph_adj u r).mpr hcol_ur,
          (crossesCut_iff S u r).mpr (Or.inl ⟨huS, hrS⟩), ?_⟩
        rw [P.edgeWeight_of_le hur_lt.le, P.edgeWeight_of_le hlt.le]
        linarith [P.coord_strictMono (lt_trans hrs_lt hsv_lt)]
    obtain ⟨a, b, hab_bip, hcr_ab, hw_lt⟩ := hex
    have hsw := tree_swap_edge hmin'.1 huv hab_bip hcr_ab
    have hopt := hmin'.2 _ hsw.1
    linarith [hsw.2]
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact Or.inl (haux p q hpq hlt)
  · exact absurd rfl hpq.ne
  · exact Or.inr (haux q p hpq.symm hgt)

/-- Discrete Jordan-curve split inside an edge `(p, q)` of a 1-page non-crossing spanning tree:
deleting `s(p, q)` partitions `[p, q]` into a prefix `[p, t]` reachable to `p` and a suffix
`(t, q]` reachable to `q`. -/
private theorem noncrossing_deleteEdge_split {N : ℕ} {P : CollinearBichromatic N}
    {T : SimpleGraph (Fin N)} (hT : IsNonCrossingSpanningTree P T) {p q : Fin N}
    (hpq : T.Adj p q) (hlt : p < q) :
    let S : Set (Fin N) := {x | (T.deleteEdges {s(p, q)}).Reachable x p}
    ∃ t : Fin N, p ≤ t ∧ t < q ∧
      (∀ w : Fin N, p ≤ w → w ≤ t → w ∈ S) ∧
      (∀ w : Fin N, t < w → w ≤ q → w ∉ S) := by
  intro S
  have hT' := (isNonCrossingSpanningTree_iff P T).mp hT
  have hTree := (isBichromaticSpanningTree_iff P T).mp hT'.1
  have hnc := isOnePageNonCrossing_iff_ordered.mp hT'.2
  let T₀ := T.deleteEdges {s(p, q)}
  have hpS : p ∈ S := SimpleGraph.Reachable.refl p
  have hqS : q ∉ S := not_reachable_deleteEdges_of_isAcyclic hTree.2.isAcyclic hpq
  have hwalk_cross_interval : ∀ {a b u v : Fin N} (w : T₀.Walk u v),
      a < u → u < b → (v < a ∨ b < v) →
      (∀ z ∈ w.support, z ≠ a ∧ z ≠ b) →
      ∃ c d : Fin N, T.Adj c d ∧ ((c < a ∧ a < d ∧ d < b) ∨ (a < c ∧ c < b ∧ b < d)) := by
    intro a b u v w
    induction w with
    | nil =>
      intro hau hub hv _
      rcases hv with h | h
      · exact absurd (lt_trans h hau) (lt_irrefl _)
      · exact absurd (lt_trans hub h) (lt_irrefl _)
    | @cons x y z hxy rest ih =>
      intro hax hxb hz hne
      have hxy_T : T.Adj x y := hxy.1
      have hy_ne := hne y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
      by_cases hy_in : a < y ∧ y < b
      · exact ih hy_in.1 hy_in.2 hz (fun w' hw' => hne w' (List.mem_cons_of_mem _ hw'))
      · rcases lt_trichotomy y a with hya | rfl | hay
        · exact ⟨y, x, hxy_T.symm, Or.inl ⟨hya, hax, hxb⟩⟩
        · exact absurd rfl hy_ne.1
        · rcases lt_trichotomy y b with hyb | rfl | hby
          · exact absurd ⟨hay, hyb⟩ hy_in
          · exact absurd rfl hy_ne.2
          · exact ⟨x, y, hxy_T, Or.inr ⟨hax, hxb, hby⟩⟩
  have hwalk_stay : ∀ {u v : Fin N} (w : T₀.Walk u v),
      p < u → u < q → (v = p ∨ v = q) →
      ∃ u' : Fin N, (u' = p ∨ u' = q) ∧ ∃ w' : T₀.Walk u u',
        (∀ z ∈ w'.support, p ≤ z ∧ z ≤ q) ∧ (u' = p → u ∈ S) ∧ (u' = q → u ∉ S) := by
    intro u v w
    induction w with
    | nil =>
      intro hpu huq hv
      rcases hv with rfl | rfl
      · exact absurd hpu (lt_irrefl _)
      · exact absurd huq (lt_irrefl _)
    | @cons x y z hxy rest ih =>
      intro hpx hxq hz
      have hxy_T : T.Adj x y := hxy.1
      have hy_ge : p ≤ y := by
        by_contra hy_lt
        exact hnc hxy_T.symm hpq (lt_of_not_ge hy_lt) hpx hxq
      have hy_le : y ≤ q := by
        by_contra hy_gt
        exact hnc hpq hxy_T hpx hxq (lt_of_not_ge hy_gt)
      by_cases hyp : y = p
      · subst hyp
        refine ⟨y, Or.inl rfl, SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, ?_,
          fun _ => hxy.reachable, fun h => absurd h hlt.ne⟩
        intro z' hz'
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz'
        rcases hz' with rfl | rfl
        · exact ⟨hpx.le, hxq.le⟩
        · exact ⟨le_rfl, hlt.le⟩
      · by_cases hyq : y = q
        · subst hyq
          refine ⟨y, Or.inr rfl, SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, ?_,
            fun h => absurd h hlt.ne', fun _ hxs => hqS (hxy.symm.reachable.trans hxs)⟩
          intro z' hz'
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz'
          rcases hz' with rfl | rfl
          · exact ⟨hpx.le, hxq.le⟩
          · exact ⟨hlt.le, le_rfl⟩
        · obtain ⟨u', hu', w', hw'_in, hw'p, hw'q⟩ :=
            ih (lt_of_le_of_ne hy_ge (Ne.symm hyp)) (lt_of_le_of_ne hy_le hyq) hz
          refine ⟨u', hu', SimpleGraph.Walk.cons hxy w', ?_,
            fun h => hxy.reachable.trans (hw'p h),
            fun h hxs => hw'q h (hxy.symm.reachable.trans hxs)⟩
          intro z' hz'
          rcases List.mem_cons.mp hz' with rfl | hz''
          · exact ⟨hpx.le, hxq.le⟩
          · exact hw'_in z' hz''
  have hdown : ∀ {y x : Fin N}, p ≤ y → y < x → x ≤ q → x ∈ S → y ∈ S := by
    intro y x hpy hyx hxq hxS
    by_contra hyS
    have hpy_lt : p < y := lt_of_le_of_ne hpy fun heq => hyS (heq ▸ hpS)
    have hxq_lt : x < q := lt_of_le_of_ne hxq fun heq => hqS (heq ▸ hxS)
    have hxS' : T₀.Reachable x p := hxS
    obtain ⟨wx0⟩ := hxS'
    obtain ⟨ux, hux, wx1, hwx1_in, _, hux_q⟩ :=
      hwalk_stay wx0 (lt_trans hpy_lt hyx) hxq_lt (Or.inl rfl)
    have hux_p : ux = p := hux.resolve_right fun h => hux_q h hxS
    let wx : T₀.Walk x p := hux_p ▸ wx1
    have hwx_in : ∀ z ∈ wx.support, p ≤ z ∧ z ≤ q := by subst hux_p; exact hwx1_in
    have hyq : T₀.Reachable y q :=
      (reach_deleteEdges_or hTree.2.connected y (a := p) (b := q)).resolve_left hyS
    obtain ⟨wy0⟩ := hyq
    obtain ⟨uy, huy, wy1, _, huy_p, _⟩ := hwalk_stay wy0 hpy_lt (lt_trans hyx hxq_lt) (Or.inr rfl)
    have huy_q : uy = q := huy.resolve_left fun h => hyS (huy_p h)
    let wy : T₀.Walk y q := huy_q ▸ wy1
    have hjump : ∀ {u v : Fin N} (w : T₀.Walk u v), v = p → y < u →
        (∀ z ∈ w.support, z ∈ S ∧ z ≤ q) →
        ∃ a b : Fin N, T.Adj a b ∧ a < y ∧ y < b ∧ a ∈ S ∧ b ∈ S ∧ b ≤ q := by
      intro u v w
      induction w with
      | nil => intro hv h _; subst hv; exact absurd (lt_trans hpy_lt h) (lt_irrefl _)
      | @cons u₁ u₂ _ hu₁₂ rest ih =>
        intro hv hyu₁ hall
        have hu₁ := hall u₁ (SimpleGraph.Walk.start_mem_support _)
        have hu₂ := hall u₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
        rcases lt_trichotomy u₂ y with hlt2 | rfl | hgt2
        · exact ⟨u₂, u₁, hu₁₂.1.symm, hlt2, hyu₁, hu₂.1, hu₁.1, hu₁.2⟩
        · exact absurd hu₂.1 hyS
        · exact ih hv hgt2 (fun z hz => hall z (List.mem_cons_of_mem _ hz))
    have hwx_in_S : ∀ z ∈ wx.support, z ∈ S ∧ z ≤ q := by
      intro z hz
      exact ⟨(wx.takeUntil z hz).reverse.reachable.trans hxS, (hwx_in z hz).2⟩
    obtain ⟨a, b, hab_T, hay, hyb, haS, hbS, hble⟩ := hjump wx rfl hyx hwx_in_S
    have hwy_notS : ∀ z ∈ wy.support, z ∉ S := by
      intro z hz hzS
      exact hyS ((wy.takeUntil z hz).reachable.trans hzS)
    have hbq : b < q := lt_of_le_of_ne hble fun heq => hqS (heq ▸ hbS)
    obtain ⟨c, d, hcd_T, hcross_ab⟩ := hwalk_cross_interval wy hay hyb (Or.inr hbq)
      (fun z hz => ⟨fun hza => hwy_notS z hz (hza ▸ haS), fun hzb => hwy_notS z hz (hzb ▸ hbS)⟩)
    rcases hcross_ab with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hnc hcd_T hab_T h1 h2 h3
    · exact hnc hab_T hcd_T h1 h2 h3
  classical
  let sFin : Finset (Fin N) := Finset.univ.filter fun w => p ≤ w ∧ w ≤ q ∧ w ∈ S
  have hs_ne : sFin.Nonempty := ⟨p, by simp [sFin, hlt.le, hpS]⟩
  obtain ⟨t, ht_mem, ht_max⟩ := sFin.exists_max_image id hs_ne
  simp only [sFin, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
  have ht_lt : t < q := lt_of_le_of_ne ht_mem.2.1 fun heq => hqS (heq ▸ ht_mem.2.2)
  refine ⟨t, ht_mem.1, ht_lt, fun w hpw hwt => ?_, fun w htw hwq hwS => ?_⟩
  · rcases eq_or_lt_of_le hwt with rfl | hw_lt
    · exact ht_mem.2.2
    · exact hdown hpw hw_lt ht_mem.2.1 ht_mem.2.2
  · have hw_le : w ≤ t := ht_max w (by simp [sFin, le_trans ht_mem.1 htw.le, hwq, hwS])
    exact not_lt.mpr hw_le htw

/-- **Section 3.2 Observation 1 (non-crossing MST version, `main.tex:376-378`)**: Every edge
`(p, q)` in a minimum-weight 1-page non-crossing bichromatic spanning tree connects consecutive
monochromatic chunks. -/
theorem minNonCrossingST_consecutive_chunks {N : ℕ} {P : CollinearBichromatic N}
    {T : SimpleGraph (Fin N)} (hmin : IsMinNonCrossingSpanningTree P T) {p q : Fin N}
    (hpq : T.Adj p q) :
    P.chunkId q = P.chunkId p + 1 ∨ P.chunkId p = P.chunkId q + 1 := by
  classical
  have hmin' := (isMinNonCrossingSpanningTree_iff P T).mp hmin
  have hnc_tree := (isNonCrossingSpanningTree_iff P T).mp hmin'.1
  have hTree := (isBichromaticSpanningTree_iff P T).mp hnc_tree.1
  have hnc := isOnePageNonCrossing_iff_ordered.mp hnc_tree.2
  by_contra hnot
  let bad : Finset (Fin N × Fin N) := Finset.univ.filter fun e =>
    e.1 < e.2 ∧ T.Adj e.1 e.2 ∧ P.chunkId e.1 + 2 ≤ P.chunkId e.2
  have hbad_ne : bad.Nonempty := by
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · have hclt := chunkId_lt_of_ne_color_of_lt hlt ((P.bipartiteGraph_adj p q).mp (hTree.1 hpq))
      exact ⟨(p, q), by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt, hpq, by omega⟩⟩
    · exact absurd rfl hpq.ne
    · have hclt :=
        chunkId_lt_of_ne_color_of_lt hgt ((P.bipartiteGraph_adj q p).mp (hTree.1 hpq.symm))
      exact ⟨(q, p), by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hgt, hpq.symm, by omega⟩⟩
  obtain ⟨⟨u, v⟩, huv_mem, huv_min⟩ := bad.exists_min_image (fun e => e.2.val - e.1.val) hbad_ne
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at huv_mem
  obtain ⟨huv_lt, huv_adj, huv_chunk⟩ := huv_mem
  have huv_gap : u.val + 2 ≤ v.val := by
    by_contra hle
    have hv1 : v.val = u.val + 1 := by omega
    have hstep := P.chunkId_succ (k := u.val) (by omega)
    have hu_eq : (⟨u.val, by omega⟩ : Fin N) = u := rfl
    have hv_eq : (⟨u.val + 1, by omega⟩ : Fin N) = v := Fin.ext hv1.symm
    rw [hu_eq, hv_eq] at hstep
    split_ifs at hstep <;> omega
  let T₀ := T.deleteEdges {s(u, v)}
  let S : Set (Fin N) := {x | T₀.Reachable x u}
  obtain ⟨t, hut, htv, hS_left, hS_right⟩ := noncrossing_deleteEdge_split hmin'.1 huv_adj huv_lt
  let t' : Fin N := ⟨t.val + 1, by omega⟩
  have htt' : t < t' := Nat.lt_succ_self t.val
  have ht'v : t' ≤ v := by change t.val + 1 ≤ v.val; omega
  have htS : t ∈ S := hS_left t hut le_rfl
  have ht'S : t' ∉ S := hS_right t' htt' ht'v
  have hcontra_swap : ∀ a b : Fin N, P.bipartiteGraph.Adj a b → CrossesCut S a b →
      P.edgeWeight s(a, b) < P.edgeWeight s(u, v) →
      (∀ ⦃c d : Fin N⦄, T₀.Adj c d → ¬ Interleaves c d a b) → False := by
    intro a b hab hcr hw_lt hnocross
    have hsw := tree_swap_edge hnc_tree.1 huv_adj hab hcr
    have hsw_nc := tree_swap_edge_noncrossing hnc_tree.2 hnocross
    have hopt := hmin'.2 _ ((isNonCrossingSpanningTree_iff P _).mpr ⟨hsw.1, hsw_nc⟩)
    linarith [hsw.2]
  have hwalk_first_nbr : ∀ {G : SimpleGraph (Fin N)} {a b : Fin N},
      G.Reachable a b → a ≠ b → ∃ y : Fin N, G.Adj a y := by
    intro G a b hr hne
    obtain ⟨w⟩ := hr
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ y _ h _ => exact ⟨y, h⟩
  by_cases hcol_t : P.color t ≠ P.color t'
  · refine hcontra_swap t t' ((P.bipartiteGraph_adj t t').mpr hcol_t)
      ((crossesCut_iff S t t').mpr (Or.inl ⟨htS, ht'S⟩)) ?_ ?_
    · rw [P.edgeWeight_of_le htt'.le, P.edgeWeight_of_le huv_lt.le]
      rcases lt_or_eq_of_le hut with h1 | heq
      · linarith [P.coord_strictMono h1, P.coord_strictMono.monotone ht'v]
      · have ht'v_lt : t' < v := by
          have : u.val = t.val := congrArg Fin.val heq
          change t.val + 1 < v.val; omega
        rw [heq]
        linarith [P.coord_strictMono ht'v_lt]
    · intro c d _ hinter
      rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only [min_eq_left htt'.le, max_eq_right htt'.le] at h1 h2 h3
        have : t.val < (max c d).val ∧ (max c d).val < t.val + 1 := ⟨h2, h3⟩
        omega
      · simp only [min_eq_left htt'.le, max_eq_right htt'.le] at h1 h2 h3
        have : t.val < (min c d).val ∧ (min c d).val < t.val + 1 := ⟨h1, h2⟩
        omega
  · have hcol_eq : P.color t = P.color t' := not_ne_iff.mp hcol_t
    rcases lt_or_eq_of_le hut with hut_lt | hut_eq
    · -- Case `u < t`: let `w` be the leftmost neighbor of `t` in `T₀`.
      let nbrs : Finset (Fin N) := Finset.univ.filter fun w => T₀.Adj w t
      have hnbrs_ne : nbrs.Nonempty := by
        obtain ⟨y, hy⟩ := hwalk_first_nbr htS hut_lt.ne'
        exact ⟨y, by simp [nbrs, hy.symm]⟩
      obtain ⟨w, hw_mem, hw_min⟩ := nbrs.exists_min_image id hnbrs_ne
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
      have hwS : w ∈ S := hw_mem.reachable.trans htS
      have hwu : u ≤ w := by
        by_contra hlt_wu
        exact hnc hw_mem.1 huv_adj (lt_of_not_ge hlt_wu) hut_lt htv
      have hwt : w < t := by
        by_contra hge_wt
        have htw : t < w := lt_of_le_of_ne (not_lt.mp hge_wt) hw_mem.ne'
        rcases le_or_gt w v with hwv | hvw
        · exact hS_right w htw hwv hwS
        · exact hnc huv_adj hw_mem.1.symm hut_lt htv hvw
      have hcol_wt' : P.color w ≠ P.color t' := by
        rw [← hcol_eq]; exact (P.bipartiteGraph_adj w t).mp (hTree.1 hw_mem.1)
      have hwt'_lt : w < t' := lt_trans hwt htt'
      have hw_gt_or_t'_lt : u < w ∨ t' < v := by
        by_contra hneither
        push Not at hneither
        have hwu_eq : w = u := le_antisymm hneither.1 hwu
        have ht'v_eq : t' = v := le_antisymm ht'v hneither.2
        have hchunk_t : P.chunkId t = P.chunkId v := by
          have hstep := P.chunkId_succ (k := t.val) (by omega)
          have ht_eq : (⟨t.val, by omega⟩ : Fin N) = t := rfl
          have ht'_eq : (⟨t.val + 1, by omega⟩ : Fin N) = v := Fin.ext (congrArg Fin.val ht'v_eq)
          rw [ht_eq, ht'_eq] at hstep
          have hc : P.color t = P.color v := ht'v_eq ▸ hcol_eq
          simp only [hc, ↓reduceIte, add_zero] at hstep
          exact hstep.symm
        have hut_bad : (u, t) ∈ bad := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hut_lt, hwu_eq ▸ hw_mem.1, hchunk_t ▸ huv_chunk⟩
        have hle_len := huv_min (u, t) hut_bad
        change v.val - u.val ≤ t.val - u.val at hle_len
        have : t.val < v.val := htv
        omega
      refine hcontra_swap w t' ((P.bipartiteGraph_adj w t').mpr hcol_wt')
        ((crossesCut_iff S w t').mpr (Or.inl ⟨hwS, ht'S⟩)) ?_ ?_
      · rw [P.edgeWeight_of_le hwt'_lt.le, P.edgeWeight_of_le huv_lt.le]
        rcases hw_gt_or_t'_lt with h1 | h2
        · linarith [P.coord_strictMono h1, P.coord_strictMono.monotone ht'v]
        · linarith [P.coord_strictMono.monotone hwu, P.coord_strictMono h2]
      · intro c d hcd hinter
        have hcd_ord : ∀ a b : Fin N, T₀.Adj a b → a < b →
            ¬ (a < w ∧ w < b ∧ b < t') ∧ ¬ (w < a ∧ a < t' ∧ t' < b) := by
          intro a b hab_0 hab_lt
          constructor
          · rintro ⟨haw, hwb, hbt'⟩
            have hbt : b ≤ t := by change b.val ≤ t.val; have : b.val < t.val + 1 := hbt'; omega
            rcases lt_or_eq_of_le hbt with hbt_lt | rfl
            · exact hnc hab_0.1 hw_mem.1 haw hwb hbt_lt
            · exact not_lt.mpr (hw_min a (by simp [nbrs, hab_0])) haw
          · rintro ⟨hwa, hat', ht'b⟩
            have haS : a ∈ S := hS_left a (le_trans hwu hwa.le)
              (by change a.val ≤ t.val; have : a.val < t.val + 1 := hat'; omega)
            have hbS : b ∈ S := hab_0.symm.reachable.trans haS
            rcases le_or_gt b v with hbv | hvb
            · exact hS_right b (lt_trans htt' ht'b) hbv hbS
            · exact hnc huv_adj hab_0.1 (lt_of_le_of_lt hwu hwa)
                (lt_of_lt_of_le hat' ht'v) hvb
        rcases lt_trichotomy c d with hlt_cd | rfl | hgt_cd
        · have h := hcd_ord c d hcd hlt_cd
          rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · simp only [min_eq_left hlt_cd.le, max_eq_right hlt_cd.le,
              min_eq_left hwt'_lt.le, max_eq_right hwt'_lt.le] at h1 h2 h3
            exact h.1 ⟨h1, h2, h3⟩
          · simp only [min_eq_left hlt_cd.le, max_eq_right hlt_cd.le,
              min_eq_left hwt'_lt.le, max_eq_right hwt'_lt.le] at h1 h2 h3
            exact h.2 ⟨h1, h2, h3⟩
        · exact hcd.ne rfl
        · have h := hcd_ord d c hcd.symm hgt_cd
          rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · simp only [min_eq_right hgt_cd.le, max_eq_left hgt_cd.le,
              min_eq_left hwt'_lt.le, max_eq_right hwt'_lt.le] at h1 h2 h3
            exact h.1 ⟨h1, h2, h3⟩
          · simp only [min_eq_right hgt_cd.le, max_eq_left hgt_cd.le,
              min_eq_left hwt'_lt.le, max_eq_right hwt'_lt.le] at h1 h2 h3
            exact h.2 ⟨h1, h2, h3⟩
    · -- Case `u = t`: then `t' < v`; let `w` be the rightmost neighbor of `t'` in `T₀`.
      have hut_val : u.val = t.val := congrArg Fin.val hut_eq
      have ht'v_lt : t' < v := by change t.val + 1 < v.val; omega
      have ht'_reach_v : T₀.Reachable t' v :=
        (reach_deleteEdges_or hTree.2.connected t' (a := u) (b := v)).resolve_left ht'S
      let nbrs : Finset (Fin N) := Finset.univ.filter fun w => T₀.Adj t' w
      have hnbrs_ne : nbrs.Nonempty := by
        obtain ⟨y, hy⟩ := hwalk_first_nbr ht'_reach_v ht'v_lt.ne
        exact ⟨y, by simp [nbrs, hy]⟩
      obtain ⟨w, hw_mem, hw_max⟩ := nbrs.exists_max_image id hnbrs_ne
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
      have hwS : w ∉ S := fun h => ht'S (hw_mem.reachable.trans h)
      have hwv : w ≤ v := by
        by_contra hgt_wv
        exact hnc huv_adj hw_mem.1 (hut_eq ▸ htt') ht'v_lt (lt_of_not_ge hgt_wv)
      have ht'w : t' < w := by
        by_contra hle_wt'
        have hwt' : w < t' := lt_of_le_of_ne (not_lt.mp hle_wt') hw_mem.ne'
        have hwt_le : w ≤ t := by
          change w.val ≤ t.val; have : w.val < t.val + 1 := hwt'; omega
        rcases lt_or_eq_of_le hwt_le with hwt_lt | hwt_eq
        · exact hnc hw_mem.1.symm huv_adj (hut_eq ▸ hwt_lt) (hut_eq ▸ htt') ht'v_lt
        · exact hwS (hwt_eq ▸ htS)
      have hcol_tw : P.color t ≠ P.color w := by
        rw [hcol_eq]; exact (P.bipartiteGraph_adj t' w).mp (hTree.1 hw_mem.1)
      have htw_lt : t < w := lt_trans htt' ht'w
      have hwv_lt : w < v := by
        refine lt_of_le_of_ne hwv fun heq => ?_
        have hchunk_t' : P.chunkId t' = P.chunkId t := by
          have hstep := P.chunkId_succ (k := t.val) (by omega)
          change P.chunkId t' = P.chunkId t + if P.color t = P.color t' then 0 else 1 at hstep
          simp only [hcol_eq, ↓reduceIte, add_zero] at hstep
          exact hstep
        have ht'v_bad : (t', v) ∈ bad := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ht'v_lt, heq ▸ hw_mem.1, by rw [hchunk_t', ← hut_eq]; exact huv_chunk⟩
        have hle_len := huv_min (t', v) ht'v_bad
        change v.val - u.val ≤ v.val - (t.val + 1) at hle_len
        have : t.val + 1 < v.val := ht'v_lt
        omega
      refine hcontra_swap t w ((P.bipartiteGraph_adj t w).mpr hcol_tw)
        ((crossesCut_iff S t w).mpr (Or.inl ⟨htS, hwS⟩)) ?_ ?_
      · rw [P.edgeWeight_of_le htw_lt.le, P.edgeWeight_of_le huv_lt.le, hut_eq]
        linarith [P.coord_strictMono hwv_lt]
      · intro c d hcd hinter
        have hcd_ord : ∀ a b : Fin N, T₀.Adj a b → a < b →
            ¬ (a < t ∧ t < b ∧ b < w) ∧ ¬ (t < a ∧ a < w ∧ w < b) := by
          intro a b hab_0 hab_lt
          constructor
          · rintro ⟨hat, htb, hbw⟩
            exact hnc hab_0.1 huv_adj (hut_eq ▸ hat) (hut_eq ▸ htb) (lt_trans hbw hwv_lt)
          · rintro ⟨hta, haw, hwb⟩
            have ht'a : t' ≤ a := by
              change t.val + 1 ≤ a.val; have : t.val < a.val := hta; omega
            rcases lt_or_eq_of_le ht'a with ht'a_lt | ht'a_eq
            · exact hnc hw_mem.1 hab_0.1 ht'a_lt haw hwb
            · exact not_lt.mpr (hw_max b (by simp [nbrs, ht'a_eq ▸ hab_0])) hwb
        rcases lt_trichotomy c d with hlt_cd | rfl | hgt_cd
        · have h := hcd_ord c d hcd hlt_cd
          rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · simp only [min_eq_left hlt_cd.le, max_eq_right hlt_cd.le,
              min_eq_left htw_lt.le, max_eq_right htw_lt.le] at h1 h2 h3
            exact h.1 ⟨h1, h2, h3⟩
          · simp only [min_eq_left hlt_cd.le, max_eq_right hlt_cd.le,
              min_eq_left htw_lt.le, max_eq_right htw_lt.le] at h1 h2 h3
            exact h.2 ⟨h1, h2, h3⟩
        · exact hcd.ne rfl
        · have h := hcd_ord d c hcd.symm hgt_cd
          rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · simp only [min_eq_right hgt_cd.le, max_eq_left hgt_cd.le,
              min_eq_left htw_lt.le, max_eq_right htw_lt.le] at h1 h2 h3
            exact h.1 ⟨h1, h2, h3⟩
          · simp only [min_eq_right hgt_cd.le, max_eq_left hgt_cd.le,
              min_eq_left htw_lt.le, max_eq_right htw_lt.le] at h1 h2 h3
            exact h.2 ⟨h1, h2, h3⟩

/-! ### Section 3.2 Observation 2 (`main.tex:382-384`): disproof of strict nesting & weak repair -/

/-- Counterexample configuration `R(0), B(1), B(2)` refuting the literal strict-inequality
claim of Section 3.2 Observation 2 (`main.tex:382-384`). -/
def cexStrictNestConfig : CollinearBichromatic 3 where
  coord := fun i => ![0, 1, 2] i
  coord_strictMono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  color := fun i => ![.red, .blue, .blue] i

/-- **Disproof of literal Section 3.2 Observation 2 (`main.tex:382-384`)**: On `R(0), B(1), B(2)`,
the unique minimum 1-page non-crossing spanning tree contains the two distinct arcs `(0, 1)` and
`(0, 2)` between chunks `P_0 = {0}` and `P_1 = {1, 2}`, which share their left endpoint `0` and
therefore satisfy neither `p₁ < p₂ < q₂ < q₁` nor `p₂ < p₁ < q₁ < q₂`. -/
theorem strict_nesting_counterexample_n3 :
    ∃ (P : CollinearBichromatic 3) (T : SimpleGraph (Fin 3)) (p₁ q₁ p₂ q₂ : Fin 3),
      IsMinNonCrossingSpanningTree P T ∧
      T.Adj p₁ q₁ ∧ T.Adj p₂ q₂ ∧ s(p₁, q₁) ≠ s(p₂, q₂) ∧
      P.chunkId p₁ = 0 ∧ P.chunkId p₂ = 0 ∧ P.chunkId q₁ = 1 ∧ P.chunkId q₂ = 1 ∧
      ¬ ((p₁ < p₂ ∧ p₂ < q₂ ∧ q₂ < q₁) ∨ (p₂ < p₁ ∧ p₁ < q₁ ∧ q₁ < q₂)) := by
  let P := cexStrictNestConfig
  let T := P.bipartiteGraph
  have hT_adj_iff : ∀ u v : Fin 3, T.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
    intro u v
    rw [P.bipartiteGraph_adj]
    fin_cases u <;> fin_cases v <;> simp [P, cexStrictNestConfig]
  have hT_conn : T.Connected := by
    have : Nonempty (Fin 3) := ⟨0⟩
    refine ⟨fun u v => ?_⟩
    have h01 : T.Adj 0 1 := (hT_adj_iff 0 1).mpr (by simp)
    have h02 : T.Adj 0 2 := (hT_adj_iff 0 2).mpr (by simp)
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h02.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h01.symm.reachable.trans h02.reachable
    · exact h02.symm.reachable
    · exact h02.symm.reachable.trans h01.reachable
    · exact SimpleGraph.Reachable.refl _
  have hT_edges : ∀ [Fintype T.edgeSet], T.edgeFinset = {s(0, 1), s(0, 2)} := by
    intro _
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hT_adj_iff]
      fin_cases u <;> fin_cases v <;> simp
  have hT_tree : T.IsTree := by
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT_conn, ?_⟩
    have hc : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hc, hT_edges]
    have hne : (s((0 : Fin 3), (1 : Fin 3))) ≠ s(0, 2) := by decide
    simp [hne]
  have hT_nc : IsOnePageNonCrossing P T := by
    rw [isOnePageNonCrossing_iff_ordered]
    intro u v w x huv hwx huw hwv hvx
    rw [hT_adj_iff] at huv hwx
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;> simp_all
  have hT_min : IsMinNonCrossingSpanningTree P T := by
    refine (isMinNonCrossingSpanningTree_iff P T).mpr
      ⟨(isNonCrossingSpanningTree_iff P T).mpr ⟨(isBichromaticSpanningTree_iff P T).mpr
        ⟨le_rfl, hT_tree⟩, hT_nc⟩, fun T' hT' => ?_⟩
    classical
    have hT'_bip :=
      (isBichromaticSpanningTree_iff P T').mp ((isNonCrossingSpanningTree_iff P T').mp hT').1
    have hsub : T'.edgeFinset ⊆ T.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hT'_bip.1 he
    have hc1 : Nat.card T'.edgeSet = T'.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hc2 : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hcard : T'.edgeFinset.card = T.edgeFinset.card := by
      have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp hT'_bip.2).2
      have h2 := (SimpleGraph.isTree_iff_connected_and_card.mp hT_tree).2
      omega
    have heq : T' = T := by
      have hed := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      ext u v
      rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hed,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    rw [heq]
  have hc0 : P.chunkId 0 = 0 := P.chunkId_zero (by omega)
  have hc1 : P.chunkId 1 = 1 := by
    have h := P.chunkId_succ (k := 0) (by omega)
    have hcol : P.color 0 ≠ P.color 1 := by decide
    change P.chunkId 1 = P.chunkId 0 + if P.color 0 = P.color 1 then 0 else 1 at h
    simp only [hc0, hcol, ↓reduceIte, zero_add] at h
    exact h
  have hc2 : P.chunkId 2 = 1 := by
    have h := P.chunkId_succ (k := 1) (by omega)
    have hcol : P.color 1 = P.color 2 := by decide
    change P.chunkId 2 = P.chunkId 1 + if P.color 1 = P.color 2 then 0 else 1 at h
    simp only [hc1, hcol, ↓reduceIte, add_zero] at h
    exact h
  exact ⟨P, T, 0, 1, 0, 2, hT_min, (hT_adj_iff 0 1).mpr (by simp), (hT_adj_iff 0 2).mpr (by simp),
    by decide, hc0, hc0, hc1, hc2, by simp⟩

/-- **Repaired Section 3.2 Observation 2 (`main.tex:382-384`)**: Any two arcs `(p₁, q₁)` and
`(p₂, q₂)` between consecutive monochromatic chunks `P_c` and `P_{c+1}` in a 1-page non-crossing
graph are weakly nested: `(p₁ ≤ p₂ ∧ q₂ ≤ q₁) ∨ (p₂ ≤ p₁ ∧ q₁ ≤ q₂)` (and strictly nested when
`p₁ ≠ p₂` and `q₁ ≠ q₂`). -/
theorem minNonCrossingST_weak_nesting {N : ℕ} {P : CollinearBichromatic N}
    {T : SimpleGraph (Fin N)} (hnc : IsOnePageNonCrossing P T) {c : ℕ}
    {p₁ q₁ p₂ q₂ : Fin N} (h1 : T.Adj p₁ q₁) (h2 : T.Adj p₂ q₂)
    (hp₁ : P.chunkId p₁ = c) (hp₂ : P.chunkId p₂ = c)
    (hq₁ : P.chunkId q₁ = c + 1) (hq₂ : P.chunkId q₂ = c + 1) :
    (p₁ ≤ p₂ ∧ q₂ ≤ q₁) ∨ (p₂ ≤ p₁ ∧ q₁ ≤ q₂) := by
  have hord := isOnePageNonCrossing_iff_ordered.mp hnc
  have hp1_lt_q2 : p₁ < q₂ := by
    by_contra h
    have := P.chunkId_mono (not_lt.mp h); omega
  have hp2_lt_q1 : p₂ < q₁ := by
    by_contra h
    have := P.chunkId_mono (not_lt.mp h); omega
  rcases le_total p₁ p₂ with hle | hle
  · rcases le_total q₂ q₁ with hq | hq
    · exact Or.inl ⟨hle, hq⟩
    · rcases eq_or_lt_of_le hle with rfl | hlt_p
      · exact Or.inr ⟨le_rfl, hq⟩
      · rcases eq_or_lt_of_le hq with rfl | hlt_q
        · exact Or.inl ⟨hlt_p.le, le_rfl⟩
        · exact absurd (hord h1 h2 hlt_p hp2_lt_q1 hlt_q) False.elim
  · rcases le_total q₁ q₂ with hq | hq
    · exact Or.inr ⟨hle, hq⟩
    · rcases eq_or_lt_of_le hle with rfl | hlt_p
      · exact Or.inl ⟨le_rfl, hq⟩
      · rcases eq_or_lt_of_le hq with rfl | hlt_q
        · exact Or.inr ⟨hlt_p.le, le_rfl⟩
        · exact absurd (hord h2 h1 hlt_p hp1_lt_q2 hlt_q) False.elim

/-! ### Consecutive-chunk umbrella decomposition -/

/-- A 1-page non-crossing bichromatic spanning tree whose edges only connect consecutive
monochromatic chunks (satisfied by every `IsMinNonCrossingSpanningTree` via
`minNonCrossingST_consecutive_chunks`). -/
def IsConsecutiveChunkTree {N : ℕ} (P : CollinearBichromatic N) (T : SimpleGraph (Fin N)) : Prop :=
  IsNonCrossingSpanningTree P T ∧
    ∀ ⦃u v : Fin N⦄, T.Adj u v → u < v → P.chunkId v = P.chunkId u + 1

theorem isConsecutiveChunkTree_iff {N : ℕ} (P : CollinearBichromatic N)
    (T : SimpleGraph (Fin N)) :
    IsConsecutiveChunkTree P T ↔
      IsNonCrossingSpanningTree P T ∧
        ∀ ⦃u v : Fin N⦄, T.Adj u v → u < v → P.chunkId v = P.chunkId u + 1 := Iff.rfl

theorem isConsecutiveChunkTree_of_min {N : ℕ} {P : CollinearBichromatic N}
    {T : SimpleGraph (Fin N)} (hmin : IsMinNonCrossingSpanningTree P T) :
    IsConsecutiveChunkTree P T := by
  refine (isConsecutiveChunkTree_iff P T).mpr
    ⟨((isMinNonCrossingSpanningTree_iff P T).mp hmin).1, fun u v huv hlt => ?_⟩
  rcases minNonCrossingST_consecutive_chunks hmin huv with h | h
  · exact h
  · have := P.chunkId_mono hlt.le; omega

/-- **Umbrella Decomposition**: Every consecutive-chunk 1-page non-crossing spanning tree `T`
admits a unique sequence of umbrella vertices `s : Fin (m + 1) → Fin N` with `s 0 = 0`,
`s m = N - 1`, `P.chunkId (s c) = c`, `T.Adj (s c) (s (c + 1))`, and every edge `(u, v)` (`u < v`)
of `T` lying inside `[s c, s (c + 1)]` for `c = P.chunkId u`. -/
theorem nonCrossingST_umbrella_decomp {N : ℕ} {P : CollinearBichromatic N}
    {T : SimpleGraph (Fin N)} (hboth : P.HasBothColors) (hT : IsConsecutiveChunkTree P T) :
    ∃ (hN : 0 < N) (s : Fin (P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ + 1) → Fin N),
      s ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, hN⟩ ∧
      s ⟨P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, Nat.lt_succ_self _⟩ =
        ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ∧
      (∀ c, P.chunkId (s c) = c.val) ∧
      (∀ (c : ℕ) (hc : c < P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩),
        T.Adj (s ⟨c, by omega⟩) (s ⟨c + 1, by omega⟩)) ∧
      (∀ ⦃u v : Fin N⦄, T.Adj u v → u < v →
        ∃ (c : ℕ) (hc : c < P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩),
          P.chunkId u = c ∧ P.chunkId v = c + 1 ∧
          s ⟨c, by omega⟩ ≤ u ∧ v ≤ s ⟨c + 1, by omega⟩) := by
  classical
  obtain ⟨hN, hm_pos⟩ := hasBothColors_pos_and_chunkId_last hboth
  let m := P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hT' := (isConsecutiveChunkTree_iff P T).mp hT
  have hnc_tree := (isNonCrossingSpanningTree_iff P T).mp hT'.1
  have hTree := (isBichromaticSpanningTree_iff P T).mp hnc_tree.1
  have hord := isOnePageNonCrossing_iff_ordered.mp hnc_tree.2
  have hchunk_le : ∀ x : Fin N, P.chunkId x ≤ m :=
    fun x => P.chunkId_mono (by change x.val ≤ N - 1; omega)
  -- For each `c < m`, `E c` is the nonempty set of edges between chunks `c` and `c + 1`.
  let E : ℕ → Finset (Fin N × Fin N) := fun c =>
    Finset.univ.filter fun e => T.Adj e.1 e.2 ∧ P.chunkId e.1 = c ∧ P.chunkId e.2 = c + 1
  have hE_ne : ∀ c, c < m → (E c).Nonempty := by
    intro c hc
    obtain ⟨w⟩ := hTree.2.connected ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    let S : Set (Fin N) := {x | P.chunkId x ≤ c}
    have h0S : (⟨0, hN⟩ : Fin N) ∈ S := by simp [S, P.chunkId_zero hN]
    have hNS : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N) ∉ S := by
      change ¬ m ≤ c; omega
    obtain ⟨a, b, _, hab, hcr⟩ := walk_exists_crossesCut w h0S hNS
    have hca_cb : ∀ x y : Fin N, T.Adj x y → P.chunkId x ≤ c → ¬ P.chunkId y ≤ c →
        P.chunkId x = c ∧ P.chunkId y = c + 1 := by
      intro x y hxy hx hy
      have hlt : x < y := by
        by_contra h; have := P.chunkId_mono (not_lt.mp h); omega
      have hsucc := hT'.2 hxy hlt
      omega
    rcases (crossesCut_iff S a b).mp hcr with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · obtain ⟨h1, h2⟩ := hca_cb a b hab ha hb
      exact ⟨(a, b), by simp [E, hab, h1, h2]⟩
    · obtain ⟨h1, h2⟩ := hca_cb b a hab.symm hb ha
      exact ⟨(b, a), by simp [E, hab.symm, h1, h2]⟩
  -- Each `E c` has a unique outermost edge `(a_c, b_c)` maximizing `b.val - a.val`.
  have houter : ∀ c, c < m → ∃ e ∈ E c, ∀ e' ∈ E c, e.1 ≤ e'.1 ∧ e'.2 ≤ e.2 := by
    intro c hc
    obtain ⟨e, he_mem, he_max⟩ := (E c).exists_max_image (fun p => p.2.val - p.1.val) (hE_ne c hc)
    refine ⟨e, he_mem, fun e' he' => ?_⟩
    have hlen := he_max e' he'
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he_mem he'
    have hnest := minNonCrossingST_weak_nesting hnc_tree.2 he_mem.1 he'.1 he_mem.2.1 he'.2.1
      he_mem.2.2 he'.2.2
    rcases hnest with h | h
    · exact h
    · have hlt1 : e.1 < e.2 := by by_contra hh; have := P.chunkId_mono (not_lt.mp hh); omega
      have hlt2 : e'.1 < e'.2 := by by_contra hh; have := P.chunkId_mono (not_lt.mp hh); omega
      have h1 : e.1.val = e'.1.val := by
        have : e'.1.val ≤ e.1.val := h.1
        have : e.2.val ≤ e'.2.val := h.2
        have : e.1.val < e.2.val := hlt1
        have : e'.1.val < e'.2.val := hlt2
        omega
      have h2 : e.2.val = e'.2.val := by
        have : e'.1.val ≤ e.1.val := h.1
        have : e.2.val ≤ e'.2.val := h.2
        have : e.1.val < e.2.val := hlt1
        have : e'.1.val < e'.2.val := hlt2
        omega
      exact ⟨Fin.ext h1 ▸ le_rfl, Fin.ext h2.symm ▸ le_rfl⟩
  choose outer houter_mem houter_dom using houter
  have hwalk_nbr : ∀ {a b : Fin N}, T.Reachable a b → a ≠ b → ∃ y : Fin N, T.Adj a y := by
    intro a b hr hne
    obtain ⟨w⟩ := hr
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ y _ h _ => exact ⟨y, h⟩
  have hfirst : (outer 0 hm_pos).1 = ⟨0, hN⟩ := by
    have h0_mem := houter_mem 0 hm_pos
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at h0_mem
    by_contra hne
    have h0_pos : (⟨0, hN⟩ : Fin N) < (outer 0 hm_pos).1 :=
      lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hne)
    obtain ⟨y, h0y⟩ := hwalk_nbr (hTree.2.connected ⟨0, hN⟩ (outer 0 hm_pos).1) h0_pos.ne
    have h0y_lt : (⟨0, hN⟩ : Fin N) < y := lt_of_le_of_ne (Nat.zero_le _) h0y.ne
    have hy_c : P.chunkId y = 1 := by
      have := hT'.2 h0y h0y_lt; rw [P.chunkId_zero hN] at this; exact this
    have hdom := (houter_dom 0 hm_pos (⟨0, hN⟩, y)
      (by simp [E, h0y, P.chunkId_zero hN, hy_c])).1
    exact not_lt.mpr hdom h0_pos
  have hlast : (outer (m - 1) (by omega)).2 = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    let lastV : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hl_mem := houter_mem (m - 1) (by omega)
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hl_mem
    by_contra hne
    have hl_lt : (outer (m - 1) (by omega)).2 < lastV :=
      lt_of_le_of_ne (by change _ ≤ N - 1; omega) hne
    obtain ⟨y, hly⟩ := hwalk_nbr (hTree.2.connected lastV (outer (m - 1) (by omega)).2) hl_lt.ne'
    have hyl_lt : y < lastV := lt_of_le_of_ne (by change _ ≤ N - 1; omega) hly.ne'
    have hy_c : P.chunkId y = m - 1 := by
      have := hT'.2 hly.symm hyl_lt
      have hm_eq : P.chunkId lastV = m := rfl
      omega
    have hdom := (houter_dom (m - 1) (by omega) (y, lastV)
      (by simp [E, hly.symm, hy_c,
        show P.chunkId lastV = m - 1 + 1 by change m = m - 1 + 1; omega])).2
    exact not_lt.mpr hdom hl_lt
  have hlink : ∀ (c : ℕ) (hc : c + 1 < m),
      (outer c (by omega)).2 = (outer (c + 1) hc).1 := by
    intro c hc
    have h1 := houter_mem c (by omega)
    have h2 := houter_mem (c + 1) hc
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_trichotomy (outer c (by omega)).2 (outer (c + 1) hc).1 with hlt | heq | hgt
    · exfalso
      let cut : Set (Fin N) := {x | x ≤ (outer c (by omega)).2}
      obtain ⟨w⟩ := hTree.2.connected (outer c (by omega)).2 (outer (c + 1) hc).1
      have hmem_cut : (outer c (by omega)).2 ∈ cut := by simp [cut]
      have hnot_cut : (outer (c + 1) hc).1 ∉ cut := not_le.mpr hlt
      obtain ⟨a, b, _, hab, hcr⟩ := walk_exists_crossesCut w hmem_cut hnot_cut
      have hcheck : ∀ x y : Fin N, T.Adj x y → x ≤ (outer c (by omega)).2 →
          (outer c (by omega)).2 < y → False := by
        intro x y hxy hx hy
        have hlt_xy : x < y := lt_of_le_of_lt hx hy
        have hsucc := hT'.2 hxy hlt_xy
        have hx_c : P.chunkId x ≤ c + 1 := by
          have := P.chunkId_mono hx; rw [h1.2.2] at this; exact this
        have hy_c : c + 1 ≤ P.chunkId y := by
          have := P.chunkId_mono hy.le; rw [h1.2.2] at this; exact this
        rcases eq_or_lt_of_le hx_c with hxc | hxc
        · have hdom := (houter_dom (c + 1) hc (x, y) (by simp [E, hxy, hxc, hsucc])).1
          exact not_le.mpr hlt (le_trans hdom hx)
        · have hxc' : P.chunkId x = c := by omega
          have hdom := (houter_dom c (by omega) (x, y) (by simp [E, hxy, hxc', hsucc])).2
          exact not_lt.mpr hdom hy
      rcases (crossesCut_iff cut a b).mp hcr with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact hcheck a b hab ha (not_le.mp hb)
      · exact hcheck b a hab.symm hb (not_le.mp ha)
    · exact heq
    · exfalso
      have ha1_lt : (outer c (by omega)).1 < (outer (c + 1) hc).1 := by
        by_contra h; have := P.chunkId_mono (not_lt.mp h); omega
      have hb1_lt : (outer c (by omega)).2 < (outer (c + 1) hc).2 := by
        by_contra h; have := P.chunkId_mono (not_lt.mp h); omega
      exact hord h1.1 h2.1 ha1_lt hgt hb1_lt
  have houter_congr : ∀ {a b : ℕ} (ha : a < m) (hb : b < m), a = b → outer a ha = outer b hb := by
    rintro a _ ha _ rfl; rfl
  have hm_pos' : 1 ≤ m := hm_pos
  let s : Fin (m + 1) → Fin N := fun c =>
    if hc : c.val < m then (outer c.val hc).1 else ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  refine ⟨hN, s, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s]
    have h0m : (0 : ℕ) < m := by omega
    simp only [h0m, ↓reduceDIte]
    exact hfirst
  · dsimp only [s]
    have hnotm : ¬ m < m := lt_irrefl m
    simp only [show P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = m from rfl, hnotm, ↓reduceDIte]
  · intro c
    dsimp only [s]
    split_ifs with hc
    · have hm := houter_mem c.val hc
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.2.1
    · have : c.val = m := by omega
      rw [this]
  · intro c hc
    have hmem := houter_mem c hc
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hcm : c < m := hc
    have hs1 : s ⟨c, by omega⟩ = (outer c hc).1 := by
      dsimp only [s]; simp only [hcm, ↓reduceDIte]
    have hs2 : s ⟨c + 1, by omega⟩ = (outer c hc).2 := by
      dsimp only [s]
      split_ifs with hc1
      · exact (hlink c hc1).symm
      · have hcm' : c = m - 1 := by omega
        rw [houter_congr hc (by omega) hcm', hlast]
    rw [hs1, hs2]
    exact hmem.1
  · intro u v huv hlt
    have hsucc := hT'.2 huv hlt
    have hcu_lt : P.chunkId u < m := by have := hchunk_le v; omega
    have hdom := houter_dom (P.chunkId u) hcu_lt (u, v) (by simp [E, huv, hsucc])
    have hs1 : s ⟨P.chunkId u, by omega⟩ = (outer (P.chunkId u) hcu_lt).1 := by
      dsimp only [s]; simp only [hcu_lt, ↓reduceDIte]
    have hs2 : s ⟨P.chunkId u + 1, by omega⟩ = (outer (P.chunkId u) hcu_lt).2 := by
      dsimp only [s]
      split_ifs with hc1
      · exact (hlink (P.chunkId u) hc1).symm
      · have hcm : P.chunkId u = m - 1 := by omega
        rw [houter_congr hcu_lt (by omega) hcm, hlast]
    exact ⟨P.chunkId u, hcu_lt, rfl, hsucc, hs1 ▸ hdom.1, hs2 ▸ hdom.2⟩

end

end Papers.arxiv_1911_08924
