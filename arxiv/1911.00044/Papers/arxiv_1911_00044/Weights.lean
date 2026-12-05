module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Baier, Thomas Büchler, Enno Ohlebusch,
   Pascal Weber, "Edge minimization in de Bruijn graphs", arXiv:1911.00044,
   https://arxiv.org/abs/1911.00044. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_00044.RotationTrie
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Rotate

/-!
# Node Weights, Edge Reduction, and Lemmas 2–5 (`arXiv:1911.00044`)

This module proves Lemmas 2–5 and the level lower bounds of Baier, Büchler, Ohlebusch, and Weber,
*Edge minimization in de Bruijn graphs* (`arXiv:1911.00044`):

* `predecessors_eq_image_weinerChars`, `successors_eq_image_rtChildren`: graph neighborhoods in
  `G_k(S)` via Weiner links and trie children.
* `lem_key` and `lem_key_exists`: Lemma 2 (`main.tex:480-503`) — fusibility characterized via
  unique Weiner links whose targets have no siblings.
* `lem_sumOfWeights`: Lemma 3 (`main.tex:516-528`) — `m_k = ∑_{φ ∈ RT_k(S)} w_k(φ)`.
* `lem_WLs`: Lemma 4 (`main.tex:551-565`) — unique threshold node with a unique Weiner link on
  every root-to-leaf path.
* `lem_oneChild`: Lemma 5 (`main.tex:567-585`) — weight inheritance for single children.
* `card_rtLevel_le_reducedEdgeCount`, `card_rtLevel_succ_le_reducedEdgeCount`,
  `reducedEdgeCount_length`: lower bounds used for early termination (`main.tex:831-840`).
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler List

variable {α : Type*} [LinearOrder α]

/-! ## Neighborhoods in `G_k(S)` and Lemma 2 (`lem-key`) -/

/-- For `1 ≤ k < |S|` and `y ∈ RT_k(S)`, the predecessors of `y` in `G_k(S)` are precisely
`{ rtParent (c :: y) | c ∈ weinerChars S y }`. -/
theorem predecessors_eq_image_weinerChars {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) {y : List α} (hy : y ∈ rtLevel S k) :
    (deBruijnGraph S k).predecessors y =
      (weinerChars S y).image (fun c => rtParent (c :: y)) := by
  have hy_len : y.length = k := length_of_mem_rtLevel (by omega) hy
  have hy_lt : y.length < S.length := by omega
  have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hyN := mem_rtNodes_of_mem_rtLevel (by omega) hy
  ext x
  rw [DirectedMultigraph.mem_predecessors, deBruijnGraph_edges, Finset.mem_image]
  constructor
  · intro hmem
    have hcnt_pos : 0 < (dbgEdges S k).count (x, y) := Multiset.count_pos.mpr hmem
    obtain ⟨i, hi, heq⟩ := mem_dbgEdges_iff.mp hmem
    have hx_len : x.length = k := by
      rw [← (Prod.mk.inj heq).1, List.length_take, length_cyclicSlice (by omega) (by omega)]
      omega
    have hx_ne : x ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨c, t, hx_cons⟩ := List.exists_cons_of_ne_nil hx_ne
    have hxc : x.head? = some c := by rw [hx_cons, List.head?_cons]
    obtain ⟨v, hwl, rfl, rfl, _⟩ :=
      (lem_edgeWL hS hk1 hkn hx_len hy_len hxc hcnt_pos).mp rfl
    have hvN : c :: y ∈ rtNodes S := (isWeinerLink_iff.mp hwl).2.1
    refine ⟨c, ?_, rfl⟩
    obtain ⟨r, hr, htake, hlast⟩ := (cons_mem_rtNodes_iff_exists_leaf hy_lt c).mp hvN
    exact (mem_weinerChars_iff_exists_leaf hS hyN c).mpr ⟨r, hr, htake, hlast⟩
  · rintro ⟨c, hc, rfl⟩
    have hvN : c :: y ∈ rtNodes S := by
      have := (mem_weinerChars_iff.mp hc).2
      rwa [weinerTarget_of_lt hy_lt] at this
    have hm_pos : 0 < leafCountWithLastChar S y c := by
      rw [leafCountWithLastChar_eq_rtSize_cons hy_lt c]
      exact rtSize_pos hvN
    have hx_len : (rtParent (c :: y)).length = k := by
      rw [length_rtParent, List.length_cons, hy_len, Nat.add_sub_cancel]
    have hx_head : (rtParent (c :: y)).head? = some c := head?_rtParent_cons c hy_ne
    have hcnt := (lem_edgeWL hS hk1 hkn hx_len hy_len hx_head hm_pos).mpr
      ⟨c :: y, isWeinerLink_iff.mpr ⟨hyN, hvN, (weinerTarget_of_lt hy_lt c).symm⟩, rfl, rfl, rfl⟩
    exact Multiset.count_pos.mp (by omega)

/-- For `k < |S|` and `x ∈ RT_k(S)`, the successors of `x` in `G_k(S)` are precisely
`{ v.drop 1 | v ∈ rtChildren S x }`. -/
theorem successors_eq_image_rtChildren {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) {x : List α} (hx : x ∈ rtLevel S k) :
    (deBruijnGraph S k).successors x = (rtChildren S x).image (·.drop 1) := by
  have hx_len : x.length = k := length_of_mem_rtLevel (by omega) hx
  ext y
  rw [DirectedMultigraph.mem_successors, deBruijnGraph_edges, Finset.mem_image]
  constructor
  · intro hmem
    obtain ⟨i, hi, heq⟩ := mem_dbgEdges_iff.mp hmem
    let z := cyclicSlice S k i (k + 1)
    have hz_rot : z = (S.rotate i).take (k + 1) :=
      cyclicSlice_eq_take_rotate hi (by omega) (by omega) (by omega)
    have hz_lvl : z ∈ rtLevel S (k + 1) :=
      mem_rtLevel_iff.mpr ⟨S.rotate i, rotate_mem_bwtMatrix hS i, hz_rot.symm⟩
    have hpre : x <+: z := by
      rw [← (Prod.mk.inj heq).1]
      exact List.take_prefix k z
    refine ⟨z, mem_rtChildren_iff.mpr ⟨by rwa [hx_len], hpre⟩, (Prod.mk.inj heq).2⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_rtChildren_iff, hx_len] at hz
    obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hz.1
    obtain ⟨i, hi, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
    have hz_eq : (S.rotate i).take (k + 1) = cyclicSlice S k i (k + 1) :=
      (cyclicSlice_eq_take_rotate hi (by omega) (by omega) (by omega)).symm
    have htake : (cyclicSlice S k i (k + 1)).take k = x := by
      rw [← hz_eq]
      obtain ⟨t, ht⟩ := hz.2
      have h1 := congrArg (·.take x.length) ht
      rw [List.take_left, hx_len] at h1
      exact h1.symm
    exact mem_dbgEdges_iff.mpr ⟨i, hi, by rw [htake, hz_eq]⟩

omit [LinearOrder α] in
/-- The map `c ↦ rtParent (c :: y)` is injective on `α` when `y ≠ []`. -/
theorem rtParent_cons_injective {y : List α} (hy : y ≠ []) :
    Function.Injective (fun c : α => rtParent (c :: y)) := by
  intro c₁ c₂ h
  dsimp only at h
  rw [rtParent_cons_of_ne_nil c₁ hy, rtParent_cons_of_ne_nil c₂ hy] at h
  exact (List.cons.inj h).1

/-- The map `v ↦ v.drop 1` is injective on `rtChildren S x` when `x ≠ []`. -/
theorem drop_one_injOn_rtChildren {S : List α} {k : ℕ} {x : List α}
    (hk1 : 1 ≤ k) (hkn : k < S.length) (hx : x ∈ rtLevel S k) :
    Set.InjOn (·.drop 1) (rtChildren S x : Set (List α)) := by
  intro v₁ hv₁ v₂ hv₂ heq
  have hx_len : x.length = k := length_of_mem_rtLevel (by omega) hx
  rw [Finset.mem_coe, mem_rtChildren_iff, hx_len] at hv₁ hv₂
  obtain ⟨t₁, rfl⟩ := hv₁.2
  obtain ⟨t₂, rfl⟩ := hv₂.2
  cases x with
  | nil => simp at hx_len; omega
  | cons a xs =>
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero] at heq
    simp only [List.cons_append, heq]

/-- **Lemma 2 (`lem-key`, `main.tex:480-503`)**:
For `1 ≤ k < |S|` and `y ∈ RT_k(S)` with `c ∈ α`, `y` has unique Weiner link `(y, c :: y, c)` and
`c :: y` has no siblings in `RT(S)` if and only if `x = rtParent (c :: y)` is the unique
predecessor of `y` and `y` is the unique successor of `x` in `G_k(S)` (i.e. `(x, y)` is fusible). -/
theorem lem_key {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) {y : List α} (hy : y ∈ rtLevel S k) (c : α) :
    (weinerChars S y = {c} ∧ ¬ rtHasSiblings S (c :: y)) ↔
      (deBruijnGraph S k).IsFusibleEdge (rtParent (c :: y)) y := by
  have hy_len : y.length = k := length_of_mem_rtLevel (by omega) hy
  have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hy_lt : y.length < S.length := by omega
  have hpred := predecessors_eq_image_weinerChars hS hk1 hkn hy
  rw [DirectedMultigraph.isFusibleEdge_iff_eq, hpred]
  constructor
  · rintro ⟨hwl, hnosib⟩
    have hc : c ∈ weinerChars S y := by rw [hwl]; exact Finset.mem_singleton_self c
    have hcy_lvl : c :: y ∈ rtLevel S (k + 1) := by
      have hmem := (mem_weinerChars_iff.mp hc).2
      rw [weinerTarget_of_lt hy_lt] at hmem
      simpa [hy_len] using mem_rtLevel_of_mem_rtNodes hmem
    have hx_lvl : rtParent (c :: y) ∈ rtLevel S k := rtParent_mem_rtLevel (by omega) hcy_lvl
    have hsucc := successors_eq_image_rtChildren hS hkn hx_lvl
    have hchild_mem := mem_rtChildren_rtParent (by omega) hcy_lvl
    have hchild_card : (rtChildren S (rtParent (c :: y))).card = 1 := by
      rw [rtHasSiblings_iff] at hnosib
      have hpos := Finset.card_pos.mpr ⟨c :: y, hchild_mem⟩
      omega
    have hchild_eq : rtChildren S (rtParent (c :: y)) = {c :: y} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hchild_card
      have : c :: y = w := Finset.mem_singleton.mp (hw ▸ hchild_mem)
      rwa [← this] at hw
    have hedge : (rtParent (c :: y), y) ∈ (deBruijnGraph S k).edges := by
      rw [← DirectedMultigraph.mem_predecessors, hpred, hwl, Finset.image_singleton]
      exact Finset.mem_singleton_self _
    refine ⟨hedge, ?_, ?_⟩
    · rw [hsucc, hchild_eq, Finset.image_singleton]; rfl
    · rw [hwl, Finset.image_singleton]
  · rintro ⟨_, hsucc, hpred_eq⟩
    have hwl : weinerChars S y = {c} := by
      ext d
      rw [Finset.mem_singleton]
      constructor
      · intro hd
        have : rtParent (d :: y) ∈ (weinerChars S y).image (fun a => rtParent (a :: y)) :=
          Finset.mem_image_of_mem _ hd
        rw [hpred_eq, Finset.mem_singleton] at this
        exact rtParent_cons_injective hy_ne this
      · intro hdc
        subst hdc
        have : rtParent (d :: y) ∈ (weinerChars S y).image (fun a => rtParent (a :: y)) := by
          rw [hpred_eq]; exact Finset.mem_singleton_self _
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp this
        rwa [rtParent_cons_injective hy_ne haeq] at ha
    have hc : c ∈ weinerChars S y := by rw [hwl]; exact Finset.mem_singleton_self c
    have hcy_lvl : c :: y ∈ rtLevel S (k + 1) := by
      have hmem := (mem_weinerChars_iff.mp hc).2
      rw [weinerTarget_of_lt hy_lt] at hmem
      simpa [hy_len] using mem_rtLevel_of_mem_rtNodes hmem
    have hx_lvl : rtParent (c :: y) ∈ rtLevel S k := rtParent_mem_rtLevel (by omega) hcy_lvl
    have hsucc_img := successors_eq_image_rtChildren hS hkn hx_lvl
    rw [hsucc_img] at hsucc
    have hcard : (rtChildren S (rtParent (c :: y))).card = 1 := by
      rw [← Finset.card_image_of_injOn (drop_one_injOn_rtChildren hk1 hkn hx_lvl), hsucc,
        Finset.card_singleton]
    refine ⟨hwl, ?_⟩
    rw [rtHasSiblings_iff]
    omega

/-- Existential form of Lemma 2 (`lem-key`): a node `y ∈ RT_k(S)` (`1 ≤ k < |S|`) has weight `1`
via a unique Weiner link with sibling-free target iff `y` has a fusible incoming edge in
`G_k(S)`. -/
theorem lem_key_exists {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) {y : List α} (hy : y ∈ rtLevel S k) :
    (∃ c ∈ weinerChars S y, HasUniqueWeinerLink S y ∧ ¬ rtHasSiblings S (weinerTarget S y c)) ↔
      ∃ x, (deBruijnGraph S k).IsFusibleEdge x y := by
  have hy_lt : y.length < S.length := by rw [length_of_mem_rtLevel (by omega) hy]; omega
  constructor
  · rintro ⟨c, hc, huniq, hnosib⟩
    rw [weinerTarget_of_lt hy_lt] at hnosib
    have hwl : weinerChars S y = {c} := by
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff S y).mp huniq)
      have hcd : c = d := Finset.mem_singleton.mp (hd ▸ hc)
      rwa [← hcd] at hd
    exact ⟨rtParent (c :: y), (lem_key hS hk1 hkn hy c).mp ⟨hwl, hnosib⟩⟩
  · rintro ⟨x, hfus⟩
    have hpred := predecessors_eq_image_weinerChars hS hk1 hkn hy
    have hfus' := (DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp hfus
    have hx_mem : x ∈ (deBruijnGraph S k).predecessors y :=
      DirectedMultigraph.mem_predecessors.mpr hfus'.1
    rw [hpred, Finset.mem_image] at hx_mem
    obtain ⟨c, hc, rfl⟩ := hx_mem
    obtain ⟨hwl, hnosib⟩ := (lem_key hS hk1 hkn hy c).mpr hfus
    refine ⟨c, hc, (hasUniqueWeinerLink_iff S y).mpr (by rw [hwl, Finset.card_singleton]), ?_⟩
    rwa [weinerTarget_of_lt hy_lt]

/-! ## Lemma 3 (`lem-sumOfWeights`) -/

private theorem multiset_sum_count_filter_snd {V : Type*} [DecidableEq V]
    (M : Multiset (V × V)) (y : V) :
    ∑ x ∈ (M.toFinset.filter fun e => e.2 = y).image Prod.fst, M.count (x, y) =
      (M.filter fun e => e.2 = y).card := by
  rw [Finset.sum_image]
  · have hcongr : ∑ e ∈ M.toFinset.filter (fun e => e.2 = y), M.count (e.1, y) =
        ∑ e ∈ M.toFinset.filter (fun e => e.2 = y), (M.filter fun e' => e'.2 = y).count e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hey : e.2 = y := (Finset.mem_filter.mp he).2
      rw [Multiset.count_filter_of_pos (p := fun e' : V × V => e'.2 = y) hey]
      cases e; simp only at hey; subst hey; rfl
    rw [hcongr]
    have htoFin : (M.filter fun e => e.2 = y).toFinset = M.toFinset.filter (fun e => e.2 = y) := by
      ext e; simp
    rw [← htoFin, Multiset.toFinset_sum_count_eq]
  · intro e₁ he₁ e₂ he₂ hfst
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    exact Prod.ext hfst (h1.trans h2.symm)

/-- Incoming edge count to a node `y ∈ RT_k(S)` in `G_k(S)` equals `rtSize S y`. -/
theorem sum_inEdgeCount_eq_rtSize {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) {y : List α} (hy : y ∈ rtLevel S k) :
    ∑ x ∈ (deBruijnGraph S k).predecessors y, (dbgEdges S k).count (x, y) = rtSize S y := by
  have hy_len : y.length = k := length_of_mem_rtLevel hkn hy
  have h1 := multiset_sum_count_filter_snd (dbgEdges S k) y
  have hpred_eq : (deBruijnGraph S k).predecessors y =
      ((dbgEdges S k).toFinset.filter fun e => e.2 = y).image Prod.fst := by
    ext x
    simp only [DirectedMultigraph.mem_predecessors, deBruijnGraph_edges, Finset.mem_image,
      Finset.mem_filter, Multiset.mem_toFinset, Prod.exists]
    exact ⟨fun h => ⟨x, y, ⟨h, rfl⟩, rfl⟩,
      fun ⟨a, b, ⟨hab, hb⟩, ha⟩ => by subst ha; subst hb; exact hab⟩
  rw [hpred_eq, h1, card_dbgEdges_filter_snd hk1 hkn y]
  have hperm_rot : ((List.range S.length).map fun i => S.rotate ((i + 1) % S.length)) ~
      S.cyclicPermutations := by
    rw [cyclicPermutations_eq_map_rotate hS.ne_nil]
    have hmap : ((List.range S.length).map fun i => S.rotate ((i + 1) % S.length)) =
        ((List.range S.length).map (S.rotate ·)).rotate 1 := by
      apply List.ext_getElem (by simp)
      intro j hj _
      rw [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_map,
        List.length_range]
    rw [hmap]
    exact List.rotate_perm _ 1
  have hperm_bwt : ((List.range S.length).map fun i => S.rotate ((i + 1) % S.length)) ~
      bwtMatrix S := hperm_rot.trans (bwtMatrix_perm S).symm
  have hmap_comp : ((List.range S.length).map fun i => (S.rotate ((i + 1) % S.length)).take k) =
      ((List.range S.length).map fun i => S.rotate ((i + 1) % S.length)).map (·.take k) := by
    rw [List.map_map]; rfl
  rw [hmap_comp, (hperm_bwt.map (·.take k)).countP_eq, List.countP_map, rtSize_eq_countP_bwtMatrix,
    hy_len]
  rfl

/-- Every node at level `|S|` is a leaf of size `1`. -/
theorem rtSize_eq_one_of_length_eq {S : List α} (hS : IsNullTerminated S) {y : List α}
    (hy : y ∈ rtLevel S S.length) :
    rtSize S y = 1 := by
  obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hy
  have hlen : r.length = S.length := length_of_mem_bwtMatrix hr
  rw [rtSize_eq_countP_bwtMatrix, List.take_of_length_le hlen.le, hlen]
  have hcongr : (bwtMatrix S).countP (fun x => decide (x.take S.length = r)) =
      (bwtMatrix S).countP (fun x => decide (x = r)) := by
    refine List.countP_congr fun x hx => ?_
    rw [List.take_of_length_le (length_of_mem_bwtMatrix hx).le]
  rw [hcongr]
  have hcnt : (bwtMatrix S).count r = 1 := by
    rw [List.Nodup.count (bwtMatrix_nodup hS), ite_eq_left_iff.mpr fun hn => absurd hr hn]
  rw [List.count_eq_countP] at hcnt
  rw [← hcnt]
  refine List.countP_congr fun x _ => ?_
  simp only [beq_iff_eq, decide_eq_true_eq]

/-- **Lemma 3 (`lem-sumOfWeights`, `main.tex:516-528`)**:
For every `1 ≤ k ≤ |S|`, the number of edges `m_k` in the edge-reduced de Bruijn graph `G̃_k(S)`
equals the sum of weights `∑_{φ ∈ RT_k(S)} w_k(φ)`. -/
theorem lem_sumOfWeights {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    reducedEdgeCount S k = ∑ u ∈ rtLevel S k, nodeWeight S u := by
  rw [reducedEdgeCount_eq_sum]
  have hpart : (deBruijnGraph S k).edges.toFinset =
      (rtLevel S k).biUnion fun y =>
        ((deBruijnGraph S k).predecessors y).image fun x => (x, y) := by
    ext ⟨x, y⟩
    simp only [Multiset.mem_toFinset, deBruijnGraph_edges, Finset.mem_biUnion, Finset.mem_image,
      DirectedMultigraph.mem_predecessors, Prod.mk.injEq]
    constructor
    · intro hxy
      obtain ⟨i, hi, heq⟩ := mem_dbgEdges_iff.mp hxy
      have hy_mem : y ∈ rtLevel S k := by
        rw [← (Prod.mk.inj heq).2, cyclicSlice_drop_one_eq_take_rotate hk1 hkn hi]
        exact mem_rtLevel_iff.mpr ⟨S.rotate ((i + 1) % S.length), rotate_mem_bwtMatrix hS _, rfl⟩
      exact ⟨y, hy_mem, x, hxy, rfl, rfl⟩
    · rintro ⟨y', _, x', hxy', rfl, rfl⟩
      exact hxy'
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_image (by intro x₁ _ x₂ _ h; exact (Prod.mk.inj h).1)]
    rcases lt_or_eq_of_le hkn with hlt | rfl
    · by_cases hfus : ∃ x, (deBruijnGraph S k).IsFusibleEdge x y
      · obtain ⟨x, hx⟩ := hfus
        have hpred : (deBruijnGraph S k).predecessors y = {x} :=
          ((DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp hx).2.2
        rw [hpred, Finset.sum_singleton, ite_eq_left_iff.mpr fun hn => absurd hx hn]
        obtain ⟨c, hc, huniq, hnosib⟩ := (lem_key_exists hS hk1 hlt hy).mpr ⟨x, hx⟩
        exact (nodeWeight_eq_one_of_unique hc huniq hnosib).symm
      · have hnot : ∀ x ∈ (deBruijnGraph S k).predecessors y,
            ¬ (deBruijnGraph S k).IsFusibleEdge x y := fun x _ h => hfus ⟨x, h⟩
        have hsum_eq : ∑ x ∈ (deBruijnGraph S k).predecessors y,
            (if (deBruijnGraph S k).IsFusibleEdge x y then 1 else (dbgEdges S k).count (x, y)) =
            ∑ x ∈ (deBruijnGraph S k).predecessors y, (dbgEdges S k).count (x, y) :=
          Finset.sum_congr rfl fun x hx => ite_eq_right_iff.mpr fun h => absurd h (hnot x hx)
        rw [deBruijnGraph_edges, hsum_eq, sum_inEdgeCount_eq_rtSize hS hk1 hkn hy]
        have hnot_wl : ¬ ∃ c ∈ weinerChars S y,
            HasUniqueWeinerLink S y ∧ ¬ rtHasSiblings S (weinerTarget S y c) :=
          mt (lem_key_exists hS hk1 hlt hy).mp hfus
        exact (nodeWeight_eq_rtSize_of_not hnot_wl).symm
    · have hsz1 : rtSize S y = 1 := rtSize_eq_one_of_length_eq hS hy
      have hin1 : ∑ x ∈ (deBruijnGraph S S.length).predecessors y,
          (dbgEdges S S.length).count (x, y) = 1 := by
        rw [sum_inEdgeCount_eq_rtSize hS hk1 le_rfl hy, hsz1]
      have hpred_card : ((deBruijnGraph S S.length).predecessors y).card = 1 := by
        have hge : ((deBruijnGraph S S.length).predecessors y).card ≤ 1 := by
          calc ((deBruijnGraph S S.length).predecessors y).card
              = ∑ _x ∈ (deBruijnGraph S S.length).predecessors y, 1 := by simp
            _ ≤ ∑ x ∈ (deBruijnGraph S S.length).predecessors y,
                  (dbgEdges S S.length).count (x, y) := Finset.sum_le_sum fun x hx =>
                    Multiset.count_pos.mpr
                      (deBruijnGraph_edges S S.length ▸ DirectedMultigraph.mem_predecessors.mp hx)
            _ = 1 := hin1
        have hpos : 0 < ((deBruijnGraph S S.length).predecessors y).card := by
          by_contra h0
          have hemp : (deBruijnGraph S S.length).predecessors y = ∅ :=
            Finset.card_eq_zero.mp (by omega)
          rw [hemp, Finset.sum_empty] at hin1
          omega
        omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hpred_card
      rw [hx_eq, Finset.sum_singleton, deBruijnGraph_edges]
      rw [hx_eq, Finset.sum_singleton] at hin1
      rw [hin1, ite_self]
      by_cases hcond : ∃ c ∈ weinerChars S y,
          HasUniqueWeinerLink S y ∧ ¬ rtHasSiblings S (weinerTarget S y c)
      · obtain ⟨c, hc, hu, hn⟩ := hcond
        rw [nodeWeight_eq_one_of_unique hc hu hn]
      · rw [nodeWeight_eq_rtSize_of_not hcond, hsz1]
  · intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image] at he₁ he₂
    obtain ⟨x₁, _, rfl⟩ := he₁
    obtain ⟨x₂, _, h2⟩ := he₂
    exact hne (Prod.mk.inj h2).2.symm

/-! ## Lemma 4 (`lem-WLs`) and Lemma 5 (`lem-oneChild`) -/

/-- **Lemma 4 (`lem-WLs`, `main.tex:551-565`)**:
For every root-to-leaf path (leaf `r ∈ bwtMatrix S`), there is a unique depth `d ≤ |S|` such that:
(1) `r.take d` has a unique Weiner link,
(2) every proper ancestor `r.take j` (`j < d`) has multiple Weiner links, and
(3) every node `v ∈ RT(S)` in the subtree rooted at `r.take d` has a unique Weiner link. -/
theorem lem_WLs {S : List α} (hS : IsNullTerminated S) {r : List α} (hr : r ∈ bwtMatrix S) :
    ∃! d : ℕ, d ≤ S.length ∧ HasUniqueWeinerLink S (r.take d) ∧
      (∀ j < d, ¬ HasUniqueWeinerLink S (r.take j)) ∧
      (∀ v ∈ rtNodes S, r.take d <+: v → HasUniqueWeinerLink S v) := by
  have hex : ∃ d : ℕ, d ≤ S.length ∧ HasUniqueWeinerLink S (r.take d) :=
    ⟨S.length, le_rfl, hasUniqueWeinerLink_of_length_eq hS (mem_rtLevel_iff.mpr ⟨r, hr, rfl⟩)⟩
  classical
  let d₀ := Nat.find hex
  have hd₀_spec : d₀ ≤ S.length ∧ HasUniqueWeinerLink S (r.take d₀) := Nat.find_spec hex
  have hd₀_min : ∀ j < d₀, ¬ HasUniqueWeinerLink S (r.take j) := fun j hj hu =>
    Nat.find_min hex hj ⟨by omega, hu⟩
  refine ⟨d₀, ⟨hd₀_spec.1, hd₀_spec.2, hd₀_min, ?_⟩, ?_⟩
  · intro v hv hpre
    have hsub := weinerChars_subset_of_prefix hS hv hpre
    have hne := weinerChars_nonempty hS hv
    have hcard_le : (weinerChars S v).card ≤ 1 := by
      calc (weinerChars S v).card ≤ (weinerChars S (r.take d₀)).card := Finset.card_le_card hsub
        _ = 1 := (hasUniqueWeinerLink_iff S _).mp hd₀_spec.2
    have hcard_pos : 0 < (weinerChars S v).card := Finset.card_pos.mpr hne
    exact (hasUniqueWeinerLink_iff S v).mpr (by omega)
  · rintro d₁ ⟨_, hd₁_uniq, hd₁_min, _⟩
    rcases lt_trichotomy d₁ d₀ with hlt | rfl | hgt
    · exact absurd hd₁_uniq (hd₀_min d₁ hlt)
    · rfl
    · exact absurd hd₀_spec.2 (hd₁_min d₀ hgt)

/-- If a Weiner link target `c :: u` (at level `k + 1` with `1 ≤ k < |S|`) has siblings, then `u`
itself has siblings (`main.tex:757`). -/
theorem rtHasSiblings_of_weinerTarget {S : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) {u : List α} (hu : u ∈ rtLevel S k) {c : α}
    (hcy : c :: u ∈ rtLevel S (k + 1)) (hsib : rtHasSiblings S (c :: u)) :
    rtHasSiblings S u := by
  have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [rtHasSiblings_iff] at hsib
  obtain ⟨w, hw_mem, hne⟩ := Finset.exists_mem_ne hsib (c :: u)
  rw [mem_rtChildren_iff, length_rtParent, List.length_cons, hu_len, Nat.add_sub_cancel] at hw_mem
  obtain ⟨r, hr, hrtake⟩ := mem_rtLevel_iff.mp hw_mem.1
  have hpar_eq : rtParent (c :: u) = c :: rtParent u := rtParent_cons_of_ne_nil c hu_ne
  rw [hpar_eq] at hw_mem
  have hw_len : w.length = k + 1 := length_of_mem_rtLevel (by omega) hw_mem.1
  cases w with
  | nil => simp at hw_len
  | cons c' w' =>
    have hc' : c' = c := by
      obtain ⟨t, ht⟩ := hw_mem.2
      exact (List.cons.inj ht).1.symm
    subst hc'
    have hpre_w' : rtParent u <+: w' := by
      obtain ⟨t, ht⟩ := hw_mem.2
      exact ⟨t, (List.cons.inj ht).2⟩
    have hw'_ne_u : w' ≠ u := fun h => hne (congrArg (List.cons c') h)
    have hrot_mem : r.rotate 1 ∈ bwtMatrix S := by
      rw [(map_rotate_one_bwtMatrix_perm S).symm.mem_iff]
      exact List.mem_map_of_mem hr
    have hrot_take : (r.rotate 1).take k = w' := by
      have hlen_r : r.length = S.length := length_of_mem_bwtMatrix hr
      have hlen_w' : w'.length = k := by simp only [List.length_cons] at hw_len; omega
      have h1 := (take_rotate_one_cons (r := r) (u := w') (c := c') (by omega)).mp
        (by rw [hlen_w']; exact hrtake)
      simpa [hlen_w'] using h1.1
    have hw'_lvl : w' ∈ rtLevel S k := mem_rtLevel_iff.mpr ⟨r.rotate 1, hrot_mem, hrot_take⟩
    have hw'_child : w' ∈ rtChildren S (rtParent u) := by
      rw [mem_rtChildren_iff, length_rtParent, hu_len, Nat.sub_add_cancel hk1]
      exact ⟨hw'_lvl, hpre_w'⟩
    have hu_child : u ∈ rtChildren S (rtParent u) := by
      have hk' : (k - 1) + 1 = k := by omega
      exact mem_rtChildren_rtParent (k := k - 1) (by omega) (hk'.symm ▸ hu)
    rw [rtHasSiblings_iff]
    have hsub : ({u, w'} : Finset (List α)) ⊆ rtChildren S (rtParent u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 1 < 2 := by omega
      _ = ({u, w'} : Finset (List α)).card := (Finset.card_pair hw'_ne_u.symm).symm
      _ ≤ (rtChildren S (rtParent u)).card := Finset.card_le_card hsub

/-- If `z ∈ RT_k(S)` (`k < |S|`) has a single child `u`, then `|u| = |z|` and
`weinerChars S u = weinerChars S z`. -/
theorem weinerChars_eq_of_only_child {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) {z u : List α} (hz : z ∈ rtLevel S k)
    (honly : rtChildren S z = {u}) :
    rtSize S u = rtSize S z ∧ weinerChars S u = weinerChars S z := by
  have hsum := sum_rtSize_rtChildren hkn hz
  rw [honly, Finset.sum_singleton] at hsum
  refine ⟨hsum, ?_⟩
  have hu_child : u ∈ rtChildren S z := by rw [honly]; exact Finset.mem_singleton_self u
  have hz_len : z.length = k := length_of_mem_rtLevel (by omega) hz
  have hu_lvl : u ∈ rtLevel S (k + 1) := by
    rw [mem_rtChildren_iff, hz_len] at hu_child; exact hu_child.1
  have huN := mem_rtNodes_of_mem_rtLevel (by omega) hu_lvl
  have hzN := mem_rtNodes_of_mem_rtLevel (by omega) hz
  have hpre : z <+: u := (mem_rtChildren_iff.mp hu_child).2
  have hint := rtInterval_subset_of_prefix huN hpre
  have hrb_u := rtRb_add_one huN
  have hrb_z := rtRb_add_one hzN
  have hlb_eq : rtLb S u = rtLb S z := by omega
  have hrb_eq : rtRb S u = rtRb S z := by omega
  ext c
  rw [mem_weinerChars_iff_exists_bwtLast hS huN, mem_weinerChars_iff_exists_bwtLast hS hzN,
    hlb_eq, hrb_eq]

/-- **Lemma 5 (`lem-oneChild`, `main.tex:567-585`)**:
Let `z ∈ RT_k(S)` (`k < |S|`) have only one child `u`.
1. If `z` has a unique Weiner link, then `nodeWeight S u = 1`.
2. If `z` has multiple Weiner links, then `nodeWeight S u = nodeWeight S z`. -/
theorem lem_oneChild {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) {z u : List α} (hz : z ∈ rtLevel S k)
    (honly : rtChildren S z = {u}) :
    (HasUniqueWeinerLink S z → nodeWeight S u = 1) ∧
    (¬ HasUniqueWeinerLink S z → nodeWeight S u = nodeWeight S z) := by
  have ⟨hsz, hwl⟩ := weinerChars_eq_of_only_child hS hkn hz honly
  have hu_child : u ∈ rtChildren S z := by rw [honly]; exact Finset.mem_singleton_self u
  have hz_len : z.length = k := length_of_mem_rtLevel (by omega) hz
  have hu_lvl : u ∈ rtLevel S (k + 1) := by
    rw [mem_rtChildren_iff, hz_len] at hu_child; exact hu_child.1
  have hu_len : u.length = k + 1 := length_of_mem_rtLevel (by omega) hu_lvl
  have hpar_u : rtParent u = z := rtParent_of_mem_rtChildren (by omega) hu_child
  constructor
  · intro huniq_z
    have huniq_u : HasUniqueWeinerLink S u :=
      (hasUniqueWeinerLink_iff S u).mpr
        (by rw [hwl]; exact (hasUniqueWeinerLink_iff S z).mp huniq_z)
    rcases lt_or_eq_of_le (show k + 1 ≤ S.length by omega) with hlt | heq
    · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff S u).mp huniq_u)
      have hc : c ∈ weinerChars S u := by rw [hc_eq]; exact Finset.mem_singleton_self c
      have hcy_mem : c :: u ∈ rtNodes S := by
        have h := (mem_weinerChars_iff.mp hc).2
        rwa [weinerTarget_of_lt (by omega)] at h
      have hcy_lvl : c :: u ∈ rtLevel S (k + 2) := by
        simpa [hu_len] using mem_rtLevel_of_mem_rtNodes hcy_mem
      have hnosib_u : ¬ rtHasSiblings S u := by
        rw [rtHasSiblings_iff, hpar_u, honly, Finset.card_singleton]; omega
      have hnosib_cy : ¬ rtHasSiblings S (weinerTarget S u c) := by
        rw [weinerTarget_of_lt (by omega)]
        intro hsib
        exact hnosib_u (rtHasSiblings_of_weinerTarget (by omega) hlt hu_lvl hcy_lvl hsib)
      exact nodeWeight_eq_one_of_unique hc huniq_u hnosib_cy
    · have hu_leaf : u ∈ rtLevel S S.length := heq ▸ hu_lvl
      have hsz1 : rtSize S u = 1 := rtSize_eq_one_of_length_eq hS hu_leaf
      by_cases hcond : ∃ c ∈ weinerChars S u,
          HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)
      · obtain ⟨c, hc, h1, h2⟩ := hcond
        exact nodeWeight_eq_one_of_unique hc h1 h2
      · rw [nodeWeight_eq_rtSize_of_not hcond, hsz1]
  · intro hmult_z
    have hmult_u : ¬ HasUniqueWeinerLink S u := fun hu =>
      hmult_z ((hasUniqueWeinerLink_iff S z).mpr
        (by rw [← hwl]; exact (hasUniqueWeinerLink_iff S u).mp hu))
    have h1 : ¬ ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c) := by
      rintro ⟨_, _, hu, _⟩; exact hmult_u hu
    have h2 : ¬ ∃ c ∈ weinerChars S z,
        HasUniqueWeinerLink S z ∧ ¬ rtHasSiblings S (weinerTarget S z c) := by
      rintro ⟨_, _, hz', _⟩; exact hmult_z hz'
    rw [nodeWeight_eq_rtSize_of_not h1, nodeWeight_eq_rtSize_of_not h2, hsz]

/-! ## Lower bounds on `m_k` for early termination (`main.tex:831-840`) -/

/-- Every node `u ∈ RT(S)` has weight at least `1`. -/
theorem one_le_nodeWeight {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    1 ≤ nodeWeight S u := by
  by_cases h : ∃ c ∈ weinerChars S u,
      HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)
  · obtain ⟨c, hc, h1, h2⟩ := h
    rw [nodeWeight_eq_one_of_unique hc h1 h2]
  · rw [nodeWeight_eq_rtSize_of_not h]
    exact rtSize_pos hu

/-- The number of edges in `G̃_k(S)` is at least the number of nodes `|RT_k(S)|`
(`main.tex:832-834`). -/
theorem card_rtLevel_le_reducedEdgeCount {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    (rtLevel S k).card ≤ reducedEdgeCount S k := by
  rw [lem_sumOfWeights hS hk1 hkn]
  calc (rtLevel S k).card = ∑ _u ∈ rtLevel S k, 1 := by simp
    _ ≤ ∑ u ∈ rtLevel S k, nodeWeight S u := Finset.sum_le_sum fun u hu =>
          one_le_nodeWeight (mem_rtNodes_of_mem_rtLevel hkn hu)

/-- Stronger lower bound (`main.tex:838-840`): for `1 ≤ k < |S|`, the number of edges in `G̃_k(S)`
is at least `|RT_{k+1}(S)|`. -/
theorem card_rtLevel_succ_le_reducedEdgeCount {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) :
    (rtLevel S (k + 1)).card ≤ reducedEdgeCount S k := by
  rw [reducedEdgeCount_eq_sum]
  have hcard_eq : (rtLevel S (k + 1)).card = ((deBruijnGraph S k).edges.toFinset).card := by
    refine Finset.card_bij (fun z _ => (z.take k, z.drop 1)) ?_ ?_ ?_
    · intro z hz
      rw [Multiset.mem_toFinset, deBruijnGraph_edges]
      obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hz
      obtain ⟨i, hi, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
      have hslice :=
        cyclicSlice_eq_take_rotate (S := S) (k := k) (len := k + 1) hi (by omega) (by omega)
          (by omega)
      exact mem_dbgEdges_iff.mpr ⟨i, hi, by rw [hslice]⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 : z₁.length = k + 1 := length_of_mem_rtLevel (by omega) hz₁
      have h2 : z₂.length = k + 1 := length_of_mem_rtLevel (by omega) hz₂
      have ht := (Prod.mk.inj heq).1
      have hd := (Prod.mk.inj heq).2
      apply List.ext_getElem (h1.trans h2.symm)
      intro j hj1 hj2
      by_cases hj : j < k
      · have hg := congrArg (·[j]?) ht
        simp only [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem hj1,
          List.getElem?_eq_getElem hj2] at hg
        exact Option.some.inj hg
      · have hg := congrArg (·[j - 1]?) hd
        rw [List.getElem?_drop, List.getElem?_drop, show 1 + (j - 1) = j by omega,
          List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hg
        exact Option.some.inj hg
    · intro e he
      rw [Multiset.mem_toFinset, deBruijnGraph_edges] at he
      obtain ⟨i, hi, rfl⟩ := mem_dbgEdges_iff.mp he
      have hslice :=
        cyclicSlice_eq_take_rotate (S := S) (k := k) (len := k + 1) hi (by omega) (by omega)
          (by omega)
      refine ⟨cyclicSlice S k i (k + 1), ?_, rfl⟩
      rw [hslice]
      exact mem_rtLevel_iff.mpr ⟨S.rotate i, rotate_mem_bwtMatrix hS i, rfl⟩
  rw [hcard_eq]
  calc ((deBruijnGraph S k).edges.toFinset).card
      = ∑ _e ∈ (deBruijnGraph S k).edges.toFinset, 1 := by simp
    _ ≤ ∑ e ∈ (deBruijnGraph S k).edges.toFinset,
          (if (deBruijnGraph S k).IsFusibleEdge e.1 e.2 then 1
           else (deBruijnGraph S k).edges.count e) := by
        refine Finset.sum_le_sum fun e he => ?_
        split_ifs
        · exact le_rfl
        · exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp he)

/-- For `1 ≤ k ≤ |S|`, `reducedEdgeCount S k ≤ |S|`. -/
theorem reducedEdgeCount_le_length {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    reducedEdgeCount S k ≤ S.length := by
  rw [lem_sumOfWeights hS hk1 hkn, ← sum_rtSize_rtLevel hS hkn]
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases h : ∃ c ∈ weinerChars S u,
      HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)
  · obtain ⟨c, hc, h1, h2⟩ := h
    rw [nodeWeight_eq_one_of_unique hc h1 h2]
    exact rtSize_pos (mem_rtNodes_of_mem_rtLevel hkn hu)
  · rw [nodeWeight_eq_rtSize_of_not h]

/-- At `k = |S|`, the edge-reduced de Bruijn graph has exactly `|S|` edges. -/
theorem reducedEdgeCount_length {S : List α} (hS : IsNullTerminated S) :
    reducedEdgeCount S S.length = S.length := by
  have hle := reducedEdgeCount_le_length hS hS.length_pos le_rfl
  have hge := card_rtLevel_le_reducedEdgeCount hS hS.length_pos le_rfl
  have hcard : (rtLevel S S.length).card = S.length := by
    have hsum := sum_rtSize_rtLevel hS le_rfl
    have heq : ∑ u ∈ rtLevel S S.length, rtSize S u = ∑ _u ∈ rtLevel S S.length, 1 :=
      Finset.sum_congr rfl fun u hu => rtSize_eq_one_of_length_eq hS hu
    rw [heq, Finset.sum_const_nat (fun _ _ => rfl), mul_one] at hsum
    exact hsum
  omega

end Papers.arxiv_1911_00044
