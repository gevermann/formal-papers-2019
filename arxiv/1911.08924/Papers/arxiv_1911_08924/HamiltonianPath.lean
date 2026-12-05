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

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_1911_08924.Defs
public import Papers.arxiv_1911_08924.HierarchicalMatching
import Mathlib.Tactic.Linarith

/-!
# Section 2.1: Constructive Non-Crossing Hamiltonian Path for Collinear Points

This module formalizes Section 2.1 of *Geometric Planar Networks on Bichromatic Points*
(`arXiv:1911.08924`, `main.tex:129-252`):

- **Definition (`main.tex:135-137`)**: `IsNonCrossingHamPath` — a bichromatic Hamiltonian path
  whose edges are geometrically disjoint open semicircles above or below `H : y = 0`.
- Recursive edge levels (`edgeLevel`) and block decomposition (`main.tex:169-178`).
- The two block invariants (`BlockPathInv`, `main.tex:180-183`), **Lemma 1** (`lem:blockchain`,
  `blockChain_hamiltonian_path`), **Lemma 2** (`lem:block`, `levelBlock_hamiltonian_path`),
  and the **Section 2.1 Theorem** (`collinear_exists_noncrossing_hamiltonian_path`).
-/

namespace Papers.arxiv_1911_08924

public section

/-- An edge list `es` realizes the consecutive vertex pairs of a vertex list `vs`. -/
structure RealizesArcChain {N : ℕ} (vs : List (Fin N)) (es : List (ArcEdge N)) : Prop where
  /-- Edge count equals vertex count minus one. -/
  length_add_one : es.length + 1 = vs.length
  /-- Each arc matches the corresponding consecutive vertex pair. -/
  edge_eq : ∀ (i : ℕ) (hi : i < es.length),
    es[i].toSym2 = s(vs[i]'(by omega), vs[i + 1]'(by omega))

/-- Non-crossing bichromatic Hamiltonian path for collinear points (`main.tex:135-137`):
`vs` visits every point of `Fin N` exactly once, consecutive vertices have opposite colors
(forming a `SimpleGraph.Walk.IsHamiltonian` in `P.bipartiteGraph`), and `es` realizes the
edges of `vs` as pairwise disjoint open semicircular arcs above or below `y = 0` in
`EuclideanSpace ℝ (Fin 2)`. -/
structure IsNonCrossingHamPath {N : ℕ} (P : CollinearBichromatic N)
    (vs : List (Fin N)) (es : List (ArcEdge N)) : Prop where
  /-- The vertex sequence is nonempty. -/
  hne : vs ≠ []
  /-- No vertex is visited more than once. -/
  nodup : vs.Nodup
  /-- Every input point is visited. -/
  mem_all : ∀ v : Fin N, v ∈ vs
  /-- Consecutive vertices have opposite colors. -/
  chain : vs.IsChain P.bipartiteGraph.Adj
  /-- The arcs realize consecutive vertex pairs of `vs`. -/
  realizes : RealizesArcChain vs es
  /-- The circular arcs are geometrically pairwise disjoint in `EuclideanSpace ℝ (Fin 2)`. -/
  nonCrossing : IsNonCrossingArcList P es

theorem IsNonCrossingHamPath.exists_hamiltonian_walk {N : ℕ} {P : CollinearBichromatic N}
    {vs : List (Fin N)} {es : List (ArcEdge N)} (h : IsNonCrossingHamPath P vs es) :
    ∃ (u v : Fin N) (w : P.bipartiteGraph.Walk u v), w.IsHamiltonian ∧ w.support = vs :=
  ⟨vs.head h.hne, vs.getLast h.hne, walkOfChain vs h.hne h.chain,
    walkOfChain_isHamiltonian vs h.hne h.chain h.nodup h.mem_all,
    walkOfChain_support vs h.hne h.chain⟩

/-! ### Section 2.1: Edge levels, blocks, and the two invariants (`main.tex:169-252`) -/

/-- Recursive edge level (`main.tex:169`): `1` if `(u, σ u)` contains no other matched edge,
otherwise `1 + max` of levels of strictly contained matched edges. -/
def edgeLevelAux {N : ℕ} (σ : Equiv.Perm (Fin N)) : (span : ℕ) → Fin N → ℕ
  | 0, _ => 1
  | span + 1, u =>
    if u < σ u then
      let inner := (List.finRange N).filter fun w => u < w ∧ w < σ w ∧ σ w < σ u
      1 + inner.foldl (fun acc w => max acc (edgeLevelAux σ span w)) 0
    else 0

/-- Level of a matched edge `(u, σ u)` with `u < σ u` in a hierarchical matching
(`main.tex:169`). -/
def edgeLevel {N : ℕ} (σ : Equiv.Perm (Fin N)) (u : Fin N) : ℕ :=
  edgeLevelAux σ N u

/-- The two block-path invariants (`main.tex:180-183`) for a non-crossing bichromatic Hamiltonian
arc-path `(vs, es)` spanning the contiguous interval `[a, b]` (`a < b`):
1. `vs` starts at the first point `a` of the block and ends at some point `v₁` (`a < v₁ ≤ b`),
   with opposite endpoint colors, visiting every point in `[a, b]` exactly once.
2. There is no pair of arcs in `es`, one above `y = 0` and one below `y = 0`, both strictly
   spanning the second endpoint `v₁`. -/
structure BlockPathInv {N : ℕ} (P : CollinearBichromatic N) (a b : Fin N)
    (vs : List (Fin N)) (es : List (ArcEdge N)) : Prop where
  /-- The block has at least two points (`a < b`). -/
  hab : a < b
  /-- The path vertex list is nonempty. -/
  hne : vs ≠ []
  /-- The first point of the block is the start endpoint of the path (Invariant 1). -/
  head_eq : vs.head hne = a
  /-- All vertices lie inside `[a, b]`, and every vertex in `[a, b]` appears in `vs`. -/
  mem_iff : ∀ x : Fin N, x ∈ vs ↔ a ≤ x ∧ x ≤ b
  /-- No vertex is repeated. -/
  nodup : vs.Nodup
  /-- Consecutive vertices have opposite colors. -/
  chain : vs.IsChain P.bipartiteGraph.Adj
  /-- The endpoints of the path have opposite colors (balanced block). -/
  end_color_ne : P.color (vs.head hne) ≠ P.color (vs.getLast hne)
  /-- `es` realizes the consecutive pairs of `vs`. -/
  realizes : RealizesArcChain vs es
  /-- The arcs in `es` are geometrically non-crossing. -/
  nonCrossing : IsNonCrossingArcList P es
  /-- Invariant 2 (`main.tex:182`): the second endpoint `v₁ = vs.getLast` cannot be strictly
  spanned simultaneously by an arc above `H` and an arc below `H`. -/
  free_side : ¬ ((∃ e ∈ es, e.side = .above ∧
      min e.u e.v < vs.getLast hne ∧ vs.getLast hne < max e.u e.v) ∧
    (∃ e ∈ es, e.side = .below ∧
      min e.u e.v < vs.getLast hne ∧ vs.getLast hne < max e.u e.v))

/-- Invariant 2 (`main.tex:182`) is equivalent to the existence of a halfplane side `s` with no
arc on side `s` strictly spanning the second endpoint `v₁`. -/
theorem BlockPathInv.exists_free_side {N : ℕ} {P : CollinearBichromatic N} {a b : Fin N}
    {vs : List (Fin N)} {es : List (ArcEdge N)} (h : BlockPathInv P a b vs es) :
    ∃ s : ArcSide, ∀ e ∈ es, e.side = s →
      ¬ (min e.u e.v < vs.getLast h.hne ∧ vs.getLast h.hne < max e.u e.v) := by
  by_cases ha : ∃ e ∈ es, e.side = .above ∧
      min e.u e.v < vs.getLast h.hne ∧ vs.getLast h.hne < max e.u e.v
  · refine ⟨.below, fun e he hs hspan => h.free_side ⟨ha, ⟨e, he, hs, hspan⟩⟩⟩
  · refine ⟨.above, fun e he hs hspan => ha ⟨e, he, hs, hspan⟩⟩

private theorem BlockPathInv.edges_loopless {N : ℕ} {P : CollinearBichromatic N} {a b : Fin N}
    {vs : List (Fin N)} {es : List (ArcEdge N)} (h : BlockPathInv P a b vs es) :
    ∀ e ∈ es, e.u ≠ e.v := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hsym := h.realizes.edge_eq i hi
  have hlen := h.realizes.length_add_one
  have hadj : P.bipartiteGraph.Adj (vs[i]'(by omega)) (vs[i + 1]'(by omega)) :=
    List.isChain_iff_getElem.mp h.chain i (by omega)
  have hne : vs[i]'(by omega) ≠ vs[i + 1]'(by omega) := hadj.ne
  intro heq
  have : s(es[i].u, es[i].v) = s(es[i].u, es[i].u) := by rw [heq]
  rw [← ArcEdge.toSym2_eq, hsym] at this
  rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (h1.trans h2.symm)

private theorem BlockPathInv.edges_in_interval {N : ℕ} {P : CollinearBichromatic N} {a b : Fin N}
    {vs : List (Fin N)} {es : List (ArcEdge N)} (h : BlockPathInv P a b vs es) :
    ∀ e ∈ es, a ≤ min e.u e.v ∧ max e.u e.v ≤ b := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hsym := h.realizes.edge_eq i hi
  have hlen := h.realizes.length_add_one
  have hm1 := (h.mem_iff (vs[i]'(by omega))).mp (List.getElem_mem _)
  have hm2 := (h.mem_iff (vs[i + 1]'(by omega))).mp (List.getElem_mem _)
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact ⟨le_min hm1.1 hm2.1, max_le hm1.2 hm2.2⟩
  · rw [h1, h2]
    exact ⟨le_min hm2.1 hm1.1, max_le hm2.2 hm1.2⟩

private theorem BlockPathInv.last_gt_head {N : ℕ} {P : CollinearBichromatic N} {a b : Fin N}
    {vs : List (Fin N)} {es : List (ArcEdge N)} (h : BlockPathInv P a b vs es) :
    a < vs.getLast h.hne ∧ vs.getLast h.hne ≤ b := by
  have hm := (h.mem_iff (vs.getLast h.hne)).mp (List.getLast_mem h.hne)
  refine ⟨lt_of_le_of_ne hm.1 ?_, hm.2⟩
  intro heq
  have hc := h.end_color_ne
  rw [h.head_eq, ← heq] at hc
  exact hc rfl

private theorem realizesArcChain_flipSide {N : ℕ} {vs : List (Fin N)} {es : List (ArcEdge N)}
    (h : RealizesArcChain vs es) :
    RealizesArcChain vs (es.map ArcEdge.flipSide) := by
  refine ⟨by simpa using h.length_add_one, fun i hi => ?_⟩
  simp only [List.getElem_map, ArcEdge.flipSide_toSym2]
  exact h.edge_eq i (by simpa using hi)

private theorem isNonCrossingArcList_flipSide {N : ℕ} {P : CollinearBichromatic N}
    {es : List (ArcEdge N)} (hloopless : ∀ e ∈ es, e.u ≠ e.v)
    (hnc : IsNonCrossingArcList P es) :
    IsNonCrossingArcList P (es.map ArcEdge.flipSide) := by
  have hl2 : ∀ e ∈ es.map ArcEdge.flipSide, e.u ≠ e.v := by
    intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    exact hloopless e' he'
  rw [isNonCrossingArcList_iff_not_interleaves hl2]
  rw [isNonCrossingArcList_iff_not_interleaves hloopless] at hnc
  intro e₁ h₁ e₂ h₂ hne hs
  rcases List.mem_map.mp h₁ with ⟨f₁, hf₁, rfl⟩
  rcases List.mem_map.mp h₂ with ⟨f₂, hf₂, rfl⟩
  have hs' : f₁.side = f₂.side := by
    have := congrArg ArcSide.flip hs
    simpa using this
  exact hnc f₁ hf₁ f₂ hf₂ hne hs'

private theorem realizesArcChain_reverse {N : ℕ} {vs : List (Fin N)} {es : List (ArcEdge N)}
    (h : RealizesArcChain vs es) :
    RealizesArcChain vs.reverse es.reverse := by
  refine ⟨by simpa using h.length_add_one, fun i hi => ?_⟩
  have hlen : es.length + 1 = vs.length := h.length_add_one
  have hi' : i < es.length := by simpa using hi
  simp only [List.getElem_reverse]
  have hidx1 : es.length - 1 - i < es.length := by omega
  have hstep := h.edge_eq (es.length - 1 - i) hidx1
  have heq1 : vs.length - 1 - i = es.length - 1 - i + 1 := by omega
  have heq2 : vs.length - 1 - (i + 1) = es.length - 1 - i := by omega
  rw [hstep, Sym2.eq_swap]
  congr 1 <;> congr 1 <;> omega

theorem realizesArcChain_append {N : ℕ} {vs₁ vs₂ : List (Fin N)}
    {es₁ es₂ : List (ArcEdge N)} (h₁ : RealizesArcChain vs₁ es₁)
    (h₂ : RealizesArcChain vs₂ es₂) (hne₁ : vs₁ ≠ []) (hne₂ : vs₂ ≠ []) (s : ArcSide) :
    RealizesArcChain (vs₁ ++ vs₂)
      (es₁ ++ [⟨vs₁.getLast hne₁, vs₂.head hne₂, s⟩] ++ es₂) := by
  have hl1 := h₁.length_add_one
  have hl2 := h₂.length_add_one
  refine ⟨by simp; omega, fun i hi => ?_⟩
  have hi_tot : i < es₁.length + 1 + es₂.length := by
    simp only [List.length_append, List.length_singleton] at hi
    omega
  by_cases hlt1 : i < es₁.length
  · have hleft : (es₁ ++ [⟨vs₁.getLast hne₁, vs₂.head hne₂, s⟩] ++ es₂)[i] = es₁[i] := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt1]
    rw [hleft, h₁.edge_eq i hlt1]
    simp only [List.getElem_append_left (show i < vs₁.length by omega),
      List.getElem_append_left (show i + 1 < vs₁.length by omega)]
  · by_cases heq1 : i = es₁.length
    · subst heq1
      have hmid : (es₁ ++ [⟨vs₁.getLast hne₁, vs₂.head hne₂, s⟩] ++ es₂)[es₁.length] =
          ⟨vs₁.getLast hne₁, vs₂.head hne₂, s⟩ := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
        simp
      rw [hmid]
      rw [ArcEdge.toSym2_eq]
      have hv1 : (vs₁ ++ vs₂)[es₁.length]'(by simp; omega) = vs₁.getLast hne₁ := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        congr 1; omega
      have hv2 : (vs₁ ++ vs₂)[es₁.length + 1]'(by simp; omega) = vs₂.head hne₂ := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]
        congr 1; omega
      rw [hv1, hv2]
    · have hgt : es₁.length + 1 ≤ i := by omega
      have hright : (es₁ ++ [⟨vs₁.getLast hne₁, vs₂.head hne₂, s⟩] ++ es₂)[i] =
          es₂[i - (es₁.length + 1)]'(by omega) := by
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rw [hright, h₂.edge_eq (i - (es₁.length + 1)) (by omega)]
      have hv1 : (vs₁ ++ vs₂)[i]'(by simp; omega) = vs₂[i - (es₁.length + 1)]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      have hv2 : (vs₁ ++ vs₂)[i + 1]'(by simp; omega) =
          vs₂[i - (es₁.length + 1) + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hv1, hv2]

theorem isChain_append_of_adj {V : Type*} {R : V → V → Prop}
    {l₁ l₂ : List V} (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) (hadj : R (l₁.getLast hne₁) (l₂.head hne₂)) :
    (l₁ ++ l₂).IsChain R := by
  rw [List.isChain_append]
  refine ⟨h₁, h₂, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast hne₁, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head hne₂, Option.mem_some_iff] at hy
  rw [← hx, ← hy]
  exact hadj

private theorem isChain_reverse_symm {V : Type*} {G : SimpleGraph V}
    {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp fun _ _ hab => hab.symm

/-- Base case (level 1 block, `main.tex:178`): a single adjacent bichromatic edge `(u, v)` with
`u + 1 = v` trivially satisfies both block invariants. -/
theorem levelOne_blockPathInv {N : ℕ} {P : CollinearBichromatic N} {u v : Fin N}
    (huv : u.val + 1 = v.val) (hcol : P.color u ≠ P.color v) :
    BlockPathInv P u v [u, v] [⟨u, v, .above⟩] where
  hab := by exact Fin.mk_lt_mk.mpr (by omega)
  hne := List.cons_ne_nil _ _
  head_eq := rfl
  mem_iff x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, Fin.mk_le_mk.mpr (by omega)⟩
      · exact ⟨Fin.mk_le_mk.mpr (by omega), le_rfl⟩
    · rintro ⟨h1, h2⟩
      have h1' : u.val ≤ x.val := h1
      have h2' : x.val ≤ v.val := h2
      rcases Nat.eq_or_lt_of_le h1' with heq | hlt
      · left; exact Fin.ext heq.symm
      · right; exact Fin.ext (by omega)
  nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h
    have : u.val = v.val := congrArg Fin.val h
    omega
  chain := by
    simp only [List.isChain_cons_cons, P.bipartiteGraph_adj, List.isChain_singleton, and_true]
    exact hcol
  end_color_ne := hcol
  realizes := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  nonCrossing := by
    have hlt : u ≠ v := fun h => by have := congrArg Fin.val h; omega
    rw [isNonCrossingArcList_iff_not_interleaves
      (by intro e he; simp only [List.mem_singleton] at he; subst he; exact hlt)]
    intro e₁ h₁ e₂ h₂ hne
    simp only [List.mem_singleton] at h₁ h₂
    subst h₁; subst h₂
    exact absurd rfl hne
  free_side := by
    rintro ⟨⟨e, he, _, _, hlt⟩, _⟩
    simp only [List.mem_singleton] at he
    subst he
    have hlt' : u < v := Fin.mk_lt_mk.mpr (by omega)
    simp [max_eq_right hlt'.le] at hlt

/-- **Lemma 1** (`lem:blockchain`, `main.tex:187-209`): two adjacent blocks `[a₁, b₁]` and
`[a₂, b₂]` (`b₁ + 1 = a₂`) whose paths satisfy both block invariants can be merged into a
non-crossing bichromatic Hamiltonian path for `[a₁, b₂]` satisfying both block invariants. -/
theorem blockChain_merge {N : ℕ} {P : CollinearBichromatic N} {a₁ b₁ a₂ b₂ : Fin N}
    {vs₁ vs₂ : List (Fin N)} {es₁ es₂ : List (ArcEdge N)}
    (h₁ : BlockPathInv P a₁ b₁ vs₁ es₁) (h₂ : BlockPathInv P a₂ b₂ vs₂ es₂)
    (hadj : b₁.val + 1 = a₂.val) :
    ∃ (vs : List (Fin N)) (es : List (ArcEdge N)), BlockPathInv P a₁ b₂ vs es := by
  have hb1a2 : b₁ < a₂ := Fin.mk_lt_mk.mpr (by omega)
  have ha1b2 : a₁ < b₂ := lt_trans (lt_trans h₁.hab hb1a2) h₂.hab
  have hv1_pos := h₁.last_gt_head
  have hv2_pos := h₂.last_gt_head
  obtain ⟨s₁, hs₁⟩ := h₁.exists_free_side
  obtain ⟨s₂, hs₂⟩ := h₂.exists_free_side
  set v₁ := vs₁.getLast h₁.hne
  set v₂ := vs₂.getLast h₂.hne
  have hdisj_vs : ∀ x, x ∈ vs₁ → x ∉ vs₂ := by
    intro x hx1 hx2
    have h1x := (h₁.mem_iff x).mp hx1
    have h2x := (h₂.mem_iff x).mp hx2
    exact not_lt.mpr (le_trans h2x.1 h1x.2) hb1a2
  by_cases hcol : P.color a₁ = P.color a₂
  · -- Case 1 (`main.tex:203`): `u₁ = a₁` and `u₂ = a₂` have the same color.
    -- Add edge `(v₁, a₂)` on side `s₁` and concatenate `vs₁ ++ vs₂`.
    have hv1a2_col : P.color v₁ ≠ P.color a₂ := by
      rw [← hcol]
      have := h₁.end_color_ne
      rw [h₁.head_eq] at this
      exact this.symm
    have hv1_lt_a2 : v₁ < a₂ := lt_of_le_of_lt hv1_pos.2 hb1a2
    let eNew : ArcEdge N := ⟨v₁, a₂, s₁⟩
    let vs := vs₁ ++ vs₂
    let es := es₁ ++ [eNew] ++ es₂
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil h₁.hne _
    have hlast : vs.getLast hne = v₂ := by
      simp [vs, List.getLast_append_of_ne_nil _ h₂.hne, v₂]
    have hloopless : ∀ e ∈ es, e.u ≠ e.v := by
      intro e he
      simp only [es, List.mem_append, List.mem_singleton] at he
      rcases he with (he1 | rfl) | he2
      · exact h₁.edges_loopless e he1
      · exact hv1_lt_a2.ne
      · exact h₂.edges_loopless e he2
    have hnc : IsNonCrossingArcList P es := by
      rw [isNonCrossingArcList_iff_not_interleaves hloopless]
      have hnc1 := (isNonCrossingArcList_iff_not_interleaves h₁.edges_loopless).mp h₁.nonCrossing
      have hnc2 := (isNonCrossingArcList_iff_not_interleaves h₂.edges_loopless).mp h₂.nonCrossing
      intro e₁ he₁ e₂ he₂ hne_e hside hinter
      simp only [es, List.mem_append, List.mem_singleton] at he₁ he₂
      have h_e1_eNew : ∀ e ∈ es₁, e.side = s₁ → ¬ Interleaves e.u e.v v₁ a₂ := by
        intro e he hse hi
        have hin := h₁.edges_in_interval e he
        have hlt_max : max e.u e.v < a₂ := lt_of_le_of_lt hin.2 hb1a2
        rcases hi with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
        · simp only [min_eq_left hv1_lt_a2.le, max_eq_right hv1_lt_a2.le] at hA hB hC
          exact hs₁ e he hse ⟨hA, hB⟩
        · simp only [min_eq_left hv1_lt_a2.le, max_eq_right hv1_lt_a2.le] at hA hB hC
          exact not_lt.mpr hlt_max.le hC
      have h_e2_eNew : ∀ e ∈ es₂, ¬ Interleaves e.u e.v v₁ a₂ := by
        intro e he hi
        have hin := h₂.edges_in_interval e he
        rcases hi with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
        · simp only [min_eq_left hv1_lt_a2.le, max_eq_right hv1_lt_a2.le] at hA hB hC
          exact not_lt.mpr (le_trans hv1_lt_a2.le hin.1) hA
        · simp only [min_eq_left hv1_lt_a2.le, max_eq_right hv1_lt_a2.le] at hA hB hC
          exact not_lt.mpr hin.1 hB
      have h_e1_e2 : ∀ f₁ ∈ es₁, ∀ f₂ ∈ es₂, ¬ Interleaves f₁.u f₁.v f₂.u f₂.v := by
        intro f₁ hf₁ f₂ hf₂ hi
        have hin1 := h₁.edges_in_interval f₁ hf₁
        have hin2 := h₂.edges_in_interval f₂ hf₂
        have hsep : max f₁.u f₁.v < min f₂.u f₂.v :=
          lt_of_le_of_lt hin1.2 (lt_of_lt_of_le hb1a2 hin2.1)
        rcases hi with ⟨_, hB, _⟩ | ⟨hA, _, _⟩
        · exact not_lt.mpr hsep.le hB
        · exact not_lt.mpr (le_trans min_le_max hsep.le) hA
      rcases he₁ with (hA1 | rfl) | hA2 <;> rcases he₂ with (hB1 | rfl) | hB2
      · exact hnc1 e₁ hA1 e₂ hB1 hne_e hside hinter
      · exact h_e1_eNew e₁ hA1 hside hinter
      · exact h_e1_e2 e₁ hA1 e₂ hB2 hinter
      · exact h_e1_eNew e₂ hB1 hside.symm (interleaves_symm.mp hinter)
      · exact hne_e rfl
      · exact h_e2_eNew e₂ hB2 (interleaves_symm.mp hinter)
      · exact h_e1_e2 e₂ hB1 e₁ hA2 (interleaves_symm.mp hinter)
      · exact h_e2_eNew e₁ hA2 hinter
      · exact hnc2 e₁ hA2 e₂ hB2 hne_e hside hinter
    refine ⟨vs, es, ⟨ha1b2, hne, ?_, ?_, ?_, ?_, ?_, ?_, hnc, ?_⟩⟩
    · rw [List.head_append_of_ne_nil h₁.hne, h₁.head_eq]
    · intro x
      simp only [vs, List.mem_append, h₁.mem_iff, h₂.mem_iff]
      constructor
      · rintro (⟨hA, hB⟩ | ⟨hA, hB⟩)
        · exact ⟨hA, le_trans hB (le_trans hb1a2.le h₂.hab.le)⟩
        · exact ⟨le_trans (le_trans h₁.hab.le hb1a2.le) hA, hB⟩
      · rintro ⟨hA, hB⟩
        by_cases hx : x ≤ b₁
        · exact Or.inl ⟨hA, hx⟩
        · exact Or.inr ⟨Fin.mk_le_mk.mpr (by
            have : b₁.val < x.val := not_le.mp hx
            omega), hB⟩
    · rw [List.nodup_append]
      exact ⟨h₁.nodup, h₂.nodup, fun x hx1 y hy2 heq => hdisj_vs x hx1 (heq ▸ hy2)⟩
    · refine isChain_append_of_adj h₁.chain h₂.chain h₁.hne h₂.hne ?_
      rw [P.bipartiteGraph_adj, h₂.head_eq]
      exact hv1a2_col
    · rw [List.head_append_of_ne_nil h₁.hne, h₁.head_eq, hlast, hcol]
      simpa [h₂.head_eq, v₂] using h₂.end_color_ne
    · have hreal := realizesArcChain_append h₁.realizes h₂.realizes h₁.hne h₂.hne s₁
      rw [h₂.head_eq] at hreal
      exact hreal
    · -- Invariant 2 at `v₂`: neither edges in `es₁` nor `eNew = (v₁, a₂)` span `v₂`,
      -- so `s₂` remains free at `v₂`.
      have hfree : ∀ e ∈ es, e.side = s₂ → ¬ (min e.u e.v < v₂ ∧ v₂ < max e.u e.v) := by
        intro e he hse hspan
        simp only [es, List.mem_append, List.mem_singleton] at he
        rcases he with (he1 | rfl) | he2
        · have hin := h₁.edges_in_interval e he1
          have : max e.u e.v < v₂ := lt_of_le_of_lt hin.2 (lt_trans hb1a2 hv2_pos.1)
          exact not_lt.mpr this.le hspan.2
        · have : max v₁ a₂ < v₂ := by
            rw [max_eq_right hv1_lt_a2.le]
            exact hv2_pos.1
          exact not_lt.mpr this.le hspan.2
        · exact hs₂ e he2 hse hspan
      rintro ⟨hA, hB⟩
      cases s₂
      · rcases hA with ⟨e, he, hs, hsp⟩; exact hfree e he hs (by simpa [hlast] using hsp)
      · rcases hB with ⟨e, he, hs, hsp⟩; exact hfree e he hs (by simpa [hlast] using hsp)
  · -- Case 2 (`main.tex:205`): `u₁ = a₁` and `u₂ = a₂` have different colors.
    -- Flip sides of `es₂` if `s₂ ≠ s₁`, add edge `(v₁, v₂)` on side `s₁`, concatenate
    -- `vs₁ ++ vs₂.reverse`.
    have hv1v2_col : P.color v₁ ≠ P.color v₂ := by
      have hc1 : P.color v₁ = (P.color a₁).flip := by
        have := h₁.end_color_ne
        rw [h₁.head_eq] at this
        exact PointColor.eq_flip_of_ne this.symm
      have hc2 : P.color v₂ = (P.color a₂).flip := by
        have := h₂.end_color_ne
        rw [h₂.head_eq] at this
        exact PointColor.eq_flip_of_ne this.symm
      rw [hc1, hc2]
      intro heq
      have := congrArg PointColor.flip heq
      simp only [PointColor.flip_flip] at this
      exact hcol this
    let es₂' : List (ArcEdge N) := if s₁ = s₂ then es₂ else es₂.map ArcEdge.flipSide
    have hes₂'_real : RealizesArcChain vs₂ es₂' := by
      dsimp only [es₂']
      split_ifs
      · exact h₂.realizes
      · exact realizesArcChain_flipSide h₂.realizes
    have hes₂'_loopless : ∀ e ∈ es₂', e.u ≠ e.v := by
      dsimp only [es₂']
      split_ifs
      · exact h₂.edges_loopless
      · intro e he
        rcases List.mem_map.mp he with ⟨f, hf, rfl⟩
        exact h₂.edges_loopless f hf
    have hes₂'_nc : IsNonCrossingArcList P es₂' := by
      dsimp only [es₂']
      split_ifs
      · exact h₂.nonCrossing
      · exact isNonCrossingArcList_flipSide h₂.edges_loopless h₂.nonCrossing
    have hes₂'_in : ∀ e ∈ es₂', a₂ ≤ min e.u e.v ∧ max e.u e.v ≤ b₂ := by
      dsimp only [es₂']
      split_ifs
      · exact h₂.edges_in_interval
      · intro e he
        rcases List.mem_map.mp he with ⟨f, hf, rfl⟩
        exact h₂.edges_in_interval f hf
    have hes₂'_free : ∀ e ∈ es₂', e.side = s₁ → ¬ (min e.u e.v < v₂ ∧ v₂ < max e.u e.v) := by
      dsimp only [es₂']
      split_ifs with hs
      · subst hs; exact hs₂
      · intro e he hse
        rcases List.mem_map.mp he with ⟨f, hf, rfl⟩
        have hfs : f.side = s₂ := by
          have h1 : f.side.flip = s₁ := hse
          have h2 : s₁ = s₂.flip := ArcSide.eq_flip_of_ne hs
          rw [h2] at h1
          have := congrArg ArcSide.flip h1
          simpa using this
        exact hs₂ f hf hfs
    have hv1_lt_v2 : v₁ < v₂ := lt_of_le_of_lt hv1_pos.2 (lt_trans hb1a2 hv2_pos.1)
    let eNew : ArcEdge N := ⟨v₁, v₂, s₁⟩
    let vs := vs₁ ++ vs₂.reverse
    let es := es₁ ++ [eNew] ++ es₂'.reverse
    have hne₂_rev : vs₂.reverse ≠ [] := by simpa using h₂.hne
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil h₁.hne _
    have hlast : vs.getLast hne = a₂ := by
      rw [List.getLast_append_of_ne_nil _ hne₂_rev, List.getLast_reverse, h₂.head_eq]
    have hloopless : ∀ e ∈ es, e.u ≠ e.v := by
      intro e he
      simp only [es, List.mem_append, List.mem_singleton, List.mem_reverse] at he
      rcases he with (he1 | rfl) | he2
      · exact h₁.edges_loopless e he1
      · exact hv1_lt_v2.ne
      · exact hes₂'_loopless e he2
    have hnc : IsNonCrossingArcList P es := by
      rw [isNonCrossingArcList_iff_not_interleaves hloopless]
      have hnc1 := (isNonCrossingArcList_iff_not_interleaves h₁.edges_loopless).mp h₁.nonCrossing
      have hnc2 := (isNonCrossingArcList_iff_not_interleaves hes₂'_loopless).mp hes₂'_nc
      intro e₁ he₁ e₂ he₂ hne_e hside hinter
      simp only [es, List.mem_append, List.mem_singleton, List.mem_reverse] at he₁ he₂
      have h_e1_eNew : ∀ e ∈ es₁, e.side = s₁ → ¬ Interleaves e.u e.v v₁ v₂ := by
        intro e he hse hi
        have hin := h₁.edges_in_interval e he
        have hlt_max : max e.u e.v < v₂ := lt_of_le_of_lt hin.2 (lt_trans hb1a2 hv2_pos.1)
        rcases hi with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
        · simp only [min_eq_left hv1_lt_v2.le, max_eq_right hv1_lt_v2.le] at hA hB hC
          exact hs₁ e he hse ⟨hA, hB⟩
        · simp only [min_eq_left hv1_lt_v2.le, max_eq_right hv1_lt_v2.le] at hA hB hC
          exact not_lt.mpr hlt_max.le hC
      have h_e2_eNew : ∀ e ∈ es₂', e.side = s₁ → ¬ Interleaves e.u e.v v₁ v₂ := by
        intro e he hse hi
        have hin := hes₂'_in e he
        have hgt_min : v₁ < min e.u e.v := lt_of_le_of_lt hv1_pos.2 (lt_of_lt_of_le hb1a2 hin.1)
        rcases hi with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
        · simp only [min_eq_left hv1_lt_v2.le, max_eq_right hv1_lt_v2.le] at hA hB hC
          exact not_lt.mpr hgt_min.le hA
        · simp only [min_eq_left hv1_lt_v2.le, max_eq_right hv1_lt_v2.le] at hA hB hC
          exact hes₂'_free e he hse ⟨hB, hC⟩
      have h_e1_e2 : ∀ f₁ ∈ es₁, ∀ f₂ ∈ es₂', ¬ Interleaves f₁.u f₁.v f₂.u f₂.v := by
        intro f₁ hf₁ f₂ hf₂ hi
        have hin1 := h₁.edges_in_interval f₁ hf₁
        have hin2 := hes₂'_in f₂ hf₂
        have hsep : max f₁.u f₁.v < min f₂.u f₂.v :=
          lt_of_le_of_lt hin1.2 (lt_of_lt_of_le hb1a2 hin2.1)
        rcases hi with ⟨_, hB, _⟩ | ⟨hA, _, _⟩
        · exact not_lt.mpr hsep.le hB
        · exact not_lt.mpr (le_trans min_le_max hsep.le) hA
      rcases he₁ with (hA1 | rfl) | hA2 <;> rcases he₂ with (hB1 | rfl) | hB2
      · exact hnc1 e₁ hA1 e₂ hB1 hne_e hside hinter
      · exact h_e1_eNew e₁ hA1 hside hinter
      · exact h_e1_e2 e₁ hA1 e₂ hB2 hinter
      · exact h_e1_eNew e₂ hB1 hside.symm (interleaves_symm.mp hinter)
      · exact hne_e rfl
      · exact h_e2_eNew e₂ hB2 hside.symm (interleaves_symm.mp hinter)
      · exact h_e1_e2 e₂ hB1 e₁ hA2 (interleaves_symm.mp hinter)
      · exact h_e2_eNew e₁ hA2 hside hinter
      · exact hnc2 e₁ hA2 e₂ hB2 hne_e hside hinter
    refine ⟨vs, es, ⟨ha1b2, hne, ?_, ?_, ?_, ?_, ?_, ?_, hnc, ?_⟩⟩
    · rw [List.head_append_of_ne_nil h₁.hne, h₁.head_eq]
    · intro x
      simp only [vs, List.mem_append, List.mem_reverse, h₁.mem_iff, h₂.mem_iff]
      constructor
      · rintro (⟨hA, hB⟩ | ⟨hA, hB⟩)
        · exact ⟨hA, le_trans hB (le_trans hb1a2.le h₂.hab.le)⟩
        · exact ⟨le_trans (le_trans h₁.hab.le hb1a2.le) hA, hB⟩
      · rintro ⟨hA, hB⟩
        by_cases hx : x ≤ b₁
        · exact Or.inl ⟨hA, hx⟩
        · exact Or.inr ⟨Fin.mk_le_mk.mpr (by
            have : b₁.val < x.val := not_le.mp hx
            omega), hB⟩
    · rw [List.nodup_append]
      refine ⟨h₁.nodup, List.nodup_reverse.mpr h₂.nodup, fun x hx1 y hy2 heq => ?_⟩
      exact hdisj_vs x hx1 (List.mem_reverse.mp (heq ▸ hy2))
    · refine isChain_append_of_adj h₁.chain (isChain_reverse_symm h₂.chain) h₁.hne hne₂_rev ?_
      rw [P.bipartiteGraph_adj, List.head_reverse]
      exact hv1v2_col
    · rw [List.head_append_of_ne_nil h₁.hne, h₁.head_eq, hlast]
      exact hcol
    · have hreal := realizesArcChain_append h₁.realizes (realizesArcChain_reverse hes₂'_real)
        h₁.hne hne₂_rev s₁
      rw [List.head_reverse hne₂_rev] at hreal
      exact hreal
    · -- Invariant 2 at `a₂`: only `eNew` (on side `s₁`) can span `a₂`; `s₁.flip` is free!
      have hfree : ∀ e ∈ es, e.side = s₁.flip → ¬ (min e.u e.v < a₂ ∧ a₂ < max e.u e.v) := by
        intro e he hse hspan
        simp only [es, List.mem_append, List.mem_singleton, List.mem_reverse] at he
        rcases he with (he1 | rfl) | he2
        · have hin := h₁.edges_in_interval e he1
          exact not_lt.mpr (le_trans hin.2 hb1a2.le) hspan.2
        · exact s₁.flip_ne_self hse.symm
        · have hin := hes₂'_in e he2
          exact not_lt.mpr hin.1 hspan.1
      rintro ⟨hA, hB⟩
      cases hs1 : s₁
      · rcases hB with ⟨e, he, hs, hsp⟩
        exact hfree e he (by simpa [hs1] using hs) (by simpa [hlast] using hsp)
      · rcases hA with ⟨e, he, hs, hsp⟩
        exact hfree e he (by simpa [hs1] using hs) (by simpa [hlast] using hsp)

/-- **Lemma 1 (chained form)** (`lem:blockchain`, `main.tex:187-189`): induction merging a
nonempty sequence of adjacent blocks `S₁, ..., S_t` into a single non-crossing bichromatic
Hamiltonian path satisfying both block invariants. -/
theorem blockChain_hamiltonian_path {N : ℕ} {P : CollinearBichromatic N}
    (blocks : List (Fin N × Fin N)) (hne : blocks ≠ [])
    (hadj : blocks.IsChain fun p q => p.2.val + 1 = q.1.val)
    (hinv : ∀ p ∈ blocks, ∃ vs es, BlockPathInv P p.1 p.2 vs es) :
    ∃ (vs : List (Fin N)) (es : List (ArcEdge N)),
      BlockPathInv P (blocks.head hne).1 (blocks.getLast hne).2 vs es := by
  induction blocks with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    cases rest with
    | nil => exact hinv p (List.mem_cons_self ..)
    | cons q tail =>
      obtain ⟨vs₁, es₁, h₁⟩ := hinv p (List.mem_cons_self ..)
      have hrest_ne : q :: tail ≠ [] := List.cons_ne_nil _ _
      obtain ⟨hpq, hrest_adj⟩ := List.isChain_cons_cons.mp hadj
      obtain ⟨vs₂, es₂, h₂⟩ := ih hrest_ne hrest_adj fun r hr =>
        hinv r (List.mem_cons_of_mem p hr)
      exact blockChain_merge h₁ h₂ hpq

/-- **Lemma 2** (`lem:block`, `main.tex:214-245`): given the merged path `T_t` of the inner
blocks `[u + 1, v - 1]` satisfying both invariants and opposite-colored outer endpoints `u, v`,
construct a non-crossing bichromatic Hamiltonian path for the level-`l` block `[u, v]`
satisfying both invariants. -/
theorem levelBlock_hamiltonian_path {N : ℕ} {P : CollinearBichromatic N}
    {u u₁ b₁ v : Fin N} {vsT : List (Fin N)} {esT : List (ArcEdge N)}
    (huu1 : u.val + 1 = u₁.val) (hb1v : b₁.val + 1 = v.val)
    (hcol_uv : P.color u ≠ P.color v)
    (hT : BlockPathInv P u₁ b₁ vsT esT) :
    ∃ (vs : List (Fin N)) (es : List (ArcEdge N)), BlockPathInv P u v vs es := by
  have hu_lt_u1 : u < u₁ := Fin.mk_lt_mk.mpr (by omega)
  have hb1_lt_v : b₁ < v := Fin.mk_lt_mk.mpr (by omega)
  have huv : u < v := lt_trans (lt_trans hu_lt_u1 hT.hab) hb1_lt_v
  have hv1_pos := hT.last_gt_head
  set v₁ := vsT.getLast hT.hne
  obtain ⟨sFree, hsFree⟩ := hT.exists_free_side
  have hu_not_mem : u ∉ vsT := fun h => not_lt.mpr ((hT.mem_iff u).mp h).1 hu_lt_u1
  have hv_not_mem : v ∉ vsT := fun h => not_lt.mpr ((hT.mem_iff v).mp h).2 hb1_lt_v
  have hmem_uv : ∀ x : Fin N, x = u ∨ x = v ∨ x ∈ vsT ↔ u ≤ x ∧ x ≤ v := by
    intro x
    rw [hT.mem_iff]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, huv.le⟩
      · exact ⟨huv.le, le_rfl⟩
      · exact ⟨le_trans hu_lt_u1.le h1, le_trans h2 hb1_lt_v.le⟩
    · rintro ⟨h1, h2⟩
      have h1' : u.val ≤ x.val := h1
      have h2' : x.val ≤ v.val := h2
      rcases Nat.eq_or_lt_of_le h1' with heq1 | hlt1
      · left; exact Fin.ext heq1.symm
      · rcases Nat.eq_or_lt_of_le h2' with heq2 | hlt2
        · right; left; exact Fin.ext heq2
        · right; right
          exact ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  by_cases hcol_uu1 : P.color u = P.color u₁
  · -- Case 1 (`main.tex:243`): `u` and `u₁` have the same color (e.g. both red, `v` and `v₁`
    -- both blue). Draw `(u, v)` and `(v, u₁)` on the side `sFree.flip` (opposite to `sFree`),
    -- keeping `sFree` free at `v₁`.
    let sDraw := sFree.flip
    let e1 : ArcEdge N := ⟨u, v, sDraw⟩
    let e2 : ArcEdge N := ⟨v, u₁, sDraw⟩
    let vs := u :: v :: vsT
    let es := e1 :: e2 :: esT
    have hne : vs ≠ [] := List.cons_ne_nil _ _
    have hlast : vs.getLast hne = v₁ := by
      simp [vs, List.getLast_cons hT.hne, v₁]
    have hloopless : ∀ e ∈ es, e.u ≠ e.v := by
      intro e he
      simp only [es, List.mem_cons] at he
      rcases he with rfl | rfl | heT
      · exact huv.ne
      · exact (lt_trans hT.hab hb1_lt_v).ne'
      · exact hT.edges_loopless e heT
    have hnc : IsNonCrossingArcList P es := by
      rw [isNonCrossingArcList_iff_not_interleaves hloopless]
      have hncT := (isNonCrossingArcList_iff_not_interleaves hT.edges_loopless).mp hT.nonCrossing
      have h_outer : ∀ e ∈ esT, ¬ Interleaves e.u e.v u v := by
        intro e he hi
        have hin := hT.edges_in_interval e he
        have h1 : u < min e.u e.v := lt_of_lt_of_le hu_lt_u1 hin.1
        have h2 : max e.u e.v < v := lt_of_le_of_lt hin.2 hb1_lt_v
        rcases hi with ⟨hA, _, _⟩ | ⟨_, _, hC⟩
        · simp only [min_eq_left huv.le] at hA
          exact not_lt.mpr h1.le hA
        · simp only [max_eq_right huv.le] at hC
          exact not_lt.mpr h2.le hC
      have h_e2_T : ∀ e ∈ esT, ¬ Interleaves e.u e.v v u₁ := by
        intro e he hi
        have hin := hT.edges_in_interval e he
        have hlt_u1v : u₁ < v := lt_trans hT.hab hb1_lt_v
        have h2 : max e.u e.v < v := lt_of_le_of_lt hin.2 hb1_lt_v
        rcases hi with ⟨hA, _, _⟩ | ⟨_, _, hC⟩
        · simp only [min_eq_right hlt_u1v.le] at hA
          exact not_lt.mpr hin.1 hA
        · simp only [max_eq_left hlt_u1v.le] at hC
          exact not_lt.mpr h2.le hC
      have h_e1_e2 : ¬ Interleaves u v v u₁ := by
        have hlt_u1v : u₁ < v := lt_trans hT.hab hb1_lt_v
        rw [interleaves_iff]
        simp [min_eq_left huv.le, max_eq_right huv.le,
          min_eq_right hlt_u1v.le, max_eq_left hlt_u1v.le, not_lt.mpr hu_lt_u1.le]
      intro a ha b hb hne_ab hside hinter
      simp only [es, List.mem_cons] at ha hb
      rcases ha with rfl | rfl | haT <;> rcases hb with rfl | rfl | hbT
      · exact hne_ab rfl
      · exact h_e1_e2 hinter
      · exact h_outer b hbT (interleaves_symm.mp hinter)
      · exact h_e1_e2 (interleaves_symm.mp hinter)
      · exact hne_ab rfl
      · exact h_e2_T b hbT (interleaves_symm.mp hinter)
      · exact h_outer a haT hinter
      · exact h_e2_T a haT hinter
      · exact hncT a haT b hbT hne_ab hside hinter
    have hreal : RealizesArcChain vs es := by
      have hTreal := hT.realizes
      have hTlen := hTreal.length_add_one
      refine ⟨by simp [vs, es]; omega, fun i hi => ?_⟩
      match i with
      | 0 => rfl
      | 1 =>
        simp only [es, vs, List.getElem_cons_succ, List.getElem_cons_zero, e2, ArcEdge.toSym2_eq]
        rw [← List.head_eq_getElem_zero hT.hne, hT.head_eq]
      | j + 2 =>
        simp only [es, vs, List.getElem_cons_succ]
        exact hTreal.edge_eq j (by simpa [es] using hi)
    refine ⟨vs, es, ⟨huv, hne, rfl, ?_, ?_, ?_, ?_, hreal, hnc, ?_⟩⟩
    · intro x
      simpa [vs] using hmem_uv x
    · simp only [vs, List.nodup_cons, List.mem_cons, huv.ne, hu_not_mem, hv_not_mem, or_self,
        not_false_eq_true, hT.nodup, and_self]
    · simp only [vs, List.isChain_cons_cons, P.bipartiteGraph_adj]
      refine ⟨hcol_uv, ?_⟩
      cases hvsT : vsT with
      | nil => exact absurd hvsT hT.hne
      | cons hd tl =>
        have hhd : hd = u₁ := by
          have := hT.head_eq
          simpa [hvsT] using this
        subst hhd
        simp only [List.isChain_cons_cons, P.bipartiteGraph_adj]
        exact ⟨by rw [← hcol_uu1]; exact hcol_uv.symm, hvsT ▸ hT.chain⟩
    · rw [List.head_cons, hlast, hcol_uu1]
      simpa [hT.head_eq, v₁] using hT.end_color_ne
    · have hfree : ∀ e ∈ es, e.side = sFree → ¬ (min e.u e.v < v₁ ∧ v₁ < max e.u e.v) := by
        intro e he hse hsp
        simp only [es, List.mem_cons] at he
        rcases he with rfl | rfl | heT
        · exact sFree.flip_ne_self hse
        · exact sFree.flip_ne_self hse
        · exact hsFree e heT hse hsp
      rintro ⟨hA, hB⟩
      cases sFree
      · rcases hA with ⟨e, he, hs, hsp⟩; exact hfree e he hs (by simpa [hlast] using hsp)
      · rcases hB with ⟨e, he, hs, hsp⟩; exact hfree e he hs (by simpa [hlast] using hsp)
  · -- Case 2 (`main.tex:244`): `u` and `u₁` have different colors (so `v₁` and `v` have
    -- different colors). Draw `(v₁, v)` on side `sFree` and `(u, v)` on side `sFree`.
    -- Path: `u :: v :: vsT.reverse`, endpoints `u` and `u₁`.
    have hv_v1_col : P.color v ≠ P.color v₁ := by
      have hc_v : P.color v = (P.color u).flip := PointColor.eq_flip_of_ne hcol_uv.symm
      have hc_u1 : P.color u₁ = (P.color u).flip := PointColor.eq_flip_of_ne (Ne.symm hcol_uu1)
      have hc_v1 : P.color v₁ = P.color u := by
        have h1 := hT.end_color_ne
        rw [hT.head_eq, hc_u1] at h1
        have h2 := PointColor.eq_flip_of_ne h1.symm
        simpa using h2
      rw [hc_v, hc_v1]
      exact PointColor.flip_ne_self _
    let e1 : ArcEdge N := ⟨u, v, sFree⟩
    let e2 : ArcEdge N := ⟨v, v₁, sFree⟩
    let vs := u :: v :: vsT.reverse
    let es := e1 :: e2 :: esT.reverse
    have hneT_rev : vsT.reverse ≠ [] := by simpa using hT.hne
    have hne : vs ≠ [] := List.cons_ne_nil _ _
    have hlast : vs.getLast hne = u₁ := by
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hneT_rev,
        List.getLast_reverse, hT.head_eq]
    have hv1_lt_v : v₁ < v := lt_of_le_of_lt hv1_pos.2 hb1_lt_v
    have hloopless : ∀ e ∈ es, e.u ≠ e.v := by
      intro e he
      simp only [es, List.mem_cons, List.mem_reverse] at he
      rcases he with rfl | rfl | heT
      · exact huv.ne
      · exact hv1_lt_v.ne'
      · exact hT.edges_loopless e heT
    have hnc : IsNonCrossingArcList P es := by
      rw [isNonCrossingArcList_iff_not_interleaves hloopless]
      have hncT := (isNonCrossingArcList_iff_not_interleaves hT.edges_loopless).mp hT.nonCrossing
      have h_outer : ∀ e ∈ esT, ¬ Interleaves e.u e.v u v := by
        intro e he hi
        have hin := hT.edges_in_interval e he
        have h1 : u < min e.u e.v := lt_of_lt_of_le hu_lt_u1 hin.1
        have h2 : max e.u e.v < v := lt_of_le_of_lt hin.2 hb1_lt_v
        rcases hi with ⟨hA, _, _⟩ | ⟨_, _, hC⟩
        · simp only [min_eq_left huv.le] at hA
          exact not_lt.mpr h1.le hA
        · simp only [max_eq_right huv.le] at hC
          exact not_lt.mpr h2.le hC
      have h_e2_T : ∀ e ∈ esT, e.side = sFree → ¬ Interleaves e.u e.v v v₁ := by
        intro e he hse hi
        have hin := hT.edges_in_interval e he
        have h2 : max e.u e.v < v := lt_of_le_of_lt hin.2 hb1_lt_v
        rcases hi with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
        · simp only [min_eq_right hv1_lt_v.le, max_eq_left hv1_lt_v.le] at hA hB hC
          exact hsFree e he hse ⟨hA, hB⟩
        · simp only [min_eq_right hv1_lt_v.le, max_eq_left hv1_lt_v.le] at hA hB hC
          exact not_lt.mpr h2.le hC
      have h_e1_e2 : ¬ Interleaves u v v v₁ := by
        have hu_lt_v1 : u < v₁ := lt_trans hu_lt_u1 hv1_pos.1
        rw [interleaves_iff]
        simp [min_eq_left huv.le, max_eq_right huv.le,
          min_eq_right hv1_lt_v.le, max_eq_left hv1_lt_v.le, not_lt.mpr hu_lt_v1.le]
      intro a ha b hb hne_ab hside hinter
      simp only [es, List.mem_cons, List.mem_reverse] at ha hb
      rcases ha with rfl | rfl | haT <;> rcases hb with rfl | rfl | hbT
      · exact hne_ab rfl
      · exact h_e1_e2 hinter
      · exact h_outer b hbT (interleaves_symm.mp hinter)
      · exact h_e1_e2 (interleaves_symm.mp hinter)
      · exact hne_ab rfl
      · exact h_e2_T b hbT hside.symm (interleaves_symm.mp hinter)
      · exact h_outer a haT hinter
      · exact h_e2_T a haT hside hinter
      · exact hncT a haT b hbT hne_ab hside hinter
    have hreal : RealizesArcChain vs es := by
      have hTreal := realizesArcChain_reverse hT.realizes
      have hTlen := hT.realizes.length_add_one
      refine ⟨by simp [vs, es]; omega, fun i hi => ?_⟩
      match i with
      | 0 => rfl
      | 1 =>
        simp only [es, vs, List.getElem_cons_succ, List.getElem_cons_zero, e2, ArcEdge.toSym2_eq]
        rw [← List.head_eq_getElem_zero hneT_rev, List.head_reverse]
      | j + 2 =>
        simp only [es, vs, List.getElem_cons_succ]
        exact hTreal.edge_eq j (by simpa [es] using hi)
    refine ⟨vs, es, ⟨huv, hne, rfl, ?_, ?_, ?_, ?_, hreal, hnc, ?_⟩⟩
    · intro x
      simpa [vs, List.mem_reverse] using hmem_uv x
    · simp only [vs, List.nodup_cons, List.mem_cons, List.mem_reverse, huv.ne, hu_not_mem,
        hv_not_mem, or_self, not_false_eq_true, List.nodup_reverse.mpr hT.nodup, and_self]
    · simp only [vs, List.isChain_cons_cons, P.bipartiteGraph_adj]
      refine ⟨hcol_uv, ?_⟩
      cases hrev : vsT.reverse with
      | nil => exact absurd hrev hneT_rev
      | cons hd tl =>
        have hhd : hd = v₁ := by
          have := List.head_reverse hneT_rev
          simpa [hrev, v₁] using this
        subst hhd
        simp only [List.isChain_cons_cons, P.bipartiteGraph_adj]
        exact ⟨hv_v1_col, hrev ▸ isChain_reverse_symm hT.chain⟩
    · rw [List.head_cons, hlast]
      exact hcol_uu1
    · -- Invariant 2 at `u₁`: `sFree.flip` has no edges from `e1, e2`, and no edge in `esT`
      -- has left endpoint `< u₁`!
      have hfree : ∀ e ∈ es, e.side = sFree.flip → ¬ (min e.u e.v < u₁ ∧ u₁ < max e.u e.v) := by
        intro e he hse hsp
        simp only [es, List.mem_cons, List.mem_reverse] at he
        rcases he with rfl | rfl | heT
        · exact sFree.flip_ne_self hse.symm
        · exact sFree.flip_ne_self hse.symm
        · have hin := hT.edges_in_interval e heT
          exact not_lt.mpr hin.1 hsp.1
      rintro ⟨hA, hB⟩
      cases hs : sFree
      · rcases hB with ⟨e, he, hse, hsp⟩
        exact hfree e he (by simpa [hs] using hse) (by simpa [hlast] using hsp)
      · rcases hA with ⟨e, he, hse, hsp⟩
        exact hfree e he (by simpa [hs] using hse) (by simpa [hlast] using hsp)

/-- Strong induction building a block path satisfying both invariants for any closed interval
`[a, b]` (`a < b`) that is closed under a hierarchical bichromatic matching `σ`
(`main.tex:178-252`). -/
theorem blockPath_of_closed_interval {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) (hH : IsHierarchicalMatching σ) :
    ∀ (len : ℕ) (a b : Fin N), b.val - a.val = len → a < b →
      (∀ x : Fin N, a ≤ x → x ≤ b → a ≤ σ x ∧ σ x ≤ b) →
      ∃ (vs : List (Fin N)) (es : List (ArcEdge N)), BlockPathInv P a b vs es := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro a b hlen hab hclosed
    have hσa_in := hclosed a le_rfl hab.le
    have hσa_gt : a < σ a := lt_of_le_of_ne hσa_in.1 (hM.ne_self a).symm
    -- First check whether `σ a = b` (a single matched block `[a, b]`) or `σ a < b` (a chain of
    -- two closed sub-intervals `[a, σ a]` and `[σ a + 1, b]`).
    by_cases hfull : σ a = b
    · by_cases hadj : a.val + 1 = b.val
      · -- Level 1 block (`[a, b] = {a, b}`)
        have hcol : P.color a ≠ P.color b := by rw [← hfull]; exact (hM.color_ne a).symm
        exact ⟨[a, b], [⟨a, b, .above⟩], levelOne_blockPathInv hadj hcol⟩
      · -- Level `l ≥ 2` block: `[a + 1, b - 1]` is closed under `σ`!
        have ha1_lt : a.val + 1 < N := by omega
        have hb1_lt : b.val - 1 < N := by omega
        let u₁ : Fin N := ⟨a.val + 1, ha1_lt⟩
        let b₁ : Fin N := ⟨b.val - 1, hb1_lt⟩
        have hclosed_inner : ∀ x : Fin N, u₁ ≤ x → x ≤ b₁ → u₁ ≤ σ x ∧ σ x ≤ b₁ := by
          intro x hx1 hx2
          have hx1' : a.val + 1 ≤ x.val := hx1
          have hx2' : x.val ≤ b.val - 1 := hx2
          have hax : a < x := Fin.mk_lt_mk.mpr (by omega)
          have hxb : x < b := Fin.mk_lt_mk.mpr (by have : a.val < b.val := hab; omega)
          have hσx := hclosed x hax.le hxb.le
          have hσx_ne_a : σ x ≠ a := fun h => hxb.ne (by rw [← hfull, ← h, hM.involutive])
          have hσx_ne_b : σ x ≠ b := fun h => hax.ne' (by rw [← hfull] at h; exact σ.injective h)
          have hgt_a : a < σ x := lt_of_le_of_ne hσx.1 (Ne.symm hσx_ne_a)
          have hlt_b : σ x < b := lt_of_le_of_ne hσx.2 hσx_ne_b
          exact ⟨Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt_a),
            Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt_b)⟩
        have hu1_lt_b1 : u₁ < b₁ := by
          have hσu1 := hclosed_inner u₁ le_rfl (Fin.mk_le_mk.mpr (by
            have : a.val < b.val := hab; omega))
          exact lt_of_lt_of_le (lt_of_le_of_ne hσu1.1 (hM.ne_self u₁).symm) hσu1.2
        have hlen' : b₁.val - u₁.val < len := by
          have : a.val < b.val := hab
          dsimp only [u₁, b₁]
          omega
        obtain ⟨vsT, esT, hT⟩ := ih (b₁.val - u₁.val) hlen' u₁ b₁ rfl hu1_lt_b1 hclosed_inner
        have hcol_ab : P.color a ≠ P.color b := by rw [← hfull]; exact (hM.color_ne a).symm
        exact levelBlock_hamiltonian_path rfl (by
          dsimp only [b₁]; have : a.val < b.val := hab; omega) hcol_ab hT
    · -- Split `[a, b]` into `[a, σ a]` and `[σ a + 1, b]`, both closed under `σ`!
      have hσa_lt_b : σ a < b := lt_of_le_of_ne hσa_in.2 hfull
      have hclosed1 : ∀ x : Fin N, a ≤ x → x ≤ σ a → a ≤ σ x ∧ σ x ≤ σ a := by
        intro x hx1 hx2
        rcases eq_or_lt_of_le hx1 with rfl | hax
        · exact ⟨hσa_gt.le, le_rfl⟩
        rcases eq_or_lt_of_le hx2 with rfl | hxσa
        · rw [hM.involutive]; exact ⟨le_rfl, hσa_gt.le⟩
        have hnc := (isHierarchicalMatching_iff_isNoncrossingMatching hM).mp hH
        have hmem := hnc.apply_mem_Ioo hM.involutive hax hxσa
        exact ⟨hmem.1.le, hmem.2.le⟩
      have ha2_lt : (σ a).val + 1 < N := by
        have : (σ a).val < b.val := hσa_lt_b
        omega
      let a₂ : Fin N := ⟨(σ a).val + 1, ha2_lt⟩
      have hclosed2 : ∀ x : Fin N, a₂ ≤ x → x ≤ b → a₂ ≤ σ x ∧ σ x ≤ b := by
        intro x hx1 hx2
        have hx1' : (σ a).val + 1 ≤ x.val := hx1
        have hgt : σ a < x := Fin.mk_lt_mk.mpr (Nat.lt_of_succ_le hx1')
        have hσx := hclosed x (lt_trans hσa_gt hgt).le hx2
        have hσx_gt : σ a < σ x := by
          by_contra hle
          push Not at hle
          have hback := hclosed1 (σ x) hσx.1 hle
          rw [hM.involutive] at hback
          exact not_lt.mpr hback.2 hgt
        exact ⟨Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hσx_gt), hσx.2⟩
      have ha2_lt_b : a₂ < b := by
        have hσa2 := hclosed2 a₂ le_rfl (Fin.mk_le_mk.mpr (by
          have : (σ a).val < b.val := hσa_lt_b; omega))
        exact lt_of_lt_of_le (lt_of_le_of_ne hσa2.1 (hM.ne_self a₂).symm) hσa2.2
      have hlen1 : (σ a).val - a.val < len := by
        have : (σ a).val < b.val := hσa_lt_b
        omega
      have hlen2 : b.val - a₂.val < len := by
        have : a.val < (σ a).val := hσa_gt
        have : (σ a).val < b.val := hσa_lt_b
        dsimp only [a₂]
        omega
      obtain ⟨vs₁, es₁, h₁⟩ := ih _ hlen1 a (σ a) rfl hσa_gt hclosed1
      obtain ⟨vs₂, es₂, h₂⟩ := ih _ hlen2 a₂ b rfl ha2_lt_b hclosed2
      exact blockChain_merge h₁ h₂ rfl

/-- **Section 2.1 Theorem** (`main.tex:250-252`): for any balanced collinear bichromatic point
set (`|R| = |B| > 0`) on `y = 0`, there always exists a non-crossing bichromatic Hamiltonian
path whose edges are open circular arcs above or below `y = 0`. -/
theorem collinear_exists_noncrossing_hamiltonian_path {N : ℕ} (P : CollinearBichromatic N)
    (hbal : P.IsBalanced) (hN : 0 < N) :
    ∃ (vs : List (Fin N)) (es : List (ArcEdge N)), IsNonCrossingHamPath P vs es := by
  obtain ⟨σ, hM, hH⟩ := exists_hierarchical_bichromaticMatching P hbal
  have hN2 : 2 ≤ N := by
    have := hbal.two_mul_red_eq
    omega
  let a : Fin N := ⟨0, hN⟩
  let b : Fin N := ⟨N - 1, by omega⟩
  have hab : a < b := Fin.mk_lt_mk.mpr (by omega)
  have hclosed : ∀ x : Fin N, a ≤ x → x ≤ b → a ≤ σ x ∧ σ x ≤ b := by
    intro x _ _
    exact ⟨Fin.mk_le_mk.mpr (Nat.zero_le _), Fin.mk_le_mk.mpr (by omega)⟩
  obtain ⟨vs, es, hinv⟩ := blockPath_of_closed_interval hM hH (b.val - a.val) a b rfl hab hclosed
  refine ⟨vs, es, hinv.hne, hinv.nodup, fun v => ?_, hinv.chain, hinv.realizes, hinv.nonCrossing⟩
  exact (hinv.mem_iff v).mpr ⟨Fin.mk_le_mk.mpr (Nat.zero_le _), Fin.mk_le_mk.mpr (by omega)⟩


end

end Papers.arxiv_1911_08924
