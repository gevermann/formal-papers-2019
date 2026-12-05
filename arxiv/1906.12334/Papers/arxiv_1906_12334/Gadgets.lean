module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxin Zhou, Fan Zhang, Xuemin Lin,
   Wenjie Zhang, Chen Chen, "K-Core Maximization through Edge Additions", arXiv:1906.12334,
   https://arxiv.org/abs/1906.12334. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_1906_12334.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Combinatorial Reduction Gadgets for Theorems 1 and 2

This module constructs and analyzes the unified graph gadget `mcGadgetGraph` underlying the
reductions from Maximum Coverage (MC) to the Edge $k$-Core problem in Theorem 1 (`the:np-hard`,
`p = 1`) and Theorem 2 (`the:inapprox`, `p ≥ 3`) of Zhongxin Zhou, Fan Zhang, Xuemin Lin,
Wenjie Zhang, and Chen Chen, *K-Core Maximization through Edge Additions* (`arXiv:1906.12334`).

## Main definitions

* `Papers.arxiv_1906_12334.GadgetVert`: vertex carrier
  `Fin (k + 1) ⊕ (Fin c × Fin (d + 3)) ⊕ (Fin d × Fin p)` decomposing the reduction graph into
  the $(k+1)$-clique $Q$, the $c$ set-cycles $M_i$ of length $d + 3$, and the $d$ element gadgets
  $L_j$ (singletons for `p = 1`, or $p$-cycles for `p ≥ 3`).
* `Papers.arxiv_1906_12334.mcGadgetGraph`: the simple graph constructed from a Boolean
  set-element incidence matrix `mem : Fin c → Fin d → Bool`, degree constraint `k ≥ 3`, and
  loop length `p`.
* `Papers.arxiv_1906_12334.coveredElems`, `Papers.arxiv_1906_12334.optCoverage`: elements
  covered by a family of sets and the optimal Maximum Coverage value under budget `b`.

## Main results

* `Papers.arxiv_1906_12334.optFollowers_congr`: graph-isomorphism invariance of `optFollowers`.
* `Papers.arxiv_1906_12334.kCoreVerts_mcGadgetGraph`: the initial $k$-core is exactly $Q$.
* `Papers.arxiv_1906_12334.card_followers_solutionA`: adding the $b$ canonical edges
  $(u^i_{d+1}, u^i_{d+3})$ for $i \in I$ yields exact follower count
  $|I|(d + 3) + p \cdot |\bigcup_{i \in I} T_i|$.
* `Papers.arxiv_1906_12334.optFollowers_mcGadgetGraph_one`: exact identity for Theorem 1
  (`p = 1`, `b ≤ c`): $\mathrm{OPT}_{\mathrm{EKC}} = b(d + 3) + \mathrm{OPT}_{\mathrm{MC}}$.
* `Papers.arxiv_1906_12334.optFollowers_mcGadgetGraph_bounds`: completeness and soundness bounds
  for Theorem 2 (`p ≥ 3`, `b ≤ c`):
  $b(d + 3) + p \cdot \mathrm{OPT}_{\mathrm{MC}} \le \mathrm{OPT}_{\mathrm{EKC}} \le
   b(d + 3) + p \cdot (\mathrm{OPT}_{\mathrm{MC}} + 2b)$.
-/

public section

namespace Papers.arxiv_1906_12334

open Finset SimpleGraph

section IsoInvariance

variable {V W : Type*}

/-- Graph-isomorphism equivariance of `kCoreStep`. -/
theorem map_kCoreStep {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) (S : Finset V) :
    (kCoreStep G k S).map e.toEquiv.toEmbedding =
      kCoreStep H k (S.map e.toEquiv.toEmbedding) := by
  have hcard : ∀ v : V, #((S.map e.toEquiv.toEmbedding).filter (H.Adj (e.toEquiv v))) =
      #(S.filter (G.Adj v)) := fun v ↦ by
    refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun x hx ↦ ?_)
    · rcases Finset.mem_filter.mp hy with ⟨hyS, hadj⟩
      rcases Finset.mem_map.mp hyS with ⟨x, hxS, rfl⟩
      have hsym : e.symm (e.toEquiv.toEmbedding x) = x := e.symm_apply_apply x
      rw [hsym]
      refine Finset.mem_filter.mpr ⟨hxS, e.map_rel_iff.mp ?_⟩
      simpa only [RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] using hadj
    · rcases Finset.mem_filter.mp hx with ⟨hxS, hadj⟩
      refine ⟨e x, Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨x, hxS, rfl⟩, ?_⟩, e.symm_apply_apply x⟩
      simpa only [RelIso.coe_fn_toEquiv] using e.map_rel_iff.mpr hadj
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_kCoreStep_iff]
  constructor
  · rintro ⟨v, ⟨hvS, hdeg⟩, rfl⟩
    refine ⟨⟨v, hvS, rfl⟩, ?_⟩
    have hc := hcard v
    omega
  · rintro ⟨⟨v, hvS, rfl⟩, hdeg⟩
    refine ⟨v, ⟨hvS, ?_⟩, rfl⟩
    have hc := hcard v
    omega

/-- Graph-isomorphism equivariance of `kCoreVerts`. -/
theorem map_kCoreVerts {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    (kCoreVerts G k).map e.toEquiv.toEmbedding = kCoreVerts H k := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hit : ∀ t : ℕ, ((kCoreStep G k)^[t] Finset.univ).map e.toEquiv.toEmbedding =
      (kCoreStep H k)^[t] Finset.univ := fun t ↦ by
    induction t with
    | zero =>
      ext w
      simp only [Function.iterate_zero, id_eq, Finset.mem_map, Finset.mem_univ,
        Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨e.symm w, e.apply_symm_apply w⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_kCoreStep, ih]
  exact (hit (Fintype.card V)).trans (by rw [hcard]; rfl)

/-- Transport embedding of unordered vertex pairs along a graph isomorphism. -/
def sym2MapEmb {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map e, fun p q h ↦ by
    have hinv := congrArg (Sym2.map e.symm) h
    simpa only [Sym2.map_map, Function.comp_def, RelIso.symm_apply_apply, Sym2.map_id', id_eq]
      using hinv⟩

/-- Graph-isomorphism invariance of follower counts under transport of added edges. -/
theorem card_followers_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) (A : Finset (Sym2 V)) :
    #(followers H k (A.map (sym2MapEmb e))) = #(followers G k A) := by
  let A' := A.map (sym2MapEmb e)
  have hsym2 : ∀ p : Sym2 V, sym2MapEmb e p = Sym2.map e p := fun _ ↦ rfl
  have hiso : addEdges G A ≃g addEdges H A' :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [addEdges_adj_iff, A', Finset.mem_map, hsym2]
        constructor
        · rintro (hH | ⟨⟨p, hpA, hpeq⟩, hne⟩)
          · exact Or.inl (e.map_rel_iff.mp hH)
          · refine Or.inr ⟨?_, fun h ↦ hne (congrArg e h)⟩
            have hinv : Sym2.map e.symm (Sym2.map e p) =
                Sym2.map e.symm s(e.toEquiv u, e.toEquiv v) :=
              congrArg (Sym2.map e.symm) hpeq
            simp only [Sym2.map_map, Function.comp_def, RelIso.coe_fn_toEquiv,
              RelIso.symm_apply_apply, Sym2.map_id', id_eq, Sym2.map_mk] at hinv
            rwa [← hinv]
        · rintro (hG | ⟨hA, hne⟩)
          · exact Or.inl (e.map_rel_iff.mpr hG)
          · exact Or.inr ⟨⟨s(u, v), hA, by simp [Sym2.map_mk]⟩, fun h ↦ hne (e.injective h)⟩ }
  rw [card_followers_eq_sub, card_followers_eq_sub]
  have h1 : #(edgeKCoreVerts H k A') = #(edgeKCoreVerts G k A) := by
    change #(kCoreVerts (addEdges H A') k) = #(kCoreVerts (addEdges G A) k)
    rw [← map_kCoreVerts hiso k, Finset.card_map]
  have h2 : #(kCoreVerts H k) = #(kCoreVerts G k) := by
    rw [← map_kCoreVerts e k, Finset.card_map]
  change #(edgeKCoreVerts H k A') - #(kCoreVerts H k) = #(edgeKCoreVerts G k A) - #(kCoreVerts G k)
  rw [h1, h2]

private lemma optFollowers_le_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k b : ℕ) :
    optFollowers G k b ≤ optFollowers H k b := by
  obtain ⟨A, hA, hcard, heq⟩ := exists_card_followers_eq_optFollowers G k b
  rw [← heq, ← card_followers_map_iso e k A]
  refine card_followers_le_optFollowers (k := k) (isCandidateEdgeSet_iff.mpr fun e' he' ↦ ?_)
    (by rwa [Finset.card_map])
  rcases Finset.mem_map.mp he' with ⟨p, hpA, rfl⟩
  change IsCandidateEdge H (Sym2.map e p)
  induction p with
  | h u v =>
    have hcand := isCandidateEdge_mk_iff.mp (isCandidateEdgeSet_iff.mp hA _ hpA)
    simp only [Sym2.map_mk, isCandidateEdge_mk_iff]
    exact ⟨fun h ↦ hcand.1 (e.injective h), fun h ↦ hcand.2 (e.map_rel_iff.mp h)⟩

/-- Graph-isomorphism invariance of `optFollowers`. -/
theorem optFollowers_congr {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k b : ℕ) :
    optFollowers G k b = optFollowers H k b :=
  le_antisymm (optFollowers_le_of_iso e k b) (optFollowers_le_of_iso e.symm k b)

end IsoInvariance

section CycleCutHelper

/-- **2-edge-connectivity of a cycle `C_L` (`L ≥ 3`)**: for any proper nonempty subset `X` of
`Fin L`, there are at least `2` directed boundary pairs `(x, y)` with `x ∈ X`, `y ∉ X`, and
`y` adjacent to `x` on the `L`-cycle. -/
private lemma two_le_cycle_cut {L : ℕ} (hL : 3 ≤ L) (X : Finset (Fin L))
    (hne : X.Nonempty) (hproper : X ≠ Finset.univ) :
    let cycAdj : Fin L → Fin L → Prop :=
      fun a b ↦ (a.1 + 1) % L = b.1 ∨ (b.1 + 1) % L = a.1
    2 ≤ ∑ x ∈ X, #((Finset.univ \ X).filter fun y ↦ cycAdj x y) := by
  intro cycAdj
  have hcompl : (Finset.univ \ X).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hproper (Finset.Subset.antisymm (Finset.subset_univ _) h)
  let next : Fin L → Fin L := fun a ↦ ⟨(a.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hnext_inj : Function.Injective next := by
    intro a b h
    have hval : (a.1 + 1) % L = (b.1 + 1) % L := congrArg Fin.val h
    have ha := a.isLt; have hb := b.isLt
    by_cases ha' : a.1 + 1 < L <;> by_cases hb' : b.1 + 1 < L
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval
      exact Fin.ext (by omega)
    · have hbL : b.1 + 1 = L := by omega
      rw [Nat.mod_eq_of_lt ha', hbL, Nat.mod_self] at hval
      omega
    · have haL : a.1 + 1 = L := by omega
      rw [haL, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hval
      omega
    · exact Fin.ext (by omega)
  have hiter_reach : ∀ x y : Fin L, ∃ t < L, next^[t] x = y := by
    intro x y
    have hval : ∀ t : ℕ, (next^[t] x).1 = (x.1 + t) % L := fun t ↦ by
      induction t with
      | zero => simp [Nat.mod_eq_of_lt x.isLt]
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        simp only [next, ih, Nat.mod_add_mod, Nat.add_assoc]
    let t := (y.1 + L - x.1) % L
    refine ⟨t, Nat.mod_lt _ (by omega), Fin.ext ?_⟩
    rw [hval t]
    have hx := x.isLt; have hy := y.isLt
    have hsum : (x.1 + (y.1 + L - x.1) % L) % L = (x.1 + (y.1 + L - x.1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hsum]
    have hadd : x.1 + (y.1 + L - x.1) = y.1 + L := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  -- Find a forward crossing x₁ ∈ X with next x₁ ∉ X.
  have hex_fwd : ∃ x₁ ∈ X, next x₁ ∉ X := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y₀, hy₀⟩ := hcompl
    have hy₀_not : y₀ ∉ X := (Finset.mem_sdiff.mp hy₀).2
    obtain ⟨t, _, ht⟩ := hiter_reach x₀ y₀
    have aux : ∀ n : ℕ, next^[n] x₀ ∉ X → ∃ x₁ ∈ X, next x₁ ∉ X := by
      intro n
      induction n with
      | zero => intro h; exact absurd hx₀ h
      | succ n ih =>
        intro hn
        by_cases hprev : next^[n] x₀ ∈ X
        · exact ⟨next^[n] x₀, hprev, by rwa [Function.iterate_succ_apply'] at hn⟩
        · exact ih hprev
    exact aux t (ht.symm ▸ hy₀_not)
  -- Find a backward crossing x₂ ∈ X with y₂ ∉ X and next y₂ = x₂.
  have hex_bwd : ∃ y₂ ∉ X, next y₂ ∈ X := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y₀, hy₀⟩ := hcompl
    have hy₀_not : y₀ ∉ X := (Finset.mem_sdiff.mp hy₀).2
    obtain ⟨t, _, ht⟩ := hiter_reach y₀ x₀
    have aux : ∀ n : ℕ, next^[n] y₀ ∈ X → ∃ y₂ ∉ X, next y₂ ∈ X := by
      intro n
      induction n with
      | zero => intro h; exact absurd h hy₀_not
      | succ n ih =>
        intro hn
        by_cases hprev : next^[n] y₀ ∈ X
        · exact ih hprev
        · exact ⟨next^[n] y₀, hprev, by rwa [Function.iterate_succ_apply'] at hn⟩
    exact aux t (ht.symm ▸ hx₀)
  obtain ⟨x₁, hx₁, hnx₁⟩ := hex_fwd
  obtain ⟨y₂, hy₂, hny₂⟩ := hex_bwd
  let x₂ := next y₂
  have hx₂ : x₂ ∈ X := hny₂
  have h1 : next x₁ ∈ (Finset.univ \ X).filter (cycAdj x₁) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnx₁⟩, Or.inl rfl⟩
  have h2 : y₂ ∈ (Finset.univ \ X).filter (cycAdj x₂) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy₂⟩, Or.inr rfl⟩
  by_cases hxx : x₁ = x₂
  · have h2' : y₂ ∈ (Finset.univ \ X).filter (cycAdj x₁) := hxx ▸ h2
    have hne_y : next x₁ ≠ y₂ := by
      intro heq
      have h2step : (next (next y₂)).1 = y₂.1 := by
        change (next x₂).1 = y₂.1
        rw [← hxx, heq]
      simp only [next, Nat.mod_add_mod] at h2step
      have hy := y₂.isLt
      have hmod : (y₂.1 + 2) % L = y₂.1 := by
        simpa only [Nat.add_assoc] using h2step
      by_cases hlt2 : y₂.1 + 2 < L
      · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
      · have hsub : (y₂.1 + 2) % L = y₂.1 + 2 - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod
        omega
    have hcard2 : 2 ≤ #((Finset.univ \ X).filter (cycAdj x₁)) := by
      have hpair : ({next x₁, y₂} : Finset (Fin L)) ⊆ (Finset.univ \ X).filter (cycAdj x₁) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact h1
        · exact (Finset.mem_singleton.mp hz') ▸ h2'
      calc 2 = #({next x₁, y₂} : Finset (Fin L)) := (Finset.card_pair hne_y).symm
        _ ≤ #((Finset.univ \ X).filter (cycAdj x₁)) := Finset.card_le_card hpair
    exact hcard2.trans
      (Finset.single_le_sum (f := fun x ↦ #((Finset.univ \ X).filter (cycAdj x)))
        (fun _ _ ↦ Nat.zero_le _) hx₁)
  · have hpair : ({x₁, x₂} : Finset (Fin L)) ⊆ X := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx₁
      · exact (Finset.mem_singleton.mp hz') ▸ hx₂
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun x ↦ #((Finset.univ \ X).filter fun y ↦ cycAdj x y)) (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair hxx] at hsum_le
    have hc1 : 1 ≤ #((Finset.univ \ X).filter fun y ↦ cycAdj x₁ y) := Finset.card_pos.mpr ⟨_, h1⟩
    have hc2 : 1 ≤ #((Finset.univ \ X).filter fun y ↦ cycAdj x₂ y) := Finset.card_pos.mpr ⟨_, h2⟩
    omega

/-- In a cycle of length `L ≥ 3`, every vertex has exactly `2` cycle neighbors. -/
private lemma card_cycle_neighbors {L : ℕ} (hL : 3 ≤ L) (r : Fin L) :
    #(Finset.univ.filter fun s : Fin L ↦ (r.1 + 1) % L = s.1 ∨ (s.1 + 1) % L = r.1) = 2 := by
  let s₁ : Fin L := ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let s₂ : Fin L := ⟨(r.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hr := r.isLt
  have hs₂_next : (s₂.1 + 1) % L = r.1 := by
    simp only [s₂, Nat.mod_add_mod]
    have hadd : r.1 + L - 1 + 1 = r.1 + L := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hne : s₁ ≠ s₂ := by
    intro h
    have hval : (r.1 + 1) % L = (r.1 + L - 1) % L := congrArg Fin.val h
    by_cases h0 : r.1 = 0
    · rw [h0] at hval
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < L),
        Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hval
      omega
    · by_cases htop : r.1 + 1 = L
      · rw [htop, Nat.mod_self] at hval
        have hsub : (r.1 + L - 1) % L = L - 2 := by
          have : r.1 + L - 1 = L + (L - 2) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hval
        omega
      · rw [Nat.mod_eq_of_lt (by omega : r.1 + 1 < L)] at hval
        have hsub : (r.1 + L - 1) % L = r.1 - 1 := by
          have : r.1 + L - 1 = (r.1 - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hval
        omega
  have heq : Finset.univ.filter (fun s : Fin L ↦ (r.1 + 1) % L = s.1 ∨ (s.1 + 1) % L = r.1) =
      {s₁, s₂} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext h.symm)
      · refine Or.inr (Fin.ext ?_)
        have hs := s.isLt
        by_cases hs1 : s.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hs1] at h
          have hsub : r.1 + L - 1 = s.1 + L := by omega
          simp only [s₂, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
        · have hsL : s.1 + 1 = L := by omega
          rw [hsL, Nat.mod_self] at h
          simp only [s₂, ← h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
          omega
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr hs₂_next
  rw [heq, Finset.card_pair hne]

end CycleCutHelper

section UnifiedMCGadget

/-- Vertex carrier of the unified Maximum Coverage reduction graph for Theorems 1 and 2:
- `.inl a`: vertex `a` of the $(k+1)$-clique $Q$,
- `.inr (.inl (i, r))`: vertex $u^i_r$ of the $(d+3)$-cycle $M_i$ for set $T_i$,
- `.inr (.inr (j, t))`: vertex $w^j_t$ of the element gadget $L_j$ (with $v_j = w^j_0$). -/
abbrev GadgetVert (c d k p : ℕ) : Type :=
  Fin (k + 1) ⊕ (Fin c × Fin (d + 3)) ⊕ (Fin d × Fin p)

/-- Elements of `Fin d` covered by a family of sets `I : Finset (Fin c)` under incidence matrix
`mem : Fin c → Fin d → Bool`. -/
def coveredElems {c d : ℕ} (mem : Fin c → Fin d → Bool) (I : Finset (Fin c)) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ ∃ i ∈ I, mem i j = true

/-- Membership characterization of `coveredElems`. -/
theorem mem_coveredElems_iff {c d : ℕ} {mem : Fin c → Fin d → Bool} {I : Finset (Fin c)}
    {j : Fin d} : j ∈ coveredElems mem I ↔ ∃ i ∈ I, mem i j = true := by
  simp [coveredElems]

/-- Maximum number of elements of `Fin d` coverable by at most `b` sets from `mem`. -/
def optCoverage {c d : ℕ} (mem : Fin c → Fin d → Bool) (b : ℕ) : ℕ :=
  (Finset.univ.filter fun I : Finset (Fin c) ↦ #I ≤ b).sup fun I ↦ #(coveredElems mem I)

/-- Any selection `I` of at most `b` sets covers at most `optCoverage mem b` elements. -/
theorem card_coveredElems_le_optCoverage {c d : ℕ} {mem : Fin c → Fin d → Bool} {b : ℕ}
    {I : Finset (Fin c)} (hI : #I ≤ b) : #(coveredElems mem I) ≤ optCoverage mem b :=
  Finset.le_sup (f := fun J ↦ #(coveredElems mem J)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)

/-- `optCoverage mem b` is attained by some `I` with `#I ≤ b`. -/
theorem exists_card_coveredElems_eq_optCoverage {c d : ℕ} (mem : Fin c → Fin d → Bool) (b : ℕ) :
    ∃ I : Finset (Fin c), #I ≤ b ∧ #(coveredElems mem I) = optCoverage mem b := by
  let S := Finset.univ.filter fun I : Finset (Fin c) ↦ #I ≤ b
  have hne : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨I, hIS, hmax⟩ := Finset.exists_max_image S (fun J ↦ #(coveredElems mem J)) hne
  have hI : #I ≤ b := (Finset.mem_filter.mp hIS).2
  exact ⟨I, hI, le_antisymm (card_coveredElems_le_optCoverage hI)
    (Finset.sup_le fun J hJ ↦ hmax J hJ)⟩

/-- Number of neighbors in $Q$ assigned to vertex `u^i_r ∈ M_i` in the reduction graph. -/
@[expose] def mQDeg {c d : ℕ} (mem : Fin c → Fin d → Bool) (k : ℕ)
    (i : Fin c) (r : Fin (d + 3)) : ℕ :=
  if hr : r.1 < d then
    if mem i ⟨r.1, hr⟩ then k - 3 else k - 2
  else if r.1 = d + 1 then
    k - 2
  else
    k - 3

/-- Number of neighbors in $Q$ assigned to vertex `w^j_t ∈ L_j` in the reduction graph
(`k - 1` when `p = 1`; `k - 3` for `t = 0` and `k - 2` for `t ≥ 1` when `p ≥ 3`). -/
@[expose] def nQDeg (k p : ℕ) (t : Fin p) : ℕ :=
  if p = 1 then k - 1 else if t.1 = 0 then k - 3 else k - 2

/-- Value of `mQDeg` on element-index positions `r < d`. -/
theorem mQDeg_eq_of_lt {c d : ℕ} (mem : Fin c → Fin d → Bool) (k : ℕ) (i : Fin c)
    (r : Fin (d + 3)) (hr : r.1 < d) :
    mQDeg mem k i r = if mem i ⟨r.1, hr⟩ then k - 3 else k - 2 := by
  simp [mQDeg, hr]

/-- Value of `mQDeg` on tail positions `d ≤ r < d + 3`. -/
theorem mQDeg_eq_of_ge {c d : ℕ} (mem : Fin c → Fin d → Bool) (k : ℕ) (i : Fin c)
    (r : Fin (d + 3)) (hr : ¬r.1 < d) :
    mQDeg mem k i r = if r.1 = d + 1 then k - 2 else k - 3 := by
  simp [mQDeg, hr]

/-- Every vertex in `M` has strictly fewer than `k + 1` neighbors in `Q`. -/
theorem mQDeg_lt_succ {c d : ℕ} (mem : Fin c → Fin d → Bool) (k : ℕ) (i : Fin c)
    (r : Fin (d + 3)) : mQDeg mem k i r < k + 1 := by
  unfold mQDeg; split_ifs <;> omega

/-- Every vertex in `N` has strictly fewer than `k + 1` neighbors in `Q`. -/
theorem nQDeg_lt_succ (k p : ℕ) (t : Fin p) : nQDeg k p t < k + 1 := by
  unfold nQDeg; split_ifs <;> omega

/-- Decidable adjacency predicate of the unified reduction graph for Theorems 1 (`p = 1`) and
2 (`p ≥ 3`). -/
@[expose] def mcGadgetAdj {c d : ℕ} (mem : Fin c → Fin d → Bool) (k p : ℕ) :
    GadgetVert c d k p → GadgetVert c d k p → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr (.inl (i, r)) => a.1 < mQDeg mem k i r
  | .inr (.inl (i, r)), .inl a => a.1 < mQDeg mem k i r
  | .inl a, .inr (.inr (_, t)) => a.1 < nQDeg k p t
  | .inr (.inr (_, t)), .inl a => a.1 < nQDeg k p t
  | .inr (.inl (i₁, r₁)), .inr (.inl (i₂, r₂)) =>
      i₁ = i₂ ∧ ((r₁.1 + 1) % (d + 3) = r₂.1 ∨ (r₂.1 + 1) % (d + 3) = r₁.1)
  | .inr (.inl (i, r)), .inr (.inr (j, t)) =>
      r.1 = j.1 ∧ t.1 = 0 ∧ mem i j = true
  | .inr (.inr (j, t)), .inr (.inl (i, r)) =>
      r.1 = j.1 ∧ t.1 = 0 ∧ mem i j = true
  | .inr (.inr (j₁, t₁)), .inr (.inr (j₂, t₂)) =>
      p ≥ 3 ∧ j₁ = j₂ ∧ ((t₁.1 + 1) % p = t₂.1 ∨ (t₂.1 + 1) % p = t₁.1)

/-- The unified reduction simple graph `mcGadgetGraph mem k p` for Theorem 1 (`p = 1`) and
Theorem 2 (`p ≥ 3`). -/
@[expose] def mcGadgetGraph {c d : ℕ} (mem : Fin c → Fin d → Bool) (k p : ℕ) :
    SimpleGraph (GadgetVert c d k p) where
  Adj := mcGadgetAdj mem k p
  symm := ⟨fun x y h ↦ by
    rcases x with a | ⟨i₁, r₁⟩ | ⟨j₁, t₁⟩ <;> rcases y with b | ⟨i₂, r₂⟩ | ⟨j₂, t₂⟩ <;>
      simp only [mcGadgetAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | ⟨i, r⟩ | ⟨j, t⟩ <;> simp only [mcGadgetAdj] at h
    · exact h rfl
    · have hr := r.isLt
      rcases h.2 with h1 | h1
      · by_cases hlt : r.1 + 1 < d + 3
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have heq : r.1 + 1 = d + 3 := by omega
          rw [heq, Nat.mod_self] at h1; omega
      · by_cases hlt : r.1 + 1 < d + 3
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have heq : r.1 + 1 = d + 3 := by omega
          rw [heq, Nat.mod_self] at h1; omega
    · have hp3 := h.1
      have ht := t.isLt
      rcases h.2.2 with h1 | h1
      · by_cases hlt : t.1 + 1 < p
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have heq : t.1 + 1 = p := by omega
          rw [heq, Nat.mod_self] at h1; omega
      · by_cases hlt : t.1 + 1 < p
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have heq : t.1 + 1 = p := by omega
          rw [heq, Nat.mod_self] at h1; omega⟩

/-- Computable decidability of adjacency in `mcGadgetGraph`. -/
instance instDecidableRelMcGadgetGraph {c d : ℕ} (mem : Fin c → Fin d → Bool) (k p : ℕ) :
    DecidableRel (mcGadgetGraph mem k p).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inr (.inl (i, r)) => inferInstanceAs (Decidable (a.1 < mQDeg mem k i r))
  | .inr (.inl (i, r)), .inl a => inferInstanceAs (Decidable (a.1 < mQDeg mem k i r))
  | .inl a, .inr (.inr (_, t)) => inferInstanceAs (Decidable (a.1 < nQDeg k p t))
  | .inr (.inr (_, t)), .inl a => inferInstanceAs (Decidable (a.1 < nQDeg k p t))
  | .inr (.inl (i₁, r₁)), .inr (.inl (i₂, r₂)) =>
      inferInstanceAs (Decidable (i₁ = i₂ ∧ ((r₁.1 + 1) % (d + 3) = r₂.1 ∨
        (r₂.1 + 1) % (d + 3) = r₁.1)))
  | .inr (.inl (i, r)), .inr (.inr (j, t)) =>
      inferInstanceAs (Decidable (r.1 = j.1 ∧ t.1 = 0 ∧ mem i j = true))
  | .inr (.inr (j, t)), .inr (.inl (i, r)) =>
      inferInstanceAs (Decidable (r.1 = j.1 ∧ t.1 = 0 ∧ mem i j = true))
  | .inr (.inr (j₁, t₁)), .inr (.inr (j₂, t₂)) =>
      inferInstanceAs (Decidable (p ≥ 3 ∧ j₁ = j₂ ∧ ((t₁.1 + 1) % p = t₂.1 ∨
        (t₂.1 + 1) % p = t₁.1)))

/-- The clique vertex set $Q$ inside `GadgetVert c d k p`. -/
def cliqueVerts (c d k p : ℕ) : Finset (GadgetVert c d k p) :=
  Finset.univ.image Sum.inl

/-- Exact degree of `u^i_r` inside `mcGadgetGraph mem k p`: `k - 1` at `r = d` and `r = d + 2`,
and `k` everywhere else. -/
private lemma card_adj_m_univ {c d : ℕ} (mem : Fin c → Fin d → Bool) {k p : ℕ}
    (hk : 3 ≤ k) (hp : 1 ≤ p) (i : Fin c) (r : Fin (d + 3)) :
    #(Finset.univ.filter ((mcGadgetGraph mem k p).Adj (.inr (.inl (i, r))))) =
      if r.1 = d ∨ r.1 = d + 2 then k - 1 else k := by
  let G := mcGadgetGraph mem k p
  let u : GadgetVert c d k p := .inr (.inl (i, r))
  let S_Q := (Finset.univ.filter fun a : Fin (k + 1) ↦ a.1 < mQDeg mem k i r).image
    (Sum.inl : Fin (k + 1) → GadgetVert c d k p)
  let S_M := (Finset.univ.filter fun r' : Fin (d + 3) ↦
    (r.1 + 1) % (d + 3) = r'.1 ∨ (r'.1 + 1) % (d + 3) = r.1).image
    (fun r' ↦ (Sum.inr (Sum.inl (i, r')) : GadgetVert c d k p))
  let S_N : Finset (GadgetVert c d k p) :=
    if hr : r.1 < d then
      if mem i ⟨r.1, hr⟩ = true then {.inr (.inr (⟨r.1, hr⟩, ⟨0, hp⟩))} else ∅
    else ∅
  have hunion : Finset.univ.filter (G.Adj u) = S_Q ∪ S_M ∪ S_N := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases x with a | ⟨i', r'⟩ | ⟨j, t⟩
    · simp only [G, u, S_Q, S_M, S_N, mcGadgetGraph, mcGadgetAdj, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, reduceCtorEq, exists_eq_right,
        and_false, exists_false, or_false]
      split_ifs <;> simp
    · simp only [G, u, S_Q, S_M, S_N, mcGadgetGraph, mcGadgetAdj, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq, and_false, exists_false, false_or]
      constructor
      · rintro ⟨rfl, hcyc⟩
        exact Or.inl ⟨r', hcyc, rfl, rfl⟩
      · rintro (⟨r'', hcyc, rfl, rfl⟩ | hN)
        · exact ⟨rfl, hcyc⟩
        · split_ifs at hN <;> simp at hN
    · simp only [G, u, S_Q, S_M, S_N, mcGadgetGraph, mcGadgetAdj, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq, reduceCtorEq, and_false,
        exists_false, false_or]
      by_cases hr : r.1 < d
      · simp only [hr, ↓reduceDIte]
        by_cases hmem : mem i ⟨r.1, hr⟩ = true
        · simp only [hmem, ↓reduceIte, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨hrj, ht0, _⟩
            exact ⟨Fin.ext hrj.symm, Fin.ext ht0⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, hmem⟩
        · have hmemf : mem i ⟨r.1, hr⟩ = false := Bool.eq_false_iff.mpr hmem
          simp only [hmemf, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, iff_false]
          rintro ⟨hrj, _, htrue⟩
          have hj : j = ⟨r.1, hr⟩ := Fin.ext hrj.symm
          exact hmem (hj ▸ htrue)
      · simp only [hr, ↓reduceDIte, Finset.notMem_empty, iff_false]
        rintro ⟨hrj, _, _⟩
        exact hr (hrj ▸ j.isLt)
  have hdisj_QM : Disjoint S_Q S_M := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    simp at h
  have hdisj_QMN : Disjoint (S_Q ∪ S_M) S_N := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    have hxN : ∃ j t, x = .inr (.inr (j, t)) := by
      dsimp only [S_N] at h2
      split_ifs at h2
      · rw [Finset.mem_singleton] at h2
        exact ⟨_, _, h2⟩
      · simp at h2
      · simp at h2
    obtain ⟨j, t, rfl⟩ := hxN
    rcases Finset.mem_union.mp h1 with hQ | hM
    · rcases Finset.mem_image.mp hQ with ⟨_, _, h⟩; simp at h
    · rcases Finset.mem_image.mp hM with ⟨_, _, h⟩; simp at h
  have hcard_Q : #S_Q = mQDeg mem k i r := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    have hle : mQDeg mem k i r ≤ k + 1 := by
      unfold mQDeg
      split_ifs <;> omega
    let e : Fin (mQDeg mem k i r) → Fin (k + 1) := fun x ↦ ⟨x.1, by omega⟩
    have he_inj : Function.Injective e := fun a b h ↦
      Fin.ext (show a.1 = b.1 from congrArg (Fin.val (n := k + 1)) h)
    have heq : Finset.univ.filter (fun a : Fin (k + 1) ↦ a.1 < mQDeg mem k i r) =
        Finset.univ.image e := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ha ↦ ⟨⟨a.1, ha⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
    rw [heq, Finset.card_image_of_injective _ he_inj, Finset.card_fin]
  have hcard_M : #S_M = 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h; exact h)]
    exact card_cycle_neighbors (by omega) r
  rw [hunion, Finset.card_union_of_disjoint hdisj_QMN, Finset.card_union_of_disjoint hdisj_QM,
    hcard_Q, hcard_M]
  unfold mQDeg
  dsimp only [S_N]
  by_cases hr : r.1 < d
  · have hnot : ¬(r.1 = d ∨ r.1 = d + 2) := by omega
    simp only [hr, ↓reduceDIte, hnot, ↓reduceIte]
    by_cases hmem : mem i ⟨r.1, hr⟩ = true
    · simp only [hmem, ↓reduceIte, Finset.card_singleton]; omega
    · have hmemf : mem i ⟨r.1, hr⟩ = false := Bool.eq_false_iff.mpr hmem
      simp only [hmemf, Bool.false_eq_true, ↓reduceIte, Finset.card_empty]; omega
  · simp only [hr, ↓reduceDIte, Finset.card_empty, Nat.add_zero]
    have hrlt := r.isLt
    by_cases h1 : r.1 = d + 1
    · have hnot : ¬(d + 1 = d ∨ d + 1 = d + 2) := by omega
      simp only [h1, hnot, ↓reduceIte]
      omega
    · have h02 : r.1 = d ∨ r.1 = d + 2 := by omega
      simp only [h02, h1, ↓reduceIte]
      omega

/-- Exact count of `Q`-neighbors of any `w^j_t ∈ L_j` inside `mcGadgetGraph mem k p`. -/
private lemma card_adj_n_Q {c d : ℕ} (mem : Fin c → Fin d → Bool) {k p : ℕ}
    (hk : 3 ≤ k) (j : Fin d) (t : Fin p) :
    #((cliqueVerts c d k p).filter ((mcGadgetGraph mem k p).Adj (.inr (.inr (j, t))))) =
      nQDeg k p t := by
  have hle : nQDeg k p t ≤ k + 1 := by
    unfold nQDeg; split_ifs <;> omega
  let f : Fin (nQDeg k p t) → GadgetVert c d k p := fun a ↦ .inl ⟨a.1, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    simp only [f, Sum.inl.injEq, Fin.mk.injEq] at h
    exact Fin.ext h
  have heq : (cliqueVerts c d k p).filter ((mcGadgetGraph mem k p).Adj (.inr (.inr (j, t)))) =
      Finset.univ.image f := by
    ext x
    simp only [cliqueVerts, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hadj⟩
      exact ⟨⟨a.1, hadj⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨⟨a.1, by omega⟩, rfl⟩, a.isLt⟩
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Exact degree of `w^j_t ∈ L_j` inside `Q ∪ L_j`: `k - 1` when `t = 0`, and `k` when `t ≥ 1`
(assuming `p = 1 ∨ 3 ≤ p` and `k ≥ 3`). -/
private lemma card_adj_n_Q_union_L {c d : ℕ} (mem : Fin c → Fin d → Bool) {k p : ℕ}
    (hk : 3 ≤ k) (hp : p = 1 ∨ 3 ≤ p) (j : Fin d) (t : Fin p) :
    let L_j : Finset (GadgetVert c d k p) :=
      Finset.univ.image fun t' : Fin p ↦ .inr (.inr (j, t'))
    #((cliqueVerts c d k p ∪ L_j).filter ((mcGadgetGraph mem k p).Adj (.inr (.inr (j, t))))) =
      if t.1 = 0 then k - 1 else k := by
  intro L_j
  have hdisj : Disjoint (cliqueVerts c d k p) L_j := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    simp at h
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj), card_adj_n_Q mem hk j t]
  rcases hp with rfl | hp3
  · have ht0 : t.1 = 0 := by omega
    have hL0 : #(L_j.filter ((mcGadgetGraph mem k 1).Adj (.inr (.inr (j, t))))) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t', _, rfl⟩
      simp only [mcGadgetGraph, mcGadgetAdj]
      omega
    rw [hL0, Nat.add_zero]
    simp [nQDeg]
  · have hL2 : #(L_j.filter ((mcGadgetGraph mem k p).Adj (.inr (.inr (j, t))))) = 2 := by
      have heq : L_j.filter ((mcGadgetGraph mem k p).Adj (.inr (.inr (j, t)))) =
          (Finset.univ.filter fun t' : Fin p ↦ (t.1 + 1) % p = t'.1 ∨ (t'.1 + 1) % p = t.1).image
            (fun t' ↦ (Sum.inr (Sum.inr (j, t')) : GadgetVert c d k p)) := by
        ext x
        simp only [L_j, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨t', rfl⟩, hadj⟩
          exact ⟨t', hadj.2.2, rfl⟩
        · rintro ⟨t', hcyc, rfl⟩
          exact ⟨⟨t', rfl⟩, ⟨hp3, rfl, hcyc⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by
        simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h; exact h)]
      exact card_cycle_neighbors hp3 t
    rw [hL2]
    have hne1 : p ≠ 1 := by omega
    unfold nQDeg
    simp only [hne1, ↓reduceIte]
    split_ifs <;> omega

/-- The clique $Q$ is always contained in $C_k(G)$ for `mcGadgetGraph`. -/
theorem cliqueVerts_subset_kCoreVerts {c d : ℕ} (mem : Fin c → Fin d → Bool) (k p : ℕ) :
    cliqueVerts c d k p ⊆ kCoreVerts (mcGadgetGraph mem k p) k := by
  refine subset_kCoreVerts_of_minDegree fun v hv ↦ ?_
  rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
  have hsub : (Finset.univ.erase a).image (Sum.inl : Fin (k + 1) → GadgetVert c d k p) ⊆
      (cliqueVerts c d k p).filter ((mcGadgetGraph mem k p).Adj (.inl a)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (Finset.mem_erase.mp hb).1.symm
  have hcard : #((Finset.univ.erase a).image (Sum.inl : Fin (k + 1) → GadgetVert c d k p)) = k := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_erase_of_mem (mem_univ a),
      Finset.card_fin]
    omega
  calc k = #((Finset.univ.erase a).image (Sum.inl : Fin (k + 1) → GadgetVert c d k p)) :=
        hcard.symm
    _ ≤ #((cliqueVerts c d k p).filter ((mcGadgetGraph mem k p).Adj (.inl a))) :=
        Finset.card_le_card hsub

/-- Number of added edges in `A` incident to a vertex `v` (counting non-diagonal pairs). -/
private def addDeg {V : Type*} [DecidableEq V] (A : Finset (Sym2 V)) (v : V) : ℕ :=
  #(A.filter fun e ↦ ¬e.IsDiag ∧ v ∈ e)

private lemma addDeg_eq_zero_of_forall {V : Type*} [DecidableEq V] (A : Finset (Sym2 V)) (v : V)
    (h : ∀ e ∈ A, ¬e.IsDiag → v ∉ e) : addDeg A v = 0 := by
  unfold addDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun e he ⟨hnd, hmem⟩ ↦ h e he hnd hmem

/-- Handshaking bound: the sum of `addDeg A v` over all vertices `v` is at most `2 * #A`. -/
private lemma sum_addDeg_le_two_mul {V : Type*} [Fintype V] [DecidableEq V] (A : Finset (Sym2 V)) :
    ∑ v : V, addDeg A v ≤ 2 * #A := by
  have hswap : ∑ v : V, addDeg A v =
      ∑ e ∈ A.filter (fun e ↦ ¬e.IsDiag), #(Finset.univ.filter fun v : V ↦ v ∈ e) := by
    unfold addDeg
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hd : ¬e.IsDiag
    · simp [hd]
    · simp [hd]
  rw [hswap]
  calc ∑ e ∈ A.filter (fun e ↦ ¬e.IsDiag), #(Finset.univ.filter fun v : V ↦ v ∈ e)
      ≤ ∑ _ ∈ A.filter (fun e ↦ ¬e.IsDiag), 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e with
        | h a b =>
          have hsub : Finset.univ.filter (fun v : V ↦ v ∈ s(a, b)) ⊆ {a, b} := by
            intro v hv
            have hmem := (Finset.mem_filter.mp hv).2
            rw [Sym2.mem_iff] at hmem
            rcases hmem with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    _ = 2 * #(A.filter (fun e ↦ ¬e.IsDiag)) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * #A := Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset _ _))

/-- Adding `A` increases the degree of `v` in any vertex subset `S` by at most `addDeg A v`. -/
private lemma card_filter_addEdges_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (A : Finset (Sym2 V)) (S : Finset V) (v : V) :
    #(S.filter ((addEdges G A).Adj v)) ≤ #(S.filter (G.Adj v)) + addDeg A v := by
  let S_G := S.filter (G.Adj v)
  let S_A := S.filter fun w ↦ s(v, w) ∈ A ∧ v ≠ w
  have hsub : S.filter ((addEdges G A).Adj v) ⊆ S_G ∪ S_A := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
    rw [addEdges_adj_iff] at hadj
    rcases hadj with hG | hA
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, hG⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hA⟩)
  have hSA_le : #S_A ≤ addDeg A v := by
    refine Finset.card_le_card_of_injOn (fun w ↦ s(v, w)) (fun w hw ↦ ?_)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    · rcases Finset.mem_filter.mp hw with ⟨_, hmem, hne⟩
      exact Finset.mem_filter.mpr ⟨hmem, ⟨by simp [hne], Sym2.mem_mk_left v w⟩⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact absurd rfl (Finset.mem_filter.mp hw₁).2.2
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hSA_le _))

/-- Key soundness lemma for set-cycles `M_i`: if `S = edgeKCoreVerts (mcGadgetGraph mem k p) k A`
contains at least one vertex of `M_i`, then the added edge set `A` has at least `2` incident
endpoint-occurrences in `M_i`. -/
private lemma two_le_sum_addDeg_M {c d : ℕ} (mem : Fin c → Fin d → Bool) {k p : ℕ}
    (hk : 3 ≤ k) (hp : 1 ≤ p) (A : Finset (Sym2 (GadgetVert c d k p))) (i : Fin c)
    (hne : ∃ r : Fin (d + 3), (.inr (.inl (i, r)) : GadgetVert c d k p) ∈
      edgeKCoreVerts (mcGadgetGraph mem k p) k A) :
    2 ≤ ∑ r : Fin (d + 3), addDeg A (.inr (.inl (i, r))) := by
  let G := mcGadgetGraph mem k p
  let S := edgeKCoreVerts G k A
  let X : Finset (Fin (d + 3)) :=
    Finset.univ.filter fun r ↦ (.inr (.inl (i, r)) : GadgetVert c d k p) ∈ S
  have hXne : X.Nonempty := by
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  let cycAdj : Fin (d + 3) → Fin (d + 3) → Prop :=
    fun a b ↦ (a.1 + 1) % (d + 3) = b.1 ∨ (b.1 + 1) % (d + 3) = a.1
  -- For every r ∈ X, we have: (if r ∈ {d, d+2} then 1 else 0) + out_M(r) ≤ addDeg A (m (i, r)).
  have hpoint : ∀ r ∈ X,
      (if r.1 = d ∨ r.1 = d + 2 then 1 else 0) +
        #((Finset.univ \ X).filter (cycAdj r)) ≤ addDeg A (.inr (.inl (i, r))) := by
    intro r hrX
    have hrS : (.inr (.inl (i, r)) : GadgetVert c d k p) ∈ S := (Finset.mem_filter.mp hrX).2
    have hdeg_ge : k ≤ #(S.filter ((addEdges G A).Adj (.inr (.inl (i, r))))) :=
      le_card_filter_adj_edgeKCoreVerts G k A _ hrS
    have hdeg_le := card_filter_addEdges_le (G := G) A S (.inr (.inl (i, r)))
    let outSet : Finset (GadgetVert c d k p) :=
      ((Finset.univ \ X).filter (cycAdj r)).image fun r' ↦ .inr (.inl (i, r'))
    have hout_sub : outSet ⊆ Finset.univ.filter (G.Adj (.inr (.inl (i, r)))) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r', hr', rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, (Finset.mem_filter.mp hr').2⟩⟩
    have hout_disj : Disjoint (S.filter (G.Adj (.inr (.inl (i, r))))) outSet := by
      refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
      rcases Finset.mem_image.mp h2 with ⟨r', hr', rfl⟩
      have hr'notX : r' ∉ X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr').1).2
      exact hr'notX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).1⟩)
    have hsum_deg : #(S.filter (G.Adj (.inr (.inl (i, r))))) + #outSet ≤
        #(Finset.univ.filter (G.Adj (.inr (.inl (i, r))))) := by
      rw [← Finset.card_union_of_disjoint hout_disj]
      exact Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) hout_sub)
    have hout_card : #outSet = #((Finset.univ \ X).filter (cycAdj r)) :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ by
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h; exact h)
    have huniv_card := card_adj_m_univ mem hk hp i r
    rw [hout_card] at hsum_deg
    have huniv_card' : #(Finset.univ.filter (G.Adj (.inr (.inl (i, r))))) =
        if r.1 = d ∨ r.1 = d + 2 then k - 1 else k := huniv_card
    split_ifs at huniv_card' ⊢ <;> omega
  by_cases hfull : X = Finset.univ
  · let r₁ : Fin (d + 3) := ⟨d, by omega⟩
    let r₂ : Fin (d + 3) := ⟨d + 2, by omega⟩
    have hrne : r₁ ≠ r₂ := by intro h; have := congrArg Fin.val h; simp [r₁, r₂] at this
    have h1 : 1 ≤ addDeg A (.inr (.inl (i, r₁))) := by
      have hp1 := hpoint r₁ (by rw [hfull]; exact Finset.mem_univ _)
      have hr1 : r₁.1 = d := rfl
      simp only [hr1, true_or, ↓reduceIte] at hp1
      omega
    have h2 : 1 ≤ addDeg A (.inr (.inl (i, r₂))) := by
      have hp2 := hpoint r₂ (by rw [hfull]; exact Finset.mem_univ _)
      have hr2 : r₂.1 = d + 2 := rfl
      simp only [hr2, or_true, ↓reduceIte] at hp2
      omega
    have hsub : ({r₁, r₂} : Finset (Fin (d + 3))) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun r ↦ addDeg A (.inr (.inl (i, r)))) (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair hrne] at hle
    omega
  · have hcut := two_le_cycle_cut (by omega : 3 ≤ d + 3) X hXne hfull
    calc 2 ≤ ∑ r ∈ X, #((Finset.univ \ X).filter (cycAdj r)) := hcut
      _ ≤ ∑ r ∈ X, addDeg A (.inr (.inl (i, r))) :=
          Finset.sum_le_sum fun r hr ↦ (Nat.le_add_left _ _).trans (hpoint r hr)
      _ ≤ ∑ r : Fin (d + 3), addDeg A (.inr (.inl (i, r))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

/-- Key soundness lemma for uncovered element gadgets `L_j`: if `j` is NOT covered by the set
indices `I` active in `S = edgeKCoreVerts (mcGadgetGraph mem k p) k A`, yet `L_j ∩ S` is nonempty,
then `A` has at least `1` incident endpoint-occurrence in `L_j`. -/
private lemma one_le_sum_addDeg_N {c d : ℕ} (mem : Fin c → Fin d → Bool) {k p : ℕ}
    (hk : 3 ≤ k) (hp : p = 1 ∨ 3 ≤ p) (A : Finset (Sym2 (GadgetVert c d k p))) (j : Fin d)
    (huncov : ∀ i : Fin c, mem i j = true →
      ∀ r : Fin (d + 3), (.inr (.inl (i, r)) : GadgetVert c d k p) ∉
        edgeKCoreVerts (mcGadgetGraph mem k p) k A)
    (hne : ∃ t : Fin p, (.inr (.inr (j, t)) : GadgetVert c d k p) ∈
      edgeKCoreVerts (mcGadgetGraph mem k p) k A) :
    1 ≤ ∑ t : Fin p, addDeg A (.inr (.inr (j, t))) := by
  let G := mcGadgetGraph mem k p
  let S := edgeKCoreVerts G k A
  let L_j : Finset (GadgetVert c d k p) := Finset.univ.image fun t' : Fin p ↦ .inr (.inr (j, t'))
  have hp_pos : 1 ≤ p := by
    rcases hp with rfl | h
    · exact le_rfl
    · omega
  -- Every neighbor of w^j_t in S under G lies in Q ∪ L_j (because no covering M_i intersects S).
  have hnbr_sub : ∀ t : Fin p, S.filter (G.Adj (.inr (.inr (j, t)))) ⊆
      (cliqueVerts c d k p ∪ L_j).filter (G.Adj (.inr (.inr (j, t)))) := by
    intro t x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hadj⟩
    refine Finset.mem_filter.mpr ⟨?_, hadj⟩
    rcases x with a | ⟨i, r⟩ | ⟨j', t'⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    · exfalso
      have hmem : mem i j = true := hadj.2.2
      exact huncov i hmem r hxS
    · have hj' : j' = j := hadj.2.1.symm
      subst hj'
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩)
  let X : Finset (Fin p) := Finset.univ.filter fun t ↦ (.inr (.inr (j, t)) : GadgetVert c d k p) ∈ S
  have hXne : X.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  by_cases hfull : X = Finset.univ
  · let t₀ : Fin p := ⟨0, hp_pos⟩
    have ht₀X : t₀ ∈ X := by rw [hfull]; exact Finset.mem_univ t₀
    have ht₀S : (.inr (.inr (j, t₀)) : GadgetVert c d k p) ∈ S := (Finset.mem_filter.mp ht₀X).2
    have hdeg_ge : k ≤ #(S.filter ((addEdges G A).Adj (.inr (.inr (j, t₀))))) :=
      le_card_filter_adj_edgeKCoreVerts G k A _ ht₀S
    have hdeg_le := card_filter_addEdges_le (G := G) A S (.inr (.inr (j, t₀)))
    have hsub_card := Finset.card_le_card (hnbr_sub t₀)
    have hQL : #((cliqueVerts c d k p ∪ L_j).filter (G.Adj (.inr (.inr (j, t₀))))) =
        if t₀.1 = 0 then k - 1 else k := card_adj_n_Q_union_L mem hk hp j t₀
    have ht0 : t₀.1 = 0 := rfl
    simp only [ht0, ↓reduceIte] at hQL
    have h1 : 1 ≤ addDeg A (.inr (.inr (j, t₀))) := by omega
    exact h1.trans (Finset.single_le_sum (f := fun t ↦ addDeg A (.inr (.inr (j, t))))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t₀))
  · rcases hp with rfl | hp3
    · -- For p = 1, X is nonempty in Fin 1, contradicting X ≠ univ!
      exfalso
      apply hfull
      ext t
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨t', ht'⟩ := hXne
      have heq : t = t' := Subsingleton.elim t t'
      exact heq ▸ ht'
    · let cycAdj : Fin p → Fin p → Prop :=
        fun a b ↦ (a.1 + 1) % p = b.1 ∨ (b.1 + 1) % p = a.1
      have hcut := two_le_cycle_cut hp3 X hXne hfull
      have hpoint : ∀ t ∈ X,
          #((Finset.univ \ X).filter (cycAdj t)) ≤ addDeg A (.inr (.inr (j, t))) := by
        intro t htX
        have htS : (.inr (.inr (j, t)) : GadgetVert c d k p) ∈ S := (Finset.mem_filter.mp htX).2
        have hdeg_ge : k ≤ #(S.filter ((addEdges G A).Adj (.inr (.inr (j, t))))) :=
          le_card_filter_adj_edgeKCoreVerts G k A _ htS
        have hdeg_le := card_filter_addEdges_le (G := G) A S (.inr (.inr (j, t)))
        let outSet : Finset (GadgetVert c d k p) :=
          ((Finset.univ \ X).filter (cycAdj t)).image fun t' ↦ .inr (.inr (j, t'))
        have hout_sub : outSet ⊆ (cliqueVerts c d k p ∪ L_j).filter (G.Adj (.inr (.inr (j, t))))
            := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t', ht', rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩),
              ⟨hp3, rfl, (Finset.mem_filter.mp ht').2⟩⟩
        have hout_disj : Disjoint (S.filter (G.Adj (.inr (.inr (j, t))))) outSet := by
          refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
          rcases Finset.mem_image.mp h2 with ⟨t', ht', rfl⟩
          have ht'notX : t' ∉ X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht').1).2
          exact ht'notX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).1⟩)
        have hsum_deg : #(S.filter (G.Adj (.inr (.inr (j, t))))) + #outSet ≤
            #((cliqueVerts c d k p ∪ L_j).filter (G.Adj (.inr (.inr (j, t))))) := by
          rw [← Finset.card_union_of_disjoint hout_disj]
          exact Finset.card_le_card (Finset.union_subset (hnbr_sub t) hout_sub)
        have hout_card : #outSet = #((Finset.univ \ X).filter (cycAdj t)) :=
          Finset.card_image_of_injective _ (fun _ _ h ↦ by
            simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h; exact h)
        have hQL : #((cliqueVerts c d k p ∪ L_j).filter (G.Adj (.inr (.inr (j, t))))) =
            if t.1 = 0 then k - 1 else k := card_adj_n_Q_union_L mem hk (Or.inr hp3) j t
        rw [hout_card] at hsum_deg
        split_ifs at hQL <;> omega
      have h2le : 2 ≤ ∑ t : Fin p, addDeg A (.inr (.inr (j, t))) :=
        calc 2 ≤ ∑ t ∈ X, #((Finset.univ \ X).filter (cycAdj t)) := hcut
          _ ≤ ∑ t ∈ X, addDeg A (.inr (.inr (j, t))) := Finset.sum_le_sum hpoint
          _ ≤ ∑ t : Fin p, addDeg A (.inr (.inr (j, t))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ Nat.zero_le _)
      omega

/-- The initial $k$-core of `mcGadgetGraph mem k p` is exactly the $(k+1)$-clique $Q$
(`main.tex:548`). -/
theorem kCoreVerts_mcGadgetGraph {c d : ℕ} (mem : Fin c → Fin d → Bool) {k p : ℕ}
    (hk : 3 ≤ k) (hp : p = 1 ∨ 3 ≤ p) :
    kCoreVerts (mcGadgetGraph mem k p) k = cliqueVerts c d k p := by
  have hp_pos : 1 ≤ p := by
    rcases hp with rfl | h
    · exact le_rfl
    · omega
  refine Finset.Subset.antisymm ?_ (cliqueVerts_subset_kCoreVerts mem k p)
  intro v hv
  have hv' : v ∈ edgeKCoreVerts (mcGadgetGraph mem k p) k ∅ := by
    rwa [edgeKCoreVerts_empty]
  have hadd0 : ∀ x : GadgetVert c d k p, addDeg (∅ : Finset _) x = 0 := fun _ ↦ by
    simp [addDeg]
  rcases v with a | ⟨i, r⟩ | ⟨j, t⟩
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · exfalso
    have h2 := two_le_sum_addDeg_M mem hk hp_pos ∅ i ⟨r, hv'⟩
    simp [hadd0] at h2
  · exfalso
    have huncov : ∀ i : Fin c, mem i j = true →
        ∀ r : Fin (d + 3), (.inr (.inl (i, r)) : GadgetVert c d k p) ∉
          edgeKCoreVerts (mcGadgetGraph mem k p) k ∅ := fun i _ r hr ↦ by
      have h2 := two_le_sum_addDeg_M mem hk hp_pos ∅ i ⟨r, hr⟩
      simp [hadd0] at h2
    have h1 := one_le_sum_addDeg_N mem hk hp ∅ j huncov ⟨t, hv'⟩
    simp [hadd0] at h1

/-- Canonical Solution (A) edge for set `i`: $(u^i_{d}, u^i_{d+2})$ (`main.tex:549`). -/
def solutionAEdge {c d k p : ℕ} (i : Fin c) : Sym2 (GadgetVert c d k p) :=
  s(.inr (.inl (i, ⟨d, by omega⟩)), .inr (.inl (i, ⟨d + 2, by omega⟩)))

/-- Solution (A) edges are valid candidate edges whenever `1 ≤ d` (so $d + 3 \ge 4$). -/
theorem isCandidateEdge_solutionAEdge {c d : ℕ} (mem : Fin c → Fin d → Bool)
    (hd : 1 ≤ d) (k p : ℕ) (i : Fin c) :
    IsCandidateEdge (mcGadgetGraph mem k p) (solutionAEdge i) := by
  rw [solutionAEdge, isCandidateEdge_mk_iff]
  refine ⟨?_, ?_⟩
  · intro h
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    omega
  · simp only [mcGadgetGraph, mcGadgetAdj, true_and]
    rintro (h1 | h2)
    · rw [Nat.mod_eq_of_lt (by omega : d + 1 < d + 3)] at h1; omega
    · rw [Nat.mod_self] at h2; omega

/-- Solution (A) is injective on set indices `i : Fin c`. -/
theorem solutionAEdge_injective {c d k p : ℕ} :
    Function.Injective (solutionAEdge (c := c) (d := d) (k := k) (p := p)) := by
  intro i₁ i₂ h
  simp only [solutionAEdge, Sym2.eq_iff, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
    Fin.mk.injEq] at h
  rcases h with ⟨⟨hi, _⟩, _⟩ | ⟨⟨hi, _⟩, _⟩ <;> exact hi

/-- **Completeness (`main.tex:549, 578`)**: adding the canonical Solution (A) edges for a family
`I : Finset (Fin c)` yields exact follower count `#I * (d + 3) + p * #(coveredElems mem I)`. -/
theorem card_followers_solutionA {c d : ℕ} (mem : Fin c → Fin d → Bool)
    (hd : 1 ≤ d) {k p : ℕ} (hk : 3 ≤ k) (hp : p = 1 ∨ 3 ≤ p) (I : Finset (Fin c)) :
    let A := I.image (solutionAEdge (c := c) (d := d) (k := k) (p := p))
    IsCandidateEdgeSet (mcGadgetGraph mem k p) A ∧
    #A = #I ∧
    #(followers (mcGadgetGraph mem k p) k A) = #I * (d + 3) + p * #(coveredElems mem I) := by
  intro A
  have hp_pos : 1 ≤ p := by
    rcases hp with rfl | h
    · exact le_rfl
    · omega
  let G := mcGadgetGraph mem k p
  have hAcand : IsCandidateEdgeSet G A := isCandidateEdgeSet_iff.mpr fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact isCandidateEdge_solutionAEdge mem hd k p i
  have hAcard : #A = #I := Finset.card_image_of_injective I solutionAEdge_injective
  let S_M : Finset (GadgetVert c d k p) :=
    (I ×ˢ (Finset.univ : Finset (Fin (d + 3)))).image fun x ↦ .inr (.inl x)
  let S_N : Finset (GadgetVert c d k p) :=
    (coveredElems mem I ×ˢ (Finset.univ : Finset (Fin p))).image fun x ↦ .inr (.inr x)
  let Target := cliqueVerts c d k p ∪ S_M ∪ S_N
  -- Step 1: Target ⊆ edgeKCoreVerts G k A.
  have hTarget_sub : Target ⊆ edgeKCoreVerts G k A := by
    refine subset_kCoreVerts_of_minDegree fun v hv ↦ ?_
    rcases Finset.mem_union.mp hv with hvQM | hvN
    · rcases Finset.mem_union.mp hvQM with hvQ | hvM
      · have hQ := le_card_filter_adj_kCoreVerts G k v
          ((kCoreVerts_mcGadgetGraph mem hk hp).symm ▸ hvQ)
        rw [kCoreVerts_mcGadgetGraph mem hk hp] at hQ
        exact hQ.trans (Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxQ, hadj⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hxQ), le_addEdges G A hadj⟩)
      · rcases Finset.mem_image.mp hvM with ⟨⟨i, r⟩, hir, rfl⟩
        have hiI : i ∈ I := (Finset.mem_product.mp hir).1
        -- Every G-neighbor of u^i_r lies in Target!
        have hall : Finset.univ.filter (G.Adj (.inr (.inl (i, r)))) ⊆
            Target.filter (G.Adj (.inr (.inl (i, r)))) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hadj⟩
          refine Finset.mem_filter.mpr ⟨?_, hadj⟩
          rcases x with a | ⟨i', r'⟩ | ⟨j, t⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))
          · have hi' : i' = i := hadj.1.symm
            rw [hi']
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr
                ⟨(i, r'), Finset.mem_product.mpr ⟨hiI, Finset.mem_univ _⟩, rfl⟩))
          · have hjcov : j ∈ coveredElems mem I :=
              mem_coveredElems_iff.mpr ⟨i, hiI, hadj.2.2⟩
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr
                ⟨(j, t), Finset.mem_product.mpr ⟨hjcov, Finset.mem_univ _⟩, rfl⟩)
        have hbase := card_adj_m_univ mem hk hp_pos i r
        by_cases h02 : r.1 = d ∨ r.1 = d + 2
        · -- Gain the extra neighbor from solutionAEdge i ∈ A!
          let r_other : Fin (d + 3) := if r.1 = d then ⟨d + 2, by omega⟩ else ⟨d, by omega⟩
          let v_other : GadgetVert c d k p := .inr (.inl (i, r_other))
          have hv_other_T : v_other ∈ Target :=
            Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(i, r_other),
                Finset.mem_product.mpr ⟨hiI, Finset.mem_univ _⟩, rfl⟩))
          have hv_other_adj : (addEdges G A).Adj (.inr (.inl (i, r))) v_other := by
            rw [addEdges_adj_iff]
            refine Or.inr ⟨Finset.mem_image.mpr ⟨i, hiI, ?_⟩, ?_⟩
            · dsimp only [solutionAEdge, v_other, r_other]
              rcases h02 with h0 | h2
              · simp only [h0, ↓reduceIte]
                have hr_eq : r = ⟨d, by omega⟩ := Fin.ext h0
                rw [hr_eq]
              · have hne_d : r.1 ≠ d := by omega
                simp only [hne_d, ↓reduceIte]
                have hr_eq : r = ⟨d + 2, by omega⟩ := Fin.ext h2
                rw [hr_eq]
                exact Sym2.eq_swap
            · intro heq
              simp only [v_other, r_other, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
                at heq
              split_ifs at heq with h0
              · have hval : r.1 = d + 2 := congrArg Fin.val heq; omega
              · have hval : r.1 = d := congrArg Fin.val heq
                rcases h02 with h0' | h2' <;> omega
          have hv_other_notG : ¬G.Adj (.inr (.inl (i, r))) v_other := by
            have hcand := isCandidateEdge_mk_iff.mp (isCandidateEdge_solutionAEdge mem hd k p i)
            dsimp only [v_other, r_other]
            rcases h02 with h0 | h2
            · simp only [h0, ↓reduceIte]
              have hr_eq : r = ⟨d, by omega⟩ := Fin.ext h0
              rw [hr_eq]
              exact hcand.2
            · have hne_d : r.1 ≠ d := by omega
              simp only [hne_d, ↓reduceIte]
              have hr_eq : r = ⟨d + 2, by omega⟩ := Fin.ext h2
              rw [hr_eq]
              exact fun h ↦ hcand.2 h.symm
          have hins_sub : insert v_other (Finset.univ.filter (G.Adj (.inr (.inl (i, r))))) ⊆
              Target.filter ((addEdges G A).Adj (.inr (.inl (i, r)))) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxG
            · exact Finset.mem_filter.mpr ⟨hv_other_T, hv_other_adj⟩
            · have hxT := hall hxG
              exact Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hxT).1, le_addEdges G A (Finset.mem_filter.mp hxT).2⟩
          have hnotmem : v_other ∉ Finset.univ.filter (G.Adj (.inr (.inl (i, r)))) := by
            simp [hv_other_notG]
          have hcard_le := Finset.card_le_card hins_sub
          rw [Finset.card_insert_of_notMem hnotmem, hbase] at hcard_le
          simp only [h02, ↓reduceIte] at hcard_le
          omega
        · have hsub_add : Finset.univ.filter (G.Adj (.inr (.inl (i, r)))) ⊆
              Target.filter ((addEdges G A).Adj (.inr (.inl (i, r)))) := fun x hx ↦
            Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (hall hx)).1, le_addEdges G A (Finset.mem_filter.mp hx).2⟩
          have hcard_le := Finset.card_le_card hsub_add
          rw [hbase] at hcard_le
          simp only [h02, ↓reduceIte] at hcard_le
          exact hcard_le
    · rcases Finset.mem_image.mp hvN with ⟨⟨j, t⟩, hjt, rfl⟩
      have hjcov : j ∈ coveredElems mem I := (Finset.mem_product.mp hjt).1
      let L_j : Finset (GadgetVert c d k p) :=
        Finset.univ.image fun t' : Fin p ↦ .inr (.inr (j, t'))
      have hQL_sub : cliqueVerts c d k p ∪ L_j ⊆ Target := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxQ | hxL
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxQ)
        · rcases Finset.mem_image.mp hxL with ⟨t', _, rfl⟩
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(j, t'), Finset.mem_product.mpr ⟨hjcov, Finset.mem_univ _⟩, rfl⟩)
      have hQL := card_adj_n_Q_union_L mem hk hp j t
      by_cases ht0 : t.1 = 0
      · obtain ⟨i, hiI, hmem⟩ := mem_coveredElems_iff.mp hjcov
        let u_cov : GadgetVert c d k p := .inr (.inl (i, ⟨j.1, by omega⟩))
        have hu_T : u_cov ∈ Target :=
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, ⟨j.1, by omega⟩),
              Finset.mem_product.mpr ⟨hiI, Finset.mem_univ _⟩, rfl⟩))
        have hu_adj : G.Adj (.inr (.inr (j, t))) u_cov := ⟨rfl, ht0, hmem⟩
        have hu_not : u_cov ∉ (cliqueVerts c d k p ∪ L_j).filter (G.Adj (.inr (.inr (j, t)))) := by
          intro h
          rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with hQ | hL
          · rcases Finset.mem_image.mp hQ with ⟨_, _, h'⟩; simp [u_cov] at h'
          · rcases Finset.mem_image.mp hL with ⟨_, _, h'⟩; simp [u_cov] at h'
        have hins : insert u_cov ((cliqueVerts c d k p ∪ L_j).filter (G.Adj (.inr (.inr (j, t))))) ⊆
            Target.filter ((addEdges G A).Adj (.inr (.inr (j, t)))) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxQL
          · exact Finset.mem_filter.mpr ⟨hu_T, le_addEdges G A hu_adj⟩
          · exact Finset.mem_filter.mpr
              ⟨hQL_sub (Finset.mem_filter.mp hxQL).1,
                le_addEdges G A (Finset.mem_filter.mp hxQL).2⟩
        have hcard_le := Finset.card_le_card hins
        rw [Finset.card_insert_of_notMem hu_not, hQL] at hcard_le
        simp only [ht0, ↓reduceIte] at hcard_le
        omega
      · have hsub_add : (cliqueVerts c d k p ∪ L_j).filter (G.Adj (.inr (.inr (j, t)))) ⊆
            Target.filter ((addEdges G A).Adj (.inr (.inr (j, t)))) := fun x hx ↦
          Finset.mem_filter.mpr
            ⟨hQL_sub (Finset.mem_filter.mp hx).1, le_addEdges G A (Finset.mem_filter.mp hx).2⟩
        have hcard_le := Finset.card_le_card hsub_add
        rw [hQL] at hcard_le
        simp only [ht0, ↓reduceIte] at hcard_le
        exact hcard_le
  -- Step 2: edgeKCoreVerts G k A ⊆ Target.
  have hsub_Target : edgeKCoreVerts G k A ⊆ Target := by
    have hadd_M_zero : ∀ i ∉ I, ∀ r : Fin (d + 3), addDeg A (.inr (.inl (i, r))) = 0 := by
      intro i hi r
      refine addDeg_eq_zero_of_forall A (.inr (.inl (i, r))) fun e heA _ hmem ↦ ?_
      rcases Finset.mem_image.mp heA with ⟨i', hi', rfl⟩
      rw [solutionAEdge, Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
        exact hi (h1.1 ▸ hi')
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h2
        exact hi (h2.1 ▸ hi')
    have hadd_N_zero : ∀ j : Fin d, ∀ t : Fin p, addDeg A (.inr (.inr (j, t))) = 0 := by
      intro j t
      refine addDeg_eq_zero_of_forall A (.inr (.inr (j, t))) fun e heA _ hmem ↦ ?_
      rcases Finset.mem_image.mp heA with ⟨i', _, rfl⟩
      rw [solutionAEdge, Sym2.mem_iff] at hmem
      rcases hmem with h | h <;> simp at h
    have hM_out : ∀ i ∉ I, ∀ r : Fin (d + 3),
        (.inr (.inl (i, r)) : GadgetVert c d k p) ∉ edgeKCoreVerts G k A := fun i hi r hr ↦ by
      have h2 := two_le_sum_addDeg_M mem hk hp_pos A i ⟨r, hr⟩
      simp [hadd_M_zero i hi] at h2
    intro v hv
    rcases v with a | ⟨i, r⟩ | ⟨j, t⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))
    · by_cases hi : i ∈ I
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, r), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩))
      · exact absurd hv (hM_out i hi r)
    · by_cases hj : j ∈ coveredElems mem I
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(j, t), Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
      · exfalso
        have huncov : ∀ i : Fin c, mem i j = true →
            ∀ r : Fin (d + 3), (.inr (.inl (i, r)) : GadgetVert c d k p) ∉
              edgeKCoreVerts G k A := fun i hmem r ↦
          hM_out i (fun hiI ↦ hj (mem_coveredElems_iff.mpr ⟨i, hiI, hmem⟩)) r
        have h1 := one_le_sum_addDeg_N mem hk hp A j huncov ⟨t, hv⟩
        simp [hadd_N_zero j] at h1
  -- Step 3: compute #(followers G k A) = #S_M + #S_N.
  have hfol_eq : followers G k A = S_M ∪ S_N := by
    have heq : edgeKCoreVerts G k A = Target := Finset.Subset.antisymm hsub_Target hTarget_sub
    have hdisj_Q : Disjoint (cliqueVerts c d k p) (S_M ∪ S_N) :=
      Finset.disjoint_left.mpr fun x hQ hMN ↦ by
        rcases Finset.mem_image.mp hQ with ⟨_, _, rfl⟩
        rcases Finset.mem_union.mp hMN with hM | hN
        · rcases Finset.mem_image.mp hM with ⟨_, _, h⟩; simp at h
        · rcases Finset.mem_image.mp hN with ⟨_, _, h⟩; simp at h
    have hkCore : kCoreVerts G k = cliqueVerts c d k p := kCoreVerts_mcGadgetGraph mem hk hp
    ext x
    simp only [mem_followers_iff, heq, hkCore, Target, Finset.mem_union]
    constructor
    · rintro ⟨(hQ | hM) | hN, hnotQ⟩
      · exact absurd hQ hnotQ
      · exact Or.inl hM
      · exact Or.inr hN
    · intro hMN
      exact ⟨hMN.elim (fun hM ↦ Or.inl (Or.inr hM)) Or.inr,
        fun hQ ↦ Finset.disjoint_left.mp hdisj_Q hQ (Finset.mem_union.mpr hMN)⟩
  have hdisj_MN : Disjoint S_M S_N := Finset.disjoint_left.mpr fun x hM hN ↦ by
    rcases Finset.mem_image.mp hM with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hN with ⟨_, _, h⟩
    simp at h
  have hcard_M : #S_M = #I * (d + 3) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h; exact h), Finset.card_product, Finset.card_fin]
  have hcard_N : #S_N = p * #(coveredElems mem I) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simp only [Sum.inr.injEq] at h; exact h), Finset.card_product, Finset.card_fin, mul_comm]
  refine ⟨hAcand, hAcard, ?_⟩
  rw [hfol_eq, Finset.card_union_of_disjoint hdisj_MN, hcard_M, hcard_N]

/-- **Universal Soundness Decomposition**: for ANY edge set `A` with `#A ≤ b` added to
`mcGadgetGraph mem k p`, there exist `I : Finset (Fin c)` (the active set-cycles) and
`U : Finset (Fin d)` (the active uncovered element gadgets) such that:
1. `2 * #I + #U ≤ 2 * b`, and
2. `#(followers (mcGadgetGraph mem k p) k A) ≤ #I * (d + 3) + p * (#(coveredElems mem I) + #U)`. -/
theorem card_followers_le_decomp {c d : ℕ} (mem : Fin c → Fin d → Bool)
    {k p b : ℕ} (hk : 3 ≤ k) (hp : p = 1 ∨ 3 ≤ p)
    {A : Finset (Sym2 (GadgetVert c d k p))} (hcard : #A ≤ b) :
    ∃ (I : Finset (Fin c)) (U : Finset (Fin d)),
      2 * #I + #U ≤ 2 * b ∧
      #(followers (mcGadgetGraph mem k p) k A) ≤
        #I * (d + 3) + p * (#(coveredElems mem I) + #U) := by
  have hp_pos : 1 ≤ p := by
    rcases hp with rfl | h
    · exact le_rfl
    · omega
  let G := mcGadgetGraph mem k p
  let S := edgeKCoreVerts G k A
  let F := followers G k A
  let I : Finset (Fin c) := Finset.univ.filter fun i ↦
    ∃ r : Fin (d + 3), (.inr (.inl (i, r)) : GadgetVert c d k p) ∈ S
  let U : Finset (Fin d) := Finset.univ.filter fun j ↦
    j ∉ coveredElems mem I ∧ ∃ t : Fin p, (.inr (.inr (j, t)) : GadgetVert c d k p) ∈ S
  -- Budget accounting: 2 * #I + #U ≤ ∑ v, addDeg A v ≤ 2 * #A ≤ 2 * b.
  have hbudget : 2 * #I + #U ≤ 2 * b := by
    have hM_sum : 2 * #I ≤ ∑ i ∈ I, ∑ r : Fin (d + 3), addDeg A (.inr (.inl (i, r))) := by
      calc 2 * #I = ∑ _ ∈ I, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ I, ∑ r : Fin (d + 3), addDeg A (.inr (.inl (i, r))) :=
            Finset.sum_le_sum fun i hi ↦ two_le_sum_addDeg_M mem hk hp_pos A i
              (Finset.mem_filter.mp hi).2
    have hN_sum : #U ≤ ∑ j ∈ U, ∑ t : Fin p, addDeg A (.inr (.inr (j, t))) := by
      calc #U = ∑ _ ∈ U, 1 := by simp
        _ ≤ ∑ j ∈ U, ∑ t : Fin p, addDeg A (.inr (.inr (j, t))) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rcases (Finset.mem_filter.mp hj).2 with ⟨hjnot, hjne⟩
            refine one_le_sum_addDeg_N mem hk hp A j ?_ hjne
            intro i hmem r hrS
            have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hrS⟩⟩
            exact hjnot (mem_coveredElems_iff.mpr ⟨i, hiI, hmem⟩)
    have htot : (∑ i ∈ I, ∑ r : Fin (d + 3), addDeg A (.inr (.inl (i, r)))) +
        (∑ j ∈ U, ∑ t : Fin p, addDeg A (.inr (.inr (j, t)))) ≤
        ∑ v : GadgetVert c d k p, addDeg A v := by
      have hM_le : ∑ i ∈ I, ∑ r : Fin (d + 3), addDeg A (.inr (.inl (i, r))) ≤
          ∑ i : Fin c, ∑ r : Fin (d + 3), addDeg A (.inr (.inl (i, r))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
      have hN_le : ∑ j ∈ U, ∑ t : Fin p, addDeg A (.inr (.inr (j, t))) ≤
          ∑ j : Fin d, ∑ t : Fin p, addDeg A (.inr (.inr (j, t))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
      have hsplit : ∑ v : GadgetVert c d k p, addDeg A v =
          (∑ a : Fin (k + 1), addDeg A (.inl a)) +
          ((∑ i : Fin c, ∑ r : Fin (d + 3), addDeg A (.inr (.inl (i, r)))) +
           (∑ j : Fin d, ∑ t : Fin p, addDeg A (.inr (.inr (j, t))))) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [hsplit]
      omega
    have hhand := sum_addDeg_le_two_mul A
    omega
  -- Follower cover: F ⊆ (I × Fin (d+3)) ∪ ((coveredElems mem I ∪ U) × Fin p).
  let B_M : Finset (GadgetVert c d k p) :=
    (I ×ˢ (Finset.univ : Finset (Fin (d + 3)))).image fun x ↦ .inr (.inl x)
  let B_N : Finset (GadgetVert c d k p) :=
    ((coveredElems mem I ∪ U) ×ˢ (Finset.univ : Finset (Fin p))).image fun x ↦ .inr (.inr x)
  have hF_sub : F ⊆ B_M ∪ B_N := by
    intro v hv
    rcases mem_followers_iff.mp hv with ⟨hvS, hvnot⟩
    rw [kCoreVerts_mcGadgetGraph mem hk hp] at hvnot
    rcases v with a | ⟨i, r⟩ | ⟨j, t⟩
    · exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩) hvnot
    · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hvS⟩⟩
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, r), Finset.mem_product.mpr ⟨hiI, Finset.mem_univ _⟩, rfl⟩)
    · have hj : j ∈ coveredElems mem I ∪ U := by
        by_cases hcov : j ∈ coveredElems mem I
        · exact Finset.mem_union_left _ hcov
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov, ⟨t, hvS⟩⟩)
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(j, t), Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
  have hcard_BM : #B_M = #I * (d + 3) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h; exact h), Finset.card_product, Finset.card_fin]
  have hcard_BN : #B_N ≤ p * (#(coveredElems mem I) + #U) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simp only [Sum.inr.injEq] at h; exact h), Finset.card_product, Finset.card_fin, mul_comm]
    exact Nat.mul_le_mul_left p (Finset.card_union_le _ _)
  refine ⟨I, U, hbudget, ?_⟩
  calc #F ≤ #(B_M ∪ B_N) := Finset.card_le_card hF_sub
    _ ≤ #B_M + #B_N := Finset.card_union_le _ _
    _ ≤ #I * (d + 3) + p * (#(coveredElems mem I) + #U) := by omega

/-- **Theorem 1 Exact Reduction Identity (`p = 1`)**: for any `1 ≤ d`, `3 ≤ k`, and `b ≤ c`,
$\mathrm{OPT}_{\mathrm{EKC}}(\text{mcGadgetGraph}(\text{mem}, k, 1), k, b) =
 b(d + 3) + \mathrm{OPT}_{\mathrm{MC}}(\text{mem}, b)$. -/
theorem optFollowers_mcGadgetGraph_one {c d : ℕ} (mem : Fin c → Fin d → Bool)
    (hd : 1 ≤ d) {k b : ℕ} (hk : 3 ≤ k) (hbc : b ≤ c) :
    optFollowers (mcGadgetGraph mem k 1) k b = b * (d + 3) + optCoverage mem b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, _, hAcard, heq⟩ := exists_card_followers_eq_optFollowers (mcGadgetGraph mem k 1) k b
    rw [← heq]
    obtain ⟨I, U, hbud, hbound⟩ := card_followers_le_decomp mem hk (Or.inl rfl) hAcard
    have hI_le : #I ≤ b := by omega
    have hU_le : #U ≤ 2 * (b - #I) := by omega
    have hcov_le : #(coveredElems mem I) ≤ optCoverage mem b :=
      card_coveredElems_le_optCoverage hI_le
    have h3 : 2 * (b - #I) ≤ (b - #I) * (d + 3) := by
      calc 2 * (b - #I) = (b - #I) * 2 := Nat.mul_comm _ _
        _ ≤ (b - #I) * (d + 3) := Nat.mul_le_mul_left _ (by omega)
    have hsplit : #I * (d + 3) + (b - #I) * (d + 3) = b * (d + 3) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hI_le]
    omega
  · obtain ⟨I, hI_le, hI_eq⟩ := exists_card_coveredElems_eq_optCoverage mem b
    -- Pad I to exact size b (possible since b ≤ c).
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ \ I) (n := b - #I) (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega)
    have hdisj : Disjoint I J := Disjoint.mono_right hJsub Finset.disjoint_sdiff
    have hIJ_card : #(I ∪ J) = b := by
      rw [Finset.card_union_of_disjoint hdisj, hJcard]
      omega
    have hcov_mono : #(coveredElems mem I) ≤ #(coveredElems mem (I ∪ J)) :=
      Finset.card_le_card fun j hj ↦ by
        obtain ⟨i, hiI, hmem⟩ := mem_coveredElems_iff.mp hj
        exact mem_coveredElems_iff.mpr ⟨i, Finset.mem_union_left _ hiI, hmem⟩
    obtain ⟨hAcand, hAcard, hAfol⟩ := card_followers_solutionA mem hd hk (Or.inl rfl) (I ∪ J)
    have hle := card_followers_le_optFollowers (k := k) hAcand (hAcard.trans hIJ_card).le
    rw [hAfol, hIJ_card, one_mul] at hle
    omega

/-- **Theorem 2 Reduction Bounds (`p ≥ 3`)**: for any `1 ≤ d`, `3 ≤ k`, `3 ≤ p`, and `b ≤ c`,
$b(d + 3) + p \cdot \mathrm{OPT}_{\mathrm{MC}} \le \mathrm{OPT}_{\mathrm{EKC}} \le
 b(d + 3) + p \cdot (\mathrm{OPT}_{\mathrm{MC}} + 2b)$. -/
theorem optFollowers_mcGadgetGraph_bounds {c d : ℕ} (mem : Fin c → Fin d → Bool)
    (hd : 1 ≤ d) {k p b : ℕ} (hk : 3 ≤ k) (hp : 3 ≤ p) (hbc : b ≤ c) :
    b * (d + 3) + p * optCoverage mem b ≤ optFollowers (mcGadgetGraph mem k p) k b ∧
    optFollowers (mcGadgetGraph mem k p) k b ≤ b * (d + 3) + p * (optCoverage mem b + 2 * b) := by
  constructor
  · obtain ⟨I, hI_le, hI_eq⟩ := exists_card_coveredElems_eq_optCoverage mem b
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ \ I) (n := b - #I) (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega)
    have hdisj : Disjoint I J := Disjoint.mono_right hJsub Finset.disjoint_sdiff
    have hIJ_card : #(I ∪ J) = b := by
      rw [Finset.card_union_of_disjoint hdisj, hJcard]
      omega
    have hcov_mono : #(coveredElems mem I) ≤ #(coveredElems mem (I ∪ J)) :=
      Finset.card_le_card fun j hj ↦ by
        obtain ⟨i, hiI, hmem⟩ := mem_coveredElems_iff.mp hj
        exact mem_coveredElems_iff.mpr ⟨i, Finset.mem_union_left _ hiI, hmem⟩
    obtain ⟨hAcand, hAcard, hAfol⟩ := card_followers_solutionA mem hd hk (Or.inr hp) (I ∪ J)
    have hle := card_followers_le_optFollowers (k := k) hAcand (hAcard.trans hIJ_card).le
    rw [hAfol, hIJ_card] at hle
    calc b * (d + 3) + p * optCoverage mem b
        = b * (d + 3) + p * #(coveredElems mem I) := by rw [hI_eq]
      _ ≤ b * (d + 3) + p * #(coveredElems mem (I ∪ J)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left p hcov_mono) _
      _ ≤ optFollowers (mcGadgetGraph mem k p) k b := hle
  · obtain ⟨A, _, hAcard, heq⟩ := exists_card_followers_eq_optFollowers (mcGadgetGraph mem k p) k b
    rw [← heq]
    obtain ⟨I, U, hbud, hbound⟩ := card_followers_le_decomp mem hk (Or.inr hp) hAcard
    have hI_le : #I ≤ b := by omega
    have hU_le : #U ≤ 2 * b := by omega
    have hcov_le : #(coveredElems mem I) ≤ optCoverage mem b :=
      card_coveredElems_le_optCoverage hI_le
    calc #(followers (mcGadgetGraph mem k p) k A)
        ≤ #I * (d + 3) + p * (#(coveredElems mem I) + #U) := hbound
      _ ≤ b * (d + 3) + p * (optCoverage mem b + 2 * b) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hI_le)
            (Nat.mul_le_mul_left p (Nat.add_le_add hcov_le hU_le))

end UnifiedMCGadget

end Papers.arxiv_1906_12334
