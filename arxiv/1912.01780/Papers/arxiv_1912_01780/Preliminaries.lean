module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Dong, "On Induced Subgraphs of the
   Hamming Graph", arXiv:1912.01780 (v3), https://arxiv.org/abs/1912.01780. Original paper
   copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.Real.Sqrt

/-!
# Preliminaries for Induced Subgraphs of Hamming Graphs

This module establishes the graph-theoretic and combinatorial preliminaries for bounding the
smallest maximum degree $f(G)$ of $(\alpha(G) + 1)$-vertex induced subgraphs of Hamming graphs:

1. **Induced maximum-degree monotonicity and $f(G)$**: monotonicity of `SimpleGraph.maxDegree`
   under inclusion of finite vertex subsets (`Papers.arxiv_1912_01780.maxDegree_induce_mono`),
   together with the invariant `Papers.arxiv_1912_01780.minInducedMaxDegree` ($f(G)$) and its
   complete API.
2. **Hamming graph alphabet isomorphism and independence numbers**: the graph isomorphism
   `Papers.arxiv_1912_01780.hammingGraphZModIsoUniform` identifying
   `SimpleGraph.hammingGraph (Fin n) (ZMod k)` with `SimpleGraph.uniformHammingGraph n k`, and exact
   independence numbers $\alpha(H(\iota, \alpha)) = |\alpha|^{|\iota| - 1}$
   (`Papers.arxiv_1912_01780.indepNum_hammingGraph`) and its `ZMod`, uniform, and hypercube
   specializations.
3. **Explicit Chung–Füredi–Graham–Seymour near-$\sqrt{n}$ partition of `Fin n`**: the explicit
   block count `Papers.arxiv_1912_01780.sqrtBlockCount` and block partition
   `Papers.arxiv_1912_01780.sqrtBlock`, proving pairwise disjointness, full coverage, exact block
   cardinalities, strict unit-distance bounds $|q - \sqrt{n}| < 1$ and $||F_j| - \sqrt{n}| < 1$,
   and ceiling bounds `≤ ⌈Real.sqrt n⌉₊`.

## Main declarations

* `Papers.arxiv_1912_01780.maxDegree_induce_mono`, `Papers.arxiv_1912_01780.minInducedMaxDegree`,
  `Papers.arxiv_1912_01780.minInducedMaxDegree_def`,
  `Papers.arxiv_1912_01780.minInducedMaxDegree_le_of_card_eq`,
  `Papers.arxiv_1912_01780.minInducedMaxDegree_le_of_lt_card`,
  `Papers.arxiv_1912_01780.exists_induce_maxDegree_eq_minInducedMaxDegree`,
  `Papers.arxiv_1912_01780.minInducedMaxDegree_le_iff`,
  `Papers.arxiv_1912_01780.Iso.minInducedMaxDegree_eq`.
* `Papers.arxiv_1912_01780.hammingGraphZModIsoUniform`,
  `Papers.arxiv_1912_01780.hammingGraphZModIsoUniform_apply`,
  `Papers.arxiv_1912_01780.hammingGraphZModIsoUniform_symm_apply`,
  `Papers.arxiv_1912_01780.indepNum_hammingGraph`,
  `Papers.arxiv_1912_01780.indepNum_hammingGraph_zmod`,
  `Papers.arxiv_1912_01780.indepNum_uniformHammingGraph`,
  `Papers.arxiv_1912_01780.indepNum_hypercubeGraph`,
  `Papers.arxiv_1912_01780.indepNum_lt_card_uniformHammingGraph`,
  `Papers.arxiv_1912_01780.indepNum_lt_card_hammingGraph_zmod`.
* `Papers.arxiv_1912_01780.sqrtBlockCount`, `Papers.arxiv_1912_01780.sqrtBlock`,
  `Papers.arxiv_1912_01780.sqrtBlockCount_def`, `Papers.arxiv_1912_01780.sqrtBlock_def`,
  `Papers.arxiv_1912_01780.sqrtBlockCount_pos`,
  `Papers.arxiv_1912_01780.pairwise_disjoint_sqrtBlock`,
  `Papers.arxiv_1912_01780.biUnion_sqrtBlock`, `Papers.arxiv_1912_01780.card_sqrtBlock`,
  `Papers.arxiv_1912_01780.card_sqrtBlock_pos`,
  `Papers.arxiv_1912_01780.abs_sqrtBlockCount_sub_sqrt_lt_one`,
  `Papers.arxiv_1912_01780.abs_card_sqrtBlock_sub_sqrt_lt_one`,
  `Papers.arxiv_1912_01780.exists_partition_abs_sub_sqrt_lt_one`,
  `Papers.arxiv_1912_01780.nat_le_ceil_of_sub_lt_one`,
  `Papers.arxiv_1912_01780.sqrtBlockCount_le_ceil_sqrt`,
  `Papers.arxiv_1912_01780.card_sqrtBlock_le_ceil_sqrt`.

## Source correspondence

* Dingding Dong, *On Induced Subgraphs of the Hamming Graph* (`arXiv:1912.01780v3`, `main.tex`):
  * Section 1 (`f(G)`): `Papers.arxiv_1912_01780.minInducedMaxDegree`,
    `Papers.arxiv_1912_01780.minInducedMaxDegree_le_of_lt_card`,
    `Papers.arxiv_1912_01780.minInducedMaxDegree_le_iff`.
  * Section 2 ($\mathbb{Z}_k^n$ alphabet and $\alpha(H(n, k)) = k^{n-1}$):
    `Papers.arxiv_1912_01780.hammingGraphZModIsoUniform`,
    `Papers.arxiv_1912_01780.indepNum_hammingGraph`,
    `Papers.arxiv_1912_01780.indepNum_hammingGraph_zmod`,
    `Papers.arxiv_1912_01780.indepNum_uniformHammingGraph`,
    `Papers.arxiv_1912_01780.indepNum_hypercubeGraph`.
  * Section 3 (partition $[n] = F_1 \sqcup \dots \sqcup F_q$):
    `Papers.arxiv_1912_01780.sqrtBlockCount`, `Papers.arxiv_1912_01780.sqrtBlock`,
    `Papers.arxiv_1912_01780.exists_partition_abs_sub_sqrt_lt_one`,
    `Papers.arxiv_1912_01780.sqrtBlockCount_le_ceil_sqrt`,
    `Papers.arxiv_1912_01780.card_sqrtBlock_le_ceil_sqrt`.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_1912_01780

/-! ### 1. Induced Subgraph Maximum-Degree Monotonicity and `f(G)` -/

section MinInducedMaxDegree

private lemma maxDegree_congr_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @SimpleGraph.maxDegree V G _ inst₁ = @SimpleGraph.maxDegree V G _ inst₂ := by
  have h : inst₁ = inst₂ := by
    funext a b
    cases inst₁ a b with
    | isTrue h₁ =>
      cases inst₂ a b with
      | isTrue _ => rfl
      | isFalse h₂ => exact absurd h₁ h₂
    | isFalse h₁ =>
      cases inst₂ a b with
      | isTrue h₂ => exact absurd h₂ h₁
      | isFalse _ => rfl
  subst h
  rfl

/-- Maximum degree of an induced finite subgraph is monotone with respect to inclusion of the
vertex finset. -/
theorem maxDegree_induce_mono {V : Type*} (G : SimpleGraph V) {U W : Finset V}
    [DecidableRel (G.induce ↑U).Adj] [DecidableRel (G.induce ↑W).Adj]
    (hUW : U ⊆ W) :
    (G.induce (U : Set V)).maxDegree ≤ (G.induce (W : Set V)).maxDegree :=
  (G.induceHomOfLE (Finset.coe_subset.mpr hUW)).toCopy.maxDegree_mono

/-- For a simple graph `G` on `V`, `minInducedMaxDegree G` ($f(G)$) is the smallest maximum degree
among all induced subgraphs of `G` with `G.indepNum + 1` vertices (defined as the infimum in `ℕ`,
which is attained whenever `G.indepNum < Fintype.card V`). -/
noncomputable def minInducedMaxDegree {V : Type*} (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf
    ({d : ℕ | ∃ W : Finset V, #W = G.indepNum + 1 ∧ (G.induce (W : Set V)).maxDegree = d} :
      Set ℕ)

/-- Definitional expansion of `minInducedMaxDegree`. -/
theorem minInducedMaxDegree_def {V : Type*} (G : SimpleGraph V) :
    minInducedMaxDegree G = by
      classical
      exact sInf
        ({d : ℕ | ∃ W : Finset V, #W = G.indepNum + 1 ∧ (G.induce (W : Set V)).maxDegree = d} :
          Set ℕ) := by
  rfl

/-- `minInducedMaxDegree G` is at most the maximum degree of any induced subgraph on
`G.indepNum + 1` vertices. -/
theorem minInducedMaxDegree_le_of_card_eq {V : Type*} (G : SimpleGraph V)
    {W : Finset V} [DecidableRel (G.induce (W : Set V)).Adj] (hW : #W = G.indepNum + 1) :
    minInducedMaxDegree G ≤ (G.induce (W : Set V)).maxDegree := by
  classical
  rw [minInducedMaxDegree_def]
  exact Nat.sInf_le ⟨W, hW, maxDegree_congr_decidable _ _ _⟩

/-- `minInducedMaxDegree G` is at most the maximum degree of any induced subgraph with strictly
more than `G.indepNum` vertices. -/
theorem minInducedMaxDegree_le_of_lt_card {V : Type*} (G : SimpleGraph V)
    {W : Finset V} [DecidableRel (G.induce (W : Set V)).Adj] (hW : G.indepNum < #W) :
    minInducedMaxDegree G ≤ (G.induce (W : Set V)).maxDegree := by
  classical
  obtain ⟨U, hUW, hU⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hW)
  exact (minInducedMaxDegree_le_of_card_eq G hU).trans (maxDegree_induce_mono G hUW)

/-- Whenever `G.indepNum < Fintype.card V`, there exists an induced subgraph on `G.indepNum + 1`
vertices whose maximum degree attains `minInducedMaxDegree G`. -/
theorem exists_induce_maxDegree_eq_minInducedMaxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : G.indepNum < Fintype.card V) :
    ∃ W : Finset V, #W = G.indepNum + 1 ∧
      (G.induce (W : Set V)).maxDegree = minInducedMaxDegree G := by
  have hle : G.indepNum + 1 ≤ #(Finset.univ : Finset V) := by
    rw [Finset.card_univ]
    exact Nat.succ_le_of_lt hcard
  obtain ⟨W₀, -, hW₀⟩ := Finset.exists_subset_card_eq hle
  let S : Set ℕ := {d : ℕ | ∃ W : Finset V, #W = G.indepNum + 1 ∧
    (G.induce (W : Set V)).maxDegree = d}
  have hS : minInducedMaxDegree G = sInf S := by
    rw [minInducedMaxDegree_def]
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq, S]
    constructor <;> rintro ⟨W, hW, hd⟩ <;>
      exact ⟨W, hW, (maxDegree_congr_decidable _ _ _).trans hd⟩
  obtain ⟨W, hW, hmax⟩ := Nat.sInf_mem (⟨_, W₀, hW₀, rfl⟩ : S.Nonempty)
  exact ⟨W, hW, hmax.trans hS.symm⟩

/-- When `G.indepNum < Fintype.card V`, `minInducedMaxDegree G ≤ B` holds if and only if some
`(G.indepNum + 1)`-vertex induced subgraph of `G` has maximum degree at most `B`. -/
theorem minInducedMaxDegree_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : G.indepNum < Fintype.card V) {B : ℕ} :
    minInducedMaxDegree G ≤ B ↔
      ∃ W : Finset V, #W = G.indepNum + 1 ∧ (G.induce (W : Set V)).maxDegree ≤ B := by
  refine ⟨fun h ↦ ?_, fun ⟨W, hW, hdeg⟩ ↦ (minInducedMaxDegree_le_of_card_eq G hW).trans hdeg⟩
  obtain ⟨W, hW, hmax⟩ := exists_induce_maxDegree_eq_minInducedMaxDegree G hcard
  exact ⟨W, hW, hmax ▸ h⟩

private lemma iso_indepNum_le {V W : Type*} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  obtain ⟨s, hs_indep, hs_card⟩ := G.exists_isNIndepSet_indepNum
  let s' := s.map e.toEquiv.toEmbedding
  have hs'_indep : H.IsIndepSet (s' : Set W) := by
    intro u hu v hv huv hadj
    simp only [s', Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    exact hs_indep hu₀ hv₀ (fun h ↦ huv (congrArg e h)) (e.map_adj_iff.mp hadj)
  simpa [s', hs_card] using hs'_indep.card_le_indepNum

private lemma iso_indepNum_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (iso_indepNum_le e) (iso_indepNum_le e.symm)

private lemma iso_induce_maxDegree_exists {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (f : GA ≃g GB) {d : ℕ} {U : Finset A}
    (hd : @SimpleGraph.maxDegree (U : Set A) (GA.induce (U : Set A)) _
      (Classical.decRel _) = d) :
    ∃ U' : Finset B, #U' = #U ∧
      @SimpleGraph.maxDegree (U' : Set B) (GB.induce (U' : Set B)) _
        (Classical.decRel _) = d := by
  classical
  refine ⟨U.map f.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
  have hbij : Set.BijOn f (U : Set A) ((U.map f.toEquiv.toEmbedding : Finset B) : Set B) := by
    refine ⟨fun a ha ↦ ?_, f.injective.injOn, fun b hb ↦ ?_⟩
    · simp only [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, Set.mem_image,
        Finset.mem_coe]
      exact ⟨a, ha, rfl⟩
    · simp only [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, Set.mem_image,
        Finset.mem_coe] at hb
      exact hb
  have hiso : GA.induce (U : Set A) ≃g GB.induce
      ((U.map f.toEquiv.toEmbedding : Finset B) : Set B) := f.induce hbij
  rw [← hd]
  calc
    @SimpleGraph.maxDegree _ (GB.induce _) _ (Classical.decRel _)
      = (GB.induce ((U.map f.toEquiv.toEmbedding : Finset B) : Set B)).maxDegree :=
        maxDegree_congr_decidable _ _ _
    _ = (GA.induce (U : Set A)).maxDegree := hiso.maxDegree_eq.symm
    _ = @SimpleGraph.maxDegree (U : Set A) (GA.induce (U : Set A)) _ (Classical.decRel _) :=
        maxDegree_congr_decidable _ _ _

/-- Graph isomorphisms between finite-vertex graphs preserve `minInducedMaxDegree`. -/
theorem Iso.minInducedMaxDegree_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minInducedMaxDegree G = minInducedMaxDegree H := by
  rw [minInducedMaxDegree_def, minInducedMaxDegree_def]
  have hind : G.indepNum = H.indepNum := iso_indepNum_eq e
  congr 1
  exact Set.ext fun d ↦ by
    constructor
    · rintro ⟨U, hU, hd⟩
      obtain ⟨U', hU', hd'⟩ := iso_induce_maxDegree_exists e hd
      exact ⟨U', hU'.trans (hU.trans (congrArg (· + 1) hind)), hd'⟩
    · rintro ⟨U', hU', hd'⟩
      obtain ⟨U, hU, hd⟩ := iso_induce_maxDegree_exists e.symm hd'
      exact ⟨U, hU.trans (hU'.trans (congrArg (· + 1) hind.symm)), hd⟩

end MinInducedMaxDegree

/-! ### 2. Alphabet Isomorphism and Independence Numbers of Hamming Graphs -/

section HammingIndepNum

/-- Canonical graph isomorphism between `SimpleGraph.hammingGraph (Fin n) (ZMod k)` and
`SimpleGraph.uniformHammingGraph n k` for nonzero `k`. -/
def hammingGraphZModIsoUniform (n k : ℕ) [NeZero k] :
    hammingGraph (Fin n) (ZMod k) ≃g uniformHammingGraph n k :=
  hammingGraphCongr (Equiv.refl (Fin n)) (ZMod.finEquiv k).symm.toEquiv

/-- Forward map evaluation for `Papers.arxiv_1912_01780.hammingGraphZModIsoUniform`. -/
@[simp, grind =]
theorem hammingGraphZModIsoUniform_apply (n k : ℕ) [NeZero k] (x : Fin n → ZMod k) :
    hammingGraphZModIsoUniform n k x = fun i ↦ (ZMod.finEquiv k).symm (x i) := by rfl

/-- Inverse map evaluation for `Papers.arxiv_1912_01780.hammingGraphZModIsoUniform`. -/
@[simp, grind =]
theorem hammingGraphZModIsoUniform_symm_apply (n k : ℕ) [NeZero k] (y : Fin n → Fin k) :
    (hammingGraphZModIsoUniform n k).symm y = fun i ↦ ZMod.finEquiv k (y i) := by rfl

/-- Over a nonempty finite coordinate type `ι` and nonempty finite alphabet `α`, the independence
number of `SimpleGraph.hammingGraph ι α` equals `Fintype.card α ^ (Fintype.card ι - 1)`. -/
theorem indepNum_hammingGraph {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α] [Nonempty α] :
    (hammingGraph ι α).indepNum = Fintype.card α ^ (Fintype.card ι - 1) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let ι' := {j : ι // j ≠ i₀}
  have hcard_sub : Fintype.card ι' = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs_indep, hs_card⟩ := (hammingGraph ι α).exists_isNIndepSet_indepNum
    let res : (ι → α) → (ι' → α) := fun x j ↦ x j.1
    have hinj : Set.InjOn res (s : Set (ι → α)) := by
      intro x hx y hy hxy
      by_contra hne
      have hagree : ∀ j, j ≠ i₀ → x j = y j := fun j hj ↦ congrFun hxy ⟨j, hj⟩
      have hdiff : x i₀ ≠ y i₀ := by
        intro heq
        apply hne
        ext j
        by_cases hj : j = i₀
        · subst hj; exact heq
        · exact hagree j hj
      have hadj : (hammingGraph ι α).Adj x y :=
        (hammingGraph_adj).mpr ⟨i₀, hdiff, hagree⟩
      exact hs_indep hx hy hne hadj
    have hle : #s ≤ Fintype.card (ι' → α) := by
      calc #s = #(s.image res) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(Finset.univ : Finset (ι' → α)) := Finset.card_le_univ _
        _ = Fintype.card (ι' → α) := Finset.card_univ
    rw [hs_card, Fintype.card_fun, hcard_sub] at hle
    exact hle
  · let k : ℕ := Fintype.card α
    have hk_pos : 0 < k := Fintype.card_pos
    have : NeZero k := ⟨Nat.ne_of_gt hk_pos⟩
    let eα : α ≃ ZMod k := (Fintype.equivFin α).trans (ZMod.finEquiv k).toEquiv
    let eG : hammingGraph ι α ≃g hammingGraph ι (ZMod k) :=
      hammingGraphCongr (Equiv.refl ι) eα
    rw [iso_indepNum_eq eG]
    let H₀ : Finset (ι → ZMod k) := Finset.univ.filter fun v ↦ ∑ i, v i = 0
    have hH₀_indep : (hammingGraph ι (ZMod k)).IsIndepSet (H₀ : Set (ι → ZMod k)) := by
      intro u hu v hv _ hadj
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      obtain ⟨i, hne, heq⟩ := (hammingGraph_adj).mp hadj
      have hsum_u : u i + ∑ j ∈ Finset.univ.erase i, u j = 0 := by
        rw [Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)]
        exact hu.2
      have hsum_v : v i + ∑ j ∈ Finset.univ.erase i, v j = 0 := by
        rw [Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)]
        exact hv.2
      have hrem : ∑ j ∈ Finset.univ.erase i, u j = ∑ j ∈ Finset.univ.erase i, v j :=
        Finset.sum_congr rfl fun j hj ↦ heq j (Finset.ne_of_mem_erase hj)
      rw [hrem] at hsum_u
      exact hne (add_right_cancel (hsum_u.trans hsum_v.symm))
    have hH₀_card : #H₀ = k ^ (Fintype.card ι - 1) := by
      have hk_card : Fintype.card (ι' → ZMod k) = k ^ (Fintype.card ι - 1) := by
        rw [Fintype.card_fun, ZMod.card, hcard_sub]
      rw [← hk_card, ← Finset.card_univ]
      symm
      refine Finset.card_bij
        (fun (w : ι' → ZMod k) _ i ↦ if h : i = i₀ then -∑ j : ι', w j else w ⟨i, h⟩)
        ?_ ?_ ?_
      · intro w _
        dsimp only [H₀]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        let f : ι → ZMod k := fun i ↦ if h : i = i₀ then -∑ j : ι', w j else w ⟨i, h⟩
        have hsum_split : ∑ i : ι, f i = f i₀ + ∑ j ∈ Finset.univ.erase i₀, f j :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
        have herase : ∑ j ∈ Finset.univ.erase i₀, f j = ∑ j' : ι', w j' := by
          rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀)
            (fun j ↦ by simp) f]
          exact Fintype.sum_congr _ _ fun j ↦ dite_eq_right j.2
        change ∑ i : ι, f i = 0
        rw [hsum_split, herase]
        have hf0 : f i₀ = -∑ j' : ι', w j' := dite_eq_left rfl
        rw [hf0, neg_add_cancel]
      · intro w₁ _ w₂ _ heq
        ext j
        have hval := congrFun heq j.1
        simpa [j.2] using hval
      · intro v hv
        dsimp only [H₀] at hv
        rw [Finset.mem_filter] at hv
        refine ⟨fun j ↦ v j.1, Finset.mem_univ _, funext fun i ↦ ?_⟩
        by_cases hi : i = i₀
        · subst hi
          rw [dite_eq_left rfl]
          have herase : ∑ j : ι', v j.1 = ∑ j ∈ Finset.univ.erase i₀, v j :=
            (Finset.sum_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀)
              (fun j ↦ by simp) v).symm
          have hsum : v i₀ + ∑ j : ι', v j.1 = 0 := by
            rw [herase, Finset.add_sum_erase Finset.univ v (Finset.mem_univ i₀)]
            exact hv.2
          exact (eq_neg_of_add_eq_zero_left hsum).symm
        · rw [dite_eq_right hi]
    exact hH₀_card ▸ hH₀_indep.card_le_indepNum

/-- Exact independence number $\alpha(H(n, \mathbb{Z}_k)) = k^{n-1}$ for `n ≥ 1` and nonzero
`k`. -/
theorem indepNum_hammingGraph_zmod {n k : ℕ} [NeZero k] (hn : 1 ≤ n) :
    (hammingGraph (Fin n) (ZMod k)).indepNum = k ^ (n - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa [ZMod.card] using indepNum_hammingGraph (ι := Fin n) (α := ZMod k)

/-- Exact independence number $\alpha(H(n, k)) = k^{n-1}$ for `n ≥ 1` and `k ≥ 1`. -/
theorem indepNum_uniformHammingGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (uniformHammingGraph n k).indepNum = k ^ (n - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [uniformHammingGraph_eq_hammingGraph]
  simpa using indepNum_hammingGraph (ι := Fin n) (α := Fin k)

/-- Exact independence number $\alpha(Q_n) = 2^{n-1}$ of the $n$-dimensional hypercube for
`n ≥ 1`. -/
theorem indepNum_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeGraph n).indepNum = 2 ^ (n - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [hypercubeGraph_eq_hammingGraph]
  simpa using indepNum_hammingGraph (ι := Fin n) (α := Bool)

/-- For `n ≥ 1` and `k ≥ 2`, the independence number of `SimpleGraph.uniformHammingGraph n k` is
strictly smaller than the total number of vertices. -/
theorem indepNum_lt_card_uniformHammingGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (uniformHammingGraph n k).indepNum < Fintype.card (Fin n → Fin k) := by
  rw [indepNum_uniformHammingGraph hn (by omega), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- For `n ≥ 1` and `k ≥ 2`, the independence number of `hammingGraph (Fin n) (ZMod k)` is
strictly smaller than the total number of vertices. -/
theorem indepNum_lt_card_hammingGraph_zmod {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (hammingGraph (Fin n) (ZMod k)).indepNum < Fintype.card (Fin n → ZMod k) := by
  rw [indepNum_hammingGraph_zmod hn, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

end HammingIndepNum

/-! ### 3. Explicit Chung–Füredi–Graham–Seymour Near-`√n` Partition of `Fin n` -/

section SqrtPartition

/-- Number of blocks $q$ in the near-$\sqrt{n}$ partition of `Fin n`: `Nat.sqrt n` when
`n ≤ Nat.sqrt n * (Nat.sqrt n + 1)`, and `Nat.sqrt n + 1` otherwise. -/
def sqrtBlockCount (n : ℕ) : ℕ :=
  let m := Nat.sqrt n
  if n ≤ m * (m + 1) then m else m + 1

/-- Definitional expansion of `sqrtBlockCount`. -/
theorem sqrtBlockCount_def (n : ℕ) :
    sqrtBlockCount n = let m := Nat.sqrt n; if n ≤ m * (m + 1) then m else m + 1 := by rfl

private def sqrtBlockBoundary (n t : ℕ) : ℕ :=
  let m := Nat.sqrt n
  let q := sqrtBlockCount n
  t * m + min t (n - q * m)

/-- The `j`-th block of the explicit near-$\sqrt{n}$ partition of `Fin n`. -/
def sqrtBlock (n : ℕ) (j : Fin (sqrtBlockCount n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n ↦
    sqrtBlockBoundary n j.val ≤ x.val ∧ x.val < sqrtBlockBoundary n (j.val + 1))

/-- Definitional expansion of `Papers.arxiv_1912_01780.sqrtBlock`. -/
theorem sqrtBlock_def (n : ℕ) (j : Fin (sqrtBlockCount n)) :
    sqrtBlock n j = Finset.univ.filter (fun x : Fin n ↦
      j.val * Nat.sqrt n + min j.val (n - sqrtBlockCount n * Nat.sqrt n) ≤ x.val ∧
        x.val < (j.val + 1) * Nat.sqrt n +
          min (j.val + 1) (n - sqrtBlockCount n * Nat.sqrt n)) := by
  rfl

private lemma mul_sqrt_le (n : ℕ) : sqrtBlockCount n * Nat.sqrt n ≤ n := by
  rw [sqrtBlockCount_def]
  dsimp only
  split_ifs with h
  · exact Nat.sqrt_le n
  · rw [Nat.mul_comm]
    omega

private lemma sub_mul_sqrt_le (n : ℕ) :
    n - sqrtBlockCount n * Nat.sqrt n ≤ sqrtBlockCount n := by
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  rw [sqrtBlockCount_def]
  dsimp only
  split_ifs with h
  · have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hexp : Nat.sqrt n * (Nat.sqrt n + 1) = Nat.sqrt n * Nat.sqrt n + Nat.sqrt n := by ring
    omega
  · have hexp : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) =
        (Nat.sqrt n + 1) * Nat.sqrt n + (Nat.sqrt n + 1) := by ring
    omega

private lemma sqrtBlockBoundary_zero (n : ℕ) : sqrtBlockBoundary n 0 = 0 := by
  simp [sqrtBlockBoundary]

private lemma sqrtBlockBoundary_count (n : ℕ) :
    sqrtBlockBoundary n (sqrtBlockCount n) = n := by
  have hmul := mul_sqrt_le n
  have hsub := sub_mul_sqrt_le n
  rw [sqrtBlockBoundary, min_eq_right hsub]
  omega

private lemma sqrtBlockBoundary_mono (n : ℕ) : Monotone (sqrtBlockBoundary n) := by
  intro a b hab
  simp only [sqrtBlockBoundary]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) (min_le_min hab le_rfl)

/-- For `n ≥ 1`, the block count `sqrtBlockCount n` is positive. -/
theorem sqrtBlockCount_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sqrtBlockCount n := by
  have hsqrt : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
  rw [sqrtBlockCount_def]
  dsimp only
  split_ifs <;> omega

/-- Distinct blocks of `Papers.arxiv_1912_01780.sqrtBlock n` are pairwise disjoint. -/
theorem pairwise_disjoint_sqrtBlock (n : ℕ) : Pairwise (Disjoint on sqrtBlock n) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [sqrtBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hmon : sqrtBlockBoundary n (j₁.val + 1) ≤ sqrtBlockBoundary n j₂.val :=
      sqrtBlockBoundary_mono n hlt
    omega
  · have hmon : sqrtBlockBoundary n (j₂.val + 1) ≤ sqrtBlockBoundary n j₁.val :=
      sqrtBlockBoundary_mono n hlt
    omega

/-- The blocks `Papers.arxiv_1912_01780.sqrtBlock n j` cover `Finset.univ : Finset (Fin n)`. -/
theorem biUnion_sqrtBlock (n : ℕ) :
    Finset.univ.biUnion (sqrtBlock n) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sqrtBlock, Finset.mem_filter]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have h0 : sqrtBlockBoundary n 0 ≤ x.val := by rw [sqrtBlockBoundary_zero]; exact Nat.zero_le _
  have hq : x.val < sqrtBlockBoundary n (sqrtBlockCount n) := by
    rw [sqrtBlockBoundary_count]; exact x.isLt
  have hpos : 0 < sqrtBlockCount n := by
    by_contra h0q
    have hq0 : sqrtBlockCount n = 0 := by omega
    rw [hq0, sqrtBlockBoundary_zero] at hq
    exact Nat.not_lt_zero _ hq
  let S : Finset ℕ := (Finset.range (sqrtBlockCount n + 1)).filter
    fun t ↦ sqrtBlockBoundary n t ≤ x.val
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  let t₀ := S.max' hS_ne
  have ht₀_mem : t₀ ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨ht₀_range, ht₀_le⟩ := Finset.mem_filter.mp ht₀_mem
  have ht₀_lt : t₀ < sqrtBlockCount n := by
    have ht₀_le_q : t₀ ≤ sqrtBlockCount n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_range)
    rcases eq_or_lt_of_le ht₀_le_q with heq | hlt
    · rw [heq] at ht₀_le
      exact absurd hq (not_lt_of_ge ht₀_le)
    · exact hlt
  have hnot : ¬ sqrtBlockBoundary n (t₀ + 1) ≤ x.val := by
    intro hle
    have hmem : t₀ + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    exact absurd (Finset.le_max' S (t₀ + 1) hmem) (by omega)
  exact ⟨⟨t₀, ht₀_lt⟩, ht₀_le, Nat.lt_of_not_le hnot⟩

/-- Exact cardinality of the `j`-th block `Papers.arxiv_1912_01780.sqrtBlock n j`. -/
theorem card_sqrtBlock (n : ℕ) (j : Fin (sqrtBlockCount n)) :
    #(sqrtBlock n j) =
      if j.val < n - sqrtBlockCount n * Nat.sqrt n then Nat.sqrt n + 1 else Nat.sqrt n := by
  let a := sqrtBlockBoundary n j.val
  let b := sqrtBlockBoundary n (j.val + 1)
  have hab : a ≤ b := sqrtBlockBoundary_mono n (Nat.le_succ j.val)
  have hbn : b ≤ n := by
    have hle : b ≤ sqrtBlockBoundary n (sqrtBlockCount n) := sqrtBlockBoundary_mono n j.isLt
    rwa [sqrtBlockBoundary_count] at hle
  have hcard_ico : #(sqrtBlock n j) = #(Finset.Ico a b) := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      simp only [sqrtBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Ico.mpr hx
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro k hk
      obtain ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk
      refine ⟨⟨k, hkb.trans_le hbn⟩, ?_, rfl⟩
      simp only [sqrtBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hak, hkb⟩
  rw [hcard_ico, Nat.card_Ico]
  simp only [a, b, sqrtBlockBoundary]
  have hmul : (j.val + 1) * Nat.sqrt n = j.val * Nat.sqrt n + Nat.sqrt n := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hmul]
  split_ifs with hj <;> omega

/-- For `n ≥ 1`, every block `Papers.arxiv_1912_01780.sqrtBlock n j` is nonempty. -/
theorem card_sqrtBlock_pos {n : ℕ} (hn : 1 ≤ n) (j : Fin (sqrtBlockCount n)) :
    0 < #(sqrtBlock n j) := by
  have hsqrt : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
  rw [card_sqrtBlock]
  split_ifs <;> omega

private lemma sqrt_le_real_sqrt (n : ℕ) : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
  have hle : ((Nat.sqrt n : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  exact Real.le_sqrt_of_sq_le hle

private lemma real_sqrt_lt_sqrt_add_one (n : ℕ) : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := by
  have hlt : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  exact (Real.sqrt_lt' (by positivity)).mpr hlt

private lemma real_nat_lt_sqrt_of_mul_lt {m n : ℕ} (h : m * m < n) : (m : ℝ) < Real.sqrt n := by
  have hsq : (m : ℝ) ^ 2 < (n : ℝ) := by
    have h' : m ^ 2 < n := by rw [sq]; exact h
    exact_mod_cast h'
  have hlt := Real.sqrt_lt_sqrt (sq_nonneg (m : ℝ)) hsq
  rwa [Real.sqrt_sq (Nat.cast_nonneg m)] at hlt

/-- The number of blocks `sqrtBlockCount n` satisfies `|sqrtBlockCount n - √n| < 1`. -/
theorem abs_sqrtBlockCount_sub_sqrt_lt_one (n : ℕ) :
    |((sqrtBlockCount n : ℝ) - Real.sqrt n)| < 1 := by
  have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := sqrt_le_real_sqrt n
  have h2 : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := real_sqrt_lt_sqrt_add_one n
  rw [sqrtBlockCount_def]
  dsimp only
  split_ifs with h
  · rw [abs_sub_lt_iff]
    constructor <;> linarith
  · have hlt_nat : Nat.sqrt n * Nat.sqrt n < n := by
      have hle : Nat.sqrt n * Nat.sqrt n ≤ Nat.sqrt n * (Nat.sqrt n + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      omega
    have hlt_sqrt : (Nat.sqrt n : ℝ) < Real.sqrt n := real_nat_lt_sqrt_of_mul_lt hlt_nat
    push_cast
    rw [abs_sub_lt_iff]
    constructor <;> linarith

/-- Every block `Papers.arxiv_1912_01780.sqrtBlock n j` has cardinality within `1` of `√n`. -/
theorem abs_card_sqrtBlock_sub_sqrt_lt_one (n : ℕ) (j : Fin (sqrtBlockCount n)) :
    |((#(sqrtBlock n j) : ℝ) - Real.sqrt n)| < 1 := by
  have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := sqrt_le_real_sqrt n
  have h2 : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := real_sqrt_lt_sqrt_add_one n
  rw [card_sqrtBlock]
  split_ifs with hj
  · have hmul_lt : sqrtBlockCount n * Nat.sqrt n < n := by
      have := mul_sqrt_le n
      omega
    have hsq_lt : Nat.sqrt n * Nat.sqrt n < n := by
      have hle : Nat.sqrt n ≤ sqrtBlockCount n := by
        rw [sqrtBlockCount_def]
        dsimp only
        split_ifs <;> omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hmul_lt
    have hlt_sqrt : (Nat.sqrt n : ℝ) < Real.sqrt n := real_nat_lt_sqrt_of_mul_lt hsq_lt
    push_cast
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  · rw [abs_sub_lt_iff]
    constructor <;> linarith

/-- For every `n : ℕ`, there exists a partition of `Fin n` into `q` pairwise-disjoint blocks
with `|q - √n| < 1` and `||F j| - √n| < 1` for every `j : Fin q`. -/
theorem exists_partition_abs_sub_sqrt_lt_one (n : ℕ) :
    ∃ (q : ℕ) (F : Fin q → Finset (Fin n)),
      Pairwise (Disjoint on F) ∧
      Finset.univ.biUnion F = Finset.univ ∧
      |((q : ℝ) - Real.sqrt n)| < 1 ∧
      ∀ j : Fin q, |((#(F j) : ℝ) - Real.sqrt n)| < 1 :=
  ⟨sqrtBlockCount n, sqrtBlock n, pairwise_disjoint_sqrtBlock n, biUnion_sqrtBlock n,
    abs_sqrtBlockCount_sub_sqrt_lt_one n, abs_card_sqrtBlock_sub_sqrt_lt_one n⟩

/-- If `r ≥ 0` and a natural number `x` satisfies `(x : ℝ) - r < 1`, then `x ≤ ⌈r⌉₊`. -/
theorem nat_le_ceil_of_sub_lt_one {x : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : (x : ℝ) - r < 1) :
    x ≤ ⌈r⌉₊ := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hx : (x : ℝ) < 1 := by simpa using h
    have hx1 : x < 1 := by exact_mod_cast hx
    rw [Nat.ceil_zero]
    omega
  · have hne : ⌈r⌉₊ ≠ 0 := Nat.ne_of_gt (Nat.ceil_pos.mpr hrpos)
    have hle : r ≤ (⌈r⌉₊ : ℝ) := ((Nat.ceil_eq_iff hne).mp rfl).2
    have hx : (x : ℝ) < ((⌈r⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp hx)

/-- The block count `sqrtBlockCount n` is at most `⌈Real.sqrt n⌉₊`. -/
theorem sqrtBlockCount_le_ceil_sqrt (n : ℕ) : sqrtBlockCount n ≤ ⌈Real.sqrt n⌉₊ :=
  nat_le_ceil_of_sub_lt_one (Real.sqrt_nonneg n)
    (abs_lt.mp (abs_sqrtBlockCount_sub_sqrt_lt_one n)).2

/-- Every block `Papers.arxiv_1912_01780.sqrtBlock n j` has cardinality at most `⌈Real.sqrt n⌉₊`. -/
theorem card_sqrtBlock_le_ceil_sqrt (n : ℕ) (j : Fin (sqrtBlockCount n)) :
    #(sqrtBlock n j) ≤ ⌈Real.sqrt n⌉₊ :=
  nat_le_ceil_of_sub_lt_one (Real.sqrt_nonneg n)
    (abs_lt.mp (abs_card_sqrtBlock_sub_sqrt_lt_one n j)).2

end SqrtPartition

end Papers.arxiv_1912_01780

end
