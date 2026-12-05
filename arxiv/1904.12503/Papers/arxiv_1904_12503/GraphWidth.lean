module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import Papers.arxiv_1904_12503.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.ENatToNat

/-!
# Pathwidth, Interval Width, Circular-Arc Supergraphs, and Dominance Reduction

This module develops the deterministic graph-theoretic results used in Section 2 and Section 3 of
Bläsius–Fischbeck–Friedrich–Katzmann (`arXiv:1904.12503`):

1. Pathwidth API, induced-subgraph and vertex-deletion bounds, and a direct bridge to
   `CslibFrontier`'s `SimpleGraph.RootedTreeDecomposition` and `SimpleGraph.treewidth`.
2. Equivalence between interval width and pathwidth
   (`intervalWidth G ≤ k + 1 ↔ pathwidth G ≤ k`, Cygan et al., Theorem 7.14).
3. Circular-arc interval-width bound (`iw(G) ≤ 2k`) and the arc-endpoint maximizer lemma
   (`hyperbolic_vertex_cover_arxiv.tex:313-321,785-788`).
4. Soundness of the single-step dominance rule, exact simultaneous soundness of the
   degree-ordered dominance reduction set `orderedDominantSet G`, and compiling `K₂`
   counterexamples to simultaneous removal of all dominant vertices and unconditional
   persistence of dominance under vertex deletion (`hyperbolic_vertex_cover_arxiv.tex:388-425,820`).

## Main results

* `Papers.arxiv_1904_12503.treewidth_le_pathwidth`
* `Papers.arxiv_1904_12503.intervalWidth_le_iff_pathwidth_le`
* `Papers.arxiv_1904_12503.hasIntervalWidthLe_angularArcGraph`
* `Papers.arxiv_1904_12503.exists_right_endpoint_load_ge`
* `Papers.arxiv_1904_12503.Dominates.vertexCoverNum_eq`
* `Papers.arxiv_1904_12503.orderedDominantSet_vertexCover_sound`
* `Papers.arxiv_1904_12503.counterexample_simultaneous_all_dominant_K2`
* `Papers.arxiv_1904_12503.counterexample_dominant_not_persistent_K2`
-/

public section

namespace Papers.arxiv_1904_12503

open SimpleGraph

/-! ### Pathwidth API and Bridge to `CslibFrontier` Treewidth -/

section PathwidthAPI

variable {V W : Type*}

lemma HasPathwidthLe.mono {G : SimpleGraph V} {k l : ℕ} (h : HasPathwidthLe G k) (hkl : k ≤ l) :
    HasPathwidthLe G l := by
  obtain ⟨m, X, hpd, hcard⟩ := h
  exact ⟨m, X, hpd, fun i => ⟨(hcard i).1, (hcard i).2.trans (Nat.add_le_add_right hkl 1)⟩⟩

lemma HasPathwidthLe.anti {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : HasPathwidthLe G₂ k) : HasPathwidthLe G₁ k := by
  obtain ⟨m, X, ⟨hm, hcov, hadj, hcon⟩, hcard⟩ := h
  exact ⟨m, X, ⟨hm, hcov, fun u v huv => hadj (hle huv), hcon⟩, hcard⟩

lemma hasPathwidthLe_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    HasPathwidthLe G (Nat.card V - 1) := by
  refine ⟨1, fun _ => Set.univ, ⟨le_rfl, ?_, fun u v _ => ⟨0, trivial, trivial⟩,
    fun _ _ _ _ _ _ h => h.1⟩, fun _ => ⟨Set.finite_univ, ?_⟩⟩
  · ext v; simp
  · rw [Set.ncard_univ]
    rcases Nat.eq_zero_or_pos (Nat.card V) with h0 | hpos <;> omega

lemma hasPathwidthLe_pathwidth [Finite V] (G : SimpleGraph V) :
    HasPathwidthLe G (pathwidth G) :=
  Nat.sInf_mem (s := {k : ℕ | HasPathwidthLe G k})
    ⟨Nat.card V - 1, hasPathwidthLe_natCard_sub_one G⟩

lemma pathwidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    pathwidth G ≤ k ↔ HasPathwidthLe G k :=
  ⟨fun h => (hasPathwidthLe_pathwidth G).mono h, fun h => Nat.sInf_le h⟩

lemma pathwidth_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    pathwidth G₁ ≤ pathwidth G₂ :=
  pathwidth_le_iff.mpr ((hasPathwidthLe_pathwidth G₂).anti hle)

lemma HasPathwidthLe.induce {G : SimpleGraph V} {k : ℕ} (h : HasPathwidthLe G k) (S : Set V) :
    HasPathwidthLe (G.induce S) k := by
  obtain ⟨m, X, ⟨hm, hcov, hadj, hcon⟩, hcard⟩ := h
  refine ⟨m, fun i => Subtype.val ⁻¹' X i, ⟨hm, ?_, ?_, ?_⟩, fun i => ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hv : v.val ∈ ⋃ i, X i := hcov ▸ Set.mem_univ v.val
    exact Set.mem_iUnion.mp hv
  · intro u v huv
    obtain ⟨i, hu, hv⟩ := hadj huv
    exact ⟨i, hu, hv⟩
  · intro i j l hij hjl v ⟨hvi, hvl⟩
    exact hcon hij hjl ⟨hvi, hvl⟩
  · refine ⟨(hcard i).1.preimage Subtype.val_injective.injOn, ?_⟩
    calc (Subtype.val ⁻¹' X i).ncard
        = (Subtype.val '' (Subtype.val ⁻¹' X i)).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (X i).ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (hcard i).1
      _ ≤ k + 1 := (hcard i).2

lemma pathwidth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    pathwidth (G.induce S) ≤ pathwidth G :=
  pathwidth_le_iff.mpr ((hasPathwidthLe_pathwidth G).induce S)

lemma HasPathwidthLe.of_induce_compl_singleton {G : SimpleGraph V} {v : V} {k : ℕ}
    (h : HasPathwidthLe (G.induce ({v}ᶜ : Set V)) k) :
    HasPathwidthLe G (k + 1) := by
  obtain ⟨m, X, ⟨hm, hcov, hadj, hcon⟩, hcard⟩ := h
  let Y : Fin m → Set V := fun i => insert v (Subtype.val '' X i)
  refine ⟨m, Y, ⟨hm, ?_, ?_, ?_⟩, fun i => ?_⟩
  · ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y]
    by_cases huv : u = v
    · exact ⟨⟨0, hm⟩, Or.inl huv⟩
    · have hu : (⟨u, huv⟩ : ({v}ᶜ : Set V)) ∈ ⋃ i, X i := hcov ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      exact ⟨i, Or.inr ⟨⟨u, huv⟩, hi, rfl⟩⟩
  · intro x y hxy
    by_cases hx : x = v
    · by_cases hy : y = v
      · exact absurd (hx.trans hy.symm) hxy.ne
      · have hy' : (⟨y, hy⟩ : ({v}ᶜ : Set V)) ∈ ⋃ i, X i := hcov ▸ Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy'
        exact ⟨i, Or.inl hx, Or.inr ⟨⟨y, hy⟩, hi, rfl⟩⟩
    · by_cases hy : y = v
      · have hx' : (⟨x, hx⟩ : ({v}ᶜ : Set V)) ∈ ⋃ i, X i := hcov ▸ Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
        exact ⟨i, Or.inr ⟨⟨x, hx⟩, hi, rfl⟩, Or.inl hy⟩
      · obtain ⟨i, hxi, hyi⟩ := hadj (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
        exact ⟨i, Or.inr ⟨_, hxi, rfl⟩, Or.inr ⟨_, hyi, rfl⟩⟩
  · intro i j l hij hjl u ⟨hui, hul⟩
    rcases hui with rfl | ⟨x, hxi, rfl⟩
    · exact Or.inl rfl
    · rcases hul with hxv | ⟨y, hyl, hyx⟩
      · exact absurd hxv (Set.mem_compl_singleton_iff.mp x.2)
      · have hxy : x = y := Subtype.ext hyx.symm
        subst hxy
        exact Or.inr ⟨x, hcon hij hjl ⟨hxi, hyl⟩, rfl⟩
  · refine ⟨((hcard i).1.image Subtype.val).insert v, ?_⟩
    calc (Y i).ncard ≤ (Subtype.val '' X i).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ (X i).ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le (hcard i).1) 1
      _ ≤ (k + 1) + 1 := Nat.add_le_add_right (hcard i).2 1

lemma pathwidth_le_induce_compl_add_card [Finite V] (G : SimpleGraph V) (S : Finset V) :
    pathwidth G ≤ pathwidth (G.induce ((S : Set V)ᶜ)) + S.card := by
  classical
  suffices hgen : ∀ (k : ℕ) {W : Type _} [Finite W] (H : SimpleGraph W) (T : Finset W),
      T.card = k → pathwidth H ≤ pathwidth (H.induce ((T : Set W)ᶜ)) + T.card from
    hgen S.card G S rfl
  intro k
  induction k with
  | zero =>
    intro W _ H T hcard
    have hTe : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hTe
    have hcompl : ((∅ : Finset W) : Set W)ᶜ = Set.univ := by simp
    simp only [Finset.card_empty, add_zero]
    rw [hcompl, pathwidth_le_iff]
    obtain ⟨m, X, ⟨hm, hcov, hadj, hcon⟩, hcardX⟩ := hasPathwidthLe_pathwidth (H.induce Set.univ)
    refine ⟨m, fun i => Subtype.val '' X i, ⟨hm, ?_, ?_, ?_⟩, fun i => ?_⟩
    · ext u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_image]
      have hu : (⟨u, trivial⟩ : (Set.univ : Set W)) ∈ ⋃ i, X i := hcov ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      exact ⟨i, ⟨u, trivial⟩, hi, rfl⟩
    · intro u v huv
      obtain ⟨i, hu, hv⟩ := hadj (show (H.induce Set.univ).Adj ⟨u, trivial⟩ ⟨v, trivial⟩ from huv)
      exact ⟨i, ⟨_, hu, rfl⟩, ⟨_, hv, rfl⟩⟩
    · intro i j l hij hjl u ⟨⟨x, hxi, hxu⟩, ⟨y, hyl, hyu⟩⟩
      have : x = y := Subtype.ext (hxu.trans hyu.symm)
      subst this
      exact ⟨x, hcon hij hjl ⟨hxi, hyl⟩, hxu⟩
    · exact ⟨(hcardX i).1.image Subtype.val, (Set.ncard_image_le (hcardX i).1).trans (hcardX i).2⟩
  | succ k ih =>
    intro W _ H T hcard
    classical
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haT⟩ := hTne
    let S := T.erase a
    have hS_card : S.card = k := by rw [Finset.card_erase_of_mem haT, hcard]; omega
    have hT_eq : insert a S = T := Finset.insert_erase haT
    have haS : a ∉ S := Finset.notMem_erase a T
    have hstep1 : pathwidth H ≤ pathwidth (H.induce ({a}ᶜ : Set W)) + 1 :=
      pathwidth_le_iff.mpr (HasPathwidthLe.of_induce_compl_singleton (hasPathwidthLe_pathwidth _))
    let S' : Finset ({a}ᶜ : Set W) := S.subtype fun x => x ∈ ({a}ᶜ : Set W)
    have hS'_card : S'.card = k := by
      rw [← hS_card]
      refine Finset.card_bij (fun x _ => x.val) (fun x hx => Finset.mem_subtype.mp hx)
        (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ?_)
      have hya : y ≠ a := fun h => haS (h ▸ hy)
      exact ⟨⟨y, hya⟩, Finset.mem_subtype.mpr hy, rfl⟩
    have hih := ih (H.induce ({a}ᶜ : Set W)) S' hS'_card
    have hsub : pathwidth ((H.induce ({a}ᶜ : Set W)).induce ((S' : Set ({a}ᶜ : Set W))ᶜ)) ≤
        pathwidth (H.induce ((T : Set W)ᶜ)) := by
      rw [pathwidth_le_iff]
      obtain ⟨m, X, ⟨hm, hcov, hadj, hcon⟩, hcardX⟩ :=
        hasPathwidthLe_pathwidth (H.induce ((T : Set W)ᶜ))
      let f : {x : ({a}ᶜ : Set W) // x ∉ (S' : Set ({a}ᶜ : Set W))} →
          {x : W // x ∉ (T : Set W)} := fun x =>
        ⟨x.1.1, by
          intro hx
          rw [← hT_eq] at hx
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
          rcases hx with hxa | hS
          · exact absurd hxa (Set.mem_compl_singleton_iff.mp x.1.2)
          · exact x.2 (Finset.mem_subtype.mpr hS)⟩
      have hf_inj : Function.Injective f := fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z => z.val) h))
      refine ⟨m, fun i => f ⁻¹' X i, ⟨hm, ?_, ?_, ?_⟩, fun i => ?_⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        have hx : f x ∈ ⋃ i, X i := hcov ▸ Set.mem_univ _
        exact Set.mem_iUnion.mp hx
      · intro u v huv
        exact hadj huv
      · intro i j l hij hjl x ⟨hxi, hxl⟩
        exact hcon hij hjl ⟨hxi, hxl⟩
      · refine ⟨(hcardX i).1.preimage hf_inj.injOn, ?_⟩
        calc (f ⁻¹' X i).ncard
            = (f '' (f ⁻¹' X i)).ncard := (Set.ncard_image_of_injective _ hf_inj).symm
          _ ≤ (X i).ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (hcardX i).1
          _ ≤ _ := (hcardX i).2
    omega

/-- Convert a path decomposition `X : Fin m → Set V` of width `≤ k` into a
`CslibFrontier` `SimpleGraph.RootedTreeDecomposition` on `Fin ((m - 1) + 1)` of width `≤ k`. -/
noncomputable def IsPathDecompositionOfWidthLe.toRootedTreeDecomposition
    {G : SimpleGraph V} {m k : ℕ} {X : Fin m → Set V}
    (hX : IsPathDecompositionOfWidthLe G X k) :
    G.RootedTreeDecomposition (m - 1) := by
  classical
  have hm : 1 ≤ m := hX.1.1
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  let bagFin : Fin (m - 1 + 1) → Finset V := fun i => (hX.2 (Fin.cast hm_eq i)).1.toFinset
  let par : Fin (m - 1 + 1) → Fin (m - 1 + 1) := fun i =>
    if h : i.val = 0 then 0 else ⟨i.val - 1, by omega⟩
  refine
    { parent := par
      parent_zero := by simp [par]
      parent_lt := fun i hi => by
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp only [par, hi0, ↓reduceDIte]
        exact Fin.mk_lt_mk.mpr (by omega)
      bag := bagFin
      exists_mem_bag := fun v => by
        have hv : v ∈ ⋃ i, X i := hX.1.2.1 ▸ Set.mem_univ v
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
        exact ⟨Fin.cast hm_eq.symm i, by simp [bagFin, hi]⟩
      exists_adj_mem_bag := fun u v huv => by
        obtain ⟨i, hu, hv⟩ := hX.1.2.2.1 huv
        exact ⟨Fin.cast hm_eq.symm i, by simp [bagFin, hu], by simp [bagFin, hv]⟩
      top_unique := fun v i j hi htop_i hj htop_j => by
        by_contra hne
        wlog hlt : i < j generalizing i j
        · exact this j i hj htop_j hi htop_i (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
        have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
        have hjp_not : v ∉ bagFin (par j) := htop_j.resolve_left hj0
        have hj0_val : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hle1 : Fin.cast hm_eq i ≤ Fin.cast hm_eq (par j) := by
          change i.val ≤ (par j).val
          simp only [par, hj0_val, ↓reduceDIte]
          have : i.val < j.val := hlt
          omega
        have hle2 : Fin.cast hm_eq (par j) ≤ Fin.cast hm_eq j := by
          change (par j).val ≤ j.val
          simp only [par, hj0_val, ↓reduceDIte]
          omega
        have hmem_p : v ∈ X (Fin.cast hm_eq (par j)) :=
          hX.1.2.2.2 hle1 hle2 ⟨(Set.Finite.mem_toFinset _).mp hi,
            (Set.Finite.mem_toFinset _).mp hj⟩
        exact hjp_not ((Set.Finite.mem_toFinset _).mpr hmem_p) }

lemma IsPathDecompositionOfWidthLe.toRootedTreeDecomposition_width_le
    {G : SimpleGraph V} {m k : ℕ} {X : Fin m → Set V}
    (hX : IsPathDecompositionOfWidthLe G X k) :
    hX.toRootedTreeDecomposition.toTreeDecomposition.width ≤ k := by
  classical
  rw [SimpleGraph.TreeDecomposition.width_le_iff,
    SimpleGraph.RootedTreeDecomposition.toTreeDecomposition_bag]
  intro t
  have hcard := (hX.2 (Fin.cast (Nat.sub_add_cancel hX.1.1) t)).2
  rw [Set.ncard_eq_toFinset_card _ (hX.2 (Fin.cast (Nat.sub_add_cancel hX.1.1) t)).1] at hcard
  exact hcard

/-- Pathwidth is an upper bound on `CslibFrontier`'s `SimpleGraph.treewidth` (Section 2). -/
theorem treewidth_le_pathwidth [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ pathwidth G := by
  obtain ⟨m, X, hX⟩ := hasPathwidthLe_pathwidth G
  let R := hX.toRootedTreeDecomposition
  exact (SimpleGraph.treewidth_le_width R.toTreeDecomposition).trans
    hX.toRootedTreeDecomposition_width_le

end PathwidthAPI

/-! ### Interval Width and Equivalence with Pathwidth (Cygan et al., Theorem 7.14) -/

section IntervalWidth

variable {V : Type*}

/-- Helly property for closed intervals on `ℝ`: every finite nonempty family of pairwise
intersecting closed intervals contains a common point (namely the maximum left endpoint). -/
lemma helly_closed_intervals {ι : Type*} {a b : ι → ℝ} {K : Finset ι} (hK : K.Nonempty)
    (hpair : ∀ i ∈ K, ∀ j ∈ K, max (a i) (a j) ≤ min (b i) (b j)) :
    ∃ x : ℝ, ∀ i ∈ K, a i ≤ x ∧ x ≤ b i := by
  obtain ⟨i₀, hi₀, hmax⟩ := K.exists_max_image a hK
  refine ⟨a i₀, fun j hj => ⟨hmax j hj, ?_⟩⟩
  have h := hpair i₀ hi₀ j hj
  exact (le_max_left (a i₀) (a j)).trans (h.trans (min_le_right (b i₀) (b j)))

/-- **Interval width vs. pathwidth (Cygan et al., Theorem 7.14)**:
`HasIntervalWidthLe G (k + 1) ↔ HasPathwidthLe G k` for every finite graph `G`. -/
theorem hasIntervalWidthLe_iff_hasPathwidthLe [Finite V] {G : SimpleGraph V} {k : ℕ} :
    HasIntervalWidthLe G (k + 1) ↔ HasPathwidthLe G k := by
  classical
  let : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨H, hGH, ⟨a, b, hab, hHadj⟩, hclique⟩
    rcases isEmpty_or_nonempty V with hV | hV
    · refine ⟨1, fun _ => ∅, ⟨le_rfl, ?_, fun u _ _ => isEmptyElim u,
        fun _ _ _ _ _ _ h => h.1⟩, fun _ => ⟨Set.finite_empty, by simp⟩⟩
      ext u; exact isEmptyElim u
    · let pts : Finset ℝ := Finset.univ.image a
      let L : List ℝ := pts.sort (· ≤ ·)
      have hL_pos : 1 ≤ L.length := by
        rw [Finset.length_sort]
        exact Finset.card_pos.mpr (Finset.image_nonempty.mpr Finset.univ_nonempty)
      let X : Fin L.length → Set V := fun i => {v : V | a v ≤ L[i] ∧ L[i] ≤ b v}
      refine ⟨L.length, X, ⟨hL_pos, ?_, ?_, ?_⟩, fun i => ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_ofPred_eq]
        have hmem : a v ∈ L :=
          (Finset.mem_sort _).mpr (Finset.mem_image_of_mem a (Finset.mem_univ v))
        obtain ⟨i, hi_lt, hi⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨i, hi_lt⟩, by simp [hi], by simp [hi, hab v]⟩
      · intro u v huv
        have hHad : H.Adj u v := hGH huv
        obtain ⟨_, hinter⟩ := (hHadj u v).mp hHad
        set x := max (a u) (a v)
        have hx_mem : x ∈ L := by
          rw [Finset.mem_sort]
          rcases le_total (a u) (a v) with h | h
          · simp only [x, max_eq_right h]; exact Finset.mem_image_of_mem a (Finset.mem_univ v)
          · simp only [x, max_eq_left h]; exact Finset.mem_image_of_mem a (Finset.mem_univ u)
        obtain ⟨i, hi_lt, hi⟩ := List.mem_iff_getElem.mp hx_mem
        refine ⟨⟨i, hi_lt⟩, ?_, ?_⟩
        · simp only [X, Set.mem_ofPred_eq, Fin.getElem_fin, hi]
          exact ⟨le_max_left _ _, hinter.trans (min_le_left _ _)⟩
        · simp only [X, Set.mem_ofPred_eq, Fin.getElem_fin, hi]
          exact ⟨le_max_right _ _, hinter.trans (min_le_right _ _)⟩
      · intro i j l hij hjl v ⟨hvi, hvl⟩
        have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
        have hle_ij : L[i] ≤ L[j] := by
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hsorted i.val j.val i.isLt j.isLt hlt
        have hle_jl : L[j] ≤ L[l] := by
          rcases eq_or_lt_of_le hjl with rfl | hlt
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hsorted j.val l.val j.isLt l.isLt hlt
        exact ⟨hvi.1.trans hle_ij, hle_jl.trans hvl.2⟩
      · refine ⟨Set.toFinite _, ?_⟩
        rw [Set.ncard_eq_toFinset_card']
        refine hclique (X i).toFinset ?_
        intro u hu v hv hne
        simp only [Finset.mem_coe, Set.mem_toFinset] at hu hv
        rw [hHadj u v]
        exact ⟨hne, (max_le hu.1 hv.1).trans (le_min hu.2 hv.2)⟩
  · rintro ⟨m, X, ⟨hm, hcov, hadj, hcon⟩, hcard⟩
    have hex : ∀ v : V, (Finset.univ.filter fun i : Fin m => v ∈ X i).Nonempty := by
      intro v
      have hv : v ∈ ⋃ i, X i := hcov ▸ Set.mem_univ v
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let a : V → ℝ := fun v => ((Finset.univ.filter fun i : Fin m => v ∈ X i).min' (hex v) : ℕ)
    let b : V → ℝ := fun v => ((Finset.univ.filter fun i : Fin m => v ∈ X i).max' (hex v) : ℕ)
    let H : SimpleGraph V :=
      { Adj := fun u v => u ≠ v ∧ max (a u) (a v) ≤ min (b u) (b v)
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by simpa only [max_comm, min_comm] using h⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    refine ⟨H, ?_, ⟨a, b, ?_, fun _ _ => Iff.rfl⟩, ?_⟩
    · intro u v huv
      obtain ⟨i, hui, hvi⟩ := hadj huv
      refine ⟨huv.ne, ?_⟩
      have hau : a u ≤ (i : ℕ) := by
        dsimp only [a]
        exact Nat.cast_le.mpr (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩))
      have hav : a v ≤ (i : ℕ) := by
        dsimp only [a]
        exact Nat.cast_le.mpr (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩))
      have hbu : ((i : ℕ) : ℝ) ≤ b u := by
        dsimp only [b]
        exact Nat.cast_le.mpr (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩))
      have hbv : ((i : ℕ) : ℝ) ≤ b v := by
        dsimp only [b]
        exact Nat.cast_le.mpr (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩))
      exact (max_le hau hav).trans (le_min hbu hbv)
    · intro v
      dsimp only [a, b]
      exact Nat.cast_le.mpr (Finset.min'_le_max' _ (hex v))
    · intro K hK
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp
      · have hab : ∀ v ∈ K, a v ≤ b v := fun v _ => by
          dsimp only [a, b]
          exact Nat.cast_le.mpr (Finset.min'_le_max' _ (hex v))
        have hpair : ∀ u ∈ K, ∀ v ∈ K, max (a u) (a v) ≤ min (b u) (b v) := by
          intro u hu v hv
          rcases eq_or_ne u v with rfl | hne
          · simpa using hab u hu
          · exact (hK hu hv hne).2
        obtain ⟨i₀, hi₀, hmax⟩ := K.exists_max_image
          (fun v => (Finset.univ.filter fun i : Fin m => v ∈ X i).min' (hex v)) hKne
        let j : Fin m := (Finset.univ.filter fun i : Fin m => i₀ ∈ X i).min' (hex i₀)
        have hsub : (K : Set V) ⊆ X j := by
          intro v hv
          have hv_mem : v ∈ K := hv
          let S_v := Finset.univ.filter fun i : Fin m => v ∈ X i
          have hmin_le : S_v.min' (hex v) ≤ j := hmax v hv_mem
          have hj_le_max : j ≤ S_v.max' (hex v) := by
            have hle : a i₀ ≤ b v :=
              (le_max_left _ _).trans ((hpair i₀ hi₀ v hv_mem).trans (min_le_right _ _))
            dsimp only [a, b] at hle
            exact Nat.cast_le.mp hle
          have hmem1 : v ∈ X (S_v.min' (hex v)) :=
            (Finset.mem_filter.mp (Finset.min'_mem S_v (hex v))).2
          have hmem2 : v ∈ X (S_v.max' (hex v)) :=
            (Finset.mem_filter.mp (Finset.max'_mem S_v (hex v))).2
          exact hcon hmin_le hj_le_max ⟨hmem1, hmem2⟩
        calc K.card = (K : Set V).ncard := (Set.ncard_coe_finset K).symm
          _ ≤ (X j).ncard := Set.ncard_le_ncard hsub (hcard j).1
          _ ≤ k + 1 := (hcard j).2

/-- **Interval width and pathwidth equivalence (Cygan et al., Theorem 7.14)**:
`intervalWidth G ≤ k + 1 ↔ pathwidth G ≤ k`. -/
theorem intervalWidth_le_iff_pathwidth_le [Finite V] (G : SimpleGraph V) (k : ℕ) :
    intervalWidth G ≤ k + 1 ↔ pathwidth G ≤ k := by
  have hne : {j : ℕ | HasIntervalWidthLe G j}.Nonempty :=
    ⟨Nat.card V - 1 + 1, hasIntervalWidthLe_iff_hasPathwidthLe.mpr
      (hasPathwidthLe_natCard_sub_one G)⟩
  have hmem : HasIntervalWidthLe G (intervalWidth G) := Nat.sInf_mem hne
  have hiw_iff : intervalWidth G ≤ k + 1 ↔ HasIntervalWidthLe G (k + 1) := by
    refine ⟨fun h => ?_, fun h => Nat.sInf_le h⟩
    obtain ⟨H, hGH, hH, hcl⟩ := hmem
    exact ⟨H, hGH, hH, fun K hK => (hcl K hK).trans h⟩
  rw [hiw_iff, hasIntervalWidthLe_iff_hasPathwidthLe, pathwidth_le_iff]

lemma pathwidth_le_intervalWidth_sub_one [Finite V] (G : SimpleGraph V) :
    pathwidth G ≤ intervalWidth G - 1 := by
  rcases Nat.eq_zero_or_pos (intervalWidth G) with h0 | hpos
  · have hle1 : intervalWidth G ≤ 0 + 1 := by omega
    have := (intervalWidth_le_iff_pathwidth_le G 0).mp hle1
    omega
  · have hle : intervalWidth G ≤ (intervalWidth G - 1) + 1 := by omega
    exact (intervalWidth_le_iff_pathwidth_le G (intervalWidth G - 1)).mp hle

end IntervalWidth

/-! ### Circular-Arc Interval-Width Bound and Arc-Endpoint Maximizer -/

section CircularArcs

variable {V : Type*}

/-- The angular-distance circle-arc intersection graph for centers `φ : V → ℝ` and radii
`θ : V → ℝ` (mapping each `v` to `{ψ | angularDist ψ (φ v) ≤ θ v}`). -/
@[expose] def angularArcGraph (φ θ : V → ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ ψ : ℝ, angularDist ψ (φ u) ≤ θ u ∧ angularDist ψ (φ v) ≤ θ v
  symm := ⟨fun _ _ ⟨hne, ψ, hu, hv⟩ => ⟨hne.symm, ψ, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma angularArcGraph_adj {φ θ : V → ℝ} {u v : V} :
    (angularArcGraph φ θ).Adj u v ↔
      u ≠ v ∧ ∃ ψ : ℝ, angularDist ψ (φ u) ≤ θ u ∧ angularDist ψ (φ v) ≤ θ v := Iff.rfl

/-- **Circular-arc interval-width bound (Section 2, L313–321)**: if `0 ≤ θ v` for all `v` and
every angle `ψ` lies in at most `k` arcs `{ψ | angularDist ψ (φ v) ≤ θ v}`, then
`angularArcGraph φ θ` has interval width at most `2 * k`. -/
theorem hasIntervalWidthLe_angularArcGraph [Fintype V] (φ θ : V → ℝ) {k : ℕ}
    (hθ : ∀ v, 0 ≤ θ v)
    (hload : ∀ ψ : ℝ, (Finset.univ.filter fun v : V => angularDist ψ (φ v) ≤ θ v).card ≤ k) :
    HasIntervalWidthLe (angularArcGraph φ θ) (2 * k) := by
  classical
  let φ' : V → ℝ := fun v => toIcoMod Real.two_pi_pos 0 (φ v)
  let a : V → ℝ := fun v => if angularDist 0 (φ v) ≤ θ v then 0 else φ' v - θ v
  let b : V → ℝ := fun v => if angularDist 0 (φ v) ≤ θ v then 2 * Real.pi else φ' v + θ v
  have hφ'_mem : ∀ v, φ' v ∈ Set.Ico 0 (2 * Real.pi) := fun v => by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 (φ v)
  have hφ'_eq : ∀ v ψ, angularDist ψ (φ v) = angularDist ψ (φ' v) := by
    intro v ψ
    rw [angularDist_eq_abs_angle_toReal, angularDist_eq_abs_angle_toReal]
    have hcoe : ((φ' v : ℝ) : Real.Angle) = ((φ v : ℝ) : Real.Angle) := by simp [φ']
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hcoe]
  have hnot0_bound : ∀ v, ¬ (angularDist 0 (φ v) ≤ θ v) →
      θ v < φ' v ∧ φ' v + θ v < 2 * Real.pi := by
    intro v hnot
    push Not at hnot
    have h0 := (hφ'_mem v).1
    have h2pi := (hφ'_mem v).2
    have hdist0 : angularDist 0 (φ v) = min (φ' v) (2 * Real.pi - φ' v) := by
      rw [hφ'_eq v 0, angularDist_eq_paper ⟨le_rfl, by positivity⟩ ⟨h0, h2pi.le⟩]
      rw [zero_sub, abs_neg, abs_of_nonneg h0]
      by_cases hpi : φ' v ≤ Real.pi
      · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring
      · push Not at hpi
        rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
    rw [hdist0] at hnot
    exact ⟨lt_of_lt_of_le hnot (min_le_left _ _),
      by linarith [lt_of_lt_of_le hnot (min_le_right _ _)]⟩
  have hab : ∀ v, a v ≤ b v := by
    intro v
    by_cases h0 : angularDist 0 (φ v) ≤ θ v
    · simp only [a, b, h0, ↓reduceIte]; positivity
    · simp only [a, b, h0, ↓reduceIte]; linarith [hθ v]
  let H : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ max (a u) (a v) ≤ min (b u) (b v)
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by simpa only [max_comm, min_comm] using h⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hmem_of_arc : ∀ v ψ, ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      angularDist ψ (φ v) ≤ θ v → a v ≤ ψ ∧ ψ ≤ b v := by
    intro v ψ hψ hdist
    by_cases h0 : angularDist 0 (φ v) ≤ θ v
    · simp only [a, b, h0, ↓reduceIte]; exact hψ
    · simp only [a, b, h0, ↓reduceIte]
      obtain ⟨hlo, hhi⟩ := hnot0_bound v h0
      rw [hφ'_eq v ψ, angularDist_eq_paper hψ ⟨(hφ'_mem v).1, (hφ'_mem v).2.le⟩] at hdist
      by_cases hpi : |ψ - φ' v| ≤ Real.pi
      · rw [abs_of_nonneg (by linarith)] at hdist
        have habs : |ψ - φ' v| ≤ θ v := by linarith
        exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
      · push Not at hpi
        rw [abs_of_neg (by linarith)] at hdist
        have h2pi : 2 * Real.pi - |ψ - φ' v| ≤ θ v := by linarith
        rcases le_total ψ (φ' v) with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h2pi; linarith [hψ.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2pi; linarith [hψ.2]
  have hmem_arc_of_interval : ∀ v x, ¬ (angularDist 0 (φ v) ≤ θ v) →
      a v ≤ x → x ≤ b v → angularDist x (φ v) ≤ θ v := by
    intro v x h0 ha hb
    simp only [a, b, h0, ↓reduceIte] at ha hb
    rw [hφ'_eq v x]
    have habs : |x - φ' v| ≤ θ v := abs_le.mpr ⟨by linarith, by linarith⟩
    have hle_pi : |x - φ' v| ≤ Real.pi := by
      obtain ⟨hlo, hhi⟩ := hnot0_bound v h0
      have : θ v < Real.pi := by linarith
      exact habs.trans this.le
    rw [angularDist_eq_arccos_cos, ← Real.cos_abs (x - φ' v),
      Real.arccos_cos (abs_nonneg _) hle_pi]
    exact habs
  refine ⟨H, ?_, ⟨a, b, hab, fun _ _ => Iff.rfl⟩, ?_⟩
  · intro u v ⟨hne, ψ, hu, hv⟩
    refine ⟨hne, ?_⟩
    let ψ' := toIcoMod Real.two_pi_pos 0 ψ
    have hψ'_mem : ψ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 ψ
      rw [zero_add] at hm
      exact ⟨hm.1, hm.2.le⟩
    have hψ'_eq : ∀ y, angularDist ψ' y = angularDist ψ y := by
      intro y
      rw [angularDist_eq_abs_angle_toReal, angularDist_eq_abs_angle_toReal]
      have hcoe : ((ψ' : ℝ) : Real.Angle) = ((ψ : ℝ) : Real.Angle) := by simp [ψ']
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hcoe]
    have hu' := hmem_of_arc u ψ' hψ'_mem (by rwa [hψ'_eq])
    have hv' := hmem_of_arc v ψ' hψ'_mem (by rwa [hψ'_eq])
    exact (max_le hu'.1 hv'.1).trans (le_min hu'.2 hv'.2)
  · intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨x, hx⟩ := helly_closed_intervals hKne fun u hu v hv => by
        rcases eq_or_ne u v with rfl | hne
        · simpa using hab u
        · exact (hK hu hv hne).2
      have hsub : K ⊆ (Finset.univ.filter fun v : V => angularDist 0 (φ v) ≤ θ v) ∪
          (Finset.univ.filter fun v : V => angularDist x (φ v) ≤ θ v) := by
        intro v hv
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h0 : angularDist 0 (φ v) ≤ θ v
        · exact Or.inl ⟨Finset.mem_univ v, h0⟩
        · exact Or.inr ⟨Finset.mem_univ v, hmem_arc_of_interval v x h0 (hx v hv).1 (hx v hv).2⟩
      calc K.card ≤ ((Finset.univ.filter fun v : V => angularDist 0 (φ v) ≤ θ v) ∪
            (Finset.univ.filter fun v : V => angularDist x (φ v) ≤ θ v)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun v : V => angularDist 0 (φ v) ≤ θ v).card +
            (Finset.univ.filter fun v : V => angularDist x (φ v) ≤ θ v).card :=
            Finset.card_union_le _ _
        _ ≤ k + k := Nat.add_le_add (hload 0) (hload x)
        _ = 2 * k := by omega

/-- **Arc-endpoint maximizer lemma (`hyperbolic_vertex_cover_arxiv.tex:785-788`)**:
for any finite nonempty family of circular arcs `{ψ | angularDist ψ (φ v) ≤ θ v}` (with `0 ≤ θ v`)
all containing a common angle `ψ`, there exists a vertex `v₀ ∈ S` whose right endpoint
`φ v₀ + θ v₀` is contained in all arcs of `S`. -/
theorem exists_right_endpoint_load_ge (φ θ : V → ℝ) (_hθ : ∀ v, 0 ≤ θ v)
    (ψ : ℝ) {S : Finset V} (hSne : S.Nonempty)
    (hS : ∀ v ∈ S, angularDist ψ (φ v) ≤ θ v) :
    ∃ v₀ ∈ S, ∀ v ∈ S, angularDist (φ v₀ + θ v₀) (φ v) ≤ θ v := by
  classical
  by_cases hfull : ∀ v ∈ S, Real.pi ≤ θ v
  · obtain ⟨v₀, hv₀⟩ := hSne
    exact ⟨v₀, hv₀, fun v hv => (angularDist_le_pi _ _).trans (hfull v hv)⟩
  · push Not at hfull
    let T := S.filter fun v => θ v < Real.pi
    have hTne : T.Nonempty := by
      obtain ⟨v, hv, hlt⟩ := hfull
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hlt⟩⟩
    -- Distance forward from `ψ` to the right endpoint `φ v + θ v` in `[0, 2π)`
    let fwd : V → ℝ := fun v => toIcoMod Real.two_pi_pos 0 (φ v + θ v - ψ)
    obtain ⟨v₀, hv₀T, hmin⟩ := T.exists_min_image fwd hTne
    have hv₀S : v₀ ∈ S := (Finset.mem_filter.mp hv₀T).1
    have hv₀_lt : θ v₀ < Real.pi := (Finset.mem_filter.mp hv₀T).2
    refine ⟨v₀, hv₀S, fun v hv => ?_⟩
    by_cases hv_pi : Real.pi ≤ θ v
    · exact (angularDist_le_pi _ _).trans hv_pi
    · push Not at hv_pi
      have hvT : v ∈ T := Finset.mem_filter.mpr ⟨hv, hv_pi⟩
      -- Both `v₀` and `v` have `θ < π` and contain `ψ`.
      -- Express `ψ - φ v` as `s_v ∈ [-θ v, θ v]` modulo `2π`.
      have hfwd_bound : ∀ u ∈ T, fwd u ≤ 2 * θ u ∧
          ∀ t : ℝ, 0 ≤ t → t ≤ fwd u → angularDist (ψ + t) (φ u) ≤ θ u := by
        intro u huT
        have huS : u ∈ S := (Finset.mem_filter.mp huT).1
        have hu_lt : θ u < Real.pi := (Finset.mem_filter.mp huT).2
        have hdu : angularDist ψ (φ u) ≤ θ u := hS u huS
        set s : ℝ := ((ψ - φ u : ℝ) : Real.Angle).toReal
        have hs_abs : |s| ≤ θ u := by
          simpa only [s, ← angularDist_eq_abs_angle_toReal] using hdu
        have hs_lo : -θ u ≤ s := (abs_le.mp hs_abs).1
        have hs_hi : s ≤ θ u := (abs_le.mp hs_abs).2
        have hdiff_mod : ((φ u + θ u - ψ : ℝ) : Real.Angle) = ((θ u - s : ℝ) : Real.Angle) := by
          have hs_coe : ((s : ℝ) : Real.Angle) = ((ψ - φ u : ℝ) : Real.Angle) :=
            Real.Angle.coe_toReal _
          conv_rhs => rw [Real.Angle.coe_sub, hs_coe, ← Real.Angle.coe_sub]
          congr 1; ring
        have hθs_nonneg : 0 ≤ θ u - s := by linarith
        have hθs_lt : θ u - s < 2 * Real.pi := by linarith
        have hfwd_eq : fwd u = θ u - s := by
          have hmem_fwd : fwd u ∈ Set.Ico 0 (2 * Real.pi) := by
            simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 (φ u + θ u - ψ)
          have hang_eq : ((fwd u : ℝ) : Real.Angle) = ((θ u - s : ℝ) : Real.Angle) := by
            simpa [fwd] using hdiff_mod
          have hshift : ((fwd u - Real.pi : ℝ) : Real.Angle) =
              ((θ u - s - Real.pi : ℝ) : Real.Angle) := by
            rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hang_eq]
          have htr : ∀ z : ℝ, 0 < z → z < 2 * Real.pi →
              ((z - Real.pi : ℝ) : Real.Angle).toReal = z - Real.pi := fun z hz1 hz2 =>
            Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩
          rcases eq_or_lt_of_le hmem_fwd.1 with h0 | hpos
          · rcases eq_or_lt_of_le hθs_nonneg with h0' | hpos'
            · linarith
            · exfalso
              have hL : ((fwd u - Real.pi : ℝ) : Real.Angle).toReal = Real.pi := by
                rw [← h0, zero_sub, Real.Angle.coe_neg, Real.Angle.neg_coe_pi, Real.Angle.toReal_pi]
              have hR := htr (θ u - s) hpos' hθs_lt
              rw [hshift, hR] at hL; linarith
          · rcases eq_or_lt_of_le hθs_nonneg with h0' | hpos'
            · exfalso
              have hR : ((θ u - s - Real.pi : ℝ) : Real.Angle).toReal = Real.pi := by
                rw [← h0', zero_sub, Real.Angle.coe_neg, Real.Angle.neg_coe_pi,
                  Real.Angle.toReal_pi]
              have hL := htr (fwd u) hpos hmem_fwd.2
              rw [← hshift, hL] at hR; linarith [hmem_fwd.2]
            · have hL := htr (fwd u) hpos hmem_fwd.2
              have hR := htr (θ u - s) hpos' hθs_lt
              rw [hshift] at hL; linarith
        refine ⟨by linarith, fun t ht0 htfwd => ?_⟩
        rw [hfwd_eq] at htfwd
        have hangle : ((ψ + t - φ u : ℝ) : Real.Angle) = ((s + t : ℝ) : Real.Angle) := by
          have hs_coe : ((s : ℝ) : Real.Angle) = ((ψ - φ u : ℝ) : Real.Angle) :=
            Real.Angle.coe_toReal _
          have : (((ψ - φ u : ℝ) : Real.Angle) + (t : Real.Angle)) =
              (((s : ℝ) : Real.Angle) + (t : Real.Angle)) := by rw [hs_coe]
          simp only [← Real.Angle.coe_add] at this
          convert this using 2; ring
        rw [angularDist_eq_abs_angle_toReal, hangle]
        have hst_abs : |s + t| ≤ θ u := abs_le.mpr ⟨by linarith, by linarith⟩
        have hst_toReal : ((s + t : ℝ) : Real.Angle).toReal = s + t := by
          apply Real.Angle.toReal_coe_eq_self_iff.mpr
          exact ⟨by linarith [abs_le.mp hst_abs], (abs_le.mp hst_abs).2.trans hu_lt.le⟩
        rw [hst_toReal]
        exact hst_abs
      have hle_fwd : fwd v₀ ≤ fwd v := hmin v hvT
      have h0_fwd : 0 ≤ fwd v₀ := (toIcoMod_mem_Ico Real.two_pi_pos 0 _).1
      have hres := (hfwd_bound v hvT).2 (fwd v₀) h0_fwd hle_fwd
      have hpt_eq : angularDist (φ v₀ + θ v₀) (φ v) = angularDist (ψ + fwd v₀) (φ v) := by
        rw [angularDist_eq_abs_angle_toReal, angularDist_eq_abs_angle_toReal]
        have hcoe : ((ψ + fwd v₀ : ℝ) : Real.Angle) = ((φ v₀ + θ v₀ : ℝ) : Real.Angle) := by
          have h1 : ((fwd v₀ : ℝ) : Real.Angle) = ((φ v₀ + θ v₀ - ψ : ℝ) : Real.Angle) := by
            simp [fwd]
          rw [Real.Angle.coe_add, h1, ← Real.Angle.coe_add]
          congr 1; ring
        rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hcoe]
      rwa [hpt_eq]

end CircularArcs

/-! ### Dominance Reduction Rule Soundness and `K₂` Counterexamples -/

section Dominance

variable {V : Type*}

/-- Single-step dominance reduction soundness (Section 3, L388–404): if `u` dominates `v` in `G`,
then any vertex cover `S` not containing `u` can be swapped to a vertex cover containing `u` of
no larger cardinality by replacing `v` with `u`. -/
theorem Dominates.exists_vertexCover_mem_of_not_mem {G : SimpleGraph V} {u v : V}
    (hdom : Dominates G u v) {S : Set V} (hS : G.IsVertexCover S) :
    ∃ S' : Set V, G.IsVertexCover S' ∧ u ∈ S' ∧ S'.encard ≤ S.encard := by
  by_cases hu : u ∈ S
  · exact ⟨S, hS, hu, le_rfl⟩
  · refine ⟨insert u (S \ {v}), ?_, Set.mem_insert u _, ?_⟩
    · intro x y hxy
      by_cases hxu : x = u
      · subst hxu; exact Or.inl (Set.mem_insert x _)
      · by_cases hyu : y = u
        · subst hyu; exact Or.inr (Set.mem_insert y _)
        · by_cases hxv : x = v
          · have hy_adj : G.Adj u y := hdom.2 y (hxv ▸ hxy) hyu
            have hyS : y ∈ S := (hS hy_adj).resolve_left hu
            exact Or.inr (Set.mem_insert_of_mem u ⟨hyS, fun hyv => hxy.ne (hxv.trans hyv.symm)⟩)
          · by_cases hyv : y = v
            · have hx_adj : G.Adj u x := hdom.2 x (hyv ▸ hxy.symm) hxu
              have hxS : x ∈ S := (hS hx_adj).resolve_left hu
              exact Or.inl (Set.mem_insert_of_mem u ⟨hxS, hxv⟩)
            · rcases hS hxy with hxS | hyS
              · exact Or.inl (Set.mem_insert_of_mem u ⟨hxS, hxv⟩)
              · exact Or.inr (Set.mem_insert_of_mem u ⟨hyS, hyv⟩)
    · have hvS : v ∈ S := (hS hdom.1).resolve_left hu
      have hcard : (insert u (S \ {v})).encard ≤ (insert v (S \ {v})).encard := by
        calc (insert u (S \ {v})).encard
            ≤ (S \ {v}).encard + 1 := Set.encard_insert_le (S \ {v}) u
          _ = (insert v (S \ {v})).encard := by
              rw [Set.encard_insert_of_notMem (show v ∉ S \ {v} from fun h => h.2 rfl)]
      have heq : insert v (S \ {v}) = S := Set.insert_sdiff_self_of_mem hvS
      rwa [heq] at hcard

/-- Single-step dominance reduction exact cardinality equation:
if `u` dominates `v` in a graph `G`, then
`G.vertexCoverNum = 1 + (G.induce ({u}ᶜ : Set V)).vertexCoverNum`. -/
theorem Dominates.vertexCoverNum_eq {G : SimpleGraph V} {u v : V}
    (hdom : Dominates G u v) :
    G.vertexCoverNum = 1 + (G.induce ({u}ᶜ : Set V)).vertexCoverNum := by
  classical
  apply le_antisymm
  · obtain ⟨C', hC'_card, hC'_cov⟩ := (G.induce ({u}ᶜ : Set V)).vertexCoverNum_exists
    let S : Set V := insert u (Subtype.val '' C')
    have hS_cov : G.IsVertexCover S := by
      intro x y hxy
      by_cases hx : x = u
      · subst hx; exact Or.inl (Set.mem_insert x _)
      · by_cases hy : y = u
        · subst hy; exact Or.inr (Set.mem_insert y _)
        · rcases hC'_cov (show (G.induce ({u}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) with h | h
          · exact Or.inl (Set.mem_insert_of_mem u ⟨_, h, rfl⟩)
          · exact Or.inr (Set.mem_insert_of_mem u ⟨_, h, rfl⟩)
    have hS_card : S.encard = 1 + C'.encard := by
      rw [Set.encard_insert_of_notMem (by rintro ⟨x, _, hx⟩; exact x.2 hx),
        Subtype.val_injective.encard_image, add_comm]
    calc G.vertexCoverNum ≤ S.encard := hS_cov.vertexCoverNum_le
      _ = 1 + (G.induce ({u}ᶜ : Set V)).vertexCoverNum := by rw [hS_card, hC'_card]
  · obtain ⟨S, hS_card, hS_cov⟩ := G.vertexCoverNum_exists
    obtain ⟨S', hS'_cov, huS', hS'_le⟩ := hdom.exists_vertexCover_mem_of_not_mem hS_cov
    let C' : Set ({u}ᶜ : Set V) := Subtype.val ⁻¹' S'
    have hC'_cov : (G.induce ({u}ᶜ : Set V)).IsVertexCover C' := by
      intro x y hxy
      exact hS'_cov hxy
    have hC'_card : 1 + C'.encard = S'.encard := by
      have himg : Subtype.val '' C' = S' \ {u} := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage, C', Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨y, hy, hyx⟩ => ⟨hyx ▸ hy, hyx ▸ y.2⟩, fun ⟨hx, hxu⟩ => ⟨⟨x, hxu⟩, hx, rfl⟩⟩
      rw [← Subtype.val_injective.encard_image, himg, add_comm,
        ← Set.encard_insert_of_notMem (show u ∉ S' \ {u} from fun h => h.2 rfl),
        Set.insert_sdiff_self_of_mem huS']
    calc 1 + (G.induce ({u}ᶜ : Set V)).vertexCoverNum
        ≤ 1 + C'.encard := add_le_add_right hC'_cov.vertexCoverNum_le 1
      _ = S'.encard := hC'_card
      _ ≤ S.encard := hS'_le
      _ = G.vertexCoverNum := hS_card

/-- **Simultaneous soundness of `orderedDominantSet G`**: on any finite graph `G` with a linear
order on vertices, removing all vertices in `orderedDominantSet G` simultaneously preserves the
exact minimum vertex cover number: `G.vertexCoverNum = (orderedDominantSet G).card +
(G.induce (orderedDominantSet G)ᶜ).vertexCoverNum`. -/
theorem orderedDominantSet_vertexCover_sound [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.vertexCoverNum = (orderedDominantSet G).card +
      (G.induce ((orderedDominantSet G : Set V)ᶜ)).vertexCoverNum := by
  classical
  -- Clean generalized induction over `W` with already-removed prefix `R`!
  suffices hgen : ∀ (k : ℕ) (R W : Finset V), W.card = k → Disjoint R W →
      (∀ x ∈ W, ∃ v : V, v ∉ R ∧ G.Adj x v ∧
        (∀ w : V, w ∉ R → G.Adj v w → w ≠ x → G.Adj x w) ∧
        (G.degree v < G.degree x ∨ (G.degree v = G.degree x ∧ x < v))) →
      (G.induce ((R : Set V)ᶜ)).vertexCoverNum =
        (W.card : ℕ∞) + (G.induce (((R ∪ W : Finset V) : Set V)ᶜ)).vertexCoverNum by
    have h := hgen (orderedDominantSet G).card ∅ (orderedDominantSet G) rfl
      (Finset.disjoint_empty_left _) (by
        intro x hx
        simp only [Finset.notMem_empty, not_false_eq_true, true_and]
        obtain ⟨v, hadj, hdom, hord⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨v, hadj, fun w _ => hdom w, hord⟩)
    have h1 : (∅ ∪ orderedDominantSet G) = orderedDominantSet G := Finset.empty_union _
    have h2 : (((∅ : Finset V) : Set V)ᶜ) = Set.univ := by simp
    rw [h1, h2] at h
    let e : (G.induce (Set.univ : Set V)) ≃g G :=
      { toFun := Subtype.val, invFun := fun x => ⟨x, trivial⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    rw [← SimpleGraph.vertexCoverNum_congr e]
    exact h
  intro k
  induction k with
  | zero =>
    intro R W hcard _ _
    have hWe : W = ∅ := Finset.card_eq_zero.mp hcard
    subst hWe
    have hR : R ∪ ∅ = R := Finset.union_empty R
    rw [hR]
    simp
  | succ k ih =>
    intro R W hcard hdisj hW
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    let degMax := W.sup' hWne (fun x => G.degree x)
    let Wmax := W.filter fun x => G.degree x = degMax
    have hWmax_ne : Wmax.Nonempty := by
      obtain ⟨x, hxW, hx⟩ := W.exists_max_image (fun x => G.degree x) hWne
      refine ⟨x, Finset.mem_filter.mpr
        ⟨hxW, le_antisymm (Finset.le_sup' (f := fun z => G.degree z) hxW) ?_⟩⟩
      exact Finset.sup'_le hWne _ fun y hy => hx y hy
    let u := Wmax.min' hWmax_ne
    have huWmax : u ∈ Wmax := Finset.min'_mem Wmax hWmax_ne
    have huW : u ∈ W := (Finset.mem_filter.mp huWmax).1
    have hu_deg : G.degree u = degMax := (Finset.mem_filter.mp huWmax).2
    have huR : u ∉ R := fun h => Finset.disjoint_left.mp hdisj h huW
    obtain ⟨v, hvR, huv, hvdom, hvord⟩ := hW u huW
    -- `u` dominates `v` inside `G.induce (Rᶜ)`!
    have hdom_R : Dominates (G.induce ((R : Set V)ᶜ)) ⟨u, huR⟩ ⟨v, hvR⟩ :=
      ⟨huv, fun w hw hwu => hvdom w.val w.2 hw (fun heq => hwu (Subtype.ext heq))⟩
    have hstep := hdom_R.vertexCoverNum_eq
    -- Identify `((G.induce Rᶜ).induce {⟨u, huR⟩}ᶜ)` with `G.induce ((insert u R)ᶜ)`.
    let e₁ : ((G.induce ((R : Set V)ᶜ)).induce ({⟨u, huR⟩}ᶜ : Set _)) ≃g
        (G.induce (((insert u R : Finset V) : Set V)ᶜ)) :=
      { toFun := fun x => ⟨x.1.1, by
          intro hx
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
          rcases hx with hxu | hR
          · exact x.2 (Set.mem_singleton_iff.mpr (Subtype.ext hxu))
          · exact x.1.2 hR⟩
        invFun := fun x => ⟨⟨x.1, fun hR => x.2 (by simp [hR])⟩,
          fun heq => x.2 (by
            have hxu : x.1 = u := congrArg Subtype.val (Set.mem_singleton_iff.mp heq)
            simp [hxu])⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hcongr := SimpleGraph.vertexCoverNum_congr e₁
    rw [hcongr] at hstep
    -- Apply `ih` to `R' = insert u R` and `W' = W.erase u`!
    let R' := insert u R
    let W' := W.erase u
    have hW'_card : W'.card = k := by
      rw [Finset.card_erase_of_mem huW, hcard]; omega
    have hdisj' : Disjoint R' W' := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase u W, hdisj.mono_right (Finset.erase_subset u W)⟩
    have hW' : ∀ x ∈ W', ∃ y : V, y ∉ R' ∧ G.Adj x y ∧
        (∀ w : V, w ∉ R' → G.Adj y w → w ≠ x → G.Adj x w) ∧
        (G.degree y < G.degree x ∨ (G.degree y = G.degree x ∧ x < y)) := by
      intro x hxW'
      have hxW : x ∈ W := Finset.mem_of_mem_erase hxW'
      obtain ⟨y, hyR, hxy, hydom, hyord⟩ := hW x hxW
      have hyu : y ≠ u := by
        intro heq
        subst heq
        have hdeg_le : G.degree x ≤ G.degree u :=
          hu_deg ▸ Finset.le_sup' (f := fun z => G.degree z) hxW
        rcases hyord with hlt | ⟨heq_deg, hlt_idx⟩
        · omega
        · have hu_le : u ≤ x :=
            Finset.min'_le Wmax x (Finset.mem_filter.mpr ⟨hxW, heq_deg.symm.trans hu_deg⟩)
          exact not_lt_of_ge hu_le hlt_idx
      refine ⟨y, ?_, hxy, fun w hw => hydom w (fun hwR => hw (Finset.mem_insert_of_mem hwR)), hyord⟩
      intro hyR'
      rcases Finset.mem_insert.mp hyR' with rfl | hR
      · exact hyu rfl
      · exact hyR hR
    have hih := ih R' W' hW'_card hdisj' hW'
    have hunion : R' ∪ W' = R ∪ W := by
      ext z
      simp only [R', W', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hzu : z = u
      · subst hzu; simp [huW]
      · simp [hzu]
    rw [hunion] at hih
    rw [hstep, hih, hcard, hW'_card, ← add_assoc, add_comm (1 : ℕ∞) (k : ℕ∞)]
    norm_cast

/-- **Counterexample to simultaneous addition of all dominant vertices (`K₂`, Section 3 L820)**:
in `completeGraph (Fin 2)`, every vertex is dominant, so the set of all dominant vertices has
size `2`, strictly exceeding `vertexCoverNum (completeGraph (Fin 2)) = 1`. -/
theorem counterexample_simultaneous_all_dominant_K2 :
    (∀ u : Fin 2, IsDominant (completeGraph (Fin 2)) u) ∧
    {u : Fin 2 | IsDominant (completeGraph (Fin 2)) u}.ncard = 2 ∧
    (completeGraph (Fin 2)).vertexCoverNum = 1 := by
  classical
  have hall : ∀ u : Fin 2, IsDominant (completeGraph (Fin 2)) u := by
    intro u
    refine ⟨1 - u, ?_, fun w _ hwu => ?_⟩
    · fin_cases u <;> decide
    · fin_cases u <;> fin_cases w <;> simp_all
  refine ⟨hall, ?_, ?_⟩
  · have : {u : Fin 2 | IsDominant (completeGraph (Fin 2)) u} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card]
    simp only [Fintype.card_fin]
    decide

/-- **Counterexample to unconditional persistence of dominance (`K₂`, Section 3 L423–425)**:
in `completeGraph (Fin 2)`, both `0` and `1` are dominant, yet deleting dominant vertex `0`
leaves `1` non-dominant in the remaining graph. -/
theorem counterexample_dominant_not_persistent_K2 :
    IsDominant (completeGraph (Fin 2)) 0 ∧
    IsDominant (completeGraph (Fin 2)) 1 ∧
    ¬ IsDominant ((completeGraph (Fin 2)).induce ({(0 : Fin 2)}ᶜ : Set (Fin 2))) ⟨1,
      by decide⟩ := by
  refine ⟨⟨1, by decide, fun w _ hw => by fin_cases w <;> simp_all⟩,
    ⟨0, by decide, fun w _ hw => by fin_cases w <;> simp_all⟩, ?_⟩
  rintro ⟨⟨v, hv⟩, hadj, _⟩
  have h1 : v = 1 := by
    fin_cases v
    · exact absurd rfl hv
    · rfl
  subst h1
  exact hadj.ne rfl

end Dominance

end Papers.arxiv_1904_12503
