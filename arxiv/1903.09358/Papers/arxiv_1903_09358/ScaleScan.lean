module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.Defs
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Ring

/-!
# MST Prefix-Forest Capacity and Union-Find Scale Index Scan (Lemma 3.4(i))

Formalizes the MST prefix-forest intra-cluster matching capacity characterization and the
verified `O(n log n)` Union-Find algorithm computing the starting scale index `i*` from
Lemma 3.4(i) (`lemma:starting_scale`, `main.tex:798-807`).

## Main definitions
* `mstEdgeWeight`, `prefixForest`, `IsIntraCluster`, `intraClusterCap`.
* `ScaleScanState`, `findScaleIdx`: Union-Find scan reusing
  `Cslib.DataStructure.DisjointSet.UnionFind`.

## Main results
* `exists_intraCluster_iff_le_cap`: intra-cluster matching capacity characterization.
* `lemma_starting_scale_findIdx`: **Lemma 3.4(i)** exact correctness and `O(n log n)` step bound.
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure.DisjointSet

public section

variable {r n : ℕ}

/-! ### Section 3.2: MST-based scale estimation (Lemma 3.4 and Corollary 3.5) -/

/-- Edge weight on the complete graph over `Fin r ⊕ Fin n` induced by `lpDistPow p q`. -/
noncomputable def mstEdgeWeight (p q : ℕ+)
    (ptsA : Fin r → EuclideanSpace ℝ (Fin 2))
    (ptsB : Fin n → EuclideanSpace ℝ (Fin 2)) : Sym2 (Fin r ⊕ Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => lpDistPow p q (Sum.elim ptsA ptsB u) (Sum.elim ptsA ptsB v),
    fun _ _ => lpDistPow_comm p q _ _⟩

theorem mstEdgeWeight_mk (p q : ℕ+)
    (ptsA : Fin r → EuclideanSpace ℝ (Fin 2))
    (ptsB : Fin n → EuclideanSpace ℝ (Fin 2)) (u v : Fin r ⊕ Fin n) :
    mstEdgeWeight p q ptsA ptsB s(u, v) =
      lpDistPow p q (Sum.elim ptsA ptsB u) (Sum.elim ptsA ptsB v) := by rfl

theorem mstEdgeWeight_nonneg (p q : ℕ+)
    (ptsA : Fin r → EuclideanSpace ℝ (Fin 2))
    (ptsB : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Sym2 (Fin r ⊕ Fin n)) :
    0 ≤ mstEdgeWeight p q ptsA ptsB e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mstEdgeWeight_mk]
    exact lpDistPow_nonneg p q _ _

/-- Prefix forest `T_i` consisting of the first `i` edges of an edge list `es`. -/
@[expose] def prefixForest {V : Type*} (es : List (Sym2 V)) (i : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ es.take i}

theorem prefixForest_eq_fromEdgeSet {V : Type*} (es : List (Sym2 V)) (i : ℕ) :
    prefixForest es i = SimpleGraph.fromEdgeSet {e | e ∈ es.take i} := rfl

/-- A matching `M` is intra-cluster in `H` if both endpoints of every edge lie in the same
connected component of `H` (`main.tex` §3.2). -/
@[expose] def IsIntraCluster (H : SimpleGraph (Fin r ⊕ Fin n))
    (M : Finset (Fin r × Fin n)) : Prop :=
  ∀ e ∈ M, H.Reachable (.inl e.1) (.inr e.2)

theorem isIntraCluster_iff (H : SimpleGraph (Fin r ⊕ Fin n)) (M : Finset (Fin r × Fin n)) :
    IsIntraCluster H M ↔ ∀ e ∈ M, H.Reachable (.inl e.1) (.inr e.2) := Iff.rfl

/-- Maximum size of an intra-cluster matching in `H`: the sum over connected components of
`min(|C ∩ A|, |C ∩ B|)`. -/
noncomputable def intraClusterCap (H : SimpleGraph (Fin r ⊕ Fin n)) : ℕ := by
  classical
  exact ∑ C : H.ConnectedComponent,
    min (Finset.univ.filter fun a : Fin r => H.connectedComponentMk (.inl a) = C).card
      (Finset.univ.filter fun b : Fin n => H.connectedComponentMk (.inr b) = C).card

private theorem isMatching_subset_aux {M₁ M₂ : Finset (Fin r × Fin n)}
    (hM : IsMatching (fun _ => true) M₂) (hsub : M₁ ⊆ M₂) :
    IsMatching (fun _ => true) M₁ :=
  ⟨fun _ _ => rfl, fun a b₁ b₂ h1 h2 => hM.2.1 a b₁ b₂ (hsub h1) (hsub h2),
    fun a₁ a₂ b h1 h2 => hM.2.2 a₁ a₂ b (hsub h1) (hsub h2)⟩

theorem exists_intraCluster_iff_le_cap (H : SimpleGraph (Fin r ⊕ Fin n)) (k : ℕ) :
    (∃ M : Finset (Fin r × Fin n), IsPartialMatching k M ∧ IsIntraCluster H M) ↔
      k ≤ intraClusterCap H := by
  classical
  constructor
  · rintro ⟨M, ⟨hM, hcard⟩, hintra⟩
    rw [← hcard]
    have hpart : M.card = ∑ C : H.ConnectedComponent,
        (M.filter fun e => H.connectedComponentMk (.inl e.1) = C).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp
      · intro C₁ _ C₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, intraClusterCap]
    refine Finset.sum_le_sum fun C _ => ?_
    set MC := M.filter fun e => H.connectedComponentMk (.inl e.1) = C
    refine le_min ?_ ?_
    · calc MC.card
        _ = (matchedLeft MC).card := (card_matchedLeft (isMatching_subset_aux hM
              (Finset.filter_subset _ _))).symm
        _ ≤ (Finset.univ.filter fun a : Fin r => H.connectedComponentMk (.inl a) = C).card := by
          refine Finset.card_le_card fun a ha => ?_
          obtain ⟨b, hab⟩ := mem_matchedLeft.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩
    · calc MC.card
        _ = (matchedRight MC).card := (card_matchedRight (isMatching_subset_aux hM
              (Finset.filter_subset _ _))).symm
        _ ≤ (Finset.univ.filter fun b : Fin n => H.connectedComponentMk (.inr b) = C).card := by
          refine Finset.card_le_card fun b hb => ?_
          obtain ⟨a, hab⟩ := mem_matchedRight.mp hb
          obtain ⟨habM, hC⟩ := Finset.mem_filter.mp hab
          have hreach := hintra (a, b) habM
          have heq : H.connectedComponentMk (.inr b) = H.connectedComponentMk (.inl a) :=
            SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hC⟩
  · intro hle
    let AC : H.ConnectedComponent → Finset (Fin r) := fun C =>
      Finset.univ.filter fun a => H.connectedComponentMk (.inl a) = C
    let BC : H.ConnectedComponent → Finset (Fin n) := fun C =>
      Finset.univ.filter fun b => H.connectedComponentMk (.inr b) = C
    let mC : H.ConnectedComponent → ℕ := fun C => min (AC C).card (BC C).card
    let pairC : (C : H.ConnectedComponent) → Fin (mC C) → Fin r × Fin n := fun C i =>
      ((AC C).equivFin.symm ⟨i.1, lt_of_lt_of_le i.2 (min_le_left _ _)⟩,
       (BC C).equivFin.symm ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩)
    let MC : H.ConnectedComponent → Finset (Fin r × Fin n) := fun C =>
      Finset.univ.image (pairC C)
    let Mfull : Finset (Fin r × Fin n) := Finset.univ.biUnion MC
    have hpairC_inj : ∀ C, Function.Injective (pairC C) := by
      intro C i j hij
      have h1 : (AC C).equivFin.symm ⟨i.1, lt_of_lt_of_le i.2 (min_le_left _ _)⟩ =
          (AC C).equivFin.symm ⟨j.1, lt_of_lt_of_le j.2 (min_le_left _ _)⟩ :=
        Subtype.ext (congrArg Prod.fst hij)
      have h2 := (AC C).equivFin.symm.injective h1
      exact Fin.ext (Fin.mk.inj h2)
    have hpairC_mem : ∀ C i, (pairC C i).1 ∈ AC C ∧ (pairC C i).2 ∈ BC C := fun C i =>
      ⟨((AC C).equivFin.symm _).2, ((BC C).equivFin.symm _).2⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset H.ConnectedComponent) MC := by
      intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
      have ha1 := (Finset.mem_filter.mp (hpairC_mem C₁ i).1).2
      have ha2 := (Finset.mem_filter.mp (hpairC_mem C₂ j).1).2
      rw [congrArg Prod.fst heq] at ha2
      exact hne (ha1.symm.trans ha2)
    have hMfull_card : Mfull.card = intraClusterCap H := by
      rw [Finset.card_biUnion hdisj, intraClusterCap]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.card_image_of_injective _ (hpairC_inj C), Finset.card_univ, Fintype.card_fin]
    have hMfull_match : IsMatching (fun _ : Fin r × Fin n => true) Mfull := by
      refine ⟨fun _ _ => rfl, ?_, ?_⟩
      · intro a b₁ b₂ h1 h2
        obtain ⟨C₁, _, hC₁⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨C₂, _, hC₂⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hC₁
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hC₂
        have hCeq : C₁ = C₂ := by
          have ha1 := (Finset.mem_filter.mp (hpairC_mem C₁ i₁).1).2
          have ha2 := (Finset.mem_filter.mp (hpairC_mem C₂ i₂).1).2
          rw [congrArg Prod.fst hi₁] at ha1
          rw [congrArg Prod.fst hi₂] at ha2
          exact ha1.symm.trans ha2
        subst hCeq
        have heq1 : (AC C₁).equivFin.symm ⟨i₁.1, lt_of_lt_of_le i₁.2 (min_le_left _ _)⟩ =
            (AC C₁).equivFin.symm ⟨i₂.1, lt_of_lt_of_le i₂.2 (min_le_left _ _)⟩ :=
          Subtype.ext ((congrArg Prod.fst hi₁).trans (congrArg Prod.fst hi₂).symm)
        have hi : i₁ = i₂ := Fin.ext (Fin.mk.inj ((AC C₁).equivFin.symm.injective heq1))
        subst hi
        exact (congrArg Prod.snd hi₁).symm.trans (congrArg Prod.snd hi₂)
      · intro a₁ a₂ b h1 h2
        obtain ⟨C₁, _, hC₁⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨C₂, _, hC₂⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hC₁
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hC₂
        have hCeq : C₁ = C₂ := by
          have hb1 := (Finset.mem_filter.mp (hpairC_mem C₁ i₁).2).2
          have hb2 := (Finset.mem_filter.mp (hpairC_mem C₂ i₂).2).2
          rw [congrArg Prod.snd hi₁] at hb1
          rw [congrArg Prod.snd hi₂] at hb2
          exact hb1.symm.trans hb2
        subst hCeq
        have heq2 : (BC C₁).equivFin.symm ⟨i₁.1, lt_of_lt_of_le i₁.2 (min_le_right _ _)⟩ =
            (BC C₁).equivFin.symm ⟨i₂.1, lt_of_lt_of_le i₂.2 (min_le_right _ _)⟩ :=
          Subtype.ext ((congrArg Prod.snd hi₁).trans (congrArg Prod.snd hi₂).symm)
        have hi : i₁ = i₂ := Fin.ext (Fin.mk.inj ((BC C₁).equivFin.symm.injective heq2))
        subst hi
        exact (congrArg Prod.fst hi₁).symm.trans (congrArg Prod.fst hi₂)
    have hMfull_intra : IsIntraCluster H Mfull := by
      intro e he
      obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
      have ha := (Finset.mem_filter.mp (hpairC_mem C i).1).2
      have hb := (Finset.mem_filter.mp (hpairC_mem C i).2).2
      exact SimpleGraph.ConnectedComponent.eq.mp (ha.trans hb.symm)
    obtain ⟨M, hsub, hcard⟩ := Finset.exists_subset_card_eq (hMfull_card ▸ hle)
    exact ⟨M, ⟨isMatching_subset_aux hMfull_match hsub, hcard⟩,
      fun e he => hMfull_intra e (hsub he)⟩

/-! #### Lemma 3.4(i): Verified `O(n log n)` Union-Find algorithm for `i*` -/

/-- Canonical embedding of `Fin r ⊕ Fin n` into `Fin (r + n)`. -/
@[expose] def sumToFin (v : Fin r ⊕ Fin n) : Fin (r + n) :=
  match v with
  | .inl a => ⟨a.1, by omega⟩
  | .inr b => ⟨r + b.1, by omega⟩

theorem sumToFin_injective : Function.Injective (sumToFin (r := r) (n := n)) := by
  intro u v h
  cases u <;> cases v <;> simp only [sumToFin, Fin.mk.injEq] at h <;>
    first | exact congrArg Sum.inl (Fin.ext h) | exact congrArg Sum.inr (Fin.ext (by omega)) | omega

/-- Concrete state for the Union-Find scan computing `i*` (`main.tex` Lemma 3.4(i)). -/
structure ScaleScanState (r n : ℕ) where
  /-- Disjoint-set forest tracking connected components of `T_j`. -/
  ds : UnionFind.State (r + n)
  /-- Number of `A`-vertices in each component (stored at component roots). -/
  cntA : Fin (r + n) → ℕ
  /-- Number of `B`-vertices in each component (stored at component roots). -/
  cntB : Fin (r + n) → ℕ
  /-- Sum of `min(cntA, cntB)` across components (maximum intra-cluster matching size). -/
  cap : ℕ
  /-- Cumulative Union-Find operation step count. -/
  steps : ℕ

/-- Initial state of the Union-Find scan with `r + n` singleton components. -/
def ScaleScanState.init (r n : ℕ) : ScaleScanState r n where
  ds := UnionFind.init (r + n)
  cntA := fun z => if z.1 < r then 1 else 0
  cntB := fun z => if r ≤ z.1 then 1 else 0
  cap := 0
  steps := 1

/-- Process one MST edge `(u, v)` in `ScaleScanState` using `UnionFind.compressWithSteps` and
`Batteries.UnionFind.link` (`CslibFrontier.DataStructure.DisjointSet.UnionFind`). -/
def ScaleScanState.addEdge (st : ScaleScanState r n) (u v : Fin r ⊕ Fin n) :
    ScaleScanState r n :=
  let x := sumToFin u
  let y := sumToFin v
  let x' : Fin st.ds.uf.size := ⟨x.1, by rw [st.ds.size_eq]; exact x.2⟩
  let c₁ := UnionFind.compressWithSteps st.ds.uf x'
  have hsz₁ : c₁.1.size = r + n := (UnionFind.compressWithSteps_size _ _).trans st.ds.size_eq
  let y' : Fin c₁.1.size := ⟨y.1, by rw [hsz₁]; exact y.2⟩
  let c₂ := UnionFind.compressWithSteps c₁.1 y'
  have hsz₂ : c₂.1.size = r + n := (UnionFind.compressWithSteps_size _ _).trans hsz₁
  let r₁ : Fin (r + n) := ⟨c₁.2.1.1, lt_of_lt_of_eq c₁.2.1.2 st.ds.size_eq⟩
  let r₂ : Fin (r + n) := ⟨c₂.2.1.1, lt_of_lt_of_eq c₂.2.1.2 hsz₁⟩
  if r₁ = r₂ then
    { st with
      ds := ⟨c₂.1, hsz₂, st.ds.numComp⟩
      steps := st.steps + c₁.2.2 + c₂.2.2 + 1 }
  else
    let rx : Fin c₂.1.size := ⟨r₁.1, by rw [hsz₂]; exact r₁.2⟩
    let ry : Fin c₂.1.size := ⟨r₂.1, by rw [hsz₂]; exact r₂.2⟩
    have hyroot : c₂.1.parent ry.1 = ry.1 := by
      have hr : r₂.1 = c₁.1.rootD y.1 :=
        congrArg (fun t => t.2.1.1) (UnionFind.compressWithSteps_eq c₁.1 y')
      have hf : c₂.1.rootD r₂.1 = c₁.1.rootD r₂.1 :=
        UnionFind.rootD_compressWithSteps c₁.1 y' r₂.1
      change c₂.1.parent r₂.1 = r₂.1
      rw [← Batteries.UnionFind.rootD_eq_self, hf, hr, Batteries.UnionFind.rootD_rootD]
    let uf' := c₂.1.link rx ry hyroot
    have hsz' : uf'.size = r + n := by
      have hl : uf'.size = c₂.1.size := Batteries.UnionFind.linkAux_size
      exact hl.trans hsz₂
    let rNew : Fin (r + n) := if uf'.parent r₁.1 = r₁.1 then r₁ else r₂
    let a₁ := st.cntA r₁
    let b₁ := st.cntB r₁
    let a₂ := st.cntA r₂
    let b₂ := st.cntB r₂
    { ds := ⟨uf', hsz', st.ds.numComp - 1⟩
      cntA := Function.update (Function.update (Function.update st.cntA r₁ 0) r₂ 0) rNew (a₁ + a₂)
      cntB := Function.update (Function.update (Function.update st.cntB r₁ 0) r₂ 0) rNew (b₁ + b₂)
      cap := st.cap - min a₁ b₁ - min a₂ b₂ + min (a₁ + a₂) (b₁ + b₂)
      steps := st.steps + c₁.2.2 + c₂.2.2 + 1 }

/-- Scan MST edges (given as endpoint pairs) to find the smallest prefix index `i*`
achieving intra-cluster capacity `≥ k`, returning `(i*, totalSteps)`. -/
def findScaleIdxGo (k : ℕ) :
    ℕ → List ((Fin r ⊕ Fin n) × (Fin r ⊕ Fin n)) → ScaleScanState r n → ℕ × ℕ
  | idx, [], st => (idx, st.steps)
  | idx, (u, v) :: rest, st =>
    if k ≤ st.cap then (idx, st.steps)
    else findScaleIdxGo k (idx + 1) rest (st.addEdge u v)

/-- Verified Union-Find procedure computing `i*` and its exact step count (`main.tex` Lemma 3.4(i)).
-/
def findScaleIdx (k : ℕ) (edges : List ((Fin r ⊕ Fin n) × (Fin r ⊕ Fin n))) : ℕ × ℕ :=
  findScaleIdxGo k 0 edges (ScaleScanState.init r n)

private def ScaleScanInv (H : SimpleGraph (Fin r ⊕ Fin n)) (st : ScaleScanState r n) : Prop :=
  UnionFind.ValidRank st.ds.uf ∧
  (∀ u v : Fin r ⊕ Fin n, st.ds.uf.Equiv (sumToFin u).1 (sumToFin v).1 ↔ H.Reachable u v) ∧
  (∀ z : Fin (r + n),
    st.cntA z = if st.ds.uf.rootD z.1 = z.1 then
      (Finset.univ.filter fun a : Fin r =>
        st.ds.uf.rootD (sumToFin (r := r) (n := n) (.inl a)).1 = z.1).card
    else 0) ∧
  (∀ z : Fin (r + n),
    st.cntB z = if st.ds.uf.rootD z.1 = z.1 then
      (Finset.univ.filter fun b : Fin n =>
        st.ds.uf.rootD (sumToFin (r := r) (n := n) (.inr b)).1 = z.1).card
    else 0) ∧
  st.cap = ∑ z : Fin (r + n), min (st.cntA z) (st.cntB z)

private theorem cap_eq_intraClusterCap {H : SimpleGraph (Fin r ⊕ Fin n)} {st : ScaleScanState r n}
    (hinv : ScaleScanInv H st) :
    st.cap = intraClusterCap H := by
  classical
  rcases hinv with ⟨_, heqv, hA, hB, hcap⟩
  rw [hcap, intraClusterCap]
  let toComp : Fin (r + n) → H.ConnectedComponent := fun z =>
    if hz : z.1 < r then H.connectedComponentMk (.inl ⟨z.1, hz⟩)
    else H.connectedComponentMk (.inr ⟨z.1 - r, by omega⟩)
  have htoComp_sum : ∀ v : Fin r ⊕ Fin n, toComp (sumToFin v) = H.connectedComponentMk v := by
    intro v; cases v with
    | inl a => simp [toComp, sumToFin, a.2]
    | inr b => simp [toComp, sumToFin]
  have hsum_eq : ∀ z : Fin (r + n), ∃ v : Fin r ⊕ Fin n, sumToFin v = z := by
    intro z
    by_cases hz : z.1 < r
    · exact ⟨.inl ⟨z.1, hz⟩, Fin.ext rfl⟩
    · exact ⟨.inr ⟨z.1 - r, by omega⟩, Fin.ext (by simp [sumToFin]; omega)⟩
  have hroot_lt : ∀ i < r + n, st.ds.uf.rootD i < r + n := fun i hi => by
    have := Batteries.UnionFind.rootD_lt (self := st.ds.uf) (x := i)
    rw [st.ds.size_eq] at this
    exact this.mpr hi
  let roots := Finset.univ.filter fun z : Fin (r + n) => st.ds.uf.rootD z.1 = z.1
  have hcap_roots :
      (∑ z : Fin (r + n), min (st.cntA z) (st.cntB z)) =
        ∑ z ∈ roots, min (st.cntA z) (st.cntB z) := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    intro z _ hz
    have hnr : st.ds.uf.rootD z.1 ≠ z.1 := by simpa [roots] using hz
    simp [hA z, hB z, hnr]
  rw [hcap_roots]
  refine Finset.sum_bij (fun z _ => toComp z) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro z₁ hz₁ z₂ hz₂ hcomp
    have hr₁ : st.ds.uf.rootD z₁.1 = z₁.1 := (Finset.mem_filter.mp hz₁).2
    have hr₂ : st.ds.uf.rootD z₂.1 = z₂.1 := (Finset.mem_filter.mp hz₂).2
    obtain ⟨v₁, hv₁⟩ := hsum_eq z₁
    obtain ⟨v₂, hv₂⟩ := hsum_eq z₂
    rw [← hv₁, ← hv₂, htoComp_sum, htoComp_sum, SimpleGraph.ConnectedComponent.eq] at hcomp
    have he := (heqv v₁ v₂).mpr hcomp
    rw [hv₁, hv₂] at he
    change st.ds.uf.rootD z₁.1 = st.ds.uf.rootD z₂.1 at he
    rw [hr₁, hr₂] at he
    exact Fin.ext he
  · intro C _
    obtain ⟨v, hv⟩ := C.exists_rep
    subst hv
    let rz : Fin (r + n) := ⟨st.ds.uf.rootD (sumToFin v).1, hroot_lt _ (sumToFin v).2⟩
    refine ⟨rz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Batteries.UnionFind.rootD_rootD⟩, ?_⟩
    obtain ⟨w, hw⟩ := hsum_eq rz
    rw [← hw, htoComp_sum]
    change H.connectedComponentMk w = H.connectedComponentMk v
    rw [SimpleGraph.ConnectedComponent.eq]
    refine (heqv w v).mp ?_
    change st.ds.uf.rootD (sumToFin w).1 = st.ds.uf.rootD (sumToFin v).1
    rw [hw]
    exact Batteries.UnionFind.rootD_rootD
  · intro z hz
    have hrz : st.ds.uf.rootD z.1 = z.1 := (Finset.mem_filter.mp hz).2
    obtain ⟨w, hw⟩ := hsum_eq z
    simp only [hA z, hB z, hrz, ↓reduceIte]
    congr 1
    · congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hw, htoComp_sum, SimpleGraph.ConnectedComponent.eq, ← heqv]
      unfold Batteries.UnionFind.Equiv
      rw [hw, hrz]
    · congr 1; ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hw, htoComp_sum, SimpleGraph.ConnectedComponent.eq, ← heqv]
      unfold Batteries.UnionFind.Equiv
      rw [hw, hrz]

private theorem scaleScanInv_init : ScaleScanInv (⊥ : SimpleGraph (Fin r ⊕ Fin n))
    (ScaleScanState.init r n) := by
  refine ⟨UnionFind.ValidRank.ofSize _, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [ScaleScanState.init, UnionFind.init, UnionFind.equiv_ofSize,
      SimpleGraph.reachable_bot]
    exact ⟨fun h => sumToFin_injective (Fin.ext h), fun h => by subst h; rfl⟩
  · intro z
    simp only [ScaleScanState.init, UnionFind.init, UnionFind.rootD_ofSize, ↓reduceIte]
    by_cases hz : z.1 < r
    · simp only [hz, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun a : Fin r =>
          (sumToFin (r := r) (n := n) (.inl a)).1 = z.1) = {⟨z.1, hz⟩} := by
        ext a
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp [sumToFin, Fin.ext_iff]
      rw [hfilt, Finset.card_singleton]
    · simp only [hz, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun a : Fin r =>
          (sumToFin (r := r) (n := n) (.inl a)).1 = z.1) = ∅ := by
        ext a
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, sumToFin, Finset.notMem_empty, iff_false]
        have := a.2; omega
      rw [hfilt, Finset.card_empty]
  · intro z
    simp only [ScaleScanState.init, UnionFind.init, UnionFind.rootD_ofSize, ↓reduceIte]
    by_cases hz : r ≤ z.1
    · simp only [hz, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun b : Fin n =>
          (sumToFin (r := r) (n := n) (.inr b)).1 = z.1) = {⟨z.1 - r, by omega⟩} := by
        ext b
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, sumToFin, Fin.ext_iff]
        have := b.2; omega
      rw [hfilt, Finset.card_singleton]
    · simp only [hz, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun b : Fin n =>
          (sumToFin (r := r) (n := n) (.inr b)).1 = z.1) = ∅ := by
        ext b
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, sumToFin, Finset.notMem_empty, iff_false]
        have := b.2; omega
      rw [hfilt, Finset.card_empty]
  · simp only [ScaleScanState.init]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z.1 < r <;> simp [hz, show ¬(r ≤ z.1) ↔ z.1 < r by omega]

private theorem reachable_sup_single_edge {V : Type*} (H : SimpleGraph V) (u v a b : V) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable a b ↔
      H.Reachable a b ∨ (H.Reachable a u ∧ H.Reachable v b) ∨
        (H.Reachable a v ∧ H.Reachable u b) := by
  constructor
  · intro hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact Or.inl (.refl _)
    | @cons p q t hpq _ ih =>
      rcases hpq with hpqH | ⟨hpqE, _⟩
      · have hpqR := SimpleGraph.Adj.reachable hpqH
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hpqR.trans h)
        · exact Or.inr (Or.inl ⟨hpqR.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hpqR.trans h1, h2⟩)
      · simp only [Sym2.toRel_prop, Set.mem_singleton_iff, Sym2.eq_iff] at hpqE
        rcases hpqE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨.refl _, h⟩)
          · exact Or.inr (Or.inl ⟨.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨.refl _, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨.refl _, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono le_sup_left
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono le_sup_left
      · have hadj : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
          Or.inr ⟨Set.mem_singleton _, huv⟩
        exact (h1.mono le_sup_left).trans (hadj.reachable.trans (h2.mono le_sup_left))
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono le_sup_left
      · have hadj : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj v u :=
          Or.inr ⟨by rw [Sym2.eq_swap]; exact Set.mem_singleton _, Ne.symm huv⟩
        exact (h1.mono le_sup_left).trans (hadj.reachable.trans (h2.mono le_sup_left))

private theorem scaleScanInv_addEdge {H : SimpleGraph (Fin r ⊕ Fin n)} {st : ScaleScanState r n}
    (hinv : ScaleScanInv H st) (u v : Fin r ⊕ Fin n) :
    ScaleScanInv (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) (st.addEdge u v) ∧
      (st.addEdge u v).steps ≤ st.steps + 2 * Nat.log 2 (r + n) + 3 := by
  classical
  rcases hinv with ⟨hvr, heqv, hA, hB, hcap⟩
  let x := sumToFin u
  let y := sumToFin v
  let x' : Fin st.ds.uf.size := ⟨x.1, by rw [st.ds.size_eq]; exact x.2⟩
  let c₁ := UnionFind.compressWithSteps st.ds.uf x'
  have hsz₁ : c₁.1.size = r + n := (UnionFind.compressWithSteps_size _ _).trans st.ds.size_eq
  let y' : Fin c₁.1.size := ⟨y.1, by rw [hsz₁]; exact y.2⟩
  let c₂ := UnionFind.compressWithSteps c₁.1 y'
  have hsz₂ : c₂.1.size = r + n := (UnionFind.compressWithSteps_size _ _).trans hsz₁
  let r₁ : Fin (r + n) := ⟨c₁.2.1.1, lt_of_lt_of_eq c₁.2.1.2 st.ds.size_eq⟩
  let r₂ : Fin (r + n) := ⟨c₂.2.1.1, lt_of_lt_of_eq c₂.2.1.2 hsz₁⟩
  have hvr₁ : UnionFind.ValidRank c₁.1 := hvr.compressWithSteps x'
  have hvr₂ : UnionFind.ValidRank c₂.1 := hvr₁.compressWithSteps y'
  have hroot₁ : ∀ i, c₁.1.rootD i = st.ds.uf.rootD i := UnionFind.rootD_compressWithSteps _ _
  have hroot₂ : ∀ i, c₂.1.rootD i = st.ds.uf.rootD i := fun i =>
    (UnionFind.rootD_compressWithSteps _ _ i).trans (hroot₁ i)
  have hr₁_eq : r₁.1 = st.ds.uf.rootD x.1 :=
    congrArg (fun t => t.2.1.1) (UnionFind.compressWithSteps_eq st.ds.uf x')
  have hr₂_eq : r₂.1 = st.ds.uf.rootD y.1 :=
    (congrArg (fun t => t.2.1.1) (UnionFind.compressWithSteps_eq c₁.1 y')).trans (hroot₁ y.1)
  have hc₁_steps : c₁.2.2 ≤ Nat.log 2 (r + n) + 1 := by
    have h1 := hvr.findSteps_le_log_add_one x'
    rw [st.ds.size_eq] at h1
    have h2 : c₁.2.2 = UnionFind.findSteps st.ds.uf x' :=
      congrArg (fun t => t.2.2) (UnionFind.compressWithSteps_eq st.ds.uf x')
    omega
  have hc₂_steps : c₂.2.2 ≤ Nat.log 2 (r + n) + 1 := by
    have h1 := hvr₁.findSteps_le_log_add_one y'
    rw [hsz₁] at h1
    have h2 : c₂.2.2 = UnionFind.findSteps c₁.1 y' :=
      congrArg (fun t => t.2.2) (UnionFind.compressWithSteps_eq c₁.1 y')
    omega
  by_cases hr_eq : r₁ = r₂
  · have hadd : st.addEdge u v =
        { st with
          ds := ⟨c₂.1, hsz₂, st.ds.numComp⟩
          steps := st.steps + c₁.2.2 + c₂.2.2 + 1 } := by
      unfold ScaleScanState.addEdge
      dsimp only
      exact ite_eq_left_iff.mpr fun h => absurd hr_eq h
    rw [hadd]
    have huv_reach : H.Reachable u v := by
      refine (heqv u v).mp ?_
      change st.ds.uf.rootD x.1 = st.ds.uf.rootD y.1
      rw [← hr₁_eq, ← hr₂_eq, hr_eq]
    have hreach_iff : ∀ a b, (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable a b ↔
        H.Reachable a b := by
      intro a b
      rw [reachable_sup_single_edge]
      exact ⟨fun h => h.elim id (fun h2 => h2.elim
          (fun ⟨h1, h2⟩ => h1.trans (huv_reach.trans h2))
          (fun ⟨h1, h2⟩ => h1.trans (huv_reach.symm.trans h2))), Or.inl⟩
    refine ⟨⟨hvr₂, fun a b => ?_, fun z => ?_, fun z => ?_, hcap⟩, by dsimp only; omega⟩
    · rw [hreach_iff, ← heqv a b]
      change c₂.1.rootD (sumToFin a).1 = c₂.1.rootD (sumToFin b).1 ↔
        st.ds.uf.rootD (sumToFin a).1 = st.ds.uf.rootD (sumToFin b).1
      simp only [hroot₂]
    · simp only [hroot₂]; exact hA z
    · simp only [hroot₂]; exact hB z
  · let rx : Fin c₂.1.size := ⟨r₁.1, by rw [hsz₂]; exact r₁.2⟩
    let ry : Fin c₂.1.size := ⟨r₂.1, by rw [hsz₂]; exact r₂.2⟩
    have hxroot : c₂.1.parent rx.1 = rx.1 := by
      change c₂.1.parent r₁.1 = r₁.1
      rw [← Batteries.UnionFind.rootD_eq_self, hroot₂, hr₁_eq, Batteries.UnionFind.rootD_rootD]
    have hyroot : c₂.1.parent ry.1 = ry.1 := by
      change c₂.1.parent r₂.1 = r₂.1
      rw [← Batteries.UnionFind.rootD_eq_self, hroot₂, hr₂_eq, Batteries.UnionFind.rootD_rootD]
    let uf' := c₂.1.link rx ry hyroot
    have hsz' : uf'.size = r + n := by
      have hl : uf'.size = c₂.1.size := Batteries.UnionFind.linkAux_size
      exact hl.trans hsz₂
    let rNew : Fin (r + n) := if uf'.parent r₁.1 = r₁.1 then r₁ else r₂
    have hadd : st.addEdge u v =
        { ds := ⟨uf', hsz', st.ds.numComp - 1⟩
          cntA := Function.update (Function.update (Function.update st.cntA r₁ 0) r₂ 0) rNew
            (st.cntA r₁ + st.cntA r₂)
          cntB := Function.update (Function.update (Function.update st.cntB r₁ 0) r₂ 0) rNew
            (st.cntB r₁ + st.cntB r₂)
          cap := st.cap - min (st.cntA r₁) (st.cntB r₁) - min (st.cntA r₂) (st.cntB r₂) +
            min (st.cntA r₁ + st.cntA r₂) (st.cntB r₁ + st.cntB r₂)
          steps := st.steps + c₁.2.2 + c₂.2.2 + 1 } := by
      unfold ScaleScanState.addEdge
      dsimp only
      exact ite_eq_right_iff.mpr fun h => absurd h hr_eq
    rw [hadd]
    obtain ⟨r₀, hr₀, hroot'⟩ := Batteries.UnionFind.root_link hxroot hyroot
    have hr₁_ne : r₁.1 ≠ r₂.1 := fun h => hr_eq (Fin.ext h)
    have hr₀_eq : r₀.1 = rNew.1 := by
      have hp_r₁ : uf'.rootD r₁.1 = r₀.1 := by
        rw [hroot' r₁.1, hroot₂, hr₁_eq, Batteries.UnionFind.rootD_rootD, ← hr₁_eq]
        simp
      have hp_r₂ : uf'.rootD r₂.1 = r₀.1 := by
        rw [hroot' r₂.1, hroot₂, hr₂_eq, Batteries.UnionFind.rootD_rootD, ← hr₂_eq]
        simp
      rcases hr₀ with h1 | h2
      · have h1' : r₀.1 = r₁.1 := congrArg Fin.val h1
        have hp1 : uf'.parent r₁.1 = r₁.1 := by
          rw [← Batteries.UnionFind.rootD_eq_self, hp_r₁]; exact h1'
        simp [rNew, hp1, h1']
      · have h2' : r₀.1 = r₂.1 := congrArg Fin.val h2
        have hp1 : uf'.parent r₁.1 ≠ r₁.1 := by
          intro h1
          have hself := Batteries.UnionFind.rootD_eq_self.mpr h1
          rw [hp_r₁] at hself
          exact hr₁_ne (hself.symm.trans h2')
        simp [rNew, hp1, h2']
    have hroot_uf' : ∀ i, uf'.rootD i =
        if st.ds.uf.rootD i = r₁.1 ∨ st.ds.uf.rootD i = r₂.1 then rNew.1 else st.ds.uf.rootD i := by
      intro i
      rw [hroot' i, hroot₂ i, hr₀_eq]
    have hrNew_mem : rNew = r₁ ∨ rNew = r₂ := by
      by_cases h : uf'.parent r₁.1 = r₁.1 <;> simp [rNew, h]
    have hr₁_self : st.ds.uf.rootD r₁.1 = r₁.1 := by
      rw [hr₁_eq]; exact Batteries.UnionFind.rootD_rootD
    have hr₂_self : st.ds.uf.rootD r₂.1 = r₂.1 := by
      rw [hr₂_eq]; exact Batteries.UnionFind.rootD_rootD
    have hvr' : UnionFind.ValidRank uf' := hvr₂.link hxroot hyroot
    have heqv' : ∀ a b : Fin r ⊕ Fin n,
        uf'.Equiv (sumToFin a).1 (sumToFin b).1 ↔
          (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable a b := by
      intro a b
      rw [reachable_sup_single_edge, ← heqv a b, ← heqv a u, ← heqv v b, ← heqv a v, ← heqv u b]
      change uf'.rootD (sumToFin a).1 = uf'.rootD (sumToFin b).1 ↔
        st.ds.uf.rootD (sumToFin a).1 = st.ds.uf.rootD (sumToFin b).1 ∨
        (st.ds.uf.rootD (sumToFin a).1 = st.ds.uf.rootD x.1 ∧
          st.ds.uf.rootD y.1 = st.ds.uf.rootD (sumToFin b).1) ∨
        (st.ds.uf.rootD (sumToFin a).1 = st.ds.uf.rootD y.1 ∧
          st.ds.uf.rootD x.1 = st.ds.uf.rootD (sumToFin b).1)
      rw [hroot_uf', hroot_uf', ← hr₁_eq, ← hr₂_eq]
      have hne_other : ∀ i, ¬(st.ds.uf.rootD i = r₁.1 ∨ st.ds.uf.rootD i = r₂.1) →
          st.ds.uf.rootD i ≠ rNew.1 := by
        intro i hi hEq
        rcases hrNew_mem with h | h <;> rw [h] at hEq <;> exact hi (by simp [hEq])
      split_ifs with ha hb hb
      · simp only [true_iff]
        rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
        · exact Or.inl (ha1.trans hb1.symm)
        · exact Or.inr (Or.inl ⟨ha1, hb2.symm⟩)
        · exact Or.inr (Or.inr ⟨ha2, hb1.symm⟩)
        · exact Or.inl (ha2.trans hb2.symm)
      · exact ⟨fun h => (hne_other _ hb h.symm).elim, by rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> simp_all⟩
      · exact ⟨fun h => (hne_other _ ha h).elim, by rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> simp_all⟩
      · exact ⟨Or.inl, by rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> simp_all⟩
    have hcntA' : ∀ z : Fin (r + n),
        Function.update (Function.update (Function.update st.cntA r₁ 0) r₂ 0) rNew
          (st.cntA r₁ + st.cntA r₂) z =
        if uf'.rootD z.1 = z.1 then
          (Finset.univ.filter fun a : Fin r =>
            uf'.rootD (sumToFin (r := r) (n := n) (.inl a)).1 = z.1).card
        else 0 := by
      intro z
      by_cases hzNew : z = rNew
      · subst hzNew
        have hrNew_root : uf'.rootD rNew.1 = rNew.1 := by
          rw [hroot_uf']
          rcases hrNew_mem with h | h <;> simp [h, hr₁_self, hr₂_self]
        simp only [Function.update_self, hrNew_root, ↓reduceIte]
        rw [hA r₁, hA r₂]
        simp only [hr₁_self, hr₂_self, ↓reduceIte]
        have hdisj : Disjoint
            (Finset.univ.filter fun a : Fin r =>
              st.ds.uf.rootD (sumToFin (r := r) (n := n) (.inl a)).1 = r₁.1)
            (Finset.univ.filter fun a : Fin r =>
              st.ds.uf.rootD (sumToFin (r := r) (n := n) (.inl a)).1 = r₂.1) := by
          rw [Finset.disjoint_left]
          intro a h1 h2
          exact hr₁_ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hroot_uf']
        split_ifs with h
        · simp [h]
        · constructor
          · intro h1; exact (h h1).elim
          · intro hEq
            rcases hrNew_mem with h0 | h0 <;> rw [h0] at hEq <;> exact (h (by simp [hEq])).elim
      · simp only [Function.update_of_ne hzNew]
        by_cases hz2 : z = r₂
        · subst hz2
          have hnr : uf'.rootD r₂.1 ≠ r₂.1 := by
            rw [hroot_uf']
            simp only [hr₂_self, or_true, ↓reduceIte]
            exact fun h => hzNew (Fin.ext h.symm)
          simp [hnr]
        · simp only [Function.update_of_ne hz2]
          by_cases hz1 : z = r₁
          · subst hz1
            have hnr : uf'.rootD r₁.1 ≠ r₁.1 := by
              rw [hroot_uf']
              simp only [hr₁_self, true_or, ↓reduceIte]
              exact fun h => hzNew (Fin.ext h.symm)
            simp [hnr]
          · simp only [Function.update_of_ne hz1]
            have hz_not : ¬(st.ds.uf.rootD z.1 = r₁.1 ∨ st.ds.uf.rootD z.1 = r₂.1) →
                uf'.rootD z.1 = st.ds.uf.rootD z.1 := fun h => by
              rw [hroot_uf']; simp only [h, ↓reduceIte]
            by_cases hzr : st.ds.uf.rootD z.1 = z.1
            · have hnot : ¬(st.ds.uf.rootD z.1 = r₁.1 ∨ st.ds.uf.rootD z.1 = r₂.1) := by
                rw [hzr]; exact fun h => h.elim (fun h1 => hz1 (Fin.ext h1))
                  (fun h2 => hz2 (Fin.ext h2))
              rw [hA z, hz_not hnot]
              simp only [hzr, ↓reduceIte]
              congr 1; ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hroot_uf']
              split_ifs with ha
              · exact ⟨fun h => (hnot (hzr.symm ▸ h ▸ ha)).elim,
                  fun h => (hzNew (Fin.ext h.symm)).elim⟩
              · rfl
            · have hnr : uf'.rootD z.1 ≠ z.1 := by
                rw [hroot_uf']
                split_ifs
                · exact fun h => hzNew (Fin.ext h.symm)
                · exact hzr
              rw [hA z]; simp only [hzr, hnr, ↓reduceIte]
    have hcntB' : ∀ z : Fin (r + n),
        Function.update (Function.update (Function.update st.cntB r₁ 0) r₂ 0) rNew
          (st.cntB r₁ + st.cntB r₂) z =
        if uf'.rootD z.1 = z.1 then
          (Finset.univ.filter fun b : Fin n =>
            uf'.rootD (sumToFin (r := r) (n := n) (.inr b)).1 = z.1).card
        else 0 := by
      intro z
      by_cases hzNew : z = rNew
      · subst hzNew
        have hrNew_root : uf'.rootD rNew.1 = rNew.1 := by
          rw [hroot_uf']
          rcases hrNew_mem with h | h <;> simp [h, hr₁_self, hr₂_self]
        simp only [Function.update_self, hrNew_root, ↓reduceIte]
        rw [hB r₁, hB r₂]
        simp only [hr₁_self, hr₂_self, ↓reduceIte]
        have hdisj : Disjoint
            (Finset.univ.filter fun b : Fin n =>
              st.ds.uf.rootD (sumToFin (r := r) (n := n) (.inr b)).1 = r₁.1)
            (Finset.univ.filter fun b : Fin n =>
              st.ds.uf.rootD (sumToFin (r := r) (n := n) (.inr b)).1 = r₂.1) := by
          rw [Finset.disjoint_left]
          intro b h1 h2
          exact hr₁_ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext b
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hroot_uf']
        split_ifs with h
        · simp [h]
        · constructor
          · intro h1; exact (h h1).elim
          · intro hEq
            rcases hrNew_mem with h0 | h0 <;> rw [h0] at hEq <;> exact (h (by simp [hEq])).elim
      · simp only [Function.update_of_ne hzNew]
        by_cases hz2 : z = r₂
        · subst hz2
          have hnr : uf'.rootD r₂.1 ≠ r₂.1 := by
            rw [hroot_uf']
            simp only [hr₂_self, or_true, ↓reduceIte]
            exact fun h => hzNew (Fin.ext h.symm)
          simp [hnr]
        · simp only [Function.update_of_ne hz2]
          by_cases hz1 : z = r₁
          · subst hz1
            have hnr : uf'.rootD r₁.1 ≠ r₁.1 := by
              rw [hroot_uf']
              simp only [hr₁_self, true_or, ↓reduceIte]
              exact fun h => hzNew (Fin.ext h.symm)
            simp [hnr]
          · simp only [Function.update_of_ne hz1]
            have hz_not : ¬(st.ds.uf.rootD z.1 = r₁.1 ∨ st.ds.uf.rootD z.1 = r₂.1) →
                uf'.rootD z.1 = st.ds.uf.rootD z.1 := fun h => by
              rw [hroot_uf']; simp only [h, ↓reduceIte]
            by_cases hzr : st.ds.uf.rootD z.1 = z.1
            · have hnot : ¬(st.ds.uf.rootD z.1 = r₁.1 ∨ st.ds.uf.rootD z.1 = r₂.1) := by
                rw [hzr]; exact fun h => h.elim (fun h1 => hz1 (Fin.ext h1))
                  (fun h2 => hz2 (Fin.ext h2))
              rw [hB z, hz_not hnot]
              simp only [hzr, ↓reduceIte]
              congr 1; ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hroot_uf']
              split_ifs with hb
              · exact ⟨fun h => (hnot (hzr.symm ▸ h ▸ hb)).elim,
                  fun h => (hzNew (Fin.ext h.symm)).elim⟩
              · rfl
            · have hnr : uf'.rootD z.1 ≠ z.1 := by
                rw [hroot_uf']
                split_ifs
                · exact fun h => hzNew (Fin.ext h.symm)
                · exact hzr
              rw [hB z]; simp only [hzr, hnr, ↓reduceIte]
    have hcap' :
        st.cap - min (st.cntA r₁) (st.cntB r₁) - min (st.cntA r₂) (st.cntB r₂) +
          min (st.cntA r₁ + st.cntA r₂) (st.cntB r₁ + st.cntB r₂) =
        ∑ z : Fin (r + n),
          min (Function.update (Function.update (Function.update st.cntA r₁ 0) r₂ 0) rNew
                (st.cntA r₁ + st.cntA r₂) z)
              (Function.update (Function.update (Function.update st.cntB r₁ 0) r₂ 0) rNew
                (st.cntB r₁ + st.cntB r₂) z) := by
      let rest : Finset (Fin (r + n)) := (Finset.univ.erase r₁).erase r₂
      have hr2_mem : r₂ ∈ Finset.univ.erase r₁ :=
        Finset.mem_erase.mpr ⟨Ne.symm hr_eq, Finset.mem_univ _⟩
      have hsplit_old :
          st.cap = min (st.cntA r₁) (st.cntB r₁) + min (st.cntA r₂) (st.cntB r₂) +
            ∑ z ∈ rest, min (st.cntA z) (st.cntB z) := by
        rw [hcap, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
          ← Finset.add_sum_erase _ _ hr2_mem]
        dsimp only [rest]
        omega
      let gNew : Fin (r + n) → ℕ := fun z =>
        min (Function.update (Function.update (Function.update st.cntA r₁ 0) r₂ 0) rNew
              (st.cntA r₁ + st.cntA r₂) z)
            (Function.update (Function.update (Function.update st.cntB r₁ 0) r₂ 0) rNew
              (st.cntB r₁ + st.cntB r₂) z)
      have hsplit_new :
          (∑ z : Fin (r + n), gNew z) = gNew r₁ + gNew r₂ + ∑ z ∈ rest, gNew z := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁), ← Finset.add_sum_erase _ _ hr2_mem]
        dsimp only [rest]
        omega
      have hrest_eq : ∑ z ∈ rest, gNew z = ∑ z ∈ rest, min (st.cntA z) (st.cntB z) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hz2 : z ≠ r₂ := (Finset.mem_erase.mp hz).1
        have hz1 : z ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        have hzNew : z ≠ rNew := by rcases hrNew_mem with h | h <;> rw [h] <;> assumption
        simp [gNew, hzNew, hz2, hz1]
      have hpair_new : gNew r₁ + gNew r₂ =
          min (st.cntA r₁ + st.cntA r₂) (st.cntB r₁ + st.cntB r₂) := by
        rcases hrNew_mem with h | h
        · simp [gNew, h, Ne.symm hr_eq]
        · simp [gNew, h, hr_eq]
      rw [hsplit_new, hrest_eq, hpair_new, hsplit_old]
      omega
    refine ⟨⟨hvr', heqv', hcntA', hcntB', hcap'⟩, by dsimp only; omega⟩

private theorem fromEdgeSet_take_succ {V : Type*} (es : List (Sym2 V)) {i : ℕ}
    (hi : i < es.length) :
    prefixForest es (i + 1) = prefixForest es i ⊔ SimpleGraph.fromEdgeSet {es[i]} := by
  ext u v
  simp only [prefixForest, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]
  tauto

private theorem findScaleIdxGo_spec (k : ℕ) :
    ∀ (edges : List ((Fin r ⊕ Fin n) × (Fin r ⊕ Fin n))) (idx : ℕ)
      (pre : List ((Fin r ⊕ Fin n) × (Fin r ⊕ Fin n))) (st : ScaleScanState r n),
      pre.length = idx →
      ScaleScanInv (prefixForest (pre.map fun p => s(p.1, p.2)) idx) st →
      (∀ j < idx, intraClusterCap (prefixForest (pre.map fun p => s(p.1, p.2)) j) < k) →
      let es := (pre ++ edges).map fun p => s(p.1, p.2)
      let res := findScaleIdxGo k idx edges st
      res.1 ≤ pre.length + edges.length ∧
      res.2 ≤ st.steps + (2 * Nat.log 2 (r + n) + 3) * edges.length ∧
      (∀ j < res.1, intraClusterCap (prefixForest es j) < k) ∧
      (k ≤ intraClusterCap (prefixForest es (pre.length + edges.length)) →
        k ≤ intraClusterCap (prefixForest es res.1))
  | [], idx, pre, st, hlen, hinv, hlt => by
    simp only [findScaleIdxGo, List.append_nil, List.length_nil, add_zero, mul_zero]
    refine ⟨by omega, le_rfl, hlt, fun hk => by rwa [hlen] at hk⟩
  | (u, v) :: rest, idx, pre, st, hlen, hinv, hlt => by
    have hpref_take : ∀ j ≤ idx,
        prefixForest (((pre ++ (u, v) :: rest).map fun p => s(p.1, p.2))) j =
          prefixForest (pre.map fun p => s(p.1, p.2)) j := by
      intro j hj
      unfold prefixForest
      congr 1; ext e
      simp only [Set.mem_ofPred_eq, List.map_append]
      rw [List.take_append_of_le_length (by rw [List.length_map, hlen]; exact hj)]
    unfold findScaleIdxGo
    split_ifs with hcap
    · have hcap_eq : st.cap = intraClusterCap (prefixForest (pre.map fun p => s(p.1, p.2)) idx) :=
        cap_eq_intraClusterCap hinv
      refine ⟨by simp; omega, Nat.le_add_right _ _, fun j hj => ?_, fun _ => ?_⟩
      · rw [hpref_take j (le_of_lt hj)]; exact hlt j hj
      · rw [hpref_take idx le_rfl, ← hcap_eq]; exact hcap
    · have hlt_idx : intraClusterCap (prefixForest (pre.map fun p => s(p.1, p.2)) idx) < k := by
        rw [← cap_eq_intraClusterCap hinv]; omega
      obtain ⟨hinv', hsteps'⟩ := scaleScanInv_addEdge hinv u v
      have hlen' : (pre ++ [(u, v)]).length = idx + 1 := by simp [hlen]
      have hgraph_eq :
          prefixForest ((pre ++ [(u, v)]).map fun p => s(p.1, p.2)) (idx + 1) =
            prefixForest (pre.map fun p => s(p.1, p.2)) idx ⊔
              SimpleGraph.fromEdgeSet {s(u, v)} := by
        have hi : idx < ((pre ++ [(u, v)]).map fun p => s(p.1, p.2)).length := by
          simp [hlen]
        rw [fromEdgeSet_take_succ _ hi]
        congr 1
        · unfold prefixForest
          congr 1; ext e
          simp only [Set.mem_ofPred_eq, List.map_append]
          rw [List.take_append_of_le_length (by rw [List.length_map, hlen])]
        · congr 1
          simp [List.getElem_append_right (by simp [hlen] : (pre.map _).length ≤ idx), hlen]
      have hinv_next : ScaleScanInv
          (prefixForest ((pre ++ [(u, v)]).map fun p => s(p.1, p.2)) (idx + 1))
          (st.addEdge u v) := hgraph_eq ▸ hinv'
      have hlt_next : ∀ j < idx + 1,
          intraClusterCap (prefixForest ((pre ++ [(u, v)]).map fun p => s(p.1, p.2)) j) < k := by
        intro j hj
        have htake_j :
            prefixForest ((pre ++ [(u, v)]).map fun p => s(p.1, p.2)) j =
              prefixForest (pre.map fun p => s(p.1, p.2)) j := by
          unfold prefixForest
          congr 1; ext e
          simp only [Set.mem_ofPred_eq, List.map_append]
          rw [List.take_append_of_le_length (by rw [List.length_map, hlen]; omega)]
        rw [htake_j]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
        · exact hlt j hltj
        · exact hlt_idx
      have hrec := findScaleIdxGo_spec k rest (idx + 1) (pre ++ [(u, v)]) (st.addEdge u v)
        hlen' hinv_next hlt_next
      have happ : (pre ++ [(u, v)]) ++ rest = pre ++ (u, v) :: rest := by simp
      rw [happ] at hrec
      rcases hrec with ⟨h1, h2, h3, h4⟩
      refine ⟨by simp at h1 ⊢; omega, ?_, h3, ?_⟩
      · simp only [List.length_cons]
        have hmul : (2 * Nat.log 2 (r + n) + 3) * (rest.length + 1) =
            (2 * Nat.log 2 (r + n) + 3) + (2 * Nat.log 2 (r + n) + 3) * rest.length := by ring
        omega
      · intro hk
        apply h4
        simpa [List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using hk

/-- **Lemma 3.4(i)** (`lemma:starting_scale`, `main.tex:798-807`): given the MST edge list `edges`
(of length `≤ r + n - 1`), `findScaleIdx k edges` returns the exact smallest index `i*` such that
`T_{i*}` admits an intra-cluster matching of size `k`, in at most
`1 + (2 * Nat.log 2 (r + n) + 3) * edges.length` (`O(n log n)`) Union-Find steps. -/
theorem lemma_starting_scale_findIdx (k : ℕ)
    (edges : List ((Fin r ⊕ Fin n) × (Fin r ⊕ Fin n))) :
    let es := edges.map fun p => s(p.1, p.2)
    let res := findScaleIdx k edges
    res.1 ≤ edges.length ∧
    res.2 ≤ 1 + (2 * Nat.log 2 (r + n) + 3) * edges.length ∧
    (∀ j < res.1, ¬∃ M : Finset (Fin r × Fin n),
      IsPartialMatching k M ∧ IsIntraCluster (prefixForest es j) M) ∧
    ((∃ M : Finset (Fin r × Fin n),
        IsPartialMatching k M ∧ IsIntraCluster (prefixForest es edges.length) M) →
      ∃ M : Finset (Fin r × Fin n),
        IsPartialMatching k M ∧ IsIntraCluster (prefixForest es res.1) M) := by
  have hspec := findScaleIdxGo_spec k edges 0 [] (ScaleScanState.init r n) rfl
    (by
      have hbot : prefixForest (([] : List ((Fin r ⊕ Fin n) × (Fin r ⊕ Fin n))).map
          fun p => s(p.1, p.2)) 0 = ⊥ := by
        ext u v; simp [prefixForest]
      rw [hbot]; exact scaleScanInv_init)
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
  simp only [List.nil_append, List.length_nil, zero_add, ScaleScanState.init] at hspec
  rcases hspec with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, fun j hj hex => ?_, fun hex => ?_⟩
  · exact Nat.not_le_of_lt (h3 j hj) ((exists_intraCluster_iff_le_cap _ k).mp hex)
  · exact (exists_intraCluster_iff_le_cap _ k).mpr
      (h4 ((exists_intraCluster_iff_le_cap _ k).mp hex))

end

end Papers.arxiv_1903_09358
