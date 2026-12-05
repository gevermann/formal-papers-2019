module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Toniann Pitassi, and Adi
   Shraibman, "On the Communication Complexity of High-Dimensional Permutations",
   lipics-itcs-2019-54, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.54. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_54.GraphHypergraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (cont.): Ruzsa–Szemerédi Graphs and Shared Directional Multi-channels

This module formalizes the Ruzsa–Szemerédi and multi-channel parts of Section 3.1 of
*On the Communication Complexity of High-Dimensional Permutations*:

- Induced matchings (`IsInducedMatching`) and `(r, t)`-Ruzsa–Szemerédi graphs (`IsRuzsaSzemeredi`).
- **Observation 16**: `ᾱ_3(n, N)` is the largest number of edges in a union of `N` edge-disjoint
  induced matchings in `K_{n,n}`.
- **Lemma 17**: equivalence between `(r, t)`-Ruzsa–Szemerédi graphs and `ᾱ_3` (including both
  even-`n` and `⌈n/2⌉` versions of Part 1, the `2n`-vertex bipartite version of Part 2, and
  compiling boundary witnesses for odd `n` with `⌊n/2⌋` and literal `n`-vertex Part 2).
- **Section 3.1.1**: bidirectional translation between `c`-receiver, `N`-round shared directional
  multi-channel schedules on `K_{n,n}` and 3-party NOF cylinder-intersection covers of linjections.
-/

namespace Papers.lipics_itcs_2019_54

open Cslib.Communication

/-- An edge set `M : Set (Sym2 V)` is an *induced matching* in `G` if every edge in `M` lies in
`G`, distinct edges in `M` are vertex-disjoint, and no edge of `G` connects endpoints of distinct
edges in `M`. -/
@[expose] public def IsInducedMatching {V : Type*} (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
      ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → u ≠ v ∧ ¬ G.Adj u v

@[simp] public lemma isInducedMatching_empty {V : Type*} (G : SimpleGraph V) :
    IsInducedMatching G ∅ :=
  ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩

@[simp] public lemma isInducedMatching_singleton_iff {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    IsInducedMatching G {e} ↔ e ∈ G.edgeSet := by
  constructor
  · intro h; exact h.1 e (Set.mem_singleton e)
  · intro he
    refine ⟨fun e' he' => by rwa [Set.mem_singleton_iff.mp he'], fun e₁ h1 e₂ h2 hne => ?_⟩
    exact False.elim (hne ((Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm))

/-! ### Ruzsa–Szemerédi graphs, Observation 16, and Lemma 17 -/

/-- A simple graph `G` is an `(r, t)`-Ruzsa–Szemerédi graph if its edge set can be partitioned
into `t` pairwise disjoint induced matchings of size `r` each. -/
@[expose] public def IsRuzsaSzemeredi {V : Type*} (G : SimpleGraph V) (r t : ℕ) : Prop :=
  ∃ M : Fin t → Finset (Sym2 V),
    (∀ i, IsInducedMatching G (M i : Set (Sym2 V))) ∧
    (∀ i, (M i).card = r) ∧
    Pairwise (fun i j => Disjoint (M i) (M j)) ∧
    G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))

/-- Vertex type of the complete bipartite graph `K_{n,n}`. -/
public abbrev BipVertex (n : ℕ) : Type :=
  Fin n ⊕ Fin n

/-- Complete bipartite graph `K_{n,n}` on `BipVertex n`. -/
@[expose] public def completeBipartite (n : ℕ) : SimpleGraph (BipVertex n) where
  Adj u v :=
    match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun u v h => by
    rcases u with a | a <;> rcases v with b | b <;> exact h⟩
  loopless := ⟨fun u => by
    rcases u with a | a <;> simp⟩

/-- Helper: a bipartite subgraph `F ≤ K_{n,n}` decomposed into `N` pairwise disjoint induced
matchings `M : Fin N → Finset (Sym2 (BipVertex n))`. -/
@[expose] public def IsBipartiteInducedMatchingDecomp {n N : ℕ} (F : SimpleGraph (BipVertex n))
    (M : Fin N → Finset (Sym2 (BipVertex n))) : Prop :=
  F ≤ completeBipartite n ∧
    (∀ b, IsInducedMatching F (M b : Set (Sym2 (BipVertex n)))) ∧
    Pairwise (fun i j => Disjoint (M i) (M j)) ∧
    F.edgeSet = ⋃ b : Fin N, (M b : Set (Sym2 (BipVertex n)))

/-- Observation 16: `ᾱ_3(n, N)` is the largest number of edges in a subgraph of `K_{n,n}` that is
the disjoint union of `N` induced matchings. -/
public theorem observation16 (n N : ℕ) :
    barAlpha3 n N =
      sSup {c : ℕ | ∃ (F : SimpleGraph (BipVertex n))
        (M : Fin N → Finset (Sym2 (BipVertex n))),
        IsBipartiteInducedMatchingDecomp F M ∧ (∑ b : Fin N, (M b).card) = c} := by
  classical
  rw [barAlpha3_eq_sSup_triFamily]
  have hneT : {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c}.Nonempty :=
    ⟨0, ∅, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
      fun _ _ _ ⟨_, hw⟩ _ _ => False.elim (Finset.notMem_empty _ hw), rfl⟩
  have hbddT : BddAbove {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c} :=
    ⟨Fintype.card (Fin n × Fin n × Fin N), fun _ ⟨T, _, _, hc⟩ => hc ▸ T.card_le_univ⟩
  have hneM : {c : ℕ | ∃ (F : SimpleGraph (BipVertex n))
      (M : Fin N → Finset (Sym2 (BipVertex n))),
      IsBipartiteInducedMatchingDecomp F M ∧ (∑ b : Fin N, (M b).card) = c}.Nonempty :=
    ⟨0, ⊥, fun _ => ∅, ⟨bot_le, fun _ => by simp,
      fun _ _ _ => Finset.disjoint_empty_left _, by simp⟩, by simp⟩
  have hbddM : BddAbove {c : ℕ | ∃ (F : SimpleGraph (BipVertex n))
      (M : Fin N → Finset (Sym2 (BipVertex n))),
      IsBipartiteInducedMatchingDecomp F M ∧ (∑ b : Fin N, (M b).card) = c} := by
    refine ⟨N * Fintype.card (Sym2 (BipVertex n)), ?_⟩
    rintro c ⟨F, M, _, rfl⟩
    calc ∑ b : Fin N, (M b).card
        ≤ ∑ _b : Fin N, Fintype.card (Sym2 (BipVertex n)) :=
          Finset.sum_le_sum fun b _ => (M b).card_le_univ
      _ = N * Fintype.card (Sym2 (BipVertex n)) := by simp
  apply le_antisymm
  · refine csSup_le hneT ?_
    rintro c ⟨T, hdisj, hstar, rfl⟩
    let F : SimpleGraph (BipVertex n) := {
      Adj := fun u v =>
        match u, v with
        | Sum.inl r, Sum.inr c => ∃ b : Fin N, (r, c, b) ∈ T
        | Sum.inr c, Sum.inl r => ∃ b : Fin N, (r, c, b) ∈ T
        | _, _ => False
      symm := ⟨fun u v h => by
        rcases u with r | c <;> rcases v with r' | c' <;> exact h⟩
      loopless := ⟨fun u => by rcases u with r | c <;> simp⟩
    }
    let M : Fin N → Finset (Sym2 (BipVertex n)) := fun b =>
      (T.filter (fun t => t.2.2 = b)).image (fun t => s(Sum.inl t.1, Sum.inr t.2.1))
    have hFle : F ≤ completeBipartite n := by
      intro u v h
      rcases u with r | c <;> rcases v with r' | c' <;> simp [F, completeBipartite] at h ⊢
    have hM_edge : ∀ b e, e ∈ M b ↔ ∃ r c, (r, c, b) ∈ T ∧ e = s(Sum.inl r, Sum.inr c) := by
      intro b e
      simp only [M, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨r, c, b'⟩, ⟨ht, rfl⟩, rfl⟩
        exact ⟨r, c, ht, rfl⟩
      · rintro ⟨r, c, ht, rfl⟩
        exact ⟨(r, c, b), ⟨ht, rfl⟩, rfl⟩
    have hMind : ∀ b, IsInducedMatching F (M b : Set (Sym2 (BipVertex n))) := by
      intro b
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨r, c, ht, rfl⟩ := (hM_edge b e).mp he
        exact ⟨b, ht⟩
      · intro e₁ he₁ e₂ he₂ hne u hu v hv
        obtain ⟨r₁, c₁, ht₁, rfl⟩ := (hM_edge b e₁).mp he₁
        obtain ⟨r₂, c₂, ht₂, rfl⟩ := (hM_edge b e₂).mp he₂
        have hrne : r₁ ≠ r₂ := fun h => hne (by
          have heq := hdisj.2.1 _ ht₁ _ ht₂ h rfl
          cases heq; rfl)
        have hcne : c₁ ≠ c₂ := fun h => hne (by
          have heq := hdisj.2.2 _ ht₁ _ ht₂ h rfl
          cases heq; rfl)
        rw [Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact ⟨fun h => hrne (Sum.inl.inj h), by simp [F]⟩
        · refine ⟨by simp, fun hadj => ?_⟩
          obtain ⟨b', hb'⟩ := hadj
          have hmem := hstar r₁ c₂ b ⟨b', hb'⟩ ⟨r₂, ht₂⟩ ⟨c₁, ht₁⟩
          exact hcne (congrArg (fun t => t.2.1) (hdisj.2.1 _ ht₁ _ hmem rfl rfl))
        · refine ⟨by simp, fun hadj => ?_⟩
          obtain ⟨b', hb'⟩ := hadj
          have hmem := hstar r₂ c₁ b ⟨b', hb'⟩ ⟨r₁, ht₁⟩ ⟨c₂, ht₂⟩
          exact hrne (congrArg Prod.fst (hdisj.2.2 _ ht₁ _ hmem rfl rfl))
        · exact ⟨fun h => hcne (Sum.inr.inj h), by simp [F]⟩
    have hMdisj : Pairwise (fun i j => Disjoint (M i) (M j)) := by
      intro b₁ b₂ hne
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨r₁, c₁, ht₁, rfl⟩ := (hM_edge b₁ e).mp he₁
      obtain ⟨r₂, c₂, ht₂, hEq⟩ := (hM_edge b₂ _).mp he₂
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2
        exact hne (congrArg (fun t => t.2.2) (hdisj.1 _ ht₁ _ ht₂ rfl rfl))
      · cases h1
    have hFedges : F.edgeSet = ⋃ b : Fin N, (M b : Set (Sym2 (BipVertex n))) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_iUnion, Finset.mem_coe, hM_edge]
        rcases u with r | c <;> rcases v with r' | c'
        · simp [F]
        · constructor
          · rintro ⟨b, hb⟩; exact ⟨b, r, c', hb, rfl⟩
          · rintro ⟨b, r₀, c₀, hb, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases h1; cases h2; exact ⟨b, hb⟩
            · cases h1
        · constructor
          · rintro ⟨b, hb⟩; exact ⟨b, r', c, hb, Sym2.eq_swap⟩
          · rintro ⟨b, r₀, c₀, hb, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · cases h1
            · cases h1; cases h2; exact ⟨b, hb⟩
        · simp [F]
    have hsum : ∑ b : Fin N, (M b).card = T.card := by
      have hcard_b : ∀ b : Fin N, (M b).card = (T.filter (fun t => t.2.2 = b)).card := by
        intro b
        refine Finset.card_image_of_injOn ?_
        intro t₁ ht₁ t₂ ht₂ hEq
        have ht₁' := Finset.mem_filter.mp ht₁
        have ht₂' := Finset.mem_filter.mp ht₂
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hr : t₁.1 = t₂.1 := Sum.inl.inj h1
          have hc : t₁.2.1 = t₂.2.1 := Sum.inr.inj h2
          exact hdisj.1 t₁ ht₁'.1 t₂ ht₂'.1 hr hc
        · cases h1
      simp_rw [hcard_b]
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
    exact le_csSup hbddM ⟨F, M, ⟨hFle, hMind, hMdisj, hFedges⟩, hsum⟩
  · refine csSup_le hneM ?_
    rintro c ⟨F, M, ⟨hFle, hMind, hMdisj, hFedges⟩, rfl⟩
    let T : Finset (Fin n × Fin n × Fin N) :=
      Finset.univ.filter fun t => s(Sum.inl t.1, Sum.inr t.2.1) ∈ M t.2.2
    have hT_mem : ∀ r c b, (r, c, b) ∈ T ↔ s(Sum.inl r, Sum.inr c) ∈ M b := by
      intro r c b; simp [T]
    have hdisj : IsEdgeDisjointTriFamily T := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨r₁, c₁, b₁⟩ ht₁ ⟨r₂, c₂, b₂⟩ ht₂ hr hc
        dsimp at hr hc; subst hr; subst hc
        have h1 := (hT_mem r₁ c₁ b₁).mp ht₁
        have h2 := (hT_mem r₁ c₁ b₂).mp ht₂
        have hb : b₁ = b₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMdisj hne) h1 h2
        subst hb; rfl
      · rintro ⟨r₁, c₁, b₁⟩ ht₁ ⟨r₂, c₂, b₂⟩ ht₂ hr hb
        dsimp at hr hb; subst hr; subst hb
        have h1 := (hT_mem r₁ c₁ b₁).mp ht₁
        have h2 := (hT_mem r₁ c₂ b₁).mp ht₂
        by_cases hc : c₁ = c₂
        · subst hc; rfl
        · have hne : s(Sum.inl r₁, Sum.inr c₁) ≠ s(Sum.inl r₁, Sum.inr c₂) := by
            intro hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact hc (Sum.inr.inj h2')
            · cases h1'
          have := (((hMind b₁)).2 h1 h2 hne
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).1
          exact False.elim (this rfl)
      · rintro ⟨r₁, c₁, b₁⟩ ht₁ ⟨r₂, c₂, b₂⟩ ht₂ hc hb
        dsimp at hc hb; subst hc; subst hb
        have h1 := (hT_mem r₁ c₁ b₁).mp ht₁
        have h2 := (hT_mem r₂ c₁ b₁).mp ht₂
        by_cases hr : r₁ = r₂
        · subst hr; rfl
        · have hne : s(Sum.inl r₁, Sum.inr c₁) ≠ s(Sum.inl r₂, Sum.inr c₁) := by
            intro hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1', _⟩ | ⟨h1', _⟩
            · exact hr (Sum.inl.inj h1')
            · cases h1'
          have := (((hMind b₁)).2 h1 h2 hne
            (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)).1
          exact False.elim (this rfl)
    have hstar : IsGStarFree T := by
      intro r c b ⟨b', hb'⟩ ⟨r', hr'⟩ ⟨c', hc'⟩
      rw [hT_mem] at hb' hr' hc' ⊢
      have hadj : F.Adj (Sum.inl r) (Sum.inr c) := by
        change s(Sum.inl r, Sum.inr c) ∈ F.edgeSet
        rw [hFedges, Set.mem_iUnion]
        exact ⟨b', hb'⟩
      by_cases hne : s(Sum.inl r, Sum.inr c') = s(Sum.inl r', Sum.inr c)
      · rw [Sym2.eq_iff] at hne
        rcases hne with ⟨h1, h2⟩ | ⟨h1, _⟩
        · cases h1; cases h2; exact hr'
        · cases h1
      · have hnot := (((hMind b)).2 hc' hr' hne
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)).2
        exact False.elim (hnot hadj)
    have hcard : T.card = ∑ b : Fin N, (M b).card := by
      have hpart : T = Finset.univ.biUnion fun b : Fin N =>
          T.filter (fun t => t.2.2 = b) := by
        ext t; simp
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.card_bij (fun t _ => s(Sum.inl t.1, Sum.inr t.2.1))
          (fun t ht => by
            have := Finset.mem_filter.mp ht
            simpa [this.2] using (hT_mem t.1 t.2.1 t.2.2).mp this.1) ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ hEq
          have h1 := Finset.mem_filter.mp ht₁
          have h2 := Finset.mem_filter.mp ht₂
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨ha, hb⟩ | ⟨ha, _⟩
          · exact hdisj.1 t₁ h1.1 t₂ h2.1 (Sum.inl.inj ha) (Sum.inr.inj hb)
          · cases ha
        · intro e he
          have hed : e ∈ F.edgeSet := ((hMind b)).1 e he
          induction e using Sym2.ind with
          | _ u v =>
            have hbip : (completeBipartite n).Adj u v := hFle hed
            rcases u with r | c <;> rcases v with r' | c'
            · simp [completeBipartite] at hbip
            · exact ⟨(r, c', b), Finset.mem_filter.mpr ⟨(hT_mem r c' b).mpr he, rfl⟩, rfl⟩
            · exact ⟨(r', c, b), Finset.mem_filter.mpr
                ⟨(hT_mem r' c b).mpr (by simpa [Sym2.eq_swap] using he), rfl⟩, Sym2.eq_swap⟩
            · simp [completeBipartite] at hbip
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
    exact le_csSup hbddT ⟨T, hdisj, hstar, hcard⟩

/-- Helper binomial identity: `n * (n - 1) * C(n - 2, k - 1) = k * (n - k) * C(n, k)` for
`1 ≤ k ≤ n - 1`. -/
lemma choose_cut_identity {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    n * (n - 1) * Nat.choose (n - 2) (k - 1) = k * (n - k) * Nat.choose n k := by
  have h1 : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
    have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hk1' : k - 1 + 1 = k := by omega
    rw [hn1, hk1'] at this
    simpa [Nat.mul_comm] using this
  have h2 : (n - 1) * Nat.choose (n - 2) (k - 1) = (n - k) * Nat.choose (n - 1) (k - 1) := by
    have hmul : (n - 1) * Nat.choose (n - 2) (k - 1) =
        Nat.choose (n - 1) (k - 1) * (n - k) := by
      have hsym1 := Nat.choose_symm (show k - 1 ≤ n - 2 by omega)
      have hsym2 := Nat.choose_symm (show k - 1 ≤ n - 1 by omega)
      have hs := Nat.add_one_mul_choose_eq (n - 2) (n - k - 1)
      have ha : n - 2 + 1 = n - 1 := by omega
      have hb : n - k - 1 + 1 = n - k := by omega
      have hc : n - 2 - (k - 1) = n - k - 1 := by omega
      have hd : n - 1 - (k - 1) = n - k := by omega
      rw [ha, hb] at hs
      rw [← hsym1, ← hsym2, hc, hd]
      simpa [Nat.mul_comm] using hs
    simpa [Nat.mul_comm] using hmul
  calc n * (n - 1) * Nat.choose (n - 2) (k - 1)
      = n * ((n - 1) * Nat.choose (n - 2) (k - 1)) := by ring
    _ = n * ((n - k) * Nat.choose (n - 1) (k - 1)) := by rw [h2]
    _ = (n - k) * (n * Nat.choose (n - 1) (k - 1)) := by ring
    _ = (n - k) * (k * Nat.choose n k) := by rw [h1]
    _ = k * (n - k) * Nat.choose n k := by ring

/-- Lemma 17, Part 1 (general `n ≥ 2` with `⌈n / 2⌉` per side): any `(r, t)`-Ruzsa–Szemerédi
graph on `n ≥ 2` vertices yields `r * t ≤ 2 * ᾱ_3(⌈n / 2⌉, t)`. -/
public theorem lemma17_part1_ceil {n r t : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hRS : IsRuzsaSzemeredi G r t) :
    r * t ≤ 2 * barAlpha3 ((n + 1) / 2) t := by
  classical
  obtain ⟨M, hMind, hMcard, hMdisj, hGedges⟩ := hRS
  let k : ℕ := n / 2
  let m : ℕ := (n + 1) / 2
  have hk1 : 1 ≤ k := by omega
  have hkn : k + 1 ≤ n := by omega
  have hkm : k ≤ m := by omega
  have hnk : n - k = m := by omega
  let E : Finset (Sym2 (Fin n)) := Finset.univ.biUnion M
  have hE_card : E.card = r * t := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hMdisj hij)]
    simp [hMcard, Nat.mul_comm]
  have hE_mem : ∀ e, e ∈ E ↔ e ∈ G.edgeSet := by
    intro e
    simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and, hGedges, Set.mem_iUnion,
      Finset.mem_coe]
  let Psets : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let crosses (A : Finset (Fin n)) (e : Sym2 (Fin n)) : Prop :=
    ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)
  have hcross_count : ∀ e ∈ E,
      (Psets.filter (fun A => crosses A e)).card = 2 * Nat.choose (n - 2) (k - 1) := by
    intro e he
    have hed : e ∈ G.edgeSet := (hE_mem e).mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj hed
      let S1 := Psets.filter (fun A => u ∈ A ∧ v ∉ A)
      let S2 := Psets.filter (fun A => v ∈ A ∧ u ∉ A)
      have hsplit : Psets.filter (fun A => crosses A s(u, v)) = S1 ∪ S2 := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_union, S1, S2, crosses]
        constructor
        · rintro ⟨hA, a, ha, b, hb, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hA, ha, hb⟩
          · exact Or.inr ⟨hA, ha, hb⟩
        · rintro (⟨hA, hu, hv⟩ | ⟨hA, hv, hu⟩)
          · exact ⟨hA, u, hu, v, hv, rfl⟩
          · exact ⟨hA, v, hv, u, hu, Sym2.eq_swap⟩
      have hdisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro A h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
      have hcard_one : ∀ (a b : Fin n), a ≠ b →
          (Psets.filter (fun A => a ∈ A ∧ b ∉ A)).card = Nat.choose (n - 2) (k - 1) := by
        intro a b hab
        let U : Finset (Fin n) := (Finset.univ.erase a).erase b
        have hUcard : U.card = n - 2 := by
          have hb_mem : b ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        rw [← hUcard, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun A _ => A.erase a) ?_ ?_ ?_
        · intro A hA
          have ⟨hAp, ha, hb⟩ := Finset.mem_filter.mp hA
          have ⟨_, hAcard⟩ := Finset.mem_powersetCard.mp hAp
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            have ⟨hxa, hxA⟩ := Finset.mem_erase.mp hx
            have hxb : x ≠ b := fun h => hb (h ▸ hxA)
            exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩⟩
          · rw [Finset.card_erase_of_mem ha, hAcard]
        · intro A₁ hA₁ A₂ hA₂ hEq
          have ha₁ := (Finset.mem_filter.mp hA₁).2.1
          have ha₂ := (Finset.mem_filter.mp hA₂).2.1
          rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, hEq]
        · intro B hB
          have ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hB
          have haB : a ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hBU h)).2).1 rfl
          have hbB : b ∉ B := fun h => (Finset.mem_erase.mp (hBU h)).1 rfl
          refine ⟨insert a B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem haB, hBcard]; omega⟩,
            Finset.mem_insert_self _ _,
            fun h => (Finset.mem_insert.mp h).elim (fun he => hab he.symm) hbB⟩,
            Finset.erase_insert haB⟩
      rw [hsplit, Finset.card_union_of_disjoint hdisj12, hcard_one u v huv, hcard_one v u huv.symm,
        two_mul]
  have hdouble : ∑ A ∈ Psets, (E.filter (fun e => crosses A e)).card =
      E.card * (2 * Nat.choose (n - 2) (k - 1)) := by
    calc ∑ A ∈ Psets, (E.filter (fun e => crosses A e)).card
        = ∑ A ∈ Psets, ∑ e ∈ E, if crosses A e then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.card_filter]
      _ = ∑ e ∈ E, ∑ A ∈ Psets, if crosses A e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, (Psets.filter (fun A => crosses A e)).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]
      _ = ∑ _e ∈ E, (2 * Nat.choose (n - 2) (k - 1)) := Finset.sum_congr rfl hcross_count
      _ = E.card * (2 * Nat.choose (n - 2) (k - 1)) := by simp
  have hPcard : Psets.card = Nat.choose n k := by
    simp [Psets, Finset.card_powersetCard]
  have hPpos : 0 < Psets.card := by
    rw [hPcard]
    exact Nat.choose_pos (by omega)
  have havg : E.card * Psets.card ≤
      2 * ∑ A ∈ Psets, (E.filter (fun e => crosses A e)).card := by
    rw [hdouble, hPcard]
    have h4 : n * (n - 1) ≤ 4 * k * (n - k) := by
      have hparity : n = 2 * k ∨ n = 2 * k + 1 := by omega
      rcases hparity with h | h
      · have hnk' : n - k = k := by omega
        have hn1 : n - 1 ≤ 2 * k := by omega
        rw [hnk']
        nlinarith
      · have hnk' : n - k = k + 1 := by omega
        have hn1 : n - 1 = 2 * k := by omega
        rw [hnk', hn1]
        nlinarith
    have hid := choose_cut_identity hk1 hkn
    have hmul : n * (n - 1) * Nat.choose n k ≤
        4 * (n * (n - 1) * Nat.choose (n - 2) (k - 1)) := by
      rw [hid]
      calc n * (n - 1) * Nat.choose n k
          ≤ (4 * k * (n - k)) * Nat.choose n k := Nat.mul_le_mul_right _ h4
        _ = 4 * (k * (n - k) * Nat.choose n k) := by ring
    have hnn1 : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have hchoose_le : Nat.choose n k ≤ 4 * Nat.choose (n - 2) (k - 1) := by
      apply Nat.le_of_mul_le_mul_left _ hnn1
      calc n * (n - 1) * Nat.choose n k
          ≤ 4 * (n * (n - 1) * Nat.choose (n - 2) (k - 1)) := hmul
        _ = n * (n - 1) * (4 * Nat.choose (n - 2) (k - 1)) := by ring
    calc E.card * Nat.choose n k
        ≤ E.card * (4 * Nat.choose (n - 2) (k - 1)) := Nat.mul_le_mul_left _ hchoose_le
      _ = 2 * (E.card * (2 * Nat.choose (n - 2) (k - 1))) := by ring
  have hexA : ∃ A ∈ Psets, E.card ≤ 2 * (E.filter (fun e => crosses A e)).card := by
    by_contra hall
    push Not at hall
    have hlt : 2 * ∑ A ∈ Psets, (E.filter (fun e => crosses A e)).card <
        E.card * Psets.card := by
      rw [Finset.mul_sum]
      calc ∑ A ∈ Psets, 2 * (E.filter (fun e => crosses A e)).card
          < ∑ _A ∈ Psets, E.card := Finset.sum_lt_sum_of_nonempty
            (Finset.card_pos.mp hPpos) (fun A hA => hall A hA)
        _ = Psets.card * E.card := by simp
        _ = E.card * Psets.card := Nat.mul_comm _ _
    omega
  obtain ⟨A, hAP, hAcut⟩ := hexA
  have hAcard : A.card = k := (Finset.mem_powersetCard.mp hAP).2
  have hAc_card : Aᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hAcard]; exact hnk
  let embL : {x : Fin n // x ∈ A} ↪ Fin m :=
    (Fintype.equivFinOfCardEq (by simp [hAcard])).toEmbedding.trans
      (Fin.castLEEmb hkm)
  let embR : {x : Fin n // x ∈ Aᶜ} ↪ Fin m :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe]; exact hAc_card)).toEmbedding
  let mapEdge : Sym2 (Fin n) → Option (Sym2 (BipVertex m)) := fun e =>
    if h : ∃ u : {x // x ∈ A}, ∃ v : {x // x ∈ Aᶜ}, e = s(u.1, v.1) then
      some s(Sum.inl (embL h.choose), Sum.inr (embR h.choose_spec.choose))
    else none
  have hmap_spec : ∀ (u : {x // x ∈ A}) (v : {x // x ∈ Aᶜ}),
      mapEdge s(u.1, v.1) = some s(Sum.inl (embL u), Sum.inr (embR v)) := by
    intro u v
    have hex : ∃ u' : {x // x ∈ A}, ∃ v' : {x // x ∈ Aᶜ}, s(u.1, v.1) = s(u'.1, v'.1) :=
      ⟨u, v, rfl⟩
    simp only [mapEdge, hex, ↓reduceDIte]
    have hEq := hex.choose_spec.choose_spec
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hu : hex.choose = u := Subtype.ext h1.symm
      have hv : hex.choose_spec.choose = v := Subtype.ext h2.symm
      exact congrArg₂
        (fun a b => some s(Sum.inl (embL a), Sum.inr (embR b))) hu hv
    · exact False.elim ((Finset.mem_compl.mp hex.choose_spec.choose.2) (h1 ▸ u.2))
  let Mb : Fin t → Finset (Sym2 (BipVertex m)) := fun i =>
    (M i).biUnion fun e => (mapEdge e).toFinset
  let F : SimpleGraph (BipVertex m) := {
    Adj := fun x y => ∃ i : Fin t, s(x, y) ∈ Mb i
    symm := ⟨fun _ _ ⟨i, hi⟩ => ⟨i, by simpa [Sym2.eq_swap] using hi⟩⟩
    loopless := ⟨fun x ⟨i, hi⟩ => by
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hi
      simp only [Option.mem_toFinset, Option.mem_def] at he
      by_cases hex : ∃ u : {a // a ∈ A}, ∃ v : {a // a ∈ Aᶜ}, e = s(u.1, v.1)
      · simp only [mapEdge, hex, ↓reduceDIte, Option.some.injEq] at he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Sum.inl_ne_inr (h1.trans h2.symm)
      · simp only [mapEdge, hex, ↓reduceDIte] at he
        exact absurd he (by simp)⟩
  }
  have hMb_mem : ∀ i e', e' ∈ Mb i ↔
      ∃ (u : {x // x ∈ A}) (v : {x // x ∈ Aᶜ}),
        s(u.1, v.1) ∈ M i ∧ e' = s(Sum.inl (embL u), Sum.inr (embR v)) := by
    intro i e'
    simp only [Mb, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]
    constructor
    · rintro ⟨e, heMi, hme⟩
      by_cases hex : ∃ u : {x // x ∈ A}, ∃ v : {x // x ∈ Aᶜ}, e = s(u.1, v.1)
      · obtain ⟨u, v, rfl⟩ := hex
        rw [hmap_spec u v, Option.some.injEq] at hme
        exact ⟨u, v, heMi, hme.symm⟩
      · simp only [mapEdge, hex, ↓reduceDIte] at hme
        exact absurd hme (by simp)
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨s(u.1, v.1), huv, hmap_spec u v⟩
  have hFle : F ≤ completeBipartite m := by
    intro x y ⟨i, hi⟩
    obtain ⟨u, v, _, hEq⟩ := (hMb_mem i _).mp hi
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [completeBipartite]
  have hFedges : F.edgeSet = ⋃ i : Fin t, (Mb i : Set (Sym2 (BipVertex m))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [F]
  have hMb_disj : Pairwise (fun i j => Disjoint (Mb i) (Mb j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e' he₁ he₂
    obtain ⟨u₁, v₁, hm₁, rfl⟩ := (hMb_mem i e').mp he₁
    obtain ⟨u₂, v₂, hm₂, hEq⟩ := (hMb_mem j _).mp he₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hu : u₁ = u₂ := embL.injective (Sum.inl.inj h1)
      have hv : v₁ = v₂ := embR.injective (Sum.inr.inj h2)
      subst hu; subst hv
      exact Finset.disjoint_left.mp (hMdisj hij) hm₁ hm₂
    · cases h1
  have hMb_ind : ∀ i, IsInducedMatching F (Mb i : Set (Sym2 (BipVertex m))) := by
    intro i
    refine ⟨fun e' he' => by rw [hFedges, Set.mem_iUnion]; exact ⟨i, he'⟩, ?_⟩
    intro e₁ he₁ e₂ he₂ hne x hx y hy
    obtain ⟨u₁, v₁, hm₁, rfl⟩ := (hMb_mem i e₁).mp he₁
    obtain ⟨u₂, v₂, hm₂, rfl⟩ := (hMb_mem i e₂).mp he₂
    have hne_orig : s(u₁.1, v₁.1) ≠ s(u₂.1, v₂.1) := by
      intro hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hu : u₁ = u₂ := Subtype.ext h1
        have hv : v₁ = v₂ := Subtype.ext h2
        exact hne (by rw [hu, hv])
      · exact (Finset.mem_compl.mp v₂.2) (h1 ▸ u₁.2)
    have hind := ((hMind i)).2 hm₁ hm₂ hne_orig
    rw [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · refine ⟨fun h => (hind (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).1
        (congrArg Subtype.val (embL.injective (Sum.inl.inj h))), fun hadj => ?_⟩
      have := hFle hadj; simp [completeBipartite] at this
    · refine ⟨by simp, fun ⟨j, hj⟩ => ?_⟩
      obtain ⟨u₃, v₃, hm₃, hEq⟩ := (hMb_mem j _).mp hj
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hu : u₁ = u₃ := embL.injective (Sum.inl.inj h1)
        have hv : v₂ = v₃ := embR.injective (Sum.inr.inj h2)
        have hadjG : G.Adj u₁.1 v₂.1 := by
          rw [hu, hv]
          exact ((hMind j)).1 _ hm₃
        exact (hind (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)).2 hadjG
      · cases h1
    · refine ⟨by simp, fun ⟨j, hj⟩ => ?_⟩
      obtain ⟨u₃, v₃, hm₃, hEq⟩ := (hMb_mem j _).mp hj
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · cases h1
      · have hu : u₂ = u₃ := embL.injective (Sum.inl.inj h2)
        have hv : v₁ = v₃ := embR.injective (Sum.inr.inj h1)
        have hadjG : G.Adj v₁.1 u₂.1 := by
          rw [hu, hv, G.adj_comm]
          exact ((hMind j)).1 _ hm₃
        exact (hind (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)).2 hadjG
    · refine ⟨fun h => (hind (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)).1
        (congrArg Subtype.val (embR.injective (Sum.inr.inj h))), fun hadj => ?_⟩
      have := hFle hadj; simp [completeBipartite] at this
  have hsum_eq : ∑ i : Fin t, (Mb i).card = (E.filter (fun e => crosses A e)).card := by
    have hbi : E.filter (fun e => crosses A e) =
        Finset.univ.biUnion fun i : Fin t => (M i).filter (fun e => crosses A e) := by
      ext e; simp [E]
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.card_bij (fun e' he' => by
        classical
        have h := (hMb_mem i e').mp he'
        exact s(h.choose.1, h.choose_spec.choose.1)) ?_ ?_ ?_
      · intro e' he'
        have h := (hMb_mem i e').mp he'
        exact Finset.mem_filter.mpr ⟨h.choose_spec.choose_spec.1,
          ⟨h.choose.1, h.choose.2, h.choose_spec.choose.1,
            Finset.mem_compl.mp h.choose_spec.choose.2, rfl⟩⟩
      · intro e₁ he₁ e₂ he₂ hEq
        have h1 := (hMb_mem i e₁).mp he₁
        have h2 := (hMb_mem i e₂).mp he₂
        rw [h1.choose_spec.choose_spec.2, h2.choose_spec.choose_spec.2]
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨hu, hv⟩ | ⟨hu, _⟩
        · have hu' : h1.choose = h2.choose := Subtype.ext hu
          have hv' : h1.choose_spec.choose = h2.choose_spec.choose := Subtype.ext hv
          exact congrArg₂
            (fun a b => s(Sum.inl (embL a), Sum.inr (embR b))) hu' hv'
        · exact False.elim ((Finset.mem_compl.mp h2.choose_spec.choose.2) (hu ▸ h1.choose.2))
      · intro e he
        obtain ⟨heM, u, huA, v, hvA, rfl⟩ := Finset.mem_filter.mp he
        let u' : {x // x ∈ A} := ⟨u, huA⟩
        let v' : {x // x ∈ Aᶜ} := ⟨v, Finset.mem_compl.mpr hvA⟩
        have hmem : s(Sum.inl (embL u'), Sum.inr (embR v')) ∈ Mb i :=
          (hMb_mem i _).mpr ⟨u', v', heM, rfl⟩
        refine ⟨s(Sum.inl (embL u'), Sum.inr (embR v')), hmem, ?_⟩
        dsimp only
        have h := (hMb_mem i s(Sum.inl (embL u'), Sum.inr (embR v'))).mp hmem
        have hEq := h.choose_spec.choose_spec.2
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hu : h.choose = u' := (embL.injective (Sum.inl.inj h1)).symm
          have hv : h.choose_spec.choose = v' := (embR.injective (Sum.inr.inj h2)).symm
          exact congrArg₂ (fun a b => s(a, b))
            (congrArg Subtype.val hu) (congrArg Subtype.val hv)
        · cases h1
    · intro i _ j _ hij
      exact (hMdisj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle_bar : (E.filter (fun e => crosses A e)).card ≤ barAlpha3 m t := by
    rw [observation16 m t]
    have hbddM : BddAbove {c : ℕ | ∃ (F : SimpleGraph (BipVertex m))
        (M : Fin t → Finset (Sym2 (BipVertex m))),
        IsBipartiteInducedMatchingDecomp F M ∧ (∑ b : Fin t, (M b).card) = c} := by
      refine ⟨t * Fintype.card (Sym2 (BipVertex m)), ?_⟩
      rintro c ⟨_, M', _, rfl⟩
      calc ∑ b : Fin t, (M' b).card
          ≤ ∑ _b : Fin t, Fintype.card (Sym2 (BipVertex m)) :=
            Finset.sum_le_sum fun b _ => (M' b).card_le_univ
        _ = t * Fintype.card (Sym2 (BipVertex m)) := by simp
    exact le_csSup hbddM ⟨F, Mb, ⟨hFle, hMb_ind, hMb_disj, hFedges⟩, hsum_eq⟩
  rw [← hE_card]
  exact hAcut.trans (Nat.mul_le_mul_left 2 hle_bar)

/-- Lemma 17, Part 1 (even `n = 2m`): any `(r, t)`-Ruzsa–Szemerédi graph on `2m` vertices
(`m ≥ 1`) yields `r * t ≤ 2 * ᾱ_3(m, t)`. -/
public theorem lemma17_part1_even {m r t : ℕ} (hm : 1 ≤ m)
    {G : SimpleGraph (Fin (2 * m))} (hRS : IsRuzsaSzemeredi G r t) :
    r * t ≤ 2 * barAlpha3 m t := by
  have h := lemma17_part1_ceil (by omega) hRS
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rwa [hdiv] at h

/-- Boundary witness for Lemma 17, Part 1: for odd `n = 3`, `K₃` is a `(1, 3)`-Ruzsa–Szemerédi
graph on `3` vertices, yet `2 * ᾱ_3(⌊3/2⌋, 3) = 2 < 3 = 1 * 3` (hence `⌈n/2⌉` is needed for
odd `n`). -/
public theorem lemma17_part1_odd_floor_counterexample :
    IsRuzsaSzemeredi (⊤ : SimpleGraph (Fin 3)) 1 3 ∧
      2 * barAlpha3 (3 / 2) 3 < 1 * 3 := by
  constructor
  · let M : Fin 3 → Finset (Sym2 (Fin 3)) :=
      ![{s((0 : Fin 3), (1 : Fin 3))}, {s((1 : Fin 3), (2 : Fin 3))},
        {s((0 : Fin 3), (2 : Fin 3))}]
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [M, isInducedMatching_singleton_iff]
    · intro i; fin_cases i <;> simp [M]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [M]
    · ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet,
          Sym2.mk_isDiag_iff, Set.mem_iUnion, Finset.mem_coe]
        fin_cases u <;> fin_cases v <;> decide
  · have hbar : barAlpha3 1 3 ≤ 1 := by
      rw [barAlpha3_eq_sSup_triFamily]
      refine csSup_le ⟨0, ∅, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
        fun _ _ _ ⟨_, hw⟩ _ _ => False.elim (Finset.notMem_empty _ hw), rfl⟩ ?_
      rintro c ⟨T, hdisj, -, rfl⟩
      have hsub : T.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
        exact hdisj.1 t₁ ht₁ t₂ ht₂ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      exact hsub
    have hdiv : 3 / 2 = 1 := by decide
    rw [hdiv]
    omega

/-- Helper: any finite set `S` of cardinality `≥ q * k` can be partitioned into `k` pairwise
disjoint subsets of `S` each of cardinality `q` (returning a list of length `k`). -/
lemma exists_disjoint_chunks {α : Type*} (q : ℕ) :
    ∀ (k : ℕ) (S : Finset α), q * k ≤ S.card →
      ∃ L : List (Finset α), L.length = k ∧
        (∀ A ∈ L, A ⊆ S ∧ A.card = q) ∧ L.Pairwise Disjoint := by
  classical
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | succ k ih =>
    intro S hcard
    have hq : q ≤ S.card := by nlinarith
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hq
    have hrem : q * k ≤ (S \ A).card := by
      rw [Finset.card_sdiff_of_subset hAS, hAcard]
      have : q * (k + 1) = q * k + q := by ring
      omega
    obtain ⟨L, hLlen, hLmem, hLdisj⟩ := ih (S \ A) hrem
    refine ⟨A :: L, by simp [hLlen], ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hBL
      · exact ⟨hAS, hAcard⟩
      · exact ⟨(hLmem B hBL).1.trans Finset.sdiff_subset, (hLmem B hBL).2⟩
    · refine List.pairwise_cons.mpr ⟨fun B hBL => ?_, hLdisj⟩
      exact Finset.disjoint_sdiff.mono_right (hLmem B hBL).1

/-- Lemma 17, Part 2 (on `2n` vertices = `BipVertex n`): if `r ≥ 2` and `r * t ≤ ᾱ_3(n, t)`,
then there exists an `(r / 2, t)`-Ruzsa–Szemerédi graph on `2n` vertices. -/
public theorem lemma17_part2 {n r t : ℕ} (hr : 2 ≤ r) (hbar : r * t ≤ barAlpha3 n t) :
    ∃ G : SimpleGraph (BipVertex n), IsRuzsaSzemeredi G (r / 2) t := by
  classical
  have hbar' := hbar
  rw [observation16 n t] at hbar'
  have hneM : {c : ℕ | ∃ (F : SimpleGraph (BipVertex n))
      (M : Fin t → Finset (Sym2 (BipVertex n))),
      IsBipartiteInducedMatchingDecomp F M ∧ (∑ b : Fin t, (M b).card) = c}.Nonempty :=
    ⟨0, ⊥, fun _ => ∅, ⟨bot_le, fun _ => by simp,
      fun _ _ _ => Finset.disjoint_empty_left _, by simp⟩, by simp⟩
  have hbddM : BddAbove {c : ℕ | ∃ (F : SimpleGraph (BipVertex n))
      (M : Fin t → Finset (Sym2 (BipVertex n))),
      IsBipartiteInducedMatchingDecomp F M ∧ (∑ b : Fin t, (M b).card) = c} := by
    refine ⟨t * Fintype.card (Sym2 (BipVertex n)), ?_⟩
    rintro c ⟨_, M', _, rfl⟩
    calc ∑ b : Fin t, (M' b).card
        ≤ ∑ _b : Fin t, Fintype.card (Sym2 (BipVertex n)) :=
          Finset.sum_le_sum fun b _ => (M' b).card_le_univ
      _ = t * Fintype.card (Sym2 (BipVertex n)) := by simp
  obtain ⟨F, M, ⟨_, hMind, hMdisj, _⟩, hsum⟩ := Nat.sSup_mem hneM hbddM
  rw [← hsum] at hbar'
  set q : ℕ := r / 2
  have hqpos : 0 < q := by omega
  have h2q : 2 * q ≤ r := by omega
  have hchunks_sum : t ≤ ∑ b : Fin t, (M b).card / q := by
    have hmod : ∀ b : Fin t, (M b).card ≤ q * ((M b).card / q) + (q - 1) := by
      intro b
      have hlt := Nat.mod_lt (M b).card hqpos
      have hdiv := Nat.div_add_mod (M b).card q
      omega
    have hsum_le : ∑ b : Fin t, (M b).card ≤
        q * (∑ b : Fin t, (M b).card / q) + t * (q - 1) := by
      calc ∑ b : Fin t, (M b).card
          ≤ ∑ b : Fin t, (q * ((M b).card / q) + (q - 1)) :=
            Finset.sum_le_sum fun b _ => hmod b
        _ = (∑ b : Fin t, q * ((M b).card / q)) + ∑ _b : Fin t, (q - 1) := Finset.sum_add_distrib
        _ = q * (∑ b : Fin t, (M b).card / q) + t * (q - 1) := by
            rw [← Finset.mul_sum]; simp
    have h2qt : 2 * q * t ≤ q * (∑ b : Fin t, (M b).card / q) + t * (q - 1) := by
      calc 2 * q * t ≤ r * t := Nat.mul_le_mul_right t h2q
        _ ≤ ∑ b : Fin t, (M b).card := hbar'
        _ ≤ q * (∑ b : Fin t, (M b).card / q) + t * (q - 1) := hsum_le
    have hqt : q * t ≤ q * (∑ b : Fin t, (M b).card / q) := by
      have hsub : t * (q - 1) ≤ q * t := by
        calc t * (q - 1) ≤ t * q := Nat.mul_le_mul_left t (Nat.sub_le q 1)
          _ = q * t := Nat.mul_comm t q
      nlinarith
    exact Nat.le_of_mul_le_mul_left hqt hqpos
  have hexL : ∀ b : Fin t, ∃ L : List (Finset (Sym2 (BipVertex n))),
      L.length = (M b).card / q ∧
      (∀ A ∈ L, A ⊆ M b ∧ A.card = q) ∧ L.Pairwise Disjoint := fun b =>
    exists_disjoint_chunks q ((M b).card / q) (M b) (Nat.mul_div_le (M b).card q)
  choose L hLlen hLmem hLdisj using hexL
  let allL : List (Finset (Sym2 (BipVertex n))) := (List.finRange t).flatMap L
  have hall_len : t ≤ allL.length := by
    rw [List.length_flatMap]
    have hmap : ((List.finRange t).map fun x => (L x).length).sum =
        ∑ b : Fin t, (M b).card / q := by
      simp_rw [hLlen]
      rw [Fin.sum_univ_def]
    omega
  have hall_mem : ∀ A ∈ allL, (∃ b, A ⊆ M b) ∧ A.card = q := by
    intro A hA
    obtain ⟨b, _, hAb⟩ := List.mem_flatMap.mp hA
    exact ⟨⟨b, (hLmem b A hAb).1⟩, (hLmem b A hAb).2⟩
  have hall_disj : allL.Pairwise Disjoint := by
    rw [List.pairwise_flatMap]
    refine ⟨fun b _ => hLdisj b, ?_⟩
    have hnd : (List.finRange t).Pairwise (· ≠ ·) := List.nodup_finRange t
    refine hnd.imp fun {b₁ b₂} hne A₁ hA₁ A₂ hA₂ => ?_
    exact (hMdisj hne).mono (hLmem b₁ A₁ hA₁).1 (hLmem b₂ A₂ hA₂).1
  let N : Fin t → Finset (Sym2 (BipVertex n)) :=
    fun i => allL[i.val]'(lt_of_lt_of_le i.isLt hall_len)
  let G : SimpleGraph (BipVertex n) := {
    Adj := fun u v => ∃ i : Fin t, s(u, v) ∈ N i
    symm := ⟨fun _ _ ⟨i, hi⟩ => ⟨i, by simpa [Sym2.eq_swap] using hi⟩⟩
    loopless := ⟨fun u ⟨i, hi⟩ => by
      obtain ⟨⟨b, hsub⟩, _⟩ := hall_mem (N i) (List.getElem_mem _)
      have hadj : F.Adj u u := ((hMind b)).1 _ (hsub hi)
      exact F.loopless.irrefl u hadj⟩
  }
  have hGle : G ≤ F := by
    intro u v ⟨i, hi⟩
    obtain ⟨⟨b, hsub⟩, _⟩ := hall_mem (N i) (List.getElem_mem _)
    exact ((hMind b)).1 _ (hsub hi)
  have hGedges : G.edgeSet = ⋃ i : Fin t, (N i : Set (Sym2 (BipVertex n))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [G]
  have hNind : ∀ i, IsInducedMatching G (N i : Set (Sym2 (BipVertex n))) := by
    intro i
    obtain ⟨⟨b, hsub⟩, _⟩ := hall_mem (N i) (List.getElem_mem _)
    refine ⟨fun e he => by rw [hGedges, Set.mem_iUnion]; exact ⟨i, he⟩, ?_⟩
    intro e₁ he₁ e₂ he₂ hne u hu v hv
    have hF := ((hMind b)).2 (hsub he₁) (hsub he₂) hne hu hv
    exact ⟨hF.1, fun hadj => hF.2 (hGle hadj)⟩
  have hNdisj : Pairwise (fun i j => Disjoint (N i) (N j)) := by
    intro i j hij
    have hpw := List.pairwise_iff_getElem.mp hall_disj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpw i.val j.val _ _ hlt
    · exact (hpw j.val i.val _ _ hgt).symm
  have hNcard : ∀ i, (N i).card = q := fun i => (hall_mem (N i) (List.getElem_mem _)).2
  exact ⟨G, N, hNind, hNcard, hNdisj, hGedges⟩

/-- Boundary witness for Lemma 17, Part 2: on `n = 2` vertices with `t = 4`, `ᾱ_3(2, 4) = 4`,
yet no graph on `2` vertices can contain `4` pairwise disjoint nonempty induced matchings
(confirming that the `K_{n,n}` construction produces a graph on `2n` vertices rather than `n`). -/
public theorem lemma17_part2_n_vertices_counterexample :
    4 ≤ barAlpha3 2 4 ∧
      ¬ ∃ (G : SimpleGraph (Fin 2)), IsRuzsaSzemeredi G 1 4 := by
  constructor
  · rw [barAlpha3_eq_sSup_triFamily]
    let T : Finset (Fin 2 × Fin 2 × Fin 4) :=
      {(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 1, 3)}
    have hdisj : IsEdgeDisjointTriFamily T := by
      refine ⟨?_, ?_, ?_⟩ <;> decide
    have hstar : IsGStarFree T := by
      intro r c b _ ⟨r', hr'⟩ ⟨c', hc'⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr' hc' ⊢
      rcases hr' with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        rcases hc' with ⟨rfl, _, hb⟩ | ⟨rfl, _, hb⟩ | ⟨rfl, _, hb⟩ | ⟨rfl, _, hb⟩ <;>
        first | exact absurd hb (by decide) | simp
    have hbdd : BddAbove {c : ℕ | ∃ T' : Finset (Fin 2 × Fin 2 × Fin 4),
        IsEdgeDisjointTriFamily T' ∧ IsGStarFree T' ∧ T'.card = c} :=
      ⟨Fintype.card (Fin 2 × Fin 2 × Fin 4), fun _ ⟨T', _, _, hc⟩ => hc ▸ T'.card_le_univ⟩
    exact le_csSup hbdd ⟨T, hdisj, hstar, by decide⟩
  · rintro ⟨G, M, hMind, hMcard, hMdisj, _⟩
    have hsum : (Finset.univ.biUnion M).card = 4 := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hMdisj hij)]
      simp [hMcard]
    have hsub :
        Finset.univ.biUnion M ⊆ ({s((0 : Fin 2), (1 : Fin 2))} : Finset (Sym2 (Fin 2))) := by
      intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      have hed : e ∈ G.edgeSet := ((hMind i)).1 e hi
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj hed
        fin_cases u <;> fin_cases v
        · exact False.elim (huv rfl)
        · simp
        · simp [Sym2.eq_swap]
        · exact False.elim (huv rfl)
    have hle := Finset.card_le_card hsub
    simp [hsum] at hle

/-! ### Section 3.1.1: Shared Directional Multi-channels -/

/-- A `c`-receiver, `N`-round schedule for a shared directional multi-channel on `n` transmitters
and `n` receivers is a partition of all edges of `K_{n,n}` into `c` subgraphs `F_j`, each
decomposed into `N` pairwise disjoint induced matchings of `F_j`. -/
@[expose] public def IsMultiChannelSchedule (n N c : ℕ) : Prop :=
  ∃ (F : Fin c → SimpleGraph (BipVertex n))
    (M : Fin c → Fin N → Finset (Sym2 (BipVertex n))),
    (∀ j, IsBipartiteInducedMatchingDecomp (F j) (M j)) ∧
    (∀ (r col : Fin n), ∃! j : Fin c, (F j).Adj (Sum.inl r) (Sum.inr col))

private lemma isCylinderIntersection_iff_closed {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {S : Set (∀ j, X j)} :
    NOF.IsCylinderIntersection S ↔
      ∀ x : ∀ j, X j, (∀ i, ∃ u ∈ S, NOF.view i u = NOF.view i x) → x ∈ S := by
  classical
  rw [NOF.isCylinderIntersection_iff]
  constructor
  · rintro ⟨φ, rfl⟩ x hx
    rw [NOF.mem_cylinderIntersection]
    intro i
    obtain ⟨u, hu, heq⟩ := hx i
    rw [NOF.mem_cylinderIntersection] at hu
    simpa [heq] using hu i
  · intro hclosed
    refine ⟨fun i a => decide (∃ u ∈ S, NOF.view i u = a), ?_⟩
    ext x
    simp only [NOF.mem_cylinderIntersection, decide_eq_true_eq]
    exact ⟨fun hx i => ⟨x, hx, rfl⟩, hclosed x⟩

/-- Section 3.1.1 (forward translation): any linjection `A : [n]^2 → [N]` with
`χ(funcOfMap A) ≤ c` induces a `c`-receiver, `N`-round shared directional multi-channel
schedule on `K_{n,n}`. -/
public theorem multichannel_of_linjection {n N c : ℕ} {A : (Fin 2 → Fin n) → Fin N}
    (hA : IsLineInjective A) (hchi : chi (funcOfMap A) ≤ c) :
    IsMultiChannelSchedule n N c := by
  classical
  obtain ⟨C₀, hC₀, hC₀cov⟩ := exists_cover_eq_chi (funcOfMap A)
  let C : Fin c → Set (∀ i : Fin 3, NOFDomain 2 n N i) := fun j =>
    if h : j.val < chi (funcOfMap A) then C₀ ⟨j.val, h⟩ else ∅
  have hC : ∀ j : Fin c, IsOneMonoCylInter (funcOfMap A) (C j) := by
    intro j
    dsimp only [C]
    split_ifs with h
    · exact hC₀ ⟨j.val, h⟩
    · exact ⟨isCylinderIntersection_empty, Set.empty_subset _⟩
  have hCcover : ∀ v, funcOfMap A v = true → ∃ j : Fin c, v ∈ C j := by
    intro v hv
    have hv' : v ∈ ⋃ j : Fin (chi (funcOfMap A)), C₀ j := by
      rw [← hC₀cov]; exact hv
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv'
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hchi⟩, ?_⟩
    simpa [C, j.isLt] using hj
  let colorOf : Fin n → Fin n → Fin c := fun r col =>
    (hCcover (mkNOFInput ![r, col] (A ![r, col])) (funcOfMap_mkNOFInput_self A ![r, col])).choose
  have hcolor_mem : ∀ r col,
      mkNOFInput ![r, col] (A ![r, col]) ∈ C (colorOf r col) := fun r col =>
    (hCcover (mkNOFInput ![r, col] (A ![r, col]))
      (funcOfMap_mkNOFInput_self A ![r, col])).choose_spec
  let F : Fin c → SimpleGraph (BipVertex n) := fun j => {
    Adj := fun u v =>
      match u, v with
      | Sum.inl r, Sum.inr col => colorOf r col = j
      | Sum.inr col, Sum.inl r => colorOf r col = j
      | _, _ => False
    symm := ⟨fun u v h => by
      rcases u with r | col <;> rcases v with r' | col' <;> exact h⟩
    loopless := ⟨fun u => by rcases u with r | col <;> simp⟩
  }
  let M : Fin c → Fin N → Finset (Sym2 (BipVertex n)) := fun j b =>
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => colorOf p.1 p.2 = j ∧ A ![p.1, p.2] = b)).image
      (fun p => s(Sum.inl p.1, Sum.inr p.2))
  have hM_mem : ∀ j b e, e ∈ M j b ↔
      ∃ r col, colorOf r col = j ∧ A ![r, col] = b ∧ e = s(Sum.inl r, Sum.inr col) := by
    intro j b e
    simp only [M, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨r, col⟩, ⟨hc, hAb⟩, rfl⟩; exact ⟨r, col, hc, hAb, rfl⟩
    · rintro ⟨r, col, hc, hAb, rfl⟩; exact ⟨(r, col), ⟨hc, hAb⟩, rfl⟩
  refine ⟨F, M, fun j => ?_, fun r col =>
    ⟨colorOf r col, rfl, fun j' hj' => (show colorOf r col = j' from hj').symm⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v h
    rcases u with r | col <;> rcases v with r' | col' <;> simp [F, completeBipartite] at h ⊢
  · intro b
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨r, col, hc, _, rfl⟩ := (hM_mem j b e).mp he
      exact hc
    · intro e₁ he₁ e₂ he₂ hne u hu v hv
      obtain ⟨r₁, c₁, hc₁, hA₁, rfl⟩ := (hM_mem j b e₁).mp he₁
      obtain ⟨r₂, c₂, hc₂, hA₂, rfl⟩ := (hM_mem j b e₂).mp he₂
      have hrne : r₁ ≠ r₂ := fun h => by
        subst h
        have hc : c₁ = c₂ := hA ![r₁, c₁] 1 c₁ c₂ (by
          have h1 : Function.update ![r₁, c₁] 1 c₁ = ![r₁, c₁] := by
            funext i; fin_cases i <;> rfl
          have h2 : Function.update ![r₁, c₁] 1 c₂ = ![r₁, c₂] := by
            funext i; fin_cases i <;> rfl
          rw [h1, h2, hA₁, hA₂])
        subst hc; exact hne rfl
      have hcne : c₁ ≠ c₂ := fun h => by
        subst h
        have hr : r₁ = r₂ := hA ![r₁, c₁] 0 r₁ r₂ (by
          have h1 : Function.update ![r₁, c₁] 0 r₁ = ![r₁, c₁] := by
            funext i; fin_cases i <;> rfl
          have h2 : Function.update ![r₁, c₁] 0 r₂ = ![r₂, c₁] := by
            funext i; fin_cases i <;> rfl
          rw [h1, h2, hA₁, hA₂])
        subst hr; exact hne rfl
      rw [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨fun h => hrne (Sum.inl.inj h), by simp [F]⟩
      · refine ⟨by simp, fun hadj => ?_⟩
        have hcyl := (isCylinderIntersection_iff_closed.mp (hC j).1)
          (mkNOFInput ![r₁, c₂] b) fun i => by
            fin_cases i
            · refine ⟨mkNOFInput ![r₂, c₂] (A ![r₂, c₂]), hc₂ ▸ hcolor_mem r₂ c₂, ?_⟩
              exact (view_triToNOF_iff (r₂, c₂, A ![r₂, c₂]) (r₁, c₂, b)).1.mpr ⟨rfl, hA₂⟩
            · refine ⟨mkNOFInput ![r₁, c₁] (A ![r₁, c₁]), hc₁ ▸ hcolor_mem r₁ c₁, ?_⟩
              exact (view_triToNOF_iff (r₁, c₁, A ![r₁, c₁]) (r₁, c₂, b)).2.1.mpr ⟨rfl, hA₁⟩
            · refine ⟨mkNOFInput ![r₁, c₂] (A ![r₁, c₂]), hadj ▸ hcolor_mem r₁ c₂, ?_⟩
              exact (view_triToNOF_iff (r₁, c₂, A ![r₁, c₂]) (r₁, c₂, b)).2.2.mpr ⟨rfl, rfl⟩
        have htrue : funcOfMap A (mkNOFInput ![r₁, c₂] b) = true := (hC j).2 hcyl
        rw [funcOfMap_eq_true_iff] at htrue
        simp only [nofLast_mkNOFInput, nofPrefix_mkNOFInput] at htrue
        have hc : c₁ = c₂ := hA ![r₁, c₁] 1 c₁ c₂ (by
          have h1 : Function.update ![r₁, c₁] 1 c₁ = ![r₁, c₁] := by
            funext i; fin_cases i <;> rfl
          have h2 : Function.update ![r₁, c₁] 1 c₂ = ![r₁, c₂] := by
            funext i; fin_cases i <;> rfl
          rw [h1, h2, hA₁, ← htrue])
        exact hcne hc
      · refine ⟨by simp, fun hadj => ?_⟩
        have hcyl := (isCylinderIntersection_iff_closed.mp (hC j).1)
          (mkNOFInput ![r₂, c₁] b) fun i => by
            fin_cases i
            · refine ⟨mkNOFInput ![r₁, c₁] (A ![r₁, c₁]), hc₁ ▸ hcolor_mem r₁ c₁, ?_⟩
              exact (view_triToNOF_iff (r₁, c₁, A ![r₁, c₁]) (r₂, c₁, b)).1.mpr ⟨rfl, hA₁⟩
            · refine ⟨mkNOFInput ![r₂, c₂] (A ![r₂, c₂]), hc₂ ▸ hcolor_mem r₂ c₂, ?_⟩
              exact (view_triToNOF_iff (r₂, c₂, A ![r₂, c₂]) (r₂, c₁, b)).2.1.mpr ⟨rfl, hA₂⟩
            · refine ⟨mkNOFInput ![r₂, c₁] (A ![r₂, c₁]), hadj ▸ hcolor_mem r₂ c₁, ?_⟩
              exact (view_triToNOF_iff (r₂, c₁, A ![r₂, c₁]) (r₂, c₁, b)).2.2.mpr ⟨rfl, rfl⟩
        have htrue : funcOfMap A (mkNOFInput ![r₂, c₁] b) = true := (hC j).2 hcyl
        rw [funcOfMap_eq_true_iff] at htrue
        simp only [nofLast_mkNOFInput, nofPrefix_mkNOFInput] at htrue
        have hr : r₁ = r₂ := hA ![r₁, c₁] 0 r₁ r₂ (by
          have h1 : Function.update ![r₁, c₁] 0 r₁ = ![r₁, c₁] := by
            funext i; fin_cases i <;> rfl
          have h2 : Function.update ![r₁, c₁] 0 r₂ = ![r₂, c₁] := by
            funext i; fin_cases i <;> rfl
          rw [h1, h2, hA₁, ← htrue])
        exact hrne hr
      · exact ⟨fun h => hcne (Sum.inr.inj h), by simp [F]⟩
  · intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨r₁, c₁, _, hA₁, rfl⟩ := (hM_mem j b₁ e).mp he₁
    obtain ⟨r₂, c₂, _, hA₂, hEq⟩ := (hM_mem j b₂ _).mp he₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h1; cases h2; exact hne (hA₁.symm.trans hA₂)
    · cases h1
  · ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_iUnion, Finset.mem_coe, hM_mem]
      rcases u with r | col <;> rcases v with r' | col'
      · simp [F]
      · constructor
        · intro h; exact ⟨A ![r, col'], r, col', h, rfl, rfl⟩
        · rintro ⟨b, r₀, c₀, hc, _, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · cases h1; cases h2; exact hc
          · cases h1
      · constructor
        · intro h; exact ⟨A ![r', col], r', col, h, rfl, Sym2.eq_swap⟩
        · rintro ⟨b, r₀, c₀, hc, _, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · cases h1
          · cases h1; cases h2; exact hc
      · simp [F]

/-- Section 3.1.1 (converse translation): any `c`-receiver, `N`-round shared directional
multi-channel schedule on `K_{n,n}` induces a linjection `A : [n]^2 → [c * N]` with
`χ(funcOfMap A) ≤ c`, and hence `χ_3(n, c * N) ≤ c`. -/
public theorem chiMin_le_of_multichannel {n N c : ℕ} (hsched : IsMultiChannelSchedule n N c) :
    chiMin 2 n (c * N) ≤ c := by
  classical
  obtain ⟨F, M, hdecomp, hpart⟩ := hsched
  let ePair : Fin c × Fin N ≃ Fin (c * N) := finProdFinEquiv
  have hex : ∀ r col : Fin n, ∃ p : Fin c × Fin N, s(Sum.inl r, Sum.inr col) ∈ M p.1 p.2 := by
    intro r col
    obtain ⟨j, hj, _⟩ := hpart r col
    have hed : s(Sum.inl r, Sum.inr col) ∈ (F j).edgeSet := hj
    rw [(hdecomp j).2.2.2, Set.mem_iUnion] at hed
    obtain ⟨b, hb⟩ := hed
    exact ⟨(j, b), hb⟩
  let A : (Fin 2 → Fin n) → Fin (c * N) := fun x => ePair (hex (x 0) (x 1)).choose
  have hA_mem : ∀ r col, s(Sum.inl r, Sum.inr col) ∈
      M (ePair.symm (A ![r, col])).1 (ePair.symm (A ![r, col])).2 := by
    intro r col
    simpa [A] using (hex r col).choose_spec
  have hA_inj : IsLineInjective A := by
    intro x i a b hab
    have hp : ePair.symm (A (Function.update x i a)) = ePair.symm (A (Function.update x i b)) :=
      congrArg ePair.symm hab
    set p := ePair.symm (A (Function.update x i a))
    fin_cases i
    · have ha : s(Sum.inl a, Sum.inr (x 1)) ∈ M p.1 p.2 := by
        simpa [p, A] using (hex a (x 1)).choose_spec
      have hb : s(Sum.inl b, Sum.inr (x 1)) ∈ M p.1 p.2 := by
        have := (hex b (x 1)).choose_spec
        have hp' : (hex b (x 1)).choose = p := by
          simpa [p, A] using hp.symm
        rwa [hp'] at this
      by_contra hne
      have hene : s(Sum.inl a, Sum.inr (x 1)) ≠ s(Sum.inl b, Sum.inr (x 1)) := by
        intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne (Sum.inl.inj h1)
        · cases h1
      exact ((((hdecomp p.1).2.1 p.2)).2 ha hb hene
        (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)).1 rfl
    · have ha : s(Sum.inl (x 0), Sum.inr a) ∈ M p.1 p.2 := by
        simpa [p, A] using (hex (x 0) a).choose_spec
      have hb : s(Sum.inl (x 0), Sum.inr b) ∈ M p.1 p.2 := by
        have := (hex (x 0) b).choose_spec
        have hp' : (hex (x 0) b).choose = p := by
          simpa [p, A] using hp.symm
        rwa [hp'] at this
      by_contra hne
      have hene : s(Sum.inl (x 0), Sum.inr a) ≠ s(Sum.inl (x 0), Sum.inr b) := by
        intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne (Sum.inr.inj h2)
        · cases h1
      exact ((((hdecomp p.1).2.1 p.2)).2 ha hb hene
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).1 rfl
  let C : Fin c → Set (∀ i : Fin 3, NOFDomain 2 n (c * N) i) := fun j =>
    {v | funcOfMap A v = true ∧ (ePair.symm (nofLast v)).1 = j}
  have hC : ∀ j, IsOneMonoCylInter (funcOfMap A) (C j) := by
    intro j
    refine ⟨?_, fun v hv => hv.1⟩
    rw [isCylinderIntersection_iff_closed]
    intro v hv
    set t := nofToTri v
    have hv_eq : v = triToNOF t := (triToNOF_nofToTri v).symm
    rw [hv_eq] at hv ⊢
    rcases t with ⟨r, col, w⟩
    obtain ⟨u₀, hu₀, h0⟩ := hv 0
    obtain ⟨u₁, hu₁, h1⟩ := hv 1
    obtain ⟨u₂, hu₂, h2⟩ := hv 2
    have ⟨hc0, hw0⟩ := (view_triToNOF_iff (r, col, w) (nofToTri u₀)).1.mp
      (by simpa [triToNOF_nofToTri] using h0.symm)
    have ⟨hr1, hw1⟩ := (view_triToNOF_iff (r, col, w) (nofToTri u₁)).2.1.mp
      (by simpa [triToNOF_nofToTri] using h1.symm)
    have ⟨hr2, hc2⟩ := (view_triToNOF_iff (r, col, w) (nofToTri u₂)).2.2.mp
      (by simpa [triToNOF_nofToTri] using h2.symm)
    rw [nofToTri_eq] at hc0 hw0 hr1 hw1 hr2 hc2
    dsimp only at hc0 hw0 hr1 hw1 hr2 hc2
    have hj : (ePair.symm w).1 = j := by rw [hw0]; exact hu₀.2
    set b := (ePair.symm w).2
    have hA₀ : A ![nofPrefix u₀ 0, col] = w := by
      have := (funcOfMap_eq_true_iff A u₀).mp hu₀.1
      have hpf : nofPrefix u₀ = ![nofPrefix u₀ 0, col] := by
        funext i; fin_cases i
        · rfl
        · exact hc0.symm
      rw [← hpf, ← this, ← hw0]
    have hA₁ : A ![r, nofPrefix u₁ 1] = w := by
      have := (funcOfMap_eq_true_iff A u₁).mp hu₁.1
      have hpf : nofPrefix u₁ = ![r, nofPrefix u₁ 1] := by
        funext i; fin_cases i
        · exact hr1.symm
        · rfl
      rw [← hpf, ← this, ← hw1]
    have hA₂ : (ePair.symm (A ![r, col])).1 = j := by
      have := (funcOfMap_eq_true_iff A u₂).mp hu₂.1
      have hpf : nofPrefix u₂ = ![r, col] := by
        funext i; fin_cases i
        · exact hr2.symm
        · exact hc2.symm
      rw [← hpf, ← this]; exact hu₂.2
    have hm0 : s(Sum.inl (nofPrefix u₀ 0), Sum.inr col) ∈ M j b := by
      have := hA_mem (nofPrefix u₀ 0) col
      simpa [hA₀, hj, b] using this
    have hm1 : s(Sum.inl r, Sum.inr (nofPrefix u₁ 1)) ∈ M j b := by
      have := hA_mem r (nofPrefix u₁ 1)
      simpa [hA₁, hj, b] using this
    have hadj : (F j).Adj (Sum.inl r) (Sum.inr col) := by
      have hm2 := hA_mem r col
      rw [hA₂] at hm2
      exact (((hdecomp j).2.1 _)).1 _ hm2
    have hEq_edge : s(Sum.inl r, Sum.inr (nofPrefix u₁ 1)) =
        s(Sum.inl (nofPrefix u₀ 0), Sum.inr col) := by
      by_contra hne
      exact ((((hdecomp j).2.1 b)).2 hm1 hm0 hne
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)).2 hadj
    rw [Sym2.eq_iff] at hEq_edge
    rcases hEq_edge with ⟨h1', h2'⟩ | ⟨h1', _⟩
    · have hr0 : r = nofPrefix u₀ 0 := Sum.inl.inj h1'
      refine ⟨?_, by simpa [nofLast_triToNOF] using hj⟩
      rw [funcOfMap_eq_true_iff, nofLast_triToNOF, nofPrefix_triToNOF]
      simpa [hr0] using hA₀.symm
    · cases h1'
  have hcover : {v | funcOfMap A v = true} = ⋃ j : Fin c, C j := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, C]
    exact ⟨fun hv => ⟨(ePair.symm (nofLast v)).1, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
  have hchi : chi (funcOfMap A) ≤ c := chi_le_of_cover C hC hcover
  exact (chiMin_le_chi ((isLinjection_funcOfMap_iff A).mpr hA_inj)).trans hchi

end Papers.lipics_itcs_2019_54
