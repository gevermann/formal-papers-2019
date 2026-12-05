module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06857.GeneralLabeling
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Graphs: Impossibility of Prioritized $\ell_\infty$-Dimension for Distortion `< 3/2`

Formalizes Theorem 2.2 and Claim 2.3 of `arXiv:1907.06857`.
-/

public section

namespace Papers.arxiv_1907_06857

section Theorem22

/-- A bipartite graph `E : BipMatrix n` is *good* (properties (1) and (2) in Theorem 2.2) if
every pair on the same side has a common neighbor and no vertex is isolated. -/
def IsGoodBip {n : ℕ} (E : BipMatrix n) : Prop :=
  (∀ u₁ u₂ : Fin n, u₁ ≠ u₂ → ∃ v : Fin n, E u₁ v = true ∧ E u₂ v = true) ∧
  (∀ v₁ v₂ : Fin n, v₁ ≠ v₂ → ∃ u : Fin n, E u v₁ = true ∧ E u v₂ = true) ∧
  (∀ u : Fin n, ∃ v : Fin n, E u v = true) ∧
  (∀ v : Fin n, ∃ u : Fin n, E u v = true)

theorem isGoodBip_iff {n : ℕ} (E : BipMatrix n) :
    IsGoodBip E ↔
      (∀ u₁ u₂ : Fin n, u₁ ≠ u₂ → ∃ v : Fin n, E u₁ v = true ∧ E u₂ v = true) ∧
      (∀ v₁ v₂ : Fin n, v₁ ≠ v₂ → ∃ u : Fin n, E u v₁ = true ∧ E u v₂ = true) ∧
      (∀ u : Fin n, ∃ v : Fin n, E u v = true) ∧
      (∀ v : Fin n, ∃ u : Fin n, E u v = true) := by rfl

instance instDecidableIsGoodBip {n : ℕ} (E : BipMatrix n) : Decidable (IsGoodBip E) :=
  decidable_of_iff _ (isGoodBip_iff E).symm

/-- The bipartite simple graph `G_E` on `Fin n ⊕ Fin n`. -/
def bipGraph {n : ℕ} (E : BipMatrix n) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr v => E u v = true
    | Sum.inr v, Sum.inl u => E u v = true
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with u | v <;> rcases y with u' | v' <;> simp_all⟩
  loopless := ⟨fun x ↦ by rcases x with u | v <;> simp⟩

/-- Augmented bipartite graph `G'_E` on `BipAugVert n` (used in Theorem 2.2 / Claim 2.3): `l` is
adjacent to all of `R`, `r` is adjacent to all of `L`, and `l` is NOT adjacent to `r`. -/
def bipAugNoEdge {n : ℕ} (E : BipMatrix n) : SimpleGraph (BipAugVert n) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr (Sum.inl v) => E u v = true
    | Sum.inr (Sum.inl v), Sum.inl u => E u v = true
    | Sum.inl _, Sum.inr (Sum.inr true) => True
    | Sum.inr (Sum.inr true), Sum.inl _ => True
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr false) => True
    | Sum.inr (Sum.inr false), Sum.inr (Sum.inl _) => True
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with u | v | (_ | _) <;> rcases y with u' | v' | (_ | _) <;> simp_all⟩
  loopless := ⟨fun x ↦ by
    rcases x with u | v | (_ | _) <;> simp⟩

theorem bipAugNoEdge_adj_iff {n : ℕ} (E : BipMatrix n) (x y : BipAugVert n) :
    (bipAugNoEdge E).Adj x y ↔
      match x, y with
      | Sum.inl u, Sum.inr (Sum.inl v) => E u v = true
      | Sum.inr (Sum.inl v), Sum.inl u => E u v = true
      | Sum.inl _, Sum.inr (Sum.inr true) => True
      | Sum.inr (Sum.inr true), Sum.inl _ => True
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr false) => True
      | Sum.inr (Sum.inr false), Sum.inr (Sum.inl _) => True
      | _, _ => False := by rfl

instance instDecidableRelBipAugNoEdgeAdj {n : ℕ} (E : BipMatrix n) :
    DecidableRel (bipAugNoEdge E).Adj := fun x y ↦
  let _ : Decidable (match x, y with
      | Sum.inl u, Sum.inr (Sum.inl v) => E u v = true
      | Sum.inr (Sum.inl v), Sum.inl u => E u v = true
      | Sum.inl _, Sum.inr (Sum.inr true) => True
      | Sum.inr (Sum.inr true), Sum.inl _ => True
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr false) => True
      | Sum.inr (Sum.inr false), Sum.inr (Sum.inl _) => True
      | _, _ => False) := by
    rcases x with u | v | (_ | _) <;> rcases y with u' | v' | (_ | _) <;> infer_instance
  decidable_of_iff _ (bipAugNoEdge_adj_iff E x y).symm

private lemma bipAugNoEdge_side_ne {n : ℕ} {E : BipMatrix n} {x y : BipAugVert n}
    (h : (bipAugNoEdge E).Adj x y) : bipAugSide x ≠ bipAugSide y := by
  rcases x with u | v | (_ | _) <;> rcases y with u' | v' | (_ | _) <;>
    simp_all [bipAugNoEdge]

private lemma bipAugNoEdge_walk_parity {n : ℕ} {E : BipMatrix n} {x y : BipAugVert n}
    (p : (bipAugNoEdge E).Walk x y) :
    (bipAugSide x = bipAugSide y ↔ Even p.length) := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have hne := bipAugNoEdge_side_ne hadj
    simp only [SimpleGraph.Walk.length_cons]
    cases hb1 : bipAugSide u <;> cases hb2 : bipAugSide v <;> cases hb3 : bipAugSide w <;>
      simp_all [Nat.even_add_one]

/-- Distance helper on `bipAugNoEdge E` for a good bipartite graph `E` (`n ≥ 1`): every pair on
opposite sides has distance `1` (if adjacent) or `3` (if non-adjacent), and every distinct pair
on the same side has distance `2`. -/
theorem bipAugNoEdge_connected {n : ℕ} (hn : 1 ≤ n) {E : BipMatrix n} (hE : IsGoodBip E) :
    (bipAugNoEdge E).Connected := by
  refine SimpleGraph.Connected.mk ?_
  let u₀ : Fin n := ⟨0, hn⟩
  obtain ⟨v₀, hv₀⟩ := hE.2.2.1 u₀
  have hreach_u0 : ∀ x : BipAugVert n, (bipAugNoEdge E).Reachable x (Sum.inl u₀) := by
    intro x
    rcases x with u | v | b
    · have h1 : (bipAugNoEdge E).Adj (Sum.inl u) (Sum.inr (Sum.inr true)) := by simp [bipAugNoEdge]
      have h2 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr true)) (Sum.inl u₀) := by simp [bipAugNoEdge]
      exact h1.reachable.trans h2.reachable
    · obtain ⟨u, hu⟩ := hE.2.2.2 v
      have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v)) (Sum.inl u) := hu
      have h2 : (bipAugNoEdge E).Adj (Sum.inl u) (Sum.inr (Sum.inr true)) := by simp [bipAugNoEdge]
      have h3 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr true)) (Sum.inl u₀) := by simp [bipAugNoEdge]
      exact h1.reachable.trans (h2.reachable.trans h3.reachable)
    · cases b
      · have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inl v₀)) := by
          simp [bipAugNoEdge]
        have h2 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v₀)) (Sum.inl u₀) := hv₀
        exact h1.reachable.trans h2.reachable
      · exact SimpleGraph.Adj.reachable (by simp [bipAugNoEdge])
  intro x y
  exact (hreach_u0 x).trans (hreach_u0 y).symm

/-- Exact distance formula in `bipAugNoEdge E` for good bipartite `E`: same-side distinct vertices
are at distance `2`; opposite-side vertices are at distance `1` if adjacent and `3` otherwise. -/
theorem bipAugNoEdge_dist {n : ℕ} (hn : 1 ≤ n) {E : BipMatrix n} (hE : IsGoodBip E)
    (x y : BipAugVert n) :
    (bipAugNoEdge E).dist x y =
      if x = y then 0
      else if (bipAugNoEdge E).Adj x y then 1
      else if bipAugSide x = bipAugSide y then 2
      else 3 := by
  split_ifs with hxy hadj hside
  · subst hxy; simp
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · apply le_antisymm
    · -- Same side, distinct: construct a walk of length 2.
      rcases x with u₁ | v₁ | b₁ <;> rcases y with u₂ | v₂ | b₂
      · have h1 : (bipAugNoEdge E).Adj (Sum.inl u₁) (Sum.inr (Sum.inr true)) := by
          simp [bipAugNoEdge]
        have h2 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr true)) (Sum.inl u₂) := by
          simp [bipAugNoEdge]
        exact (SimpleGraph.dist_le
          (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans_eq (by simp)
      · simp at hside
      · cases b₂
        · obtain ⟨v, hv⟩ := hE.2.2.1 u₁
          have h1 : (bipAugNoEdge E).Adj (Sum.inl u₁) (Sum.inr (Sum.inl v)) := hv
          have h2 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr false)) := by
            simp [bipAugNoEdge]
          exact (SimpleGraph.dist_le
            (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans_eq (by simp)
        · simp at hside
      · simp at hside
      · have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v₁)) (Sum.inr (Sum.inr false)) := by
          simp [bipAugNoEdge]
        have h2 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inl v₂)) := by
          simp [bipAugNoEdge]
        exact (SimpleGraph.dist_le
          (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans_eq (by simp)
      · cases b₂
        · simp at hside
        · obtain ⟨u, hu⟩ := hE.2.2.2 v₁
          have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v₁)) (Sum.inl u) := hu
          have h2 : (bipAugNoEdge E).Adj (Sum.inl u) (Sum.inr (Sum.inr true)) := by
            simp [bipAugNoEdge]
          exact (SimpleGraph.dist_le
            (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans_eq (by simp)
      · cases b₁
        · obtain ⟨v, hv⟩ := hE.2.2.1 u₂
          have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inl v)) := by
            simp [bipAugNoEdge]
          have h2 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v)) (Sum.inl u₂) := hv
          exact (SimpleGraph.dist_le
            (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans_eq (by simp)
        · simp at hside
      · cases b₁
        · simp at hside
        · obtain ⟨u, hu⟩ := hE.2.2.2 v₂
          have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr true)) (Sum.inl u) := by
            simp [bipAugNoEdge]
          have h2 : (bipAugNoEdge E).Adj (Sum.inl u) (Sum.inr (Sum.inl v₂)) := hu
          exact (SimpleGraph.dist_le
            (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans_eq (by simp)
      · cases b₁ <;> cases b₂ <;> simp at hside hxy
    · obtain ⟨p, hp⟩ := (bipAugNoEdge_connected hn hE x y).exists_walk_length_eq_dist
      rw [← hp]
      have hev : Even p.length := (bipAugNoEdge_walk_parity p).mp hside
      have hne0 : p.length ≠ 0 := by
        intro h0
        exact hxy (SimpleGraph.Walk.eq_of_length_eq_zero h0)
      obtain ⟨k, hk⟩ := hev
      omega
  · apply le_antisymm
    · -- Opposite side, non-adjacent: construct a walk of length 3.
      rcases x with u₁ | v₁ | b₁ <;> rcases y with u₂ | v₂ | b₂
      · simp at hside
      · obtain ⟨v', hv'⟩ := hE.2.2.1 u₁
        obtain ⟨u', hu'⟩ := hE.2.2.2 v₂
        have h1 : (bipAugNoEdge E).Adj (Sum.inl u₁) (Sum.inr (Sum.inr true)) := by
          simp [bipAugNoEdge]
        have h2 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr true)) (Sum.inl u') := by
          simp [bipAugNoEdge]
        have h3 : (bipAugNoEdge E).Adj (Sum.inl u') (Sum.inr (Sum.inl v₂)) := hu'
        let w : (bipAugNoEdge E).Walk _ _ :=
          SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
        exact (SimpleGraph.dist_le w).trans_eq (by simp [w])
      · cases b₂
        · simp at hside
        · exact absurd (by simp [bipAugNoEdge]) hadj
      · obtain ⟨u', hu'⟩ := hE.2.2.2 v₁
        have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v₁)) (Sum.inl u') := hu'
        have h2 : (bipAugNoEdge E).Adj (Sum.inl u') (Sum.inr (Sum.inr true)) := by
          simp [bipAugNoEdge]
        have h3 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr true)) (Sum.inl u₂) := by
          simp [bipAugNoEdge]
        let w : (bipAugNoEdge E).Walk _ _ :=
          SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
        exact (SimpleGraph.dist_le w).trans_eq (by simp [w])
      · simp at hside
      · cases b₂
        · exact absurd (by simp [bipAugNoEdge]) hadj
        · simp at hside
      · cases b₁
        · simp at hside
        · exact absurd (by simp [bipAugNoEdge]) hadj
      · cases b₁
        · exact absurd (by simp [bipAugNoEdge]) hadj
        · simp at hside
      · cases b₁ <;> cases b₂
        · simp at hside
        · let u₀ : Fin n := ⟨0, hn⟩
          obtain ⟨v₀, hv₀⟩ := hE.2.2.1 u₀
          have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inl v₀)) := by
            simp [bipAugNoEdge]
          have h2 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v₀)) (Sum.inl u₀) := hv₀
          have h3 : (bipAugNoEdge E).Adj (Sum.inl u₀) (Sum.inr (Sum.inr true)) := by
            simp [bipAugNoEdge]
          let w : (bipAugNoEdge E).Walk _ _ :=
            SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
          exact (SimpleGraph.dist_le w).trans_eq (by simp [w])
        · let u₀ : Fin n := ⟨0, hn⟩
          obtain ⟨v₀, hv₀⟩ := hE.2.2.1 u₀
          have h1 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inr true)) (Sum.inl u₀) := by
            simp [bipAugNoEdge]
          have h2 : (bipAugNoEdge E).Adj (Sum.inl u₀) (Sum.inr (Sum.inl v₀)) := hv₀
          have h3 : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v₀)) (Sum.inr (Sum.inr false)) := by
            simp [bipAugNoEdge]
          let w : (bipAugNoEdge E).Walk _ _ :=
            SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
          exact (SimpleGraph.dist_le w).trans_eq (by simp [w])
        · simp at hside
    · obtain ⟨p, hp⟩ := (bipAugNoEdge_connected hn hE x y).exists_walk_length_eq_dist
      rw [← hp]
      have hodd : ¬ Even p.length := by
        rw [← bipAugNoEdge_walk_parity p]; exact hside
      have hne1 : p.length ≠ 1 := fun h1 ↦ hadj (SimpleGraph.Walk.adj_of_length_eq_one h1)
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
      omega

/-- Exact distances in `bipGraph E` match `bipAugNoEdge E` on `L ∪ R` when `IsGoodBip E`. -/
theorem bipGraph_connected {n : ℕ} (hn : 1 ≤ n) {E : BipMatrix n} (hE : IsGoodBip E) :
    (bipGraph E).Connected := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk ?_
  let u₀ : Fin n := ⟨0, hn⟩
  have hto_u0 : ∀ x : Fin n ⊕ Fin n, (bipGraph E).Reachable x (Sum.inl u₀) := by
    intro x
    rcases x with u | v
    · by_cases hu : u = u₀
      · subst hu; exact SimpleGraph.Reachable.refl _
      · obtain ⟨v, hv1, hv2⟩ := hE.1 u u₀ hu
        have h1 : (bipGraph E).Adj (Sum.inl u) (Sum.inr v) := hv1
        have h2 : (bipGraph E).Adj (Sum.inr v) (Sum.inl u₀) := hv2
        exact h1.reachable.trans h2.reachable
    · obtain ⟨u, hu⟩ := hE.2.2.2 v
      have h1 : (bipGraph E).Adj (Sum.inr v) (Sum.inl u) := hu
      by_cases hu0 : u = u₀
      · subst hu0; exact h1.reachable
      · obtain ⟨v', hv1, hv2⟩ := hE.1 u u₀ hu0
        have h2 : (bipGraph E).Adj (Sum.inl u) (Sum.inr v') := hv1
        have h3 : (bipGraph E).Adj (Sum.inr v') (Sum.inl u₀) := hv2
        exact h1.reachable.trans (h2.reachable.trans h3.reachable)
  intro x y
  exact (hto_u0 x).trans (hto_u0 y).symm

/-- Inclusion of `Fin n ⊕ Fin n` into `BipAugVert n`. -/
def bipToAug {n : ℕ} : Fin n ⊕ Fin n → BipAugVert n
  | Sum.inl u => Sum.inl u
  | Sum.inr v => Sum.inr (Sum.inl v)

/-- For good `E`, `bipGraph E` has identical shortest-path distances to `bipAugNoEdge E` on
`L ∪ R`. -/
theorem bipGraph_dist_eq_bipAugNoEdge {n : ℕ} (hn : 1 ≤ n) {E : BipMatrix n} (hE : IsGoodBip E)
    (x y : Fin n ⊕ Fin n) :
    (bipGraph E).dist x y = (bipAugNoEdge E).dist (bipToAug x) (bipToAug y) := by
  have hle_aug : (bipAugNoEdge E).dist (bipToAug x) (bipToAug y) ≤ (bipGraph E).dist x y := by
    obtain ⟨p, hp⟩ := (bipGraph_connected hn hE x y).exists_walk_length_eq_dist
    let hom : bipGraph E →g bipAugNoEdge E :=
      ⟨bipToAug, fun {a b} hab ↦ by rcases a with u | v <;> rcases b with u' | v' <;> exact hab⟩
    have := SimpleGraph.dist_le (p.map hom)
    simpa [hom, hp] using this
  apply le_antisymm _ hle_aug
  rw [bipAugNoEdge_dist hn hE]
  split_ifs with hxy hadj hside
  · have : x = y := by
      rcases x with u | v <;> rcases y with u' | v'
      · exact congrArg Sum.inl (Sum.inl.inj hxy)
      · exact absurd hxy (by simp [bipToAug])
      · exact absurd hxy (by simp [bipToAug])
      · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj hxy))
    subst this; simp
  · have hadj' : (bipGraph E).Adj x y := by
      rcases x with u | v <;> rcases y with u' | v' <;> exact hadj
    exact (SimpleGraph.dist_le hadj'.toWalk).trans_eq (by simp)
  · rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
    · have hne : u₁ ≠ u₂ := fun h ↦ hxy (by simp [bipToAug, h])
      obtain ⟨v, hv1, hv2⟩ := hE.1 u₁ u₂ hne
      have h1 : (bipGraph E).Adj (Sum.inl u₁) (Sum.inr v) := hv1
      have h2 : (bipGraph E).Adj (Sum.inr v) (Sum.inl u₂) := hv2
      exact (SimpleGraph.dist_le
        (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans_eq (by simp)
    · simp [bipToAug] at hside
    · simp [bipToAug] at hside
    · have hne : v₁ ≠ v₂ := fun h ↦ hxy (by simp [bipToAug, h])
      obtain ⟨u, hu1, hu2⟩ := hE.2.1 v₁ v₂ hne
      have h1 : (bipGraph E).Adj (Sum.inr v₁) (Sum.inl u) := hu1
      have h2 : (bipGraph E).Adj (Sum.inl u) (Sum.inr v₂) := hu2
      exact (SimpleGraph.dist_le
        (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans_eq (by simp)
  · rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
    · simp [bipToAug] at hside
    · obtain ⟨u', hu'⟩ := hE.2.2.2 v₂
      by_cases hu : u₁ = u'
      · subst hu; exact absurd hu' hadj
      · obtain ⟨v', hv1, hv2⟩ := hE.1 u₁ u' hu
        have h1 : (bipGraph E).Adj (Sum.inl u₁) (Sum.inr v') := hv1
        have h2 : (bipGraph E).Adj (Sum.inr v') (Sum.inl u') := hv2
        have h3 : (bipGraph E).Adj (Sum.inl u') (Sum.inr v₂) := hu'
        let w : (bipGraph E).Walk _ _ :=
          SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
        exact (SimpleGraph.dist_le w).trans_eq (by simp [w])
    · obtain ⟨u', hu'⟩ := hE.2.2.2 v₁
      by_cases hu : u' = u₂
      · subst hu; exact absurd hu' hadj
      · obtain ⟨v', hv1, hv2⟩ := hE.1 u' u₂ hu
        have h1 : (bipGraph E).Adj (Sum.inr v₁) (Sum.inl u') := hu'
        have h2 : (bipGraph E).Adj (Sum.inl u') (Sum.inr v') := hv1
        have h3 : (bipGraph E).Adj (Sum.inr v') (Sum.inl u₂) := hv2
        let w : (bipGraph E).Walk _ _ :=
          SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
        exact (SimpleGraph.dist_le w).trans_eq (by simp [w])
    · simp [bipToAug] at hside

private lemma bad_common_neighbor_card {n : ℕ} (u₁ u₂ : Fin n) (hne : u₁ ≠ u₂) :
    (Finset.univ.filter fun E : BipMatrix n ↦
      ∀ v : Fin n, ¬ (E u₁ v = true ∧ E u₂ v = true)).card =
    3 ^ n * 2 ^ (n * (n - 2)) := by
  classical
  let P : Type := { p : Bool × Bool // ¬ (p.1 = true ∧ p.2 = true) }
  let Rest : Type := { u : Fin n // u ≠ u₁ ∧ u ≠ u₂ } → Fin n → Bool
  let S := Finset.univ.filter fun E : BipMatrix n ↦
    ∀ v : Fin n, ¬ (E u₁ v = true ∧ E u₂ v = true)
  have hP : Fintype.card P = 3 := by decide
  have hRestCard : Fintype.card { u : Fin n // u ≠ u₁ ∧ u ≠ u₂ } = n - 2 := by
    have h1 : Fintype.card { u : Fin n // u ≠ u₁ ∧ u ≠ u₂ } =
        ((Finset.univ : Finset (Fin n)) \ {u₁, u₂}).card := by
      rw [Fintype.card_subtype]
      congr 1; ext u; simp [not_or]
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair hne]
  let e : { E : BipMatrix n // E ∈ S } ≃ (Fin n → P) × Rest :=
    { toFun := fun ⟨E, hE⟩ ↦
        (fun v ↦ ⟨(E u₁ v, E u₂ v), (Finset.mem_filter.mp hE).2 v⟩, fun u v ↦ E u.1 v)
      invFun := fun ⟨f, r⟩ ↦
        ⟨fun u v ↦
          if h1 : u = u₁ then (f v).1.1
          else if h2 : u = u₂ then (f v).1.2
          else r ⟨u, h1, h2⟩ v,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ by
          simp only [↓reduceDIte, hne.symm]
          exact (f v).2⟩⟩
      left_inv := fun ⟨E, hE⟩ ↦ by
        ext u v
        by_cases h1 : u = u₁
        · subst h1; simp
        · by_cases h2 : u = u₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨f, r⟩ ↦ by
        ext v
        · simp
        · simp [hne.symm]
        · simp [v.2.1, v.2.2] }
  have hcard : S.card = Fintype.card { E : BipMatrix n // E ∈ S } := (Fintype.card_coe S).symm
  rw [hcard, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, hP, Fintype.card_fin]
  simp only [Rest, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hRestCard,
    ← pow_mul, mul_comm]

private lemma bad_isolated_left_card {n : ℕ} (u₀ : Fin n) :
    (Finset.univ.filter fun E : BipMatrix n ↦ ∀ v : Fin n, E u₀ v = false).card =
    2 ^ (n * (n - 1)) := by
  classical
  let S := Finset.univ.filter fun E : BipMatrix n ↦ ∀ v : Fin n, E u₀ v = false
  let Rest := { u : Fin n // u ≠ u₀ } → Fin n → Bool
  have hRestCard : Fintype.card { u : Fin n // u ≠ u₀ } = n - 1 := by
    have h1 : Fintype.card { u : Fin n // u ≠ u₀ } =
        ((Finset.univ : Finset (Fin n)) \ {u₀}).card := by
      rw [Fintype.card_subtype]; congr 1; ext u; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_singleton]
  let e : { E : BipMatrix n // E ∈ S } ≃ Rest :=
    { toFun := fun ⟨E, _⟩ u v ↦ E u.1 v
      invFun := fun r ↦
        ⟨fun u v ↦ if h : u = u₀ then false else r ⟨u, h⟩ v,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ by simp⟩⟩
      left_inv := fun ⟨E, hE⟩ ↦ by
        ext u v
        by_cases h : u = u₀
        · subst h; simp [(Finset.mem_filter.mp hE).2 v]
        · simp [h]
      right_inv := fun r ↦ by
        ext u v; simp [u.2] }
  have hcard : S.card = Fintype.card { E : BipMatrix n // E ∈ S } := (Fintype.card_coe S).symm
  rw [hcard, Fintype.card_congr e]
  simp only [Rest, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hRestCard,
    ← pow_mul]

private lemma union_bound_nat_ineq :
    ∀ n : ℕ, 26 ≤ n → 2 * (n * (n - 1) * 3 ^ n + 2 * n * 2 ^ n) ≤ 4 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) * k * 3 ^ (k + 1) ≤ 4 * (k * (k - 1) * 3 ^ k) := by
      have hk2 : 26 ≤ k := hk
      have hfactor : 3 * (k + 1) ≤ 4 * (k - 1) := by omega
      calc (k + 1) * k * 3 ^ (k + 1)
          = (3 * (k + 1)) * (k * 3 ^ k) := by ring
        _ ≤ (4 * (k - 1)) * (k * 3 ^ k) := Nat.mul_le_mul_right _ hfactor
        _ = 4 * (k * (k - 1) * 3 ^ k) := by ring
    have h2 : 2 * (k + 1) * 2 ^ (k + 1) ≤ 4 * (2 * k * 2 ^ k) := by
      have : k + 1 ≤ 2 * k := by omega
      calc 2 * (k + 1) * 2 ^ (k + 1)
          = 4 * ((k + 1) * 2 ^ k) := by ring
        _ ≤ 4 * ((2 * k) * 2 ^ k) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ this)
        _ = 4 * (2 * k * 2 ^ k) := by ring
    calc 2 * ((k + 1) * k * 3 ^ (k + 1) + 2 * (k + 1) * 2 ^ (k + 1))
        ≤ 2 * (4 * (k * (k - 1) * 3 ^ k) + 4 * (2 * k * 2 ^ k)) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add h1 h2)
      _ = 4 * (2 * (k * (k - 1) * 3 ^ k + 2 * k * 2 ^ k)) := by ring
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1) := by ring

/-- **Good bipartite graph counting bound (Theorem 2.2)**: for `n ≥ 26`, at least `2^(n² / 2)`
bipartite graphs on `n + n` vertices satisfy properties (1) and (2) (`IsGoodBip`). -/
theorem card_goodBip_ge {n : ℕ} (hn : 26 ≤ n) :
    2 ^ (n ^ 2 / 2) ≤ (Finset.univ.filter fun E : BipMatrix n ↦ IsGoodBip E).card := by
  classical
  let badL1 : Finset (BipMatrix n) :=
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).biUnion fun p ↦
      Finset.univ.filter fun E : BipMatrix n ↦ ∀ v : Fin n, ¬ (E p.1 v = true ∧ E p.2 v = true)
  let badR1 : Finset (BipMatrix n) :=
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).biUnion fun p ↦
      Finset.univ.filter fun E : BipMatrix n ↦ ∀ u : Fin n, ¬ (E u p.1 = true ∧ E u p.2 = true)
  let badL2 : Finset (BipMatrix n) :=
    Finset.univ.biUnion fun u : Fin n ↦
      Finset.univ.filter fun E : BipMatrix n ↦ ∀ v : Fin n, E u v = false
  let badR2 : Finset (BipMatrix n) :=
    Finset.univ.biUnion fun v : Fin n ↦
      Finset.univ.filter fun E : BipMatrix n ↦ ∀ u : Fin n, E u v = false
  let bad := (badL1 ∪ badR1) ∪ (badL2 ∪ badR2)
  let good := Finset.univ.filter fun E : BipMatrix n ↦ IsGoodBip E
  have hcover : (Finset.univ : Finset (BipMatrix n)) ⊆ good ∪ bad := by
    intro E _
    by_cases hg : IsGoodBip E
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
    · refine Finset.mem_union_right _ ?_
      unfold IsGoodBip at hg
      push Not at hg
      by_cases h1 : ∀ u₁ u₂ : Fin n, u₁ ≠ u₂ → ∃ v : Fin n, E u₁ v = true ∧ E u₂ v = true
      · by_cases h2 : ∀ v₁ v₂ : Fin n, v₁ ≠ v₂ → ∃ u : Fin n, E u v₁ = true ∧ E u v₂ = true
        · by_cases h3 : ∀ u : Fin n, ∃ v : Fin n, E u v = true
          · obtain ⟨v, hv⟩ := hg h1 h2 h3
            refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun u ↦ Bool.eq_false_iff.mpr (hv u)⟩⟩
          · push Not at h3
            obtain ⟨u, hu⟩ := h3
            refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
            refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun v ↦ Bool.eq_false_iff.mpr (hu v)⟩⟩
        · push Not at h2
          obtain ⟨v₁, v₂, hne, hno⟩ := h2
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Finset.mem_biUnion.mpr ⟨(v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ⟨ha, hb⟩ ↦ hno u ha hb⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨(v₂, v₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ⟨ha, hb⟩ ↦ hno u hb ha⟩⟩
      · push Not at h1
        obtain ⟨u₁, u₂, hne, hno⟩ := h1
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.mem_biUnion.mpr ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ⟨ha, hb⟩ ↦ hno v ha hb⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨(u₂, u₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ⟨ha, hb⟩ ↦ hno v hb ha⟩⟩
  have hpairs : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
    rw [← card_upperPair n, Fintype.card_subtype]
  have hbadL1 : badL1.card ≤ n.choose 2 * (3 ^ n * 2 ^ (n * (n - 2))) := by
    calc badL1.card
        ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            (Finset.univ.filter fun E : BipMatrix n ↦
              ∀ v : Fin n, ¬ (E p.1 v = true ∧ E p.2 v = true)).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            (3 ^ n * 2 ^ (n * (n - 2))) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          exact bad_common_neighbor_card p.1 p.2 (Finset.mem_filter.mp hp).2.ne
      _ = n.choose 2 * (3 ^ n * 2 ^ (n * (n - 2))) := by rw [Finset.sum_const, smul_eq_mul, hpairs]
  have htrans : ∀ (p : Fin n × Fin n), p.1 < p.2 →
      (Finset.univ.filter fun E : BipMatrix n ↦
        ∀ u : Fin n, ¬ (E u p.1 = true ∧ E u p.2 = true)).card =
      3 ^ n * 2 ^ (n * (n - 2)) := by
    intro p hp
    have hbi : (Finset.univ.filter fun E : BipMatrix n ↦
        ∀ u : Fin n, ¬ (E u p.1 = true ∧ E u p.2 = true)).card =
      (Finset.univ.filter fun E : BipMatrix n ↦
        ∀ v : Fin n, ¬ (E p.1 v = true ∧ E p.2 v = true)).card := by
      refine Finset.card_bij (fun E _ u v ↦ E v u) ?_ ?_ ?_
      · intro E hE
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
        exact hE
      · intro E₁ _ E₂ _ heq
        funext u v; exact congrFun (congrFun heq v) u
      · intro E hE
        refine ⟨fun u v ↦ E v u, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
        exact hE
    rw [hbi, bad_common_neighbor_card p.1 p.2 hp.ne]
  have hbadR1 : badR1.card ≤ n.choose 2 * (3 ^ n * 2 ^ (n * (n - 2))) := by
    calc badR1.card
        ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            (Finset.univ.filter fun E : BipMatrix n ↦
              ∀ u : Fin n, ¬ (E u p.1 = true ∧ E u p.2 = true)).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            (3 ^ n * 2 ^ (n * (n - 2))) :=
          Finset.sum_congr rfl fun p hp ↦ htrans p (Finset.mem_filter.mp hp).2
      _ = n.choose 2 * (3 ^ n * 2 ^ (n * (n - 2))) := by rw [Finset.sum_const, smul_eq_mul, hpairs]
  have hbadL2 : badL2.card ≤ n * 2 ^ (n * (n - 1)) := by
    calc badL2.card
        ≤ ∑ u : Fin n, (Finset.univ.filter fun E : BipMatrix n ↦ ∀ v : Fin n, E u v = false).card :=
          Finset.card_biUnion_le
      _ = ∑ _u : Fin n, 2 ^ (n * (n - 1)) :=
          Finset.sum_congr rfl fun u _ ↦ bad_isolated_left_card u
      _ = n * 2 ^ (n * (n - 1)) := by simp
  have hbadR2 : badR2.card ≤ n * 2 ^ (n * (n - 1)) := by
    calc badR2.card
        ≤ ∑ v : Fin n, (Finset.univ.filter fun E : BipMatrix n ↦ ∀ u : Fin n, E u v = false).card :=
          Finset.card_biUnion_le
      _ = ∑ _v : Fin n, 2 ^ (n * (n - 1)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hbi : (Finset.univ.filter fun E : BipMatrix n ↦ ∀ u : Fin n, E u v = false).card =
              (Finset.univ.filter fun E : BipMatrix n ↦ ∀ u : Fin n, E v u = false).card := by
            refine Finset.card_bij (fun E _ a b ↦ E b a) ?_ ?_ ?_
            · intro E hE; simp_all
            · intro E₁ _ E₂ _ heq; funext a b; exact congrFun (congrFun heq b) a
            · intro E hE; exact ⟨fun a b ↦ E b a, by simp_all, rfl⟩
          rw [hbi, bad_isolated_left_card v]
      _ = n * 2 ^ (n * (n - 1)) := by simp
  have hbad_le : bad.card ≤ 2 * (n.choose 2 * (3 ^ n * 2 ^ (n * (n - 2)))) +
      2 * (n * 2 ^ (n * (n - 1))) := by
    calc bad.card ≤ (badL1 ∪ badR1).card + (badL2 ∪ badR2).card := Finset.card_union_le _ _
      _ ≤ (badL1.card + badR1.card) + (badL2.card + badR2.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ _ := by omega
  have h2choose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hexp1 : 2 ^ (n * (n - 1)) = 2 ^ n * 2 ^ (n * (n - 2)) := by
    rw [← pow_add]
    congr 1
    have : n + n * (n - 2) = n * (n - 1) := by
      calc n + n * (n - 2) = n * (1 + (n - 2)) := by ring
        _ = n * (n - 1) := by congr 1; omega
    omega
  have hexp2 : 4 ^ n * 2 ^ (n * (n - 2)) = 2 ^ (n ^ 2) := by
    have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, ← pow_add]
    congr 1
    have : 2 * n + n * (n - 2) = n * n := by
      calc 2 * n + n * (n - 2) = n * (2 + (n - 2)) := by ring
        _ = n * n := by congr 1; omega
    rw [pow_two]; exact this
  have h2bad : 2 * bad.card ≤ 2 ^ (n ^ 2) := by
    have hineq := union_bound_nat_ineq n hn
    calc 2 * bad.card
        ≤ 2 * (2 * (n.choose 2 * (3 ^ n * 2 ^ (n * (n - 2)))) +
            2 * (n * 2 ^ (n * (n - 1)))) := Nat.mul_le_mul_left 2 hbad_le
      _ = 2 * (n * (n - 1) * 3 ^ n + 2 * n * 2 ^ n) * 2 ^ (n * (n - 2)) := by
          rw [hexp1]
          have : 2 * (n.choose 2 * (3 ^ n * 2 ^ (n * (n - 2)))) =
              n * (n - 1) * 3 ^ n * 2 ^ (n * (n - 2)) := by
            calc 2 * (n.choose 2 * (3 ^ n * 2 ^ (n * (n - 2))))
                = (2 * n.choose 2) * 3 ^ n * 2 ^ (n * (n - 2)) := by ring
              _ = n * (n - 1) * 3 ^ n * 2 ^ (n * (n - 2)) := by rw [h2choose]
          rw [this]; ring
      _ ≤ 4 ^ n * 2 ^ (n * (n - 2)) := Nat.mul_le_mul_right _ hineq
      _ = 2 ^ (n ^ 2) := hexp2
  have huniv : (Finset.univ : Finset (BipMatrix n)).card = 2 ^ (n ^ 2) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      pow_two, pow_mul]
  have hgb : 2 ^ (n ^ 2) ≤ good.card + bad.card := by
    rw [← huniv]
    exact (Finset.card_le_card hcover).trans (Finset.card_union_le good bad)
  have hhalf : 2 ^ (n ^ 2 / 2) ≤ 2 ^ (n ^ 2 - 1) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have : 2 ≤ n ^ 2 := by nlinarith
    omega
  have h2half : 2 * 2 ^ (n ^ 2 - 1) = 2 ^ (n ^ 2) := by
    have : 1 ≤ n ^ 2 := by nlinarith
    calc 2 * 2 ^ (n ^ 2 - 1) = 2 ^ (n ^ 2 - 1) * 2 := mul_comm _ _
      _ = 2 ^ (n ^ 2 - 1 + 1) := (pow_succ _ _).symm
      _ = 2 ^ (n ^ 2) := by congr 1; omega
  change 2 ^ (n ^ 2 / 2) ≤ good.card
  omega

/-- **Matoušek Proposition 3.3.1 (coordinate discretization bound)**: if every graph `E` in a
family `S` of good bipartite graphs embeds into `LinfSpace d` with distortion `D < 3`, then
`S.card ≤ (2 * M + 1) ^ (2 * n * d)` where `M` depends only on `D`. -/
theorem matousek_bip_linf_dim_lb {n d : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD1 : 1 ≤ D) (hD3 : D < 3)
    (S : Finset (BipMatrix n)) (hgood : ∀ E ∈ S, IsGoodBip E)
    (hemb : ∀ E (hES : E ∈ S),
      let _ := simpleGraphMetricSpace (bipGraph E) (bipGraph_connected hn (hgood E hES))
      ∃ f : Fin n ⊕ Fin n → LinfSpace d, HasDistortion f D) :
    let δ : ℝ := (3 - D) / 4
    let M : ℕ := ⌈6 * D / δ⌉₊ + 2
    S.card ≤ (2 * M + 1) ^ (2 * n * d) := by
  classical
  intro δ M
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let v₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, hn⟩
  -- For each `E ∈ S`, choose an embedding `f_E` shifted so `f_E v₀ = 0`, then discretize.
  have hchoose : ∀ E : { E : BipMatrix n // E ∈ S },
      let _ := simpleGraphMetricSpace (bipGraph E.1) (bipGraph_connected hn (hgood E.1 E.2))
      ∃ f : Fin n ⊕ Fin n → LinfSpace d, HasDistortion f D ∧ f v₀ = 0 := by
    intro ⟨E, hES⟩
    let _ := simpleGraphMetricSpace (bipGraph E) (bipGraph_connected hn (hgood E hES))
    obtain ⟨f, hf⟩ := hemb E hES
    refine ⟨fun x ↦ f x - f v₀, ?_, sub_self _⟩
    rw [hasDistortion_iff] at hf ⊢
    intro x y
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hf x y
  choose f hf hfv0 using hchoose
  -- Discretization map into `(Fin n ⊕ Fin n) → Fin d → Fin (2 * M + 1)`.
  let disc (E : { E : BipMatrix n // E ∈ S }) (x : Fin n ⊕ Fin n) (i : Fin d) : Fin (2 * M + 1) :=
    let q : ℤ := ⌊(f E x) i / δ⌋
    if h : 0 ≤ q + M ∧ q + M < 2 * M + 1 then ⟨(q + M).toNat, by omega⟩ else ⟨0, by omega⟩
  have hq_bounds : ∀ (E : { E : BipMatrix n // E ∈ S }) (x : Fin n ⊕ Fin n) (i : Fin d),
      -(M : ℤ) ≤ ⌊(f E x) i / δ⌋ ∧ ⌊(f E x) i / δ⌋ ≤ (M : ℤ) := by
    intro E x i
    let _ := simpleGraphMetricSpace (bipGraph E.1) (bipGraph_connected hn (hgood E.1 E.2))
    have hdiam : ((bipGraph E.1).dist x v₀ : ℝ) ≤ 3 := by
      have h1 := bipGraph_dist_eq_bipAugNoEdge hn (hgood E.1 E.2) x v₀
      rw [h1, bipAugNoEdge_dist hn (hgood E.1 E.2)]
      split_ifs <;> norm_num
    have hdist_le : dist (f E x) (f E v₀) ≤ 3 * D := by
      have h2 := ((hasDistortion_iff.mp (hf E)) x v₀).2
      rw [simpleGraphMetricSpace_dist] at h2
      nlinarith
    have habs : |(f E x) i| ≤ 3 * D := by
      have h3 := abs_sub_le_dist_linfSpace (f E x) (f E v₀) i
      rw [hfv0 E, PiLp.zero_apply, sub_zero] at h3
      rw [hfv0 E] at hdist_le
      exact h3.trans hdist_le
    have hdiv : |(f E x) i / δ| ≤ 3 * D / δ := by
      rw [abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right habs hδ.le
    have hM_ge : 3 * D / δ + 1 ≤ (M : ℝ) := by
      have hceil : 6 * D / δ ≤ (⌈6 * D / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h6 : 3 * D / δ ≤ 6 * D / δ := by
        rw [mul_div_assoc, mul_div_assoc]
        linarith [show 0 ≤ D / δ by positivity]
      have hMcast : (M : ℝ) = (⌈6 * D / δ⌉₊ : ℝ) + 2 := by dsimp [M]; push_cast; rfl
      linarith
    have hval_bounds := abs_le.mp hdiv
    constructor
    · refine Int.le_floor.mpr ?_
      have : ((-(M : ℤ) : ℤ) : ℝ) = -(M : ℝ) := by push_cast; rfl
      rw [this]; linarith
    · refine Int.le_of_lt_add_one (Int.floor_lt.mpr ?_)
      have : (((M : ℤ) + 1 : ℤ) : ℝ) = (M : ℝ) + 1 := by push_cast; rfl
      rw [this]; linarith
  have hinj : Function.Injective disc := by
    intro E₁ E₂ heq
    apply Subtype.ext
    funext u v
    -- Compare rounded coordinates on `Sum.inl u` and `Sum.inr v`.
    have hfloor_eq : ∀ (x : Fin n ⊕ Fin n) (i : Fin d),
        ⌊(f E₁ x) i / δ⌋ = ⌊(f E₂ x) i / δ⌋ := by
      intro x i
      have h1 := hq_bounds E₁ x i
      have h2 := hq_bounds E₂ x i
      have hcond1 : 0 ≤ ⌊(f E₁ x) i / δ⌋ + M ∧ ⌊(f E₁ x) i / δ⌋ + M < 2 * M + 1 := by omega
      have hcond2 : 0 ≤ ⌊(f E₂ x) i / δ⌋ + M ∧ ⌊(f E₂ x) i / δ⌋ + M < 2 * M + 1 := by omega
      have hd := congrFun (congrFun heq x) i
      dsimp only [disc] at hd
      simp only [hcond1, hcond2] at hd
      have hval : (⌊(f E₁ x) i / δ⌋ + M).toNat = (⌊(f E₂ x) i / δ⌋ + M).toNat :=
        congrArg Fin.val hd
      omega
    have hdiff_coord : ∀ i : Fin d,
        abs (|(f E₁ (Sum.inl u)) i - (f E₁ (Sum.inr v)) i| -
          |(f E₂ (Sum.inl u)) i - (f E₂ (Sum.inr v)) i|) < 2 * δ := by
      intro i
      have hclose : ∀ x : Fin n ⊕ Fin n, |(f E₁ x) i - (f E₂ x) i| < δ := by
        intro x
        have heqf := hfloor_eq x i
        have h1lo : (⌊(f E₁ x) i / δ⌋ : ℝ) ≤ (f E₁ x) i / δ := Int.floor_le _
        have h1hi : (f E₁ x) i / δ < (⌊(f E₁ x) i / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h2lo : (⌊(f E₂ x) i / δ⌋ : ℝ) ≤ (f E₂ x) i / δ := Int.floor_le _
        have h2hi : (f E₂ x) i / δ < (⌊(f E₂ x) i / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        rw [heqf] at h1lo h1hi
        have habs_div : |(f E₁ x) i / δ - (f E₂ x) i / δ| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at habs_div
        exact habs_div
      have h1 := hclose (Sum.inl u)
      have h2 := hclose (Sum.inr v)
      have htri : abs (|(f E₁ (Sum.inl u)) i - (f E₁ (Sum.inr v)) i| -
          |(f E₂ (Sum.inl u)) i - (f E₂ (Sum.inr v)) i|) ≤
          |((f E₁ (Sum.inl u)) i - (f E₁ (Sum.inr v)) i) -
            ((f E₂ (Sum.inl u)) i - (f E₂ (Sum.inr v)) i)| := abs_abs_sub_abs_le _ _
      have hrearr : ((f E₁ (Sum.inl u)) i - (f E₁ (Sum.inr v)) i) -
            ((f E₂ (Sum.inl u)) i - (f E₂ (Sum.inr v)) i) =
            ((f E₁ (Sum.inl u)) i - (f E₂ (Sum.inl u)) i) -
            ((f E₁ (Sum.inr v)) i - (f E₂ (Sum.inr v)) i) := by ring
      rw [hrearr] at htri
      have htri2 := abs_sub ((f E₁ (Sum.inl u)) i - (f E₂ (Sum.inl u)) i)
        ((f E₁ (Sum.inr v)) i - (f E₂ (Sum.inr v)) i)
      linarith
    by_contra hne
    have hcase : (E₁.1 u v = true ∧ E₂.1 u v = false) ∨ (E₁.1 u v = false ∧ E₂.1 u v = true) := by
      cases h1 : E₁.1 u v <;> cases h2 : E₂.1 u v <;> simp_all
    have haux : ∀ (A B : { E : BipMatrix n // E ∈ S }),
        A.1 u v = true → B.1 u v = false →
        (∀ i : Fin d, abs (|(f A (Sum.inl u)) i - (f A (Sum.inr v)) i| -
          |(f B (Sum.inl u)) i - (f B (Sum.inr v)) i|) < 2 * δ) → False := by
      intro A B hA hB hclose
      let _ := simpleGraphMetricSpace (bipGraph A.1) (bipGraph_connected hn (hgood A.1 A.2))
      have hdistA : (bipGraph A.1).dist (Sum.inl u) (Sum.inr v) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hA
      have hdistB : (bipGraph B.1).dist (Sum.inl u) (Sum.inr v) = 3 := by
        rw [bipGraph_dist_eq_bipAugNoEdge hn (hgood B.1 B.2),
          bipAugNoEdge_dist hn (hgood B.1 B.2)]
        have hne_uv : bipToAug (Sum.inl u) ≠ bipToAug (Sum.inr v) := by simp [bipToAug]
        have hnotadj : ¬ (bipAugNoEdge B.1).Adj (bipToAug (Sum.inl u)) (bipToAug (Sum.inr v)) := by
          simp [bipToAug, bipAugNoEdge, hB]
        have hnside : bipAugSide (bipToAug (Sum.inl u)) ≠ bipAugSide (bipToAug (Sum.inr v)) := by
          simp [bipToAug]
        simp [hne_uv, hnotadj, hnside]
      have hB_lb : 3 ≤ dist (f B (Sum.inl u)) (f B (Sum.inr v)) := by
        have h1 := ((@hasDistortion_iff _ _
          (simpleGraphMetricSpace (bipGraph B.1)
            (bipGraph_connected hn (hgood B.1 B.2))).toPseudoMetricSpace _ _ _).mp
          (hf B) (Sum.inl u) (Sum.inr v)).1
        rw [simpleGraphMetricSpace_dist, hdistB] at h1; exact_mod_cast h1
      have hd_pos : 0 < d := by
        by_contra hd0
        have hdeq : d = 0 := by omega
        subst hdeq
        rw [dist_linfSpace_eq_sup] at hB_lb
        simp at hB_lb
        linarith
      obtain ⟨i, hi⟩ := exists_coord_abs_sub_eq_dist_linfSpace hd_pos
        (f B (Sum.inl u)) (f B (Sum.inr v))
      have hA_ub : |(f A (Sum.inl u)) i - (f A (Sum.inr v)) i| ≤ D := by
        have h1 := ((hasDistortion_iff.mp (hf A)) (Sum.inl u) (Sum.inr v)).2
        rw [simpleGraphMetricSpace_dist, hdistA, Nat.cast_one, mul_one] at h1
        exact (abs_sub_le_dist_linfSpace _ _ i).trans h1
      have hcl := abs_lt.mp (hclose i)
      dsimp [δ] at hcl
      linarith
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact haux E₁ E₂ h1 h2 hdiff_coord
    · exact haux E₂ E₁ h2 h1 (fun i ↦ by rw [abs_sub_comm]; exact hdiff_coord i)
  calc S.card = Fintype.card { E : BipMatrix n // E ∈ S } := (Fintype.card_coe S).symm
    _ ≤ Fintype.card ((Fin n ⊕ Fin n) → Fin d → Fin (2 * M + 1)) :=
      Fintype.card_le_of_injective _ hinj
    _ = (2 * M + 1) ^ (2 * n * d) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin, ← pow_mul]
        congr 1; ring

/-- Clique embedding of `Fin m` into `{0, 1}^{Nat.clog 2 m}` with pairwise $\ell_\infty$-distance
`1` for all distinct pairs. -/
private def cliqueLinfEmbed (m : ℕ) (x : Fin m) : LinfSpace (Nat.clog 2 m) :=
  WithLp.toLp ⊤ fun i : Fin (Nat.clog 2 m) ↦ if x.val.testBit i.val then 1 else 0

private lemma cliqueLinfEmbed_dist {m : ℕ} (x y : Fin m) :
    dist (cliqueLinfEmbed m x) (cliqueLinfEmbed m y) = if x = y then 0 else 1 := by
  split_ifs with hxy
  · subst hxy; simp
  · apply le_antisymm
    · refine dist_linfSpace_le_of_forall _ _ zero_le_one fun i ↦ ?_
      dsimp only [cliqueLinfEmbed]
      split_ifs <;> norm_num
    · have hlt : x.val < 2 ^ Nat.clog 2 m :=
        lt_of_lt_of_le x.isLt (Nat.le_pow_clog (by norm_num) m)
      have hlt' : y.val < 2 ^ Nat.clog 2 m :=
        lt_of_lt_of_le y.isLt (Nat.le_pow_clog (by norm_num) m)
      have hne_val : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
      have hex : ∃ i < Nat.clog 2 m, x.val.testBit i ≠ y.val.testBit i := by
        by_contra hall
        push Not at hall
        apply hne_val
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < Nat.clog 2 m
        · exact hall i hi
        · have hge : Nat.clog 2 m ≤ i := not_lt.mp hi
          have hx0 : x.val < 2 ^ i := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hge)
          have hy0 : y.val < 2 ^ i := lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by norm_num) hge)
          rw [Nat.testBit_lt_two_pow hx0, Nat.testBit_lt_two_pow hy0]
      obtain ⟨i, hi, hbit⟩ := hex
      have hcoord := abs_sub_le_dist_linfSpace (cliqueLinfEmbed m x) (cliqueLinfEmbed m y) ⟨i, hi⟩
      have hval : |cliqueLinfEmbed m x ⟨i, hi⟩ - cliqueLinfEmbed m y ⟨i, hi⟩| = 1 := by
        dsimp only [cliqueLinfEmbed]
        cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;> simp_all
      linarith

/-- **Claim 2.3 (`clm:GeneralNoPriority`)**: for every `1 ≤ t < 3 / 2`, there exist `c > 0` and
`N₀` such that for all `n ≥ N₀` there is a good bipartite graph `E` whose augmented graph
`G' = bipAugNoEdge E` satisfies: every distortion-`t` embedding `f : BipAugVert n → LinfSpace D`
has at least `c * n` coordinates `i` with `f l i ≠ f r i`. -/
theorem clm_general_no_priority {t : ℝ} (ht1 : 1 ≤ t) (ht32 : t < 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∃ hN₀1 : 1 ≤ N₀, ∀ (n : ℕ) (hn : N₀ ≤ n),
      ∃ E : BipMatrix n, ∃ hE : IsGoodBip E,
        let _ := simpleGraphMetricSpace (bipAugNoEdge E)
          (bipAugNoEdge_connected (le_trans hN₀1 hn) hE)
        ∀ (D : ℕ) (f : BipAugVert n → LinfSpace D), HasDistortion f t →
          c * (n : ℝ) ≤
            ((Finset.univ.filter fun i : Fin D ↦
              f (Sum.inr (Sum.inr false)) i ≠ f (Sum.inr (Sum.inr true)) i).card : ℝ) := by
  classical
  have h2t1 : 1 ≤ 2 * t := by linarith
  have h2t3 : 2 * t < 3 := by linarith
  let δ : ℝ := (3 - 2 * t) / 4
  let M : ℕ := ⌈6 * (2 * t) / δ⌉₊ + 2
  let K : ℝ := Real.logb 2 ((2 * M + 1 : ℕ) : ℝ)
  have hM2 : 2 ≤ M := Nat.le_add_left 2 _
  have hKpos : 0 < K := by
    refine Real.logb_pos (by norm_num) ?_
    exact_mod_cast (show 1 < 2 * M + 1 by omega)
  let c₁ : ℝ := 1 / (6 * K)
  have hc₁ : 0 < c₁ := by positivity
  have hlog_small : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      3 * (Nat.clog 2 (2 * n) : ℝ) ≤ (c₁ / 2) * (n : ℝ) := by
    let B : ℕ := ⌈12 / c₁⌉₊ + 16
    refine ⟨B ^ 2 + 1, fun n hn ↦ ?_⟩
    set k := Nat.clog 2 (2 * n)
    have hpow_le : ∀ m ≥ 8, m ^ 2 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ r hr ih =>
        have hstep : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
        calc (r + 1) ^ 2 ≤ 2 * r ^ 2 := hstep
          _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
    by_cases hk : k ≤ 9
    · have hk_real : (k : ℝ) ≤ 9 := by exact_mod_cast hk
      have hB : 12 / c₁ ≤ (B : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_add_right _ _)
      have hB16 : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.le_add_left 16 _
      have hB2 : (B : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show B * B ≤ n by rw [← sq]; omega)
      have hc1n' : 54 ≤ c₁ * (n : ℝ) := by
        have h1 : 192 / c₁ ≤ (n : ℝ) := by
          have : 192 / c₁ = (12 / c₁) * 16 := by ring
          rw [this]; nlinarith
        have h2 : 192 ≤ (n : ℝ) * c₁ := (div_le_iff₀ hc₁).mp h1
        linarith
      linarith
    · have hk10 : 10 ≤ k := by omega
      have h2k : 2 ^ (k - 1) < 2 * n :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega : k - 1 < k)
      have hsq : (k - 1) ^ 2 ≤ 2 ^ (k - 1) := hpow_le (k - 1) (by omega)
      have hk_sq : k ^ 2 ≤ 4 * n := by
        have hk1 : k = (k - 1) + 1 := by omega
        have hstep : ((k - 1) + 1) ^ 2 ≤ 2 * (k - 1) ^ 2 := by nlinarith
        rw [hk1]; linarith
      have hB : 12 / c₁ ≤ (B : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_add_right _ _)
      have hk_le_n : (k : ℝ) ≤ 2 * (n : ℝ) / (B : ℝ) := by
        have hBn : (B : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (show B ^ 2 ≤ n by omega)
        have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
        rw [le_div_iff₀ hBpos]
        have hksq_r : (k : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hk_sq
        nlinarith [sq_nonneg ((k : ℝ) * (B : ℝ) - 2 * (n : ℝ))]
      have hinv : 1 / (B : ℝ) ≤ c₁ / 12 := by
        have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
        rw [div_le_div_iff₀ hBpos (by norm_num)]
        have := (div_le_iff₀ hc₁).mp hB
        linarith
      calc 3 * (k : ℝ) ≤ 3 * (2 * (n : ℝ) / (B : ℝ)) := by linarith
        _ = 6 * (n : ℝ) * (1 / (B : ℝ)) := by ring
        _ ≤ 6 * (n : ℝ) * (c₁ / 12) := by gcongr
        _ = (c₁ / 2) * (n : ℝ) := by ring
  obtain ⟨N₁, hN₁⟩ := hlog_small
  refine ⟨c₁ / 2, by positivity, max 26 N₁, by omega, fun n hn ↦ ?_⟩
  have hn26 : 26 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  -- Step 1: Existence of a good bipartite graph `E` requiring `d ≥ c₁ * n` for distortion `2t`.
  let goodSet := Finset.univ.filter fun E : BipMatrix n ↦ IsGoodBip E
  have hex_hard : ∃ E, ∃ hE : E ∈ goodSet,
      ∀ (d : ℕ) (g : Fin n ⊕ Fin n → LinfSpace d),
        let _ := simpleGraphMetricSpace (bipGraph E)
          (bipGraph_connected hn1 (Finset.mem_filter.mp hE).2)
        HasDistortion g (2 * t) → c₁ * (n : ℝ) ≤ (d : ℝ) := by
    by_contra hall
    push Not at hall
    let d₀ : ℕ := ⌊c₁ * (n : ℝ)⌋₊
    have hemb : ∀ E (hE : E ∈ goodSet),
        let _ := simpleGraphMetricSpace (bipGraph E)
          (bipGraph_connected hn1 (Finset.mem_filter.mp hE).2)
        ∃ g : Fin n ⊕ Fin n → LinfSpace d₀, HasDistortion g (2 * t) := by
      intro E hE
      let _ := simpleGraphMetricSpace (bipGraph E)
        (bipGraph_connected hn1 (Finset.mem_filter.mp hE).2)
      obtain ⟨d, g, hnot⟩ := hall E hE
      dsimp only at hnot
      push Not at hnot
      obtain ⟨hg, hd_lt⟩ := hnot
      have hd_le : d ≤ d₀ := Nat.le_floor hd_lt.le
      refine ⟨fun x ↦ WithLp.toLp ⊤ fun i : Fin d₀ ↦
        if h : i.val < d then g x ⟨i.val, h⟩ else 0, ?_⟩
      rw [hasDistortion_iff] at hg ⊢
      intro x y
      have hdist_eq : dist (WithLp.toLp ⊤ (fun i : Fin d₀ ↦
            if h : i.val < d then g x ⟨i.val, h⟩ else 0))
          (WithLp.toLp ⊤ (fun i : Fin d₀ ↦
            if h : i.val < d then g y ⟨i.val, h⟩ else 0)) = dist (g x) (g y) := by
        apply le_antisymm
        · refine dist_linfSpace_le_of_forall _ _ dist_nonneg fun i ↦ ?_
          dsimp only
          split_ifs with h
          · exact abs_sub_le_dist_linfSpace (g x) (g y) ⟨i.val, h⟩
          · simp [dist_nonneg]
        · refine dist_linfSpace_le_of_forall _ _ dist_nonneg fun i ↦ ?_
          have h1 := abs_sub_le_dist_linfSpace
            (WithLp.toLp ⊤ fun j : Fin d₀ ↦ if h : j.val < d then g x ⟨j.val, h⟩ else 0)
            (WithLp.toLp ⊤ fun j : Fin d₀ ↦ if h : j.val < d then g y ⟨j.val, h⟩ else 0)
            ⟨i.val, lt_of_lt_of_le i.isLt hd_le⟩
          simpa [i.isLt] using h1
      rw [hdist_eq]
      exact hg x y
    have hmat := matousek_bip_linf_dim_lb hn1 h2t1 h2t3 goodSet
      (fun E hE ↦ (Finset.mem_filter.mp hE).2) hemb
    have hgood_lb := card_goodBip_ge hn26
    have hcomb : 2 ^ (n ^ 2 / 2) ≤ (2 * M + 1) ^ (2 * n * d₀) := hgood_lb.trans hmat
    have hcomb_r : ((2 ^ (n ^ 2 / 2) : ℕ) : ℝ) ≤ (((2 * M + 1) ^ (2 * n * d₀) : ℕ) : ℝ) := by
      exact_mod_cast hcomb
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcomb_r
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_pow, Real.logb_pow] at hlog
    have hd0_le : (d₀ : ℝ) ≤ c₁ * (n : ℝ) := Nat.floor_le (by positivity)
    have hdiv_lb : ((n : ℝ) ^ 2) / 3 ≤ ((n ^ 2 / 2 : ℕ) : ℝ) := by
      have : 2 * (n ^ 2) ≤ 6 * (n ^ 2 / 2) := by
        have : 6 ≤ n ^ 2 := by nlinarith
        omega
      have : 2 * (n : ℝ) ^ 2 ≤ 6 * ((n ^ 2 / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hrhs : ((2 * n * d₀ : ℕ) : ℝ) * K ≤ (n : ℝ) ^ 2 / 3 := by
      have hcast : ((2 * n * d₀ : ℕ) : ℝ) = 2 * (n : ℝ) * (d₀ : ℝ) := by push_cast; ring
      rw [hcast]
      have hK_eq : 2 * c₁ * K = 1 / 3 := by dsimp [c₁]; field_simp; ring
      calc 2 * (n : ℝ) * (d₀ : ℝ) * K
          ≤ 2 * (n : ℝ) * (c₁ * (n : ℝ)) * K := by gcongr
        _ = (2 * c₁ * K) * (n : ℝ) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 / 3 := by rw [hK_eq]; ring
    -- Contradiction from `n^2 / 2 - 1 > n^2 / 3` for `n ≥ 26`.
    have hstrict : (n : ℝ) ^ 2 / 3 < ((n ^ 2 / 2 : ℕ) : ℝ) := by
      have : 2 * (n ^ 2) < 6 * (n ^ 2 / 2) := by
        have : 7 ≤ n ^ 2 := by nlinarith
        omega
      have : 2 * (n : ℝ) ^ 2 < 6 * ((n ^ 2 / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    linarith
  obtain ⟨E, hE_mem, hE_hard⟩ := hex_hard
  have hE : IsGoodBip E := (Finset.mem_filter.mp hE_mem).2
  refine ⟨E, hE, ?_⟩
  intro _ D f hf
  rw [hasDistortion_iff] at hf
  -- Step 2: Coordinates `I₃` where some distance-3 pair in `G` is satisfied.
  let I₃ : Finset (Fin D) := Finset.univ.filter fun i : Fin D ↦
    ∃ u v : Fin n, E u v = false ∧ 3 ≤ |f (Sum.inl u) i - f (Sum.inr (Sum.inl v)) i|
  -- Every `i ∈ I₃` must satisfy `f l i ≠ f r i`.
  have hsub : I₃ ⊆ Finset.univ.filter fun i : Fin D ↦
      f (Sum.inr (Sum.inr false)) i ≠ f (Sum.inr (Sum.inr true)) i := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    obtain ⟨u, v, huv, h3⟩ := hi.2
    have hdu : dist (f (Sum.inl u)) (f (Sum.inr (Sum.inr true))) ≤ t := by
      have h := (hf (Sum.inl u) (Sum.inr (Sum.inr true))).2
      have hadj : (bipAugNoEdge E).Adj (Sum.inl u) (Sum.inr (Sum.inr true)) := by
        simp [bipAugNoEdge]
      have hd1 : (bipAugNoEdge E).dist (Sum.inl u) (Sum.inr (Sum.inr true)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rw [simpleGraphMetricSpace_dist, hd1, Nat.cast_one, mul_one] at h; exact h
    have hdv : dist (f (Sum.inr (Sum.inl v))) (f (Sum.inr (Sum.inr false))) ≤ t := by
      have h := (hf (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr false))).2
      have hadj : (bipAugNoEdge E).Adj (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr false)) := by
        simp [bipAugNoEdge]
      have hd1 : (bipAugNoEdge E).dist (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr false)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rw [simpleGraphMetricSpace_dist, hd1, Nat.cast_one, mul_one] at h; exact h
    have hu_c : |f (Sum.inl u) i - f (Sum.inr (Sum.inr true)) i| ≤ t :=
      (abs_sub_le_dist_linfSpace _ _ i).trans hdu
    have hv_c : |f (Sum.inr (Sum.inl v)) i - f (Sum.inr (Sum.inr false)) i| ≤ t :=
      (abs_sub_le_dist_linfSpace _ _ i).trans hdv
    rw [heq] at hv_c
    have htri : |f (Sum.inl u) i - f (Sum.inr (Sum.inl v)) i| ≤
        |f (Sum.inl u) i - f (Sum.inr (Sum.inr true)) i| +
        |f (Sum.inr (Sum.inl v)) i - f (Sum.inr (Sum.inr true)) i| := by
      have := abs_sub_le (f (Sum.inl u) i) (f (Sum.inr (Sum.inr true)) i)
        (f (Sum.inr (Sum.inl v)) i)
      rwa [abs_sub_comm (f (Sum.inr (Sum.inr true)) i)] at this
    linarith
  -- Step 3: Build a distortion-`2t` embedding of `bipGraph E` using `I₃` plus `3 * clog 2 (2n)`
  -- coords.
  let cLog := Nat.clog 2 (2 * n)
  let eI₃ : Fin I₃.card ≃ { i : Fin D // i ∈ I₃ } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I₃)).symm
  let eAll : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin n))).trans
      (finSumFinEquiv.trans (finCongr (by ring)))
  let cLogN := Nat.clog 2 n
  have hclogN_le : cLogN ≤ cLog := Nat.clog_mono_right 2 (by omega)
  let dTot : ℕ := I₃.card + cLog + cLog + cLog
  let g : Fin n ⊕ Fin n → LinfSpace dTot := fun x ↦ WithLp.toLp ⊤ fun j : Fin dTot ↦
    if h1 : j.val < I₃.card then
      f (bipToAug x) (eI₃ ⟨j.val, h1⟩).1
    else if h2 : j.val < I₃.card + cLog then
      cliqueLinfEmbed (2 * n) (eAll x) ⟨j.val - I₃.card, by omega⟩
    else if h3 : j.val < I₃.card + cLog + cLog then
      match x with
      | Sum.inl u =>
        if h4 : j.val - (I₃.card + cLog) < cLogN then
          2 * (cliqueLinfEmbed n u ⟨j.val - (I₃.card + cLog), h4⟩) - 1
        else 0
      | Sum.inr _ => 0
    else
      match x with
      | Sum.inl _ => 0
      | Sum.inr v =>
        if h4 : j.val - (I₃.card + cLog + cLog) < cLogN then
          2 * (cliqueLinfEmbed n v ⟨j.val - (I₃.card + cLog + cLog), h4⟩) - 1
        else 0
  have hg_dist :
      let _ := simpleGraphMetricSpace (bipGraph E) (bipGraph_connected hn1 hE)
      HasDistortion g (2 * t) := by
    let _ := simpleGraphMetricSpace (bipGraph E) (bipGraph_connected hn1 hE)
    rw [hasDistortion_iff]
    intro x y
    rw [simpleGraphMetricSpace_dist]
    have hdeq : (bipGraph E).dist x y = (bipAugNoEdge E).dist (bipToAug x) (bipToAug y) :=
      bipGraph_dist_eq_bipAugNoEdge hn1 hE x y
    constructor
    · -- Lower bound: case split on distance `0, 1, 2, 3`.
      rw [hdeq, bipAugNoEdge_dist hn1 hE]
      split_ifs with hxy hadj hside
      · simp [dist_nonneg]
      · -- Distance 1: satisfied by the `cliqueLinfEmbed (2 * n)` block.
        have hxy' : x ≠ y := fun h ↦ hxy (by rw [h])
        have hcl := cliqueLinfEmbed_dist (eAll x) (eAll y)
        simp only [show eAll x ≠ eAll y from fun h ↦ hxy' (eAll.injective h), ↓reduceIte] at hcl
        have hcLog_pos : 0 < cLog := Nat.clog_pos (by norm_num) (by omega)
        obtain ⟨k, hk⟩ := exists_coord_abs_sub_eq_dist_linfSpace hcLog_pos
          (cliqueLinfEmbed (2 * n) (eAll x)) (cliqueLinfEmbed (2 * n) (eAll y))
        rw [hcl] at hk
        let j : Fin dTot := ⟨I₃.card + k.val, by omega⟩
        have hle := abs_sub_le_dist_linfSpace (g x) (g y) j
        have hgx : g x j = cliqueLinfEmbed (2 * n) (eAll x) k := by
          dsimp only [g, j]
          split_ifs <;> try omega
          exact congrArg (fun idx ↦ cliqueLinfEmbed (2 * n) (eAll x) idx)
            (Fin.ext (by dsimp only; omega))
        have hgy : g y j = cliqueLinfEmbed (2 * n) (eAll y) k := by
          dsimp only [g, j]
          split_ifs <;> try omega
          exact congrArg (fun idx ↦ cliqueLinfEmbed (2 * n) (eAll y) idx)
            (Fin.ext (by dsimp only; omega))
        rw [hgx, hgy, hk] at hle
        simpa using hle
      · -- Distance 2: both in `L` or both in `R`.
        have hxy' : x ≠ y := fun h ↦ hxy (by rw [h])
        have hcLogN_pos : 0 < cLogN := Nat.clog_pos (by norm_num) (by omega)
        rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
        · have hu : u₁ ≠ u₂ := fun h ↦ hxy' (by rw [h])
          have hcl := cliqueLinfEmbed_dist u₁ u₂
          simp only [hu, ↓reduceIte] at hcl
          obtain ⟨k, hk⟩ := exists_coord_abs_sub_eq_dist_linfSpace hcLogN_pos
            (cliqueLinfEmbed n u₁) (cliqueLinfEmbed n u₂)
          rw [hcl] at hk
          let j : Fin dTot := ⟨I₃.card + cLog + k.val, by omega⟩
          have hle := abs_sub_le_dist_linfSpace (g (Sum.inl u₁)) (g (Sum.inl u₂)) j
          have hgx : g (Sum.inl u₁) j = 2 * cliqueLinfEmbed n u₁ k - 1 := by
            dsimp only [g, j]
            split_ifs <;> try omega
            exact congrArg (fun idx ↦ 2 * cliqueLinfEmbed n u₁ idx - 1)
              (Fin.ext (by dsimp only; omega))
          have hgy : g (Sum.inl u₂) j = 2 * cliqueLinfEmbed n u₂ k - 1 := by
            dsimp only [g, j]
            split_ifs <;> try omega
            exact congrArg (fun idx ↦ 2 * cliqueLinfEmbed n u₂ idx - 1)
              (Fin.ext (by dsimp only; omega))
          rw [hgx, hgy] at hle
          have h2 : |(2 * cliqueLinfEmbed n u₁ k - 1) - (2 * cliqueLinfEmbed n u₂ k - 1)| = 2 := by
            have : (2 * cliqueLinfEmbed n u₁ k - 1) - (2 * cliqueLinfEmbed n u₂ k - 1) =
                2 * (cliqueLinfEmbed n u₁ k - cliqueLinfEmbed n u₂ k) := by ring
            rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hk, mul_one]
          rw [h2] at hle
          simpa using hle
        · simp [bipToAug] at hside
        · simp [bipToAug] at hside
        · have hv : v₁ ≠ v₂ := fun h ↦ hxy' (by rw [h])
          have hcl := cliqueLinfEmbed_dist v₁ v₂
          simp only [hv, ↓reduceIte] at hcl
          obtain ⟨k, hk⟩ := exists_coord_abs_sub_eq_dist_linfSpace hcLogN_pos
            (cliqueLinfEmbed n v₁) (cliqueLinfEmbed n v₂)
          rw [hcl] at hk
          let j : Fin dTot := ⟨I₃.card + cLog + cLog + k.val, by omega⟩
          have hle := abs_sub_le_dist_linfSpace (g (Sum.inr v₁)) (g (Sum.inr v₂)) j
          have hgx : g (Sum.inr v₁) j = 2 * cliqueLinfEmbed n v₁ k - 1 := by
            dsimp only [g, j]
            split_ifs <;> try omega
            exact congrArg (fun idx ↦ 2 * cliqueLinfEmbed n v₁ idx - 1)
              (Fin.ext (by dsimp only; omega))
          have hgy : g (Sum.inr v₂) j = 2 * cliqueLinfEmbed n v₂ k - 1 := by
            dsimp only [g, j]
            split_ifs <;> try omega
            exact congrArg (fun idx ↦ 2 * cliqueLinfEmbed n v₂ idx - 1)
              (Fin.ext (by dsimp only; omega))
          rw [hgx, hgy] at hle
          have h2 : |(2 * cliqueLinfEmbed n v₁ k - 1) - (2 * cliqueLinfEmbed n v₂ k - 1)| = 2 := by
            have : (2 * cliqueLinfEmbed n v₁ k - 1) - (2 * cliqueLinfEmbed n v₂ k - 1) =
                2 * (cliqueLinfEmbed n v₁ k - cliqueLinfEmbed n v₂ k) := by ring
            rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hk, mul_one]
          rw [h2] at hle
          simpa using hle
      · -- Distance 3: satisfied by some coordinate in `I₃`.
        have hflb : 3 ≤ dist (f (bipToAug x)) (f (bipToAug y)) := by
          have h := (hf (bipToAug x) (bipToAug y)).1
          rw [simpleGraphMetricSpace_dist, bipAugNoEdge_dist hn1 hE] at h
          simp only [hxy, hadj, hside, ↓reduceIte] at h
          exact_mod_cast h
        have hDpos : 0 < D := by
          by_contra hD0
          have hDeq : D = 0 := by omega
          subst hDeq
          rw [dist_linfSpace_eq_sup] at hflb
          simp at hflb; linarith
        obtain ⟨i, hi⟩ := exists_coord_abs_sub_eq_dist_linfSpace hDpos
          (f (bipToAug x)) (f (bipToAug y))
        rw [← hi] at hflb
        have hiI3 : i ∈ I₃ := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases x with u | v <;> rcases y with u' | v'
          · simp [bipToAug] at hside
          · exact ⟨u, v', Bool.eq_false_iff.mpr hadj, hflb⟩
          · refine ⟨u', v, Bool.eq_false_iff.mpr hadj, ?_⟩
            rwa [abs_sub_comm]
          · simp [bipToAug] at hside
        let idx := eI₃.symm ⟨i, hiI3⟩
        let j : Fin dTot := ⟨idx.val, by omega⟩
        have hle := abs_sub_le_dist_linfSpace (g x) (g y) j
        have hgx : g x j = f (bipToAug x) i := by
          dsimp only [g, j]
          simp only [idx.isLt, ↓reduceDIte]
          have : eI₃ ⟨idx.val, idx.isLt⟩ = ⟨i, hiI3⟩ := eI₃.apply_symm_apply _
          rw [this]
        have hgy : g y j = f (bipToAug y) i := by
          dsimp only [g, j]
          simp only [idx.isLt, ↓reduceDIte]
          have : eI₃ ⟨idx.val, idx.isLt⟩ = ⟨i, hiI3⟩ := eI₃.apply_symm_apply _
          rw [this]
        rw [hgx, hgy] at hle
        exact_mod_cast hflb.trans hle
    · -- Upper bound: every coordinate has expansion `≤ t ≤ 2 * t`.
      by_cases hxy : x = y
      · subst hxy; simp
      have hdist_ge1 : (1 : ℝ) ≤ ((bipGraph E).dist x y : ℝ) := by
        have hne0 : (bipGraph E).dist x y ≠ 0 := fun h0 ↦
          hxy ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
            (fun hnr ↦ hnr (bipGraph_connected hn1 hE x y)))
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
      refine dist_linfSpace_le_of_forall (g x) (g y) (by positivity) fun j ↦ ?_
      dsimp only [g]
      by_cases h1 : j.val < I₃.card
      · simp only [h1, ↓reduceDIte]
        have hle := abs_sub_le_dist_linfSpace (f (bipToAug x)) (f (bipToAug y)) (eI₃ ⟨j.val, h1⟩).1
        have h2' := (hf (bipToAug x) (bipToAug y)).2
        rw [simpleGraphMetricSpace_dist, ← hdeq] at h2'
        nlinarith
      · by_cases h2 : j.val < I₃.card + cLog
        · simp only [h1, h2, ↓reduceDIte]
          have hle := abs_sub_le_dist_linfSpace
            (cliqueLinfEmbed (2 * n) (eAll x)) (cliqueLinfEmbed (2 * n) (eAll y))
            ⟨j.val - I₃.card, by omega⟩
          rw [cliqueLinfEmbed_dist] at hle
          simp only [show eAll x ≠ eAll y from fun h ↦ hxy (eAll.injective h), ↓reduceIte] at hle
          nlinarith
        · by_cases h3 : j.val < I₃.card + cLog + cLog
          · simp only [h1, h2, h3, ↓reduceDIte]
            have hcoord_abs : ∀ (u : Fin n) (k : Fin cLogN),
                |2 * cliqueLinfEmbed n u k - 1| = 1 := by
              intro u k
              dsimp only [cliqueLinfEmbed]
              split_ifs <;> norm_num
            rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
            · by_cases h4 : j.val - (I₃.card + cLog) < cLogN
              · simp only [h4, ↓reduceDIte]
                have h2le : (2 : ℝ) ≤ ((bipGraph E).dist (Sum.inl u₁) (Sum.inl u₂) : ℝ) := by
                  rw [hdeq, bipAugNoEdge_dist hn1 hE]
                  have hne' : u₁ ≠ u₂ := fun h ↦ hxy (congrArg Sum.inl h)
                  have hna : ¬ (bipAugNoEdge E).Adj (Sum.inl u₁) (Sum.inl u₂) := by
                    simp [bipAugNoEdge]
                  simp [bipToAug, hne', hna]
                have htri := abs_sub (2 * cliqueLinfEmbed n u₁ ⟨j.val - (I₃.card + cLog), h4⟩ - 1)
                  (2 * cliqueLinfEmbed n u₂ ⟨j.val - (I₃.card + cLog), h4⟩ - 1)
                rw [hcoord_abs, hcoord_abs] at htri
                nlinarith
              · simp only [h4, ↓reduceDIte, sub_self, abs_zero]; positivity
            · by_cases h4 : j.val - (I₃.card + cLog) < cLogN
              · simp only [h4, ↓reduceDIte, sub_zero, hcoord_abs]; nlinarith
              · simp only [h4, ↓reduceDIte, sub_self, abs_zero]; positivity
            · by_cases h4 : j.val - (I₃.card + cLog) < cLogN
              · simp only [h4, ↓reduceDIte, zero_sub, abs_neg, hcoord_abs]; nlinarith
              · simp only [h4, ↓reduceDIte, sub_self, abs_zero]; positivity
            · simp only [sub_self, abs_zero]; positivity
          · simp only [h1, h2, h3, ↓reduceDIte]
            have hcoord_abs : ∀ (v : Fin n) (k : Fin cLogN),
                |2 * cliqueLinfEmbed n v k - 1| = 1 := by
              intro v k
              dsimp only [cliqueLinfEmbed]
              split_ifs <;> norm_num
            rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
            · simp only [sub_self, abs_zero]; positivity
            · by_cases h4 : j.val - (I₃.card + cLog + cLog) < cLogN
              · simp only [h4, ↓reduceDIte, zero_sub, abs_neg, hcoord_abs]; nlinarith
              · simp only [h4, ↓reduceDIte, sub_self, abs_zero]; positivity
            · by_cases h4 : j.val - (I₃.card + cLog + cLog) < cLogN
              · simp only [h4, ↓reduceDIte, sub_zero, hcoord_abs]; nlinarith
              · simp only [h4, ↓reduceDIte, sub_self, abs_zero]; positivity
            · by_cases h4 : j.val - (I₃.card + cLog + cLog) < cLogN
              · simp only [h4, ↓reduceDIte]
                have h2le : (2 : ℝ) ≤ ((bipGraph E).dist (Sum.inr v₁) (Sum.inr v₂) : ℝ) := by
                  rw [hdeq, bipAugNoEdge_dist hn1 hE]
                  have hne' : v₁ ≠ v₂ := fun h ↦ hxy (congrArg Sum.inr h)
                  have hna : ¬ (bipAugNoEdge E).Adj
                      (Sum.inr (Sum.inl v₁)) (Sum.inr (Sum.inl v₂)) := by
                    simp [bipAugNoEdge]
                  simp [bipToAug, hne', hna]
                have htri := abs_sub
                  (2 * cliqueLinfEmbed n v₁ ⟨j.val - (I₃.card + cLog + cLog), h4⟩ - 1)
                  (2 * cliqueLinfEmbed n v₂ ⟨j.val - (I₃.card + cLog + cLog), h4⟩ - 1)
                rw [hcoord_abs, hcoord_abs] at htri
                nlinarith
              · simp only [h4, ↓reduceDIte, sub_self, abs_zero]; positivity
  have hdTot_lb : c₁ * (n : ℝ) ≤ (dTot : ℝ) := hE_hard dTot g hg_dist
  have hlog_ub : 3 * (cLog : ℝ) ≤ (c₁ / 2) * (n : ℝ) := hN₁ n hnN1
  have hdTot_eq : (dTot : ℝ) = (I₃.card : ℝ) + 3 * (cLog : ℝ) := by
    dsimp [dTot]; push_cast; ring
  have hI3_lb : (c₁ / 2) * (n : ℝ) ≤ (I₃.card : ℝ) := by linarith
  have hcard_le : (I₃.card : ℝ) ≤
      ((Finset.univ.filter fun i : Fin D ↦
        f (Sum.inr (Sum.inr false)) i ≠ f (Sum.inr (Sum.inr true)) i).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hI3_lb.trans hcard_le

/-- **Theorem 2.2 (`thm:GeneralGraphPriorityEmbedding`)**: for any fixed `t < 3 / 2` and any
function `α : ℕ → ℕ`, there exists a finite connected unweighted graph (hence a finite metric
space) with a priority ordering `π` admitting no distortion-`t` embedding into $\ell_\infty$
(either `LinfSpace D` for any `D`, or `LinfSeq`) with prioritized dimension `α`. -/
theorem thm_general_graph_priority_embedding {t : ℝ} (ht : t < 3 / 2) (α : ℕ → ℕ) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (hconn : G.Connected) (π : Fin m ≃ Fin m),
      let _ := simpleGraphMetricSpace G hconn
      (∀ (D : ℕ) (f : Fin m → LinfSpace D), ¬ (HasDistortion f t ∧ HasPrioritizedDim f π α)) ∧
      (∀ (f : Fin m → LinfSeq), ¬ (HasDistortion f t ∧ HasPrioritizedDimLp f π α)) := by
  classical
  -- Reduce to `1 ≤ t` (if `t < 1`, even a 2-point graph has no distortion-`t` embedding).
  by_cases ht1 : 1 ≤ t
  · obtain ⟨c, hc, N₀, hN₀1, hN₀⟩ := clm_general_no_priority ht1 ht
    let n : ℕ := max N₀ (⌈((max (α 1) (α 2) : ℕ) + 1 : ℝ) / c⌉₊ + 1)
    have hnN0 : N₀ ≤ n := le_max_left _ _
    have hn1 : 1 ≤ n := le_trans hN₀1 hnN0
    obtain ⟨E, hE, hclaim⟩ := hN₀ n hnN0
    let _ : MetricSpace (BipAugVert n) :=
      simpleGraphMetricSpace (bipAugNoEdge E) (bipAugNoEdge_connected hn1 hE)
    -- Construct a bijection `e : Fin (2 * n + 2) ≃ BipAugVert n` placing `l` at 0 and `r` at 1.
    let e : Fin (2 * n + 2) ≃ BipAugVert n :=
      { toFun := fun i ↦
          if i.val = 0 then Sum.inr (Sum.inr false)
          else if i.val = 1 then Sum.inr (Sum.inr true)
          else if h : i.val < n + 2 then Sum.inl ⟨i.val - 2, by omega⟩
          else Sum.inr (Sum.inl ⟨i.val - (n + 2), by omega⟩)
        invFun := fun
          | Sum.inr (Sum.inr false) => ⟨0, by omega⟩
          | Sum.inr (Sum.inr true) => ⟨1, by omega⟩
          | Sum.inl u => ⟨u.val + 2, by omega⟩
          | Sum.inr (Sum.inl v) => ⟨v.val + (n + 2), by omega⟩
        left_inv := fun i ↦ by
          dsimp only
          split_ifs with h0 h1 h2
          · exact Fin.ext h0.symm
          · exact Fin.ext h1.symm
          · dsimp only; exact Fin.ext (by dsimp only; omega)
          · dsimp only; exact Fin.ext (by dsimp only; omega)
        right_inv := fun x ↦ by
          rcases x with u | v | (_ | _)
          · dsimp only
            have h0 : ¬ (u.val + 2 = 0) := by omega
            have h1 : ¬ (u.val + 2 = 1) := by omega
            have h2 : u.val + 2 < n + 2 := by omega
            simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
            exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
          · dsimp only
            have h0 : ¬ (v.val + (n + 2) = 0) := by omega
            have h1 : ¬ (v.val + (n + 2) = 1) := by omega
            have h2 : ¬ (v.val + (n + 2) < n + 2) := by omega
            simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
            exact congrArg (fun w ↦ Sum.inr (Sum.inl w)) (Fin.ext (by dsimp only; omega))
          · simp
          · simp }
    let G : SimpleGraph (Fin (2 * n + 2)) := (bipAugNoEdge E).comap e
    let hiso : G ≃g bipAugNoEdge E := SimpleGraph.Iso.comap e (bipAugNoEdge E)
    have hconn : G.Connected := hiso.connected_iff.mpr (bipAugNoEdge_connected hn1 hE)
    have he0 : e ⟨0, by omega⟩ = Sum.inr (Sum.inr false) := by simp [e]
    have he1 : e ⟨1, by omega⟩ = Sum.inr (Sum.inr true) := by simp [e]
    have hno_fin : ∀ (D : ℕ) (f : Fin (2 * n + 2) → LinfSpace D),
        let _ := simpleGraphMetricSpace G hconn
        ¬ (HasDistortion f t ∧ HasPrioritizedDim f (Equiv.refl _) α) := by
      intro D f _ ⟨hf_dist, hf_dim⟩
      rw [hasDistortion_iff] at hf_dist
      rw [hasPrioritizedDim_iff] at hf_dim
      let f' : BipAugVert n → LinfSpace D := fun x ↦ f (e.symm x)
      have hf'_dist :
          let _ := simpleGraphMetricSpace (bipAugNoEdge E) (bipAugNoEdge_connected hn1 hE)
          HasDistortion f' t := by
        intro _
        rw [hasDistortion_iff]
        intro x y
        have hdeq : G.dist (e.symm x) (e.symm y) = (bipAugNoEdge E).dist x y := by
          have h1 := hiso.dist_eq (e.symm x) (e.symm y)
          have h2 : hiso (e.symm x) = x := e.apply_symm_apply x
          have h3 : hiso (e.symm y) = y := e.apply_symm_apply y
          rw [h2, h3] at h1
          exact h1.symm
        have h := hf_dist (e.symm x) (e.symm y)
        rw [simpleGraphMetricSpace_dist, hdeq] at h
        rw [simpleGraphMetricSpace_dist]
        exact h
      have hlb := hclaim D f' hf'_dist
      have hsub : (Finset.univ.filter fun i : Fin D ↦
          f' (Sum.inr (Sum.inr false)) i ≠ f' (Sum.inr (Sum.inr true)) i) ⊆
          Finset.univ.filter fun i : Fin D ↦ i.val < max (α 1) (α 2) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hge' : max (α 1) (α 2) ≤ i.val := not_lt.mp hge
        have h0 : f' (Sum.inr (Sum.inr false)) i = 0 := by
          have h := hf_dim ⟨0, by omega⟩ i (le_trans (le_max_left _ _) hge')
          simpa [f', ← he0] using h
        have h1 : f' (Sum.inr (Sum.inr true)) i = 0 := by
          have h := hf_dim ⟨1, by omega⟩ i (le_trans (le_max_right _ _) hge')
          simpa [f', ← he1] using h
        exact hi.2 (h0.trans h1.symm)
      have hub : (Finset.univ.filter fun i : Fin D ↦ i.val < max (α 1) (α 2)).card ≤
          max (α 1) (α 2) := by
        have h1 : ((Finset.univ.filter fun i : Fin D ↦ i.val < max (α 1) (α 2)).image Fin.val) ⊆
            Finset.range (max (α 1) (α 2)) := by
          intro k hk
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        calc _ = ((Finset.univ.filter fun i : Fin D ↦ i.val < max (α 1)
          (α 2)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range (max (α 1) (α 2))).card := Finset.card_le_card h1
          _ = max (α 1) (α 2) := Finset.card_range _
      have hub_r : ((Finset.univ.filter fun i : Fin D ↦
          f' (Sum.inr (Sum.inr false)) i ≠ f' (Sum.inr (Sum.inr true)) i).card : ℝ) ≤
          (max (α 1) (α 2) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans hub
      have hcn : ((max (α 1) (α 2) : ℕ) + 1 : ℝ) ≤ c * (n : ℝ) := by
        have hceil : ((max (α 1) (α 2) : ℕ) + 1 : ℝ) / c ≤ (n : ℝ) := by
          have h1 : ⌈((max (α 1) (α 2) : ℕ) + 1 : ℝ) / c⌉₊ ≤ n :=
            le_trans (Nat.le_succ _) (le_max_right _ _)
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have hmul := (div_le_iff₀ hc).mp hceil
        linarith
      push_cast at hcn
      linarith
    refine ⟨2 * n + 2, G, hconn, Equiv.refl _, hno_fin, ?_⟩
    intro f ⟨hf_dist, hf_dim⟩
    obtain ⟨D, g, hgd, hg_dim⟩ := exists_piLp_of_hasPrioritizedDimLp hf_dim
    have hg_dist :
        let _ := simpleGraphMetricSpace G hconn
        HasDistortion g t := by
      let _ := simpleGraphMetricSpace G hconn
      rw [hasDistortion_iff] at hf_dist ⊢
      intro x y
      rw [hgd x y]
      exact hf_dist x y
    exact hno_fin D g ⟨hg_dist, hg_dim⟩
  · -- Case `t < 1`: already `K₂` has no distortion-`t` embedding.
    let G : SimpleGraph (Fin 2) := ⊤
    have hconn : G.Connected := SimpleGraph.connected_top
    have hd01 : G.dist (0 : Fin 2) (1 : Fin 2) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (by decide : G.Adj 0 1)
    refine ⟨2, G, hconn, Equiv.refl _, ?_, ?_⟩
    · intro D f ⟨hf, _⟩
      let _ := simpleGraphMetricSpace G hconn
      have h := (hasDistortion_iff.mp hf) 0 1
      rw [simpleGraphMetricSpace_dist, hd01, Nat.cast_one, mul_one] at h
      linarith
    · intro f ⟨hf, _⟩
      let _ := simpleGraphMetricSpace G hconn
      have h := (hasDistortion_iff.mp hf) 0 1
      rw [simpleGraphMetricSpace_dist, hd01, Nat.cast_one, mul_one] at h
      linarith

end Theorem22

end Papers.arxiv_1907_06857
