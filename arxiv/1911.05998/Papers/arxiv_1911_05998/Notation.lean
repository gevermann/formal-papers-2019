module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.MeynielExt
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Notation, Extremal Digraph Families, and Cyclic Subpath Calculus (`arXiv:1911.05998`)

Section 1–2 definitions, extremal digraph families, and cyclic subpath calculus for Samvel Kh.
Darbinyan, *Cycles of many lengths in digraphs with Meyniel-like condition* (`arXiv:1911.05998`):

1. **Graph properties and extremal families**:
   pancyclicity `IsPancyclic` (cycles of all lengths `3 ≤ m ≤ |V|`), `k`-strong connectivity
   `IsKStronglyConnected`, transitive tournaments `IsTransitiveTournament`, digraph isomorphism
   `IsIso` (`Nonempty (D.Iso E)`), the non-2-strong extremal digraph `twoCliqueJoinApex m n`
   representing `[(K_m ∪ K_n) + K_1]^*`, and the complete bipartite digraph
   `completeBipartiteDigraph a b := (_root_.completeBipartiteGraph (Fin a) (Fin b)).toDigraph`
   representing `K^*_{a, b}` together with its even-cycle construction, odd-cycle obstruction,
   and odd-cycle creation upon adding any arc inside the smaller partite set.
2. **Degree and reversal helpers**:
   singleton degree vanishing `degreeOn_singleton_eq_zero_iff`, indicator-sum expansion
   `degreeOn_eq_sum`, complete-set degree `IsCompleteOn.toFinset_degreeOn_eq`, double-adjacency
   saturation `adj_both_of_degreeOn_eq_two_mul_card`, and converse/isomorphism cycle transport.
3. **Cyclic indexing and subpaths**:
   cyclic vertex lookup `cycleGet`, closed cyclic subpath `cycleSubpath` (`C[x_a, x_b]`), and open
   cyclic interval `cycleOpenBetween` (`{x_{a+1}, ..., x_{b-1}}`), with partition and path
   structure APIs.

## Main declarations

- `Papers.arxiv_1911_05998.IsPancyclic`,
  `Papers.arxiv_1911_05998.IsKStronglyConnected`,
  `Papers.arxiv_1911_05998.IsTransitiveTournament`,
  `Papers.arxiv_1911_05998.IsIso`
- `Papers.arxiv_1911_05998.twoCliqueJoinApex`,
  `Papers.arxiv_1911_05998.completeBipartiteDigraph`,
  `Papers.arxiv_1911_05998.exists_isDirectedCycle_even_completeBipartiteDigraph`,
  `Papers.arxiv_1911_05998.not_exists_isDirectedCycle_odd_completeBipartiteDigraph`,
  `Papers.arxiv_1911_05998.exists_isDirectedCycle_odd_of_arc_in_left`
- `Papers.arxiv_1911_05998.cycleGet`,
  `Papers.arxiv_1911_05998.cycleSubpath`,
  `Papers.arxiv_1911_05998.cycleOpenBetween`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`):
  - Section 1 (`lines 65–135`): `IsPancyclic`, `twoCliqueJoinApex`, `IsTransitiveTournament`,
    `completeBipartiteDigraph`.
  - Section 2 (`lines 141–177`): `IsIso`, `IsKStronglyConnected`, `cycleGet`, `cycleSubpath`,
    `cycleOpenBetween`.
-/

@[expose] public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation SimpleGraph

/-! ### Section 1–2: Pancyclicity, `k`-Strong Connectivity, and Extremal Digraphs -/

section GraphProperties

variable {V : Type*}

/-- A finite digraph `D` of order `p` is *pancyclic* if it contains a directed cycle of every
length `m` with `3 ≤ m ≤ Fintype.card V`. -/
def IsPancyclic [Fintype V] (D : Digraph V) : Prop :=
  ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V → ∃ C : List V, D.IsDirectedCycle C ∧ C.length = m

lemma isPancyclic_def [Fintype V] (D : Digraph V) :
    IsPancyclic D =
      (∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V → ∃ C : List V, D.IsDirectedCycle C ∧ C.length = m) :=
  rfl

@[simp, grind =] theorem isPancyclic_iff [Fintype V] {D : Digraph V} :
    IsPancyclic D ↔
      ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V → ∃ C : List V, D.IsDirectedCycle C ∧ C.length = m :=
  .rfl

/-- A finite digraph `D` is *`k`-strongly connected* (`k ≥ 1`) if `|V| ≥ k + 1` and removing any
subset `S` of at most `k - 1` vertices leaves a strongly connected induced subdigraph. -/
def IsKStronglyConnected [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  k + 1 ≤ Fintype.card V ∧
    ∀ S : Finset V, #S ≤ k - 1 → (D.induce (S : Set V)ᶜ).IsStronglyConnected

lemma isKStronglyConnected_def [Fintype V] (D : Digraph V) (k : ℕ) :
    IsKStronglyConnected D k =
      (k + 1 ≤ Fintype.card V ∧
        ∀ S : Finset V, #S ≤ k - 1 → (D.induce (S : Set V)ᶜ).IsStronglyConnected) :=
  rfl

@[simp, grind =] theorem isKStronglyConnected_iff [Fintype V] {D : Digraph V} {k : ℕ} :
    IsKStronglyConnected D k ↔
      k + 1 ≤ Fintype.card V ∧
        ∀ S : Finset V, #S ≤ k - 1 → (D.induce (S : Set V)ᶜ).IsStronglyConnected :=
  .rfl

/-- `IsKStronglyConnected D 2` holds iff `3 ≤ |V|` and `D⟨V \ {v}⟩` is strongly connected for
every vertex `v : V`. -/
theorem isKStronglyConnected_two_iff [Fintype V] {D : Digraph V} :
    IsKStronglyConnected D 2 ↔
      3 ≤ Fintype.card V ∧ ∀ v : V, (D.induce ({v} : Set V)ᶜ).IsStronglyConnected := by
  classical
  rw [isKStronglyConnected_iff]
  refine ⟨fun ⟨h3, h⟩ ↦ ⟨h3, fun v ↦ ?_⟩, fun ⟨h3, h⟩ ↦ ⟨h3, fun S hS ↦ ?_⟩⟩
  · have h1 := h {v} (by simp)
    rwa [Finset.coe_singleton] at h1
  · rcases Finset.eq_empty_or_nonempty S with hS0 | ⟨v, hv⟩
    · intro a b
      have h2 : #({a.1, b.1} : Finset V) ≤ 2 := Finset.card_le_two
      have hpos : 0 < #(Finset.univ \ ({a.1, b.1} : Finset V)) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have hva : a.1 ∈ ({v} : Set V)ᶜ := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        exact Ne.symm hv.2.1
      have hvb : b.1 ∈ ({v} : Set V)ᶜ := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        exact Ne.symm hv.2.2
      have hr := h v ⟨a.1, hva⟩ ⟨b.1, hvb⟩
      have hlift : ∀ x y : ↑({v} : Set V)ᶜ,
          ReflTransGen (D.induce ({v} : Set V)ᶜ).Adj x y →
          ∀ hx : x.1 ∈ (S : Set V)ᶜ,
          ∀ hy : y.1 ∈ (S : Set V)ᶜ,
          ReflTransGen (D.induce (S : Set V)ᶜ).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y hxy; induction hxy with
        | refl => intro _ _; exact .refl
        | @tail z w _ hzw ih =>
          intro hx hw
          have hz : z.1 ∈ (S : Set V)ᶜ := by simp [hS0]
          exact (ih hx hz).tail
            (Digraph.induce_adj.mpr ((@Digraph.induce_adj V D ({v} : Set V)ᶜ z w).mp hzw))
      exact hlift ⟨a.1, hva⟩ ⟨b.1, hvb⟩ hr a.2 b.2
    · have hsub := Finset.card_le_one.mp (by omega : #S ≤ 1)
      have hSv : S = {v} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hv, fun w hw ↦ hsub w hw v hv⟩
      subst hSv; have hv' := h v; rwa [Finset.coe_singleton]

/-- A digraph `D` is a *transitive tournament* if it is a tournament whose adjacency relation is
transitive. -/
def IsTransitiveTournament (D : Digraph V) : Prop :=
  D.IsTournament ∧ IsTrans V D.Adj

lemma isTransitiveTournament_def (D : Digraph V) :
    IsTransitiveTournament D = (D.IsTournament ∧ IsTrans V D.Adj) := rfl

@[simp, grind =] theorem isTransitiveTournament_iff {D : Digraph V} :
    IsTransitiveTournament D ↔ D.IsTournament ∧ IsTrans V D.Adj := .rfl

/-- Two digraphs `D` and `E` are isomorphic (`Nonempty (D.Iso E)`). -/
def IsIso {W : Type*} (D : Digraph V) (E : Digraph W) : Prop := Nonempty (D.Iso E)

lemma isIso_def {W : Type*} (D : Digraph V) (E : Digraph W) : IsIso D E = Nonempty (D.Iso E) := rfl

@[simp, grind =] theorem isIso_iff {W : Type*} {D : Digraph V} {E : Digraph W} :
    IsIso D E ↔ Nonempty (D.Iso E) := .rfl

/-- Symmetric join of two disjoint complete digraphs with a single universal apex:
`[(K_m ∪ K_n) + K_1]^*` on `(Fin m ⊕ Fin n) ⊕ Unit`. -/
def twoCliqueJoinApex (m n : ℕ) : Digraph ((Fin m ⊕ Fin n) ⊕ Unit) where
  Adj u v := u ≠ v ∧ match u, v with
    | .inr _, _ => True
    | _, .inr _ => True
    | .inl (.inl _), .inl (.inl _) => True
    | .inl (.inr _), .inl (.inr _) => True
    | _, _ => False

lemma twoCliqueJoinApex_def (m n : ℕ) :
    twoCliqueJoinApex m n =
      ⟨fun u v ↦ u ≠ v ∧ match u, v with
        | .inr _, _ => True
        | _, .inr _ => True
        | .inl (.inl _), .inl (.inl _) => True
        | .inl (.inr _), .inl (.inr _) => True
        | _, _ => False⟩ := rfl

@[simp, grind =] theorem twoCliqueJoinApex_adj (m n : ℕ) (u v : (Fin m ⊕ Fin n) ⊕ Unit) :
    (twoCliqueJoinApex m n).Adj u v ↔
      u ≠ v ∧ match u, v with
        | .inr _, _ => True
        | _, .inr _ => True
        | .inl (.inl _), .inl (.inl _) => True
        | .inl (.inr _), .inl (.inr _) => True
        | _, _ => False := .rfl

/-- `twoCliqueJoinApex m n` is loopless. -/
theorem isLoopless_twoCliqueJoinApex (m n : ℕ) : (twoCliqueJoinApex m n).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- `twoCliqueJoinApex m n` is symmetric. -/
theorem isSymmetric_twoCliqueJoinApex (m n : ℕ) : (twoCliqueJoinApex m n).IsSymmetric := by
  rintro ((a | a) | _) ((b | b) | _) ⟨hne, hadj⟩ <;> exact ⟨hne.symm, hadj⟩

/-- Whenever `1 ≤ m` and `1 ≤ n`, `twoCliqueJoinApex m n` is not 2-strongly connected because
deleting the apex `.inr ()` disconnects `.inl (.inl 0)` from `.inl (.inr 0)`. -/
theorem not_isKStronglyConnected_two_twoCliqueJoinApex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ IsKStronglyConnected (twoCliqueJoinApex m n) 2 := by
  rw [isKStronglyConnected_two_iff]; rintro ⟨_, h2⟩
  let S : Set ((Fin m ⊕ Fin n) ⊕ Unit) := {(.inr () : (Fin m ⊕ Fin n) ⊕ Unit)}
  let u : (Sᶜ : Set _) := ⟨.inl (.inl ⟨0, hm⟩), by simp [S]⟩
  let v : (Sᶜ : Set _) := ⟨.inl (.inr ⟨0, hn⟩), by simp [S]⟩
  have hreach : ∀ w : (Sᶜ : Set _),
      ReflTransGen ((twoCliqueJoinApex m n).induce Sᶜ).Adj u w →
      ∃ i : Fin m, w.1 = .inl (.inl i) := by
    intro w hr; induction hr with
    | refl => exact ⟨⟨0, hm⟩, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨i, hi⟩ := ih
      rcases z with ⟨((j | j) | _), hz⟩
      · exact ⟨j, rfl⟩
      · have hadj : (twoCliqueJoinApex m n).Adj (.inl (.inl i)) (.inl (.inr j)) := by
          simpa [hi] using Digraph.induce_adj.mp hyz
        simp at hadj
      · exact absurd rfl hz
  obtain ⟨i, hi⟩ := hreach v (h2 (.inr ()) u v)
  change (Sum.inl (Sum.inr ⟨0, hn⟩) : (Fin m ⊕ Fin n) ⊕ Unit) = Sum.inl (Sum.inl i) at hi
  cases hi

/-- Complete bipartite digraph `K^*_{a, b}` on `Fin a ⊕ Fin b`, obtained by orienting every edge
of `_root_.completeBipartiteGraph (Fin a) (Fin b)` in both directions. -/
def completeBipartiteDigraph (a b : ℕ) : Digraph (Fin a ⊕ Fin b) :=
  (_root_.completeBipartiteGraph (Fin a) (Fin b)).toDigraph

lemma completeBipartiteDigraph_def (a b : ℕ) :
    completeBipartiteDigraph a b = (_root_.completeBipartiteGraph (Fin a) (Fin b)).toDigraph := rfl

@[simp, grind =] theorem completeBipartiteDigraph_adj (a b : ℕ) (u v : Fin a ⊕ Fin b) :
    (completeBipartiteDigraph a b).Adj u v ↔
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  simp [completeBipartiteDigraph, SimpleGraph.toDigraph_adj, _root_.completeBipartiteGraph_adj]

/-- `completeBipartiteDigraph a b` is loopless. -/
theorem isLoopless_completeBipartiteDigraph (a b : ℕ) :
    (completeBipartiteDigraph a b).IsLoopless := by
  intro u; cases u <;> simp

/-- `completeBipartiteDigraph a b` is symmetric. -/
theorem isSymmetric_completeBipartiteDigraph (a b : ℕ) :
    (completeBipartiteDigraph a b).IsSymmetric := by
  intro u v; cases u <;> cases v <;> simp

private def altBipList {a b : ℕ} : (k : ℕ) → (ℕ → Fin a) → (ℕ → Fin b) →
    List (Fin a ⊕ Fin b)
  | 0, _, _ => []
  | k + 1, x, y => .inl (x 0) :: .inr (y 0) ::
      altBipList k (fun i ↦ x (i + 1)) (fun i ↦ y (i + 1))

private lemma altBipList_length {a b : ℕ} : ∀ (k : ℕ) (x : ℕ → Fin a) (y : ℕ → Fin b),
    (altBipList k x y).length = 2 * k
  | 0, _, _ => rfl
  | k + 1, x, y => by simp [altBipList, altBipList_length k]; omega

private lemma mem_altBipList {a b : ℕ} : ∀ {k : ℕ} {x : ℕ → Fin a} {y : ℕ → Fin b}
    {w : Fin a ⊕ Fin b}, w ∈ altBipList k x y →
    (∃ i < k, w = .inl (x i)) ∨ (∃ i < k, w = .inr (y i))
  | 0, _, _, _, hw => by simp [altBipList] at hw
  | k + 1, x, y, w, hw => by
    simp only [altBipList, List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · exact .inl ⟨0, Nat.succ_pos k, rfl⟩
    · exact .inr ⟨0, Nat.succ_pos k, rfl⟩
    · rcases mem_altBipList hw with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact .inl ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
      · exact .inr ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩

private lemma altBipList_nodup {a b : ℕ} : ∀ {k : ℕ} {x : ℕ → Fin a} {y : ℕ → Fin b},
    Set.InjOn x (Set.Iio k) → Set.InjOn y (Set.Iio k) → (altBipList k x y).Nodup
  | 0, _, _, _, _ => List.nodup_nil
  | k + 1, x, y, hx, hy => by
    have hx' : Set.InjOn (fun i ↦ x (i + 1)) (Set.Iio k) := fun i hi j hj hEq ↦
      Nat.succ.inj (hx (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hEq)
    have hy' : Set.InjOn (fun i ↦ y (i + 1)) (Set.Iio k) := fun i hi j hj hEq ↦
      Nat.succ.inj (hy (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hEq)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, altBipList_nodup hx' hy'⟩⟩
    · intro hmem; simp only [List.mem_cons] at hmem
      rcases hmem with h0 | hmem
      · cases h0
      · rcases mem_altBipList hmem with ⟨i, hi, hEq⟩ | ⟨i, _, hEq⟩
        · exact absurd (hx (Nat.succ_pos k) (Nat.succ_lt_succ hi) (Sum.inl.inj hEq))
            (Nat.succ_ne_zero i).symm
        · cases hEq
    · intro hmem
      rcases mem_altBipList hmem with ⟨_, _, hEq⟩ | ⟨i, hi, hEq⟩
      · cases hEq
      · exact absurd (hy (Nat.succ_pos k) (Nat.succ_lt_succ hi) (Sum.inr.inj hEq))
          (Nat.succ_ne_zero i).symm

private lemma altBipList_isChain {a b : ℕ} : ∀ (k : ℕ) (x : ℕ → Fin a) (y : ℕ → Fin b),
    (altBipList k x y).IsChain (completeBipartiteDigraph a b).Adj
  | 0, _, _ => List.isChain_nil
  | 1, x, y => List.isChain_cons_cons.mpr ⟨by simp, List.isChain_singleton _⟩
  | k + 2, x, y => List.isChain_cons_cons.mpr ⟨by simp, List.isChain_cons_cons.mpr ⟨by simp,
      altBipList_isChain (k + 1) (fun i ↦ x (i + 1)) (fun i ↦ y (i + 1))⟩⟩

private lemma altBipList_head_getLast {a b : ℕ} :
    ∀ {k : ℕ} (_hk : 1 ≤ k) (x : ℕ → Fin a) (y : ℕ → Fin b),
    ∃ hne : altBipList k x y ≠ [],
      (altBipList k x y).head hne = .inl (x 0) ∧
      (altBipList k x y).getLast hne = .inr (y (k - 1))
  | 0, hk, _, _ => by omega
  | 1, _, x, y => ⟨by simp [altBipList], rfl, rfl⟩
  | k + 2, _, x, y => by
    obtain ⟨hne', _, hgl⟩ := altBipList_head_getLast (k := k + 1) (by omega)
      (fun i ↦ x (i + 1)) (fun i ↦ y (i + 1))
    refine ⟨by simp [altBipList], rfl, ?_⟩
    change (.inl (x 0) :: .inr (y 0) ::
      altBipList (k + 1) (fun i ↦ x (i + 1)) (fun i ↦ y (i + 1))).getLast _ = _
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne', hgl]
    congr 2

/-- For every even `r` with `2 ≤ r` and `r ≤ 2 * min a b`, `completeBipartiteDigraph a b`
contains a directed cycle of length `r`. -/
theorem exists_isDirectedCycle_even_completeBipartiteDigraph {a b r : ℕ}
    (hr2 : 2 ≤ r) (heven : Even r) (hrab : r ≤ 2 * min a b) :
    ∃ C : List (Fin a ⊕ Fin b),
      (completeBipartiteDigraph a b).IsDirectedCycle C ∧ C.length = r := by
  obtain ⟨k, rfl⟩ := heven
  have hk1 : 1 ≤ k := by omega
  have hka : k ≤ a := by omega
  have hkb : k ≤ b := by omega
  let x : ℕ → Fin a := fun i ↦ ⟨i % a, Nat.mod_lt _ (by omega)⟩
  let y : ℕ → Fin b := fun i ↦ ⟨i % b, Nat.mod_lt _ (by omega)⟩
  have hx : Set.InjOn x (Set.Iio k) := fun i hi j hj hEq ↦ by
    have hv := Fin.mk.inj hEq; change i % a = j % a at hv
    rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hka), Nat.mod_eq_of_lt (lt_of_lt_of_le hj hka)] at hv
  have hy : Set.InjOn y (Set.Iio k) := fun i hi j hj hEq ↦ by
    have hv := Fin.mk.inj hEq; change i % b = j % b at hv
    rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hkb), Nat.mod_eq_of_lt (lt_of_lt_of_le hj hkb)] at hv
  obtain ⟨hne, hhd, hgl⟩ := altBipList_head_getLast hk1 x y
  refine ⟨altBipList k x y,
    ⟨hne, altBipList_nodup hx hy, altBipList_isChain k x y, ?_⟩,
    by rw [altBipList_length]; omega⟩
  rw [hgl, hhd]; simp

/-- `completeBipartiteDigraph a b` contains no odd-length directed cycle. -/
theorem not_exists_isDirectedCycle_odd_completeBipartiteDigraph {a b r : ℕ} (hodd : Odd r) :
    ¬ ∃ C : List (Fin a ⊕ Fin b),
      (completeBipartiteDigraph a b).IsDirectedCycle C ∧ C.length = r := by
  rintro ⟨C, hC, rfl⟩
  have hpos := hC.isDirectedPath.length_pos
  have hflip : ∀ (i : ℕ) (hi : i < C.length),
      (C[i]'hi).isLeft =
        if i % 2 = 0 then (C[0]'hpos).isLeft else !(C[0]'hpos).isLeft := by
    intro i hi; induction i with
    | zero => simp
    | succ m ih =>
      have hadj := List.isChain_iff_getElem.mp hC.isChain m hi
      simp only [completeBipartiteDigraph_adj] at hadj
      have ihm := ih (by omega)
      by_cases hm2 : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm2, hm1, ↓reduceIte] at ihm ⊢
        rcases h1 : C[m]'(by omega) with u | u <;> rcases h2 : C[m + 1]'hi with v | v <;>
          simp_all
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm2, hm1, ↓reduceIte] at ihm ⊢
        rcases h1 : C[m]'(by omega) with u | u <;> rcases h2 : C[m + 1]'hi with v | v <;>
          simp_all
  have hlast_adj := hC.adj_getLast_head
  rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hlast_adj
  obtain ⟨k, hk⟩ := hodd
  have hmod : (C.length - 1) % 2 = 0 := by omega
  have hfl : (C[C.length - 1]'(by omega)).isLeft = (C[0]'hpos).isLeft := by
    simpa [hmod] using hflip (C.length - 1) (by omega)
  rcases h0 : C[0]'hpos with u | u <;>
    rcases hl : C[C.length - 1]'(by omega) with v | v
  · rw [h0, hl] at hlast_adj; simp at hlast_adj
  · rw [h0, hl] at hfl; simp at hfl
  · rw [h0, hl] at hfl; simp at hfl
  · rw [h0, hl] at hlast_adj; simp at hlast_adj

/-- Adding any arc `(inl u, inl v)` (`u ≠ v`) inside the smaller partite set of `K^*_{n, n+1}`
creates directed cycles of every odd length `r` with `3 ≤ r ≤ 2 * n - 1`. -/
theorem exists_isDirectedCycle_odd_of_arc_in_left {n : ℕ} {D : Digraph (Fin n ⊕ Fin (n + 1))}
    (hsub : completeBipartiteDigraph n (n + 1) ≤ D) {u v : Fin n} (huv : u ≠ v)
    (hadj : D.Adj (.inl u) (.inl v)) {r : ℕ} (hr3 : 3 ≤ r) (hrub : r ≤ 2 * n - 1) (hodd : Odd r) :
    ∃ C : List (Fin n ⊕ Fin (n + 1)), D.IsDirectedCycle C ∧ C.length = r := by
  classical
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n - 1 := by omega
  let S : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hScard : #S = n - 2 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hn2 : 2 ≤ n := by have h := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩; simp at h; omega
  obtain ⟨T, hTS, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := S) (n := k - 1) (by rw [hScard]; omega)
  let eT : Fin (k - 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let x : ℕ → Fin n := fun i ↦
    if i = 0 then v else if hi : i - 1 < k - 1 then (eT ⟨i - 1, hi⟩).1 else v
  have hx0 : x 0 = v := by simp [x]
  have hxu : ∀ i < k, x i ≠ u := by
    intro i hi; dsimp [x]; split_ifs with h0 hi'
    · exact huv.symm
    · have hmem := hTS (eT ⟨i - 1, hi'⟩).2
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
    · omega
  have hxinj : Set.InjOn x (Set.Iio k) := by
    intro i hi j hj hEq
    have hi_lt : i < k := hi
    have hj_lt : j < k := hj
    by_cases h0i : i = 0 <;> by_cases h0j : j = 0
    · exact h0i.trans h0j.symm
    · have hj1 : j - 1 < k - 1 := by omega
      have hxi : x i = v := by simp [x, h0i]
      have hxj : x j = (eT ⟨j - 1, hj1⟩).1 := by simp [x, h0j, hj1]
      rw [hxi, hxj] at hEq
      have hmem := hTS (eT ⟨j - 1, hj1⟩).2
      exact absurd hEq.symm (Finset.mem_erase.mp hmem).1
    · have hi1 : i - 1 < k - 1 := by omega
      have hxi : x i = (eT ⟨i - 1, hi1⟩).1 := by simp [x, h0i, hi1]
      have hxj : x j = v := by simp [x, h0j]
      rw [hxi, hxj] at hEq
      have hmem := hTS (eT ⟨i - 1, hi1⟩).2
      exact absurd hEq (Finset.mem_erase.mp hmem).1
    · have hi1 : i - 1 < k - 1 := by omega
      have hj1 : j - 1 < k - 1 := by omega
      have hxi : x i = (eT ⟨i - 1, hi1⟩).1 := by simp [x, h0i, hi1]
      have hxj : x j = (eT ⟨j - 1, hj1⟩).1 := by simp [x, h0j, hj1]
      rw [hxi, hxj] at hEq
      have := Fin.mk.inj (eT.injective (Subtype.ext hEq))
      omega
  let y : ℕ → Fin (n + 1) := fun i ↦ ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hyinj : Set.InjOn y (Set.Iio k) := fun i hi j hj hEq ↦ by
    have hv := Fin.mk.inj hEq; change i % (n + 1) = j % (n + 1) at hv
    have hi' : i < n + 1 := by have : i < k := hi; omega
    have hj' : j < n + 1 := by have : j < k := hj; omega
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hv
  let P := altBipList k x y
  obtain ⟨hneP, hhdP, hglP⟩ := altBipList_head_getLast hk1 x y
  have hu_not_P : (.inl u : Fin n ⊕ Fin (n + 1)) ∉ P := by
    intro hmem
    rcases mem_altBipList hmem with ⟨i, hi, hEq⟩ | ⟨_, _, hEq⟩
    · exact hxu i hi (Sum.inl.inj hEq).symm
    · cases hEq
  refine ⟨.inl u :: P, ⟨List.cons_ne_nil _ _,
    List.nodup_cons.mpr ⟨hu_not_P, altBipList_nodup hxinj hyinj⟩, ?_, ?_⟩,
    by simp [P, altBipList_length]⟩
  · rcases hPeq : P with _ | ⟨p₀, ps⟩
    · exact absurd hPeq hneP
    · have hp₀ : p₀ = .inl v := by rw [← hx0, ← hhdP]; simp [P, hPeq]
      exact List.isChain_cons_cons.mpr
        ⟨hp₀ ▸ hadj, hPeq ▸ ((altBipList_isChain k x y).imp fun _ _ h ↦ hsub h)⟩
  · rw [List.getLast_cons hneP, hglP]; exact hsub (by simp)

/-- Adding any arc `(inr u, inr v)` (`u ≠ v`) inside the larger partite set of `K^*_{n, n+1}`
creates directed cycles of every odd length `r` with `3 ≤ r ≤ 2 * n + 1`. -/
theorem exists_isDirectedCycle_odd_of_arc_in_right {n : ℕ} {D : Digraph (Fin n ⊕ Fin (n + 1))}
    (hsub : completeBipartiteDigraph n (n + 1) ≤ D) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hadj : D.Adj (.inr u) (.inr v)) {r : ℕ} (hr3 : 3 ≤ r) (hrub : r ≤ 2 * n + 1) (hodd : Odd r) :
    ∃ C : List (Fin n ⊕ Fin (n + 1)), D.IsDirectedCycle C ∧ C.length = r := by
  classical
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  let S : Finset (Fin (n + 1)) := (Finset.univ.erase u).erase v
  have hScard : #S = n - 1 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨T, hTS, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := S) (n := k - 1) (by rw [hScard]; omega)
  let eT : Fin (k - 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let y : ℕ → Fin (n + 1) := fun i ↦
    if i = 0 then v else if hi : i - 1 < k - 1 then (eT ⟨i - 1, hi⟩).1 else v
  have hy0 : y 0 = v := by simp [y]
  have hyu : ∀ i < k, y i ≠ u := by
    intro i hi; dsimp [y]; split_ifs with h0 hi'
    · exact huv.symm
    · have hmem := hTS (eT ⟨i - 1, hi'⟩).2
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
    · omega
  have hyinj : Set.InjOn y (Set.Iio k) := by
    intro i hi j hj hEq
    have hi_lt : i < k := hi
    have hj_lt : j < k := hj
    by_cases h0i : i = 0 <;> by_cases h0j : j = 0
    · exact h0i.trans h0j.symm
    · have hj1 : j - 1 < k - 1 := by omega
      have hyi : y i = v := by simp [y, h0i]
      have hyj : y j = (eT ⟨j - 1, hj1⟩).1 := by simp [y, h0j, hj1]
      rw [hyi, hyj] at hEq
      have hmem := hTS (eT ⟨j - 1, hj1⟩).2
      exact absurd hEq.symm (Finset.mem_erase.mp hmem).1
    · have hi1 : i - 1 < k - 1 := by omega
      have hyi : y i = (eT ⟨i - 1, hi1⟩).1 := by simp [y, h0i, hi1]
      have hyj : y j = v := by simp [y, h0j]
      rw [hyi, hyj] at hEq
      have hmem := hTS (eT ⟨i - 1, hi1⟩).2
      exact absurd hEq (Finset.mem_erase.mp hmem).1
    · have hi1 : i - 1 < k - 1 := by omega
      have hj1 : j - 1 < k - 1 := by omega
      have hyi : y i = (eT ⟨i - 1, hi1⟩).1 := by simp [y, h0i, hi1]
      have hyj : y j = (eT ⟨j - 1, hj1⟩).1 := by simp [y, h0j, hj1]
      rw [hyi, hyj] at hEq
      have := Fin.mk.inj (eT.injective (Subtype.ext hEq))
      omega
  let x : ℕ → Fin n := fun i ↦ ⟨i % n, Nat.mod_lt _ (by omega)⟩
  have hxinj : Set.InjOn x (Set.Iio k) := fun i hi j hj hEq ↦ by
    have hv := Fin.mk.inj hEq; change i % n = j % n at hv
    have hi' : i < n := by have : i < k := hi; omega
    have hj' : j < n := by have : j < k := hj; omega
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hv
  let P : List (Fin n ⊕ Fin (n + 1)) := (altBipList k y x).map Sum.swap
  obtain ⟨hneP0, hhdP0, hglP0⟩ := altBipList_head_getLast hk1 y x
  have hneP : P ≠ [] := by simp [P, hneP0]
  have hhdP : P.head hneP = .inr (y 0) := by
    simp [P, List.head_map, hhdP0]
  have hglP : P.getLast hneP = .inl (x (k - 1)) := by
    simp [P, List.getLast_map, hglP0]
  have hu_not_P : (.inr u : Fin n ⊕ Fin (n + 1)) ∉ P := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨w, hw, hswap⟩ := hmem
    rcases mem_altBipList hw with ⟨i, hi, rfl⟩ | ⟨_, _, rfl⟩
    · exact hyu i hi (Sum.inr.inj hswap)
    · cases hswap
  have hndP : P.Nodup :=
    (altBipList_nodup hyinj hxinj).map (Equiv.sumComm _ _).injective
  have hchP : P.IsChain D.Adj := by
    rw [List.isChain_map]
    refine (altBipList_isChain k y x).imp fun a b h ↦ hsub ?_
    rcases a with a | a <;> rcases b with b | b <;> simp at h ⊢
  refine ⟨.inr u :: P, ⟨List.cons_ne_nil _ _,
    List.nodup_cons.mpr ⟨hu_not_P, hndP⟩, ?_, ?_⟩,
    by simp [P, altBipList_length]⟩
  · rcases hPeq : P with _ | ⟨p₀, ps⟩
    · exact absurd hPeq hneP
    · have hp₀ : p₀ = .inr v := by rw [← hy0, ← hhdP]; simp [P, hPeq]
      exact List.isChain_cons_cons.mpr
        ⟨hp₀ ▸ hadj, hPeq ▸ hchP⟩
  · rw [List.getLast_cons hneP, hglP]; exact hsub (by simp)

end GraphProperties

/-! ### Degree and Reverse Helpers -/

section DegreeAndReverse

variable {V : Type*}

/-- `D.degreeOn {w} v = 0` iff `v` and `w` are non-adjacent in `D`. -/
theorem degreeOn_singleton_eq_zero_iff (D : Digraph V) {v w : V} :
    D.degreeOn {w} v = 0 ↔ ¬ D.Adj v w ∧ ¬ D.Adj w v := by
  classical
  rw [degreeOn_eq_card_filter]
  simp only [Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_singleton, forall_eq]

/-- Total degree of `v` into `S` as a sum of directed out/in indicators. -/
theorem degreeOn_eq_sum (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (v : V) :
    D.degreeOn S v = ∑ w ∈ S, ((if D.Adj v w then 1 else 0) + (if D.Adj w v then 1 else 0)) := by
  rw [degreeOn_eq_card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_add_distrib]

/-- Reverse invariance for `Digraph.IsDirectedCycle`. -/
theorem isDirectedCycle_reverse_iff {D : Digraph V} {C : List V} :
    D.reverse.IsDirectedCycle C.reverse ↔ D.IsDirectedCycle C := by
  refine ⟨fun ⟨hne, hnd, hch, hcl⟩ ↦ ?_, fun hC ↦ ?_⟩
  · have hne' : C ≠ [] := by simpa using hne
    refine ⟨hne', List.nodup_reverse.mp hnd, ?_, ?_⟩
    · have hch' := List.isChain_reverse.mp hch
      simpa using hch'.imp fun _ _ h ↦ h
    · simpa [List.getLast_reverse, List.head_reverse] using hcl
  · refine ⟨by simp [hC.ne_nil], List.nodup_reverse.mpr hC.nodup, ?_, ?_⟩
    · rw [List.isChain_reverse]
      exact hC.isChain.imp fun _ _ h ↦ h
    · simpa [List.getLast_reverse, List.head_reverse] using hC.adj_getLast_head

/-- Mapping a directed cycle backwards across a digraph isomorphism `φ : D.Iso E`. -/
theorem Iso.exists_isDirectedCycle_of {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {C : List W} (hC : E.IsDirectedCycle C) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = C.length := by
  refine ⟨C.map φ.symm, ⟨by simp [hC.ne_nil], hC.nodup.map φ.symm.injective, ?_, ?_⟩,
    List.length_map _⟩
  · rw [List.isChain_map]; exact hC.isChain.imp fun _ _ h ↦ φ.symm.map_rel_iff.mpr h
  · rw [List.getLast_map, List.head_map]; exact φ.symm.map_rel_iff.mpr hC.adj_getLast_head

/-- Reversing `D` does not change whether `D` has a directed cycle of length `r`. -/
theorem exists_isDirectedCycle_length_reverse_iff {D : Digraph V} {r : ℕ} :
    (∃ C : List V, D.reverse.IsDirectedCycle C ∧ C.length = r) ↔
      ∃ C : List V, D.IsDirectedCycle C ∧ C.length = r := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    refine ⟨C.reverse, isDirectedCycle_reverse_iff.mp (by simpa using hC), by simp⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C.reverse, isDirectedCycle_reverse_iff.mpr hC, by simp⟩

/-- Reversing `D` preserves and reflects `HasDirectedHamiltonCycle`. -/
theorem hasDirectedHamiltonCycle_reverse_iff [Fintype V] {D : Digraph V} :
    D.reverse.HasDirectedHamiltonCycle ↔ D.HasDirectedHamiltonCycle := by
  simp_rw [← exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle,
    exists_isDirectedCycle_length_reverse_iff]

/-- Complete digraph on `S` implies every vertex `v ∈ S` has degree `2 * (#S - 1)` in `S`. -/
theorem IsCompleteOn.toFinset_degreeOn_eq {D : Digraph V} (hloop : D.IsLoopless)
    {S : Finset V} (hcomp : D.IsCompleteOn (S : Set V)) {v : V} (hv : v ∈ S) :
    D.degreeOn S v = 2 * (#S - 1) := by
  classical
  refine le_antisymm (D.degreeOn_le_two_mul_card_sub_one hloop hv) ?_
  rw [degreeOn_eq_card_filter]
  have hsub : S.erase v ⊆ S.filter fun w ↦ D.Adj v w := fun w hw ↦
    mem_filter.mpr ⟨(mem_erase.mp hw).2, hcomp hv (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm⟩
  have hsub2 : S.erase v ⊆ S.filter fun w ↦ D.Adj w v := fun w hw ↦
    mem_filter.mpr ⟨(mem_erase.mp hw).2, hcomp (mem_erase.mp hw).2 hv (mem_erase.mp hw).1⟩
  have hc1 := card_le_card hsub; have hc2 := card_le_card hsub2
  rw [card_erase_of_mem hv] at hc1 hc2; omega

/-- If `D.degreeOn S v = 2 * #S`, then `v` is doubly adjacent to every vertex of `S`. -/
theorem adj_both_of_degreeOn_eq_two_mul_card {D : Digraph V} {S : Finset V} {v : V}
    (hdeg : D.degreeOn S v = 2 * #S) {w : V} (hw : w ∈ S) : D.Adj v w ∧ D.Adj w v := by
  classical
  rw [degreeOn_eq_card_filter] at hdeg
  have h1 := card_filter_le S fun u ↦ D.Adj v u
  have h2 := card_filter_le S fun u ↦ D.Adj u v
  have hc1 : #{u ∈ S | D.Adj v u} = #S := by omega
  have hc2 : #{u ∈ S | D.Adj u v} = #S := by omega
  have hs1 : S.filter (fun u ↦ D.Adj v u) = S :=
    Finset.eq_of_subset_of_card_le (filter_subset _ _) (hc1 ▸ le_rfl)
  have hs2 : S.filter (fun u ↦ D.Adj u v) = S :=
    Finset.eq_of_subset_of_card_le (filter_subset _ _) (hc2 ▸ le_rfl)
  have hw1 : w ∈ S.filter (fun u ↦ D.Adj v u) := by rw [hs1]; exact hw
  have hw2 : w ∈ S.filter (fun u ↦ D.Adj u v) := by rw [hs2]; exact hw
  exact ⟨(mem_filter.mp hw1).2, (mem_filter.mp hw2).2⟩

end DegreeAndReverse

/-! ### Cyclic Indexing and Subpaths on a Directed Cycle -/

section CycleSubpaths

variable {V : Type*}

/-- Cyclic `k`-th vertex `C[k % C.length]` on a nonempty vertex list `C`. -/
def cycleGet (C : List V) (hne : C ≠ []) (k : ℕ) : V :=
  C[k % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))

lemma cycleGet_def (C : List V) (hne : C ≠ []) (k : ℕ) :
    cycleGet C hne k = C[k % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) := rfl

@[simp] theorem cycleGet_mod (C : List V) (hne : C ≠ []) (k : ℕ) :
    cycleGet C hne (k % C.length) = cycleGet C hne k := by simp [cycleGet]

theorem cycleGet_add_length (C : List V) (hne : C ≠ []) (k : ℕ) :
    cycleGet C hne (k + C.length) = cycleGet C hne k := by simp [cycleGet]

theorem cycleGet_mem (C : List V) (hne : C ≠ []) (k : ℕ) : cycleGet C hne k ∈ C :=
  List.getElem_mem _

theorem cycleGet_inj_mod {C : List V} (hnd : C.Nodup) (hne : C ≠ []) {a b : ℕ} :
    cycleGet C hne a = cycleGet C hne b ↔ a % C.length = b % C.length := by
  rw [cycleGet_def, cycleGet_def, List.Nodup.getElem_inj_iff hnd]

/-- Consecutive cyclic vertices on a directed cycle are adjacent in `D`. -/
theorem adj_cycleGet {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) (k : ℕ) :
    D.Adj (cycleGet C hC.ne_nil k) (cycleGet C hC.ne_nil (k + 1)) := by
  have hpos := hC.isDirectedPath.length_pos
  let r := k % C.length
  have hr : r < C.length := Nat.mod_lt _ hpos
  change D.Adj (C[r]'hr) (C[(k + 1) % C.length]'(Nat.mod_lt _ hpos))
  by_cases hlast : r + 1 < C.length
  · have hmod : (k + 1) % C.length = r + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlast]
    simp only [hmod]
    exact List.isChain_iff_getElem.mp hC.isChain r hlast
  · have hreq : r = C.length - 1 := by omega
    have hmod : (k + 1) % C.length = 0 := by
      rw [← Nat.mod_add_mod, show r + 1 = C.length by omega, Nat.mod_self]
    simp only [hmod]
    have hgl : C[r]'hr = C.getLast hC.ne_nil := by rw [List.getLast_eq_getElem]; congr 1
    have hhd : C[0]'hpos = C.head hC.ne_nil := by rw [List.head_eq_getElem_zero]
    rw [hgl, hhd]; exact hC.adj_getLast_head

/-- Subpath `C[x_a, x_b]` along the cyclic orientation of `C` starting at index `a` and ending at
index `b`, where `d = (b % m + m - a % m) % m` is the cyclic distance from `a` to `b`. -/
def cycleSubpath (C : List V) (hne : C ≠ []) (a b : ℕ) : List V :=
  let d := (b % C.length + C.length - a % C.length) % C.length
  (List.range (d + 1)).map fun t ↦ cycleGet C hne (a + t)

/-- The open cyclic interval `{x_{a+1}, ..., x_{b-1}}` strictly between `x_a` and `x_b` along
`C`. Empty when `b ≡ a (mod m)` or `b ≡ a + 1 (mod m)`. -/
def cycleOpenBetween (C : List V) (hne : C ≠ []) (a b : ℕ) : List V :=
  let d := (b % C.length + C.length - a % C.length) % C.length
  (List.range (d - 1)).map fun t ↦ cycleGet C hne (a + 1 + t)

lemma cycleSubpath_def (C : List V) (hne : C ≠ []) (a b : ℕ) :
    cycleSubpath C hne a b =
      (List.range ((b % C.length + C.length - a % C.length) % C.length + 1)).map
        fun t ↦ cycleGet C hne (a + t) := rfl

lemma cycleOpenBetween_def (C : List V) (hne : C ≠ []) (a b : ℕ) :
    cycleOpenBetween C hne a b =
      (List.range ((b % C.length + C.length - a % C.length) % C.length - 1)).map
        fun t ↦ cycleGet C hne (a + 1 + t) := rfl

theorem cycleSubpath_length_eq {C : List V} (hne : C ≠ []) (a b : ℕ) :
    (cycleSubpath C hne a b).length =
      (b % C.length + C.length - a % C.length) % C.length + 1 := by simp [cycleSubpath]

theorem cycleOpenBetween_length_eq {C : List V} (hne : C ≠ []) (a b : ℕ) :
    (cycleOpenBetween C hne a b).length =
      (b % C.length + C.length - a % C.length) % C.length - 1 := by simp [cycleOpenBetween]

private lemma mod_add_cyclic_dist (m a b : ℕ) (hm : 0 < m) :
    (a + (b % m + m - a % m) % m) % m = b % m := by
  have ha : a % m < m := Nat.mod_lt _ hm
  have hb : b % m < m := Nat.mod_lt _ hm
  by_cases hle : a % m ≤ b % m
  · have hd : (b % m + m - a % m) % m = b % m - a % m := by
      rw [show b % m + m - a % m = (b % m - a % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [← Nat.mod_add_mod, hd, show a % m + (b % m - a % m) = b % m by omega, Nat.mod_eq_of_lt hb]
  · have hd : (b % m + m - a % m) % m = b % m + m - a % m := Nat.mod_eq_of_lt (by omega)
    rw [← Nat.mod_add_mod, hd, show a % m + (b % m + m - a % m) = b % m + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma cyclic_dist_eq_zero_iff (m a b : ℕ) (hm : 0 < m) :
    (b % m + m - a % m) % m = 0 ↔ a % m = b % m := by
  have ha : a % m < m := Nat.mod_lt _ hm
  have hb : b % m < m := Nat.mod_lt _ hm
  by_cases hle : a % m ≤ b % m
  · rw [show b % m + m - a % m = (b % m - a % m) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma cyclic_dist_add_symm (m a b : ℕ) (hm : 0 < m) (hab : a % m ≠ b % m) :
    (a % m + m - b % m) % m + (b % m + m - a % m) % m = m := by
  have ha : a % m < m := Nat.mod_lt _ hm
  have hb : b % m < m := Nat.mod_lt _ hm
  by_cases hle : a % m ≤ b % m
  · have h1 : (a % m + m - b % m) % m = a % m + m - b % m := Nat.mod_eq_of_lt (by omega)
    have h2 : (b % m + m - a % m) % m = b % m - a % m := by
      rw [show b % m + m - a % m = (b % m - a % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (a % m + m - b % m) % m = a % m - b % m := by
      rw [show a % m + m - b % m = (a % m - b % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : (b % m + m - a % m) % m = b % m + m - a % m := Nat.mod_eq_of_lt (by omega)
    omega

private lemma cyclic_interval_injOn {C : List V} (hnd : C.Nodup) (hne : C ≠ []) (s d : ℕ)
    (hd : d ≤ C.length) :
    ((List.range d).map fun t ↦ cycleGet C hne (s + t)).Nodup := by
  have hpos := List.length_pos_iff.mpr hne
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hEq ↦ ?_
  rw [List.mem_range] at hi hj
  have hmod : (s + i) % C.length = (s + j) % C.length := (cycleGet_inj_mod hnd hne).mp hEq
  have h1 : (s + i + (C.length - s % C.length)) % C.length =
      (s + j + (C.length - s % C.length)) % C.length := by
    rw [Nat.add_mod (s + i), hmod, ← Nat.add_mod (s + j)]
  have hs : s % C.length < C.length := Nat.mod_lt _ hpos
  have hsimp : ∀ k, k < d → (s + k + (C.length - s % C.length)) % C.length = k := fun k hk ↦ by
    have hdiv := Nat.div_add_mod s C.length
    rw [show s + k + (C.length - s % C.length) = k + C.length * (s / C.length + 1) by
      rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simpa only [hsimp i hi, hsimp j hj] using h1

theorem cycleSubpath_isDirectedPathFromTo {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    (a b : ℕ) :
    D.IsDirectedPathFromTo (cycleSubpath C hC.ne_nil a b)
      (cycleGet C hC.ne_nil a) (cycleGet C hC.ne_nil b) := by
  have hpos := hC.isDirectedPath.length_pos
  set d := (b % C.length + C.length - a % C.length) % C.length
  have hd_lt : d < C.length := Nat.mod_lt _ hpos
  have hlast_idx : (a + d) % C.length = b % C.length := mod_add_cyclic_dist C.length a b hpos
  have hne : cycleSubpath C hC.ne_nil a b ≠ [] := by simp [cycleSubpath]
  have hnd : (cycleSubpath C hC.ne_nil a b).Nodup :=
    cyclic_interval_injOn hC.nodup hC.ne_nil a (d + 1) (by omega)
  have hchain : (cycleSubpath C hC.ne_nil a b).IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [cycleSubpath, List.getElem_map, List.getElem_range]
    simpa [Nat.add_assoc] using adj_cycleGet hC (a + i)
  refine ⟨⟨hne, hnd, hchain⟩, ?_, ?_⟩
  · rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]; simp [cycleSubpath]
  · rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp only [cycleSubpath, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range, Nat.add_sub_cancel]
    congr 1; exact (cycleGet_inj_mod hC.nodup hC.ne_nil).mpr hlast_idx

theorem cycleOpenBetween_nodup {C : List V} (hnd : C.Nodup) (hne : C ≠ []) (a b : ℕ) :
    (cycleOpenBetween C hne a b).Nodup := by
  have hpos := List.length_pos_iff.mpr hne
  have hd_lt : (b % C.length + C.length - a % C.length) % C.length < C.length := Nat.mod_lt _ hpos
  exact cyclic_interval_injOn hnd hne (a + 1) _ (by omega)

/-- If `x_a ≠ x_b` on `C`, `cycleSubpath C hne b a` and `cycleOpenBetween C hne a b` partition
`C`. -/
theorem cycleSubpath_disjoint_cycleOpenBetween [DecidableEq V] {C : List V} (hnd : C.Nodup)
    (hne : C ≠ []) {a b : ℕ} (hab : a % C.length ≠ b % C.length) :
    Disjoint (cycleSubpath C hne b a).toFinset (cycleOpenBetween C hne a b).toFinset := by
  have hpos := List.length_pos_iff.mpr hne
  have ha_lt := Nat.mod_lt a hpos; have hb_lt := Nat.mod_lt b hpos
  let d1 := (a % C.length + C.length - b % C.length) % C.length
  let d2 := (b % C.length + C.length - a % C.length) % C.length
  have hd12 : d1 + d2 = C.length := cyclic_dist_add_symm C.length a b hpos hab
  rw [Finset.disjoint_left]; intro w hw1 hw2; rw [List.mem_toFinset] at hw1 hw2
  simp only [cycleSubpath, List.mem_map, List.mem_range] at hw1
  simp only [cycleOpenBetween, List.mem_map, List.mem_range] at hw2
  obtain ⟨t1, ht1, rfl⟩ := hw1
  obtain ⟨t2, ht2, hEq⟩ := hw2
  have hbd : (b + t1) % C.length = (a + 1 + t2) % C.length :=
    ((cycleGet_inj_mod hnd hne).mp hEq).symm
  have hs : (b + t1 + (C.length - b % C.length)) % C.length =
      (a + 1 + t2 + (C.length - b % C.length)) % C.length := by
    rw [Nat.add_mod (b + t1), hbd, ← Nat.add_mod (a + 1 + t2)]
  have hd1eq : d1 = if a % C.length ≤ b % C.length then a % C.length + C.length - b % C.length
      else a % C.length - b % C.length := by
    by_cases hle : a % C.length ≤ b % C.length
    · simp [hle, d1, Nat.mod_eq_of_lt
        (by omega : a % C.length + C.length - b % C.length < C.length)]
    · simp only [hle, ↓reduceIte, d1]
      rw [show a % C.length + C.length - b % C.length =
        (a % C.length - b % C.length) + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hdiv_b := Nat.div_add_mod b C.length
  have hdiv_a := Nat.div_add_mod a C.length
  have hL : (b + t1 + (C.length - b % C.length)) % C.length = t1 := by
    rw [show b + t1 + (C.length - b % C.length) = t1 + C.length * (b / C.length + 1) by
      rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hR : (a + 1 + t2 + (C.length - b % C.length)) % C.length = d1 + 1 + t2 := by
    by_cases hle : a % C.length ≤ b % C.length
    · simp only [hle, ↓reduceIte] at hd1eq
      rw [show a + 1 + t2 + (C.length - b % C.length) =
        (d1 + 1 + t2) + C.length * (a / C.length) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [hle, ↓reduceIte] at hd1eq
      rw [show a + 1 + t2 + (C.length - b % C.length) =
        (d1 + 1 + t2) + C.length * (a / C.length + 1) by
        rw [Nat.mul_add, Nat.mul_one]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hL, hR] at hs; omega

/-- If `x_a ≠ x_b` on `C`, `cycleSubpath C hne b a` and `cycleOpenBetween C hne a b` union to
`C`. -/
theorem cycleSubpath_union_cycleOpenBetween [DecidableEq V] {C : List V} (hnd : C.Nodup)
    (hne : C ≠ []) {a b : ℕ} (hab : a % C.length ≠ b % C.length) :
    (cycleSubpath C hne b a).toFinset ∪ (cycleOpenBetween C hne a b).toFinset = C.toFinset := by
  have hpos := List.length_pos_iff.mpr hne
  let d1 := (a % C.length + C.length - b % C.length) % C.length
  let d2 := (b % C.length + C.length - a % C.length) % C.length
  have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero fun hz ↦
    hab ((cyclic_dist_eq_zero_iff C.length a b hpos).mp hz)
  have hd1_lt : d1 < C.length := Nat.mod_lt _ hpos
  have hd12 : d1 + d2 = C.length := cyclic_dist_add_symm C.length a b hpos hab
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [Finset.union_subset_iff]
    refine ⟨?_, ?_⟩
    · intro w hw; rw [List.mem_toFinset] at hw ⊢
      simp only [cycleSubpath, List.mem_map, List.mem_range] at hw
      obtain ⟨t, _, rfl⟩ := hw; exact cycleGet_mem C hne _
    · intro w hw; rw [List.mem_toFinset] at hw ⊢
      simp only [cycleOpenBetween, List.mem_map, List.mem_range] at hw
      obtain ⟨t, _, rfl⟩ := hw; exact cycleGet_mem C hne _
  · have hnd_sub : (cycleSubpath C hne b a).Nodup :=
      cyclic_interval_injOn hnd hne b (d1 + 1) (by omega)
    rw [Finset.card_union_of_disjoint (cycleSubpath_disjoint_cycleOpenBetween hnd hne hab),
      List.toFinset_card_of_nodup hnd_sub, List.toFinset_card_of_nodup (cycleOpenBetween_nodup hnd
        hne a b), List.toFinset_card_of_nodup hnd, cycleSubpath_length_eq,
      cycleOpenBetween_length_eq]
    change C.length ≤ (d1 + 1) + (d2 - 1); omega

end CycleSubpaths

end Papers.arxiv_1911_05998
