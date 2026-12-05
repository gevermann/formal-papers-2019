module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.CongestCovers
public import Papers.arxiv_1911_07154.MPCEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MPC Relaxation Specifications, Limited Neighborhood Covers, and Query Subroutines

This module instantiates the sublinear-memory `B`-ary segmented-tree `MPC` engine
(`MPCEngine.lean`) for Bellman–Ford shortest-path relaxation and discrete MPX low-diameter
decompositions, and proves:

* `mpc_limited_neighborhood_cover` (`lem:MPC_covers`, `main.tex:305-307`): `O((ℓ / γ) log n)`-round
  `ValidMPC` protocol with `O(n^γ)` memory per machine and `O((m + n + n^γ) log n)` total memory
  (single scale; `mpc_multi_scale_neighborhood_cover` covers `K` scales in parallel in the same
  round complexity and `O(K (m + n + n^γ) log n)` total memory).
* `mpc_augmented_bellman_ford_memory_exceeds_sparse`: compiling Case-1 counterexample showing that
  storing `⌊√n⌋` parallel Bellman–Ford copies on an augmented graph `G ⊔ H` with
  `|E(H)| ≥ c n^{3/2}` exceeds `C * m * √n` on sparse graphs (`m = n - 1`, `main.tex:312, 318`),
  motivating the sharp total memory bound `Õ(m √n + n²)`.
* `mpc_mssp` (`main.tex:122-124, 315-317`) and `mpc_sssp_sparse_memory` (`main.tex:119`): given a
  `(β, ε)`-hopset `(H, wH)`, compute `(1 + ε)`-approximate MSSP from `k_src` sources in
  `O(β / γ)` MPC rounds with `O(n^γ)` per-machine memory and `O(k_src * (m + |H| + n + n^γ))`
  total memory (which is `Õ(m √n)` for SSSP on every connected graph).

## Main definitions

* `mpcBlockSize`: sublinear per-machine branching factor `max 2 ⌈n^γ⌉`.
* `bellmanFordRelaxSpec`: `MPCRelaxSpec` for `ℝ≥0∞` min-plus Bellman–Ford relaxation.
* `lddRelaxSpec`: `MPCRelaxSpec` for discrete MPX shifted-distance propagation.

## Main results

* `bellmanFordRelaxSpec_iter_set`, `bellmanFordRelaxSpec_iter`: exactness of Bellman–Ford steps.
* `lddRelaxSpec_iter_eq_mpxCenter`: exactness of `M`-round discrete MPX propagation.
* `mpc_limited_neighborhood_cover`, `mpc_multi_scale_neighborhood_cover`: `lem:MPC_covers`.
* `mpc_augmented_bellman_ford_memory_exceeds_sparse`: sparse-graph memory counterexample.
* `mpc_mssp`, `mpc_sssp_sparse_memory`: MPC multi-source and single-source shortest-path queries.
-/

public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_1911_07154

universe u

/-! ### Sublinear Branching Factor & Resource Bounds -/

/-- Branching factor `B = max 2 ⌈n^γ⌉ = Θ(n^γ)` for sublinear-memory MPC (`0 < γ ≤ 1`). -/
@[expose]
noncomputable def mpcBlockSize (n : ℕ) (γ : ℝ) : ℕ :=
  max 2 (Nat.ceil ((n : ℝ) ^ γ))

/-- `mpcBlockSize n γ` is always at least `2`. -/
theorem two_le_mpcBlockSize (n : ℕ) (γ : ℝ) : 2 ≤ mpcBlockSize n γ :=
  le_max_left 2 _

/-- Lower bound `n^γ ≤ mpcBlockSize n γ`. -/
theorem rpow_le_mpcBlockSize (n : ℕ) (γ : ℝ) : (n : ℝ) ^ γ ≤ (mpcBlockSize n γ : ℝ) := by
  calc (n : ℝ) ^ γ ≤ (Nat.ceil ((n : ℝ) ^ γ) : ℝ) := Nat.le_ceil _
    _ ≤ (mpcBlockSize n γ : ℝ) := by exact_mod_cast le_max_right 2 _

/-- Upper bound `mpcBlockSize n γ ≤ n^γ + 2`. -/
theorem mpcBlockSize_le (n : ℕ) (γ : ℝ) :
    (mpcBlockSize n γ : ℝ) ≤ (n : ℝ) ^ γ + 2 := by
  have hrpow_nn : 0 ≤ (n : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg n) γ
  unfold mpcBlockSize
  push_cast
  refine max_le (by linarith) ?_
  have hlt := Nat.ceil_lt_add_one hrpow_nn
  linarith

/-- For any simple graph `G` on `n = |V| ≥ 2` vertices, `2 * edgeCount G + n ≤ n * n`. -/
theorem length_mpcSortedItems_le_sq {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mpcSortedItems G).length ≤ Fintype.card V * Fintype.card V := by
  rw [length_mpcSortedItems]
  have hcard : (mpcDirectedItems G).card ≤ (Finset.univ : Finset (V × V)).card :=
    Finset.card_le_univ _
  rw [card_mpcDirectedItems, Finset.card_univ, Fintype.card_prod] at hcard
  exact hcard

/-- Tree height bound `mpcTreeHeight B L ≤ ⌈2 / γ⌉` for any simple graph on `n ≥ 2` vertices with
`B = mpcBlockSize n γ`. -/
theorem mpcTreeHeight_le_of_blockSize {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {γ : ℝ} (hγ : 0 < γ) :
    let B := mpcBlockSize (Fintype.card V) γ
    mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) ≤ Nat.ceil (2 / γ) := by
  intro B
  have hB : 2 ≤ B := two_le_mpcBlockSize _ γ
  have hN_le : (mpcSortedItems G).length ≤ Fintype.card V * Fintype.card V :=
    length_mpcSortedItems_le_sq G
  have hN_pos : 1 ≤ (mpcSortedItems G).length := by
    rw [length_mpcSortedItems]; omega
  have hL_le : ((mpcSortedItems G).length + B - 1) / B ≤ Fintype.card V * Fintype.card V := by
    refine le_trans ?_ hN_le
    refine Nat.div_le_of_le_mul ?_
    have hmul : (B - 1) * 1 ≤ (B - 1) * (mpcSortedItems G).length :=
      Nat.mul_le_mul_left (B - 1) hN_pos
    have hBsplit : B * (mpcSortedItems G).length =
        (B - 1) * (mpcSortedItems G).length + (mpcSortedItems G).length := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ B)
      calc B * (mpcSortedItems G).length
          = (B - 1 + 1) * (mpcSortedItems G).length := by rw [this]
        _ = (B - 1) * (mpcSortedItems G).length + (mpcSortedItems G).length := by ring
    omega
  exact mpcTreeHeight_le_ceil_div_gamma hn hγ (rpow_le_mpcBlockSize _ γ) hL_le

/-- Total memory bound `≤ 12 * K * (2 * edgeCount G + |V| + B)` words for `K` parallel copies of
`mpcTreeRelaxProto G A B` with per-machine memory `4 * B`. -/
theorem mpcParallelCopy_tree_totalMemory_le {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K B : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ Fintype.card V) :
    let L := ((mpcSortedItems G).length + B - 1) / B
    MPCProtocol.totalMemory (K * mpcTreeMachines B L) (4 * B) ≤
      12 * K * (2 * edgeCount G + Fintype.card V + B) := by
  intro L
  have hN : (mpcSortedItems G).length = 2 * edgeCount G + Fintype.card V :=
    length_mpcSortedItems G
  have hL1 : 1 ≤ L := Nat.div_pos (by omega) (by omega)
  have hm : mpcTreeMachines B L ≤ 3 * L := mpcTreeMachines_le hB hL1
  have hLB : L * B ≤ 2 * edgeCount G + Fintype.card V + B := by
    have h1 : L * B ≤ (mpcSortedItems G).length + B - 1 := Nat.div_mul_le_self _ B
    omega
  rw [MPCProtocol.totalMemory_eq_mul]
  calc K * mpcTreeMachines B L * (4 * B)
      ≤ K * (3 * L) * (4 * B) := by gcongr
    _ = 12 * K * (L * B) := by ring
    _ ≤ 12 * K * (2 * edgeCount G + Fintype.card V + B) := by gcongr

/-! ### Bellman–Ford `MPCRelaxSpec` and Exact Multi-Source Iterates -/

/-- `MPCRelaxSpec` implementing one synchronous Bellman–Ford min-plus relaxation step on `ℝ≥0∞`. -/
noncomputable def bellmanFordRelaxSpec {V : Type u} (w : Sym2 V → ℝ) : MPCRelaxSpec V ℝ≥0∞ where
  bot := ⊤
  op := min
  relax u v d := d + ENNReal.ofReal (w s(u, v))
  op_comm := min_comm
  op_assoc := min_assoc
  op_idem := min_self
  op_bot := min_top_right

private theorem bellmanFordRelaxSpec_finsetFold_eq_iInf {V : Type u} {β : Type*}
    (w : Sym2 V → ℝ) (s : Finset β) (f : β → ℝ≥0∞) :
    (bellmanFordRelaxSpec w).finsetFold s f = ⨅ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MPCRelaxSpec.finsetFold_empty, bellmanFordRelaxSpec]
  | @insert a s ha ih =>
    rw [MPCRelaxSpec.finsetFold_insert _ ha, ih]
    change min (f a) (⨅ x ∈ s, f x) = ⨅ x ∈ insert a s, f x
    simp [iInf_or, iInf_inf_eq]

private theorem hopDist_zero_eq {V : Type u} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (u s : V) :
    hopDist G w 0 u s = if u = s then (0 : ℝ≥0∞) else ⊤ := by
  split_ifs with hus
  · subst hus; exact hopDist_self G w 0 u
  · by_contra hne
    obtain ⟨p, hp, _⟩ := exists_walk_eq_hopDist (G := G) (w := w) (lt_top_iff_ne_top.mpr hne)
    cases p with
    | nil => exact hus rfl
    | cons _ _ => simp at hp

/-- Exact multi-source Bellman–Ford iteration identity: `h` synchronous steps of
`bellmanFordRelaxSpec w` from `{s ∈ S ↦ 0, else ⊤}` compute `⨅ s ∈ S, hopDist G w h u s`. -/
theorem bellmanFordRelaxSpec_iter_set {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (S : Finset V) (h : ℕ) (u : V) :
    ((bellmanFordRelaxSpec w).step G)^[h] (fun v ↦ if v ∈ S then (0 : ℝ≥0∞) else ⊤) u =
      ⨅ s ∈ S, hopDist G w h u s := by
  induction h generalizing u with
  | zero =>
    simp only [Function.iterate_zero_apply]
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      refine le_antisymm bot_le ?_
      refine iInf₂_le_of_le u hu ?_
      rw [hopDist_self]
    · simp only [hu, ↓reduceIte]
      refine le_antisymm (le_iInf₂ fun s hs ↦ ?_) le_top
      have hne : u ≠ s := fun hEq ↦ hu (hEq ▸ hs)
      simp [hopDist_zero_eq, hne]
  | succ h ih =>
    rw [Function.iterate_succ_apply', MPCRelaxSpec.step_eq,
      bellmanFordRelaxSpec_finsetFold_eq_iInf]
    change min (((bellmanFordRelaxSpec w).step G)^[h] _ u)
      (⨅ v ∈ G.neighborFinset u,
        (((bellmanFordRelaxSpec w).step G)^[h] _ v + ENNReal.ofReal (w s(u, v)))) =
      ⨅ s ∈ S, hopDist G w (h + 1) u s
    simp_rw [ih]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun s hs ↦ ?_
      by_cases htop : hopDist G w (h + 1) u s = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hp, hpeq⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr htop)
        rw [← hpeq]
        cases p with
        | nil =>
          refine (min_le_left _ _).trans (iInf₂_le_of_le u hs ?_)
          simp [hopDist_self]
        | @cons _ b _ hadj q =>
          rw [SimpleGraph.walkLength_cons, ENNReal.ofReal_add (hw0 hadj)
            (SimpleGraph.walkLength_nonneg w hw0 q), add_comm]
          have hqlen : q.length ≤ h := by simp at hp; omega
          refine (min_le_right _ _).trans
            (iInf₂_le_of_le b ((G.mem_neighborFinset u b).mpr hadj) ?_)
          exact add_le_add_left
            (iInf₂_le_of_le s hs (hopDist_le_of_walk q hqlen)) _
    · refine le_min ?_ ?_
      · refine le_iInf₂ fun s hs ↦ iInf₂_le_of_le s hs (hopDist_anti_hops (Nat.le_succ h) u s)
      · refine le_iInf₂ fun b hb ↦ ?_
        have hadj : G.Adj u b := (G.mem_neighborFinset u b).mp hb
        rw [ENNReal.iInf_add]
        refine le_iInf fun s ↦ ?_
        rw [ENNReal.iInf_add]
        refine le_iInf fun hs ↦ iInf₂_le_of_le s hs ?_
        have h1 : hopDist G w 1 u b ≤ ENNReal.ofReal (w s(u, b)) := hopDist_adj_le le_rfl hadj
        calc hopDist G w (h + 1) u s
            ≤ hopDist G w (1 + h) u s := hopDist_anti_hops (by omega) u s
          _ ≤ hopDist G w 1 u b + hopDist G w h b s := hopDist_triangle_add hw0 1 h u b s
          _ ≤ ENNReal.ofReal (w s(u, b)) + hopDist G w h b s := add_le_add_left h1 _
          _ = hopDist G w h b s + ENNReal.ofReal (w s(u, b)) := add_comm _ _

/-- Exact single-source Bellman–Ford iteration identity: `h` synchronous steps of
`bellmanFordRelaxSpec w` from `{s ↦ 0, else ⊤}` compute `hopDist G w h u s`. -/
theorem bellmanFordRelaxSpec_iter {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (s : V) (h : ℕ) (u : V) :
    ((bellmanFordRelaxSpec w).step G)^[h] (fun v ↦ if v = s then (0 : ℝ≥0∞) else ⊤) u =
      hopDist G w h u s := by
  have h1 := bellmanFordRelaxSpec_iter_set hw0 {s} h u
  simpa using h1

/-! ### Discrete MPX `MPCRelaxSpec` and Exact `M`-Round Convergence -/

/-- Total preorder on `Option (Fin (M + 1) × V)` selecting smaller arrival time, breaking ties
by larger vertex ID (matching `mpxCenter`), with `none` as top (`⊤`). -/
private def lddLe {V : Type u} [LinearOrder V] {M : ℕ} :
    Option (Fin (M + 1) × V) → Option (Fin (M + 1) × V) → Prop
  | none, none => True
  | none, some _ => False
  | some _, none => True
  | some (a₁, c₁), some (a₂, c₂) => a₁ < a₂ ∨ (a₁ = a₂ ∧ c₂ ≤ c₁)

private instance instDecidableLddLe {V : Type u} [LinearOrder V] {M : ℕ} :
    DecidableRel (lddLe (V := V) (M := M)) := by
  intro x y
  cases x with
  | none =>
    cases y with
    | none => dsimp only [lddLe]; infer_instance
    | some _ => dsimp only [lddLe]; infer_instance
  | some p =>
    cases y with
    | none => dsimp only [lddLe]; infer_instance
    | some q => dsimp only [lddLe]; infer_instance

private theorem lddLe_refl {V : Type u} [LinearOrder V] {M : ℕ}
    (x : Option (Fin (M + 1) × V)) : lddLe x x := by
  cases x with
  | none => trivial
  | some p => exact Or.inr ⟨rfl, le_rfl⟩

private theorem lddLe_trans {V : Type u} [LinearOrder V] {M : ℕ}
    {x y z : Option (Fin (M + 1) × V)} (hxy : lddLe x y) (hyz : lddLe y z) : lddLe x z := by
  cases x with
  | none =>
    cases y with
    | none => exact hyz
    | some _ => cases hxy
  | some p =>
    cases z with
    | none => trivial
    | some r =>
      cases y with
      | none => cases hyz
      | some q =>
        rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩
        · exact Or.inl (h1.trans h3)
        · exact Or.inl (h3 ▸ h1)
        · exact Or.inl (h1.symm ▸ h3)
        · exact Or.inr ⟨h1.trans h3, h4.trans h2⟩

private theorem lddLe_antisymm {V : Type u} [LinearOrder V] {M : ℕ}
    {x y : Option (Fin (M + 1) × V)} (hxy : lddLe x y) (hyx : lddLe y x) : x = y := by
  cases x with
  | none => cases y with | none => rfl | some _ => cases hxy
  | some p =>
    cases y with
    | none => cases hyx
    | some q =>
      rcases hxy with h1 | ⟨h1, h2⟩
      · rcases hyx with h3 | ⟨h3, _⟩
        · exact absurd (h1.trans h3) (lt_irrefl _)
        · exact absurd h3 (ne_of_gt h1)
      · rcases hyx with h3 | ⟨_, h4⟩
        · exact absurd h1 (ne_of_gt h3)
        · exact congrArg some (Prod.ext h1 (le_antisymm h4 h2))

private theorem lddLe_total {V : Type u} [LinearOrder V] {M : ℕ}
    (x y : Option (Fin (M + 1) × V)) : lddLe x y ∨ lddLe y x := by
  cases x with
  | none => exact Or.inr (by cases y <;> trivial)
  | some p =>
    cases y with
    | none => exact Or.inl trivial
    | some q =>
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total q.2 p.2 with h2 | h2
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
      · exact Or.inr (Or.inl h)

/-- Binary merge selecting the better `(arrivalTime, center)` candidate under `lddLe`. -/
def lddBest {V : Type u} [LinearOrder V] {M : ℕ}
    (x y : Option (Fin (M + 1) × V)) : Option (Fin (M + 1) × V) :=
  if lddLe x y then x else y

private theorem lddBest_le_left {V : Type u} [LinearOrder V] {M : ℕ}
    (x y : Option (Fin (M + 1) × V)) : lddLe (lddBest x y) x := by
  unfold lddBest; split_ifs with h
  · exact lddLe_refl x
  · exact (lddLe_total x y).resolve_left h

private theorem lddBest_le_right {V : Type u} [LinearOrder V] {M : ℕ}
    (x y : Option (Fin (M + 1) × V)) : lddLe (lddBest x y) y := by
  unfold lddBest; split_ifs with h
  · exact h
  · exact lddLe_refl y

private theorem le_lddBest {V : Type u} [LinearOrder V] {M : ℕ}
    {z x y : Option (Fin (M + 1) × V)} (hx : lddLe z x) (hy : lddLe z y) :
    lddLe z (lddBest x y) := by
  unfold lddBest; split_ifs <;> assumption

private theorem lddBest_comm {V : Type u} [LinearOrder V] {M : ℕ}
    (x y : Option (Fin (M + 1) × V)) : lddBest x y = lddBest y x :=
  lddLe_antisymm
    (le_lddBest (lddBest_le_right x y) (lddBest_le_left x y))
    (le_lddBest (lddBest_le_right y x) (lddBest_le_left y x))

private theorem lddBest_assoc {V : Type u} [LinearOrder V] {M : ℕ}
    (x y z : Option (Fin (M + 1) × V)) : lddBest (lddBest x y) z = lddBest x (lddBest y z) :=
  lddLe_antisymm
    (le_lddBest (lddLe_trans (lddBest_le_left _ _) (lddBest_le_left _ _))
      (le_lddBest (lddLe_trans (lddBest_le_left _ _) (lddBest_le_right _ _))
        (lddBest_le_right _ _)))
    (le_lddBest (le_lddBest (lddBest_le_left _ _)
        (lddLe_trans (lddBest_le_right _ _) (lddBest_le_left _ _)))
      (lddLe_trans (lddBest_le_right _ _) (lddBest_le_right _ _)))

private theorem lddBest_idem {V : Type u} [LinearOrder V] {M : ℕ}
    (x : Option (Fin (M + 1) × V)) : lddBest x x = x :=
  lddLe_antisymm (lddBest_le_left x x) (le_lddBest (lddLe_refl x) (lddLe_refl x))

private theorem lddBest_none {V : Type u} [LinearOrder V] {M : ℕ}
    (x : Option (Fin (M + 1) × V)) : lddBest x none = x :=
  lddLe_antisymm (lddBest_le_left x none)
    (le_lddBest (lddLe_refl x) (by cases x <;> trivial))

/-- `MPCRelaxSpec` implementing discrete MPX shifted-distance propagation on integer-weighted
`(G, wInt)` with radius cap `M`. -/
def lddRelaxSpec {V : Type u} [LinearOrder V] (wInt : Sym2 V → ℕ) (M : ℕ) :
    MPCRelaxSpec V (Option (Fin (M + 1) × V)) where
  bot := none
  op := lddBest
  relax u v x := match x with
    | none => none
    | some (a, c) =>
      if h : a.val + wInt s(u, v) ≤ M then
        some (⟨a.val + wInt s(u, v), Nat.lt_succ_of_le h⟩, c)
      else none
  op_comm := lddBest_comm
  op_assoc := lddBest_assoc
  op_idem := lddBest_idem
  op_bot := lddBest_none

private theorem lddRelaxSpec_finsetFold_le {V : Type u} [LinearOrder V] {β : Type*}
    (wInt : Sym2 V → ℕ) (M : ℕ) (s : Finset β) (f : β → Option (Fin (M + 1) × V))
    {b : β} (hb : b ∈ s) :
    lddLe ((lddRelaxSpec wInt M).finsetFold s f) (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => cases hb
  | @insert a s ha ih =>
    rw [MPCRelaxSpec.finsetFold_insert _ ha]
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact lddBest_le_left _ _
    · exact lddLe_trans (lddBest_le_right _ _) (ih hbs)

private theorem le_lddRelaxSpec_finsetFold {V : Type u} [LinearOrder V] {β : Type*}
    (wInt : Sym2 V → ℕ) (M : ℕ) (s : Finset β) (f : β → Option (Fin (M + 1) × V))
    (z : Option (Fin (M + 1) × V)) (hz : ∀ b ∈ s, lddLe z (f b)) :
    lddLe z ((lddRelaxSpec wInt M).finsetFold s f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [MPCRelaxSpec.finsetFold_empty]
    cases z <;> trivial
  | @insert a s ha ih =>
    rw [MPCRelaxSpec.finsetFold_insert _ ha]
    exact le_lddBest (hz a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hz b (Finset.mem_insert_of_mem hb))

private theorem lddRelaxSpec_relax_mono {V : Type u} [LinearOrder V] (wInt : Sym2 V → ℕ) (M : ℕ)
    (u v : V) {x y : Option (Fin (M + 1) × V)} (hxy : lddLe x y) :
    lddLe ((lddRelaxSpec wInt M).relax u v x) ((lddRelaxSpec wInt M).relax u v y) := by
  cases x with
  | none =>
    cases y with
    | none => trivial
    | some _ => cases hxy
  | some p =>
    cases y with
    | none =>
      dsimp only [lddRelaxSpec]
      split_ifs <;> trivial
    | some q =>
      dsimp only [lddRelaxSpec]
      rcases hxy with hlt | ⟨heq, hle⟩
      · have hlt' : p.1.val < q.1.val := hlt
        split_ifs with h1 h2
        · exact Or.inl (by change p.1.val + wInt s(u, v) < q.1.val + wInt s(u, v); omega)
        · trivial
        · omega
        · trivial
      · have heq' : p.1.val = q.1.val := congrArg Fin.val heq
        split_ifs with h1 h2
        · exact Or.inr ⟨Fin.ext (by dsimp only; omega), hle⟩
        · omega
        · omega
        · trivial

private theorem exists_nat_vertexDist_mpc {V : Type u} [Finite V] {G : SimpleGraph V}
    {wInt : Sym2 V → ℕ} {u v : V} (hr : G.Reachable u v) :
    ∃ d : ℕ, SimpleGraph.vertexDist G (fun e ↦ (wInt e : ℝ)) u v = (d : ℝ) := by
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ (wInt s(a, b) : ℝ) := fun _ _ _ ↦ Nat.cast_nonneg _
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
    (w := fun e ↦ (wInt e : ℝ)) hw0 hr
  suffices h : ∃ d : ℕ, SimpleGraph.walkLength (fun e ↦ (wInt e : ℝ)) p = (d : ℝ) by
    obtain ⟨d, hd⟩ := h; exact ⟨d, hp.symm.trans hd⟩
  clear hp hr
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons a b _ _ q ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨wInt s(a, b) + d, by simp [SimpleGraph.walkLength_cons, hd]⟩

/-- Exactness of `M` synchronous iterations of `lddRelaxSpec`: on any positive-integer-weighted
graph (`wInt ≥ 1`), every vertex `u` converges to its exact discrete MPX center `mpxCenter`. -/
theorem lddRelaxSpec_iter_eq_mpxCenter {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {wInt : Sym2 V → ℕ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 1 ≤ wInt s(a, b))
    (M : ℕ) (r : V → Fin (M + 1)) (u : V) :
    (((lddRelaxSpec wInt M).step G)^[M]
        (fun v ↦ some (⟨M - (r v).val, by omega⟩, v)) u).map Prod.snd =
      some (mpxCenter G (fun e ↦ (wInt e : ℝ)) (fun v ↦ ((r v).val : ℝ)) u) := by
  classical
  let wR : Sym2 V → ℝ := fun e ↦ (wInt e : ℝ)
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ wR s(a, b) := fun _ _ _ ↦ Nat.cast_nonneg _
  let rR : V → ℝ := fun v ↦ ((r v).val : ℝ)
  let optC : V → V := fun v ↦ mpxCenter G wR rR v
  let dToC : V → ℕ := fun v ↦
    (exists_nat_vertexDist_mpc (G := G) (wInt := wInt)
      (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) v)).choose
  have hdToC : ∀ v : V, SimpleGraph.vertexDist G wR v (optC v) = (dToC v : ℝ) := fun v ↦
    (exists_nat_vertexDist_mpc (G := G) (wInt := wInt)
      (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) v)).choose_spec
  have hopt_le_init : ∀ v : V, M - (r (optC v)).val + dToC v ≤ M - (r v).val := by
    intro v
    have hsp := mpxCenter_spec (G := G) (w := wR) (r := rR) v v (SimpleGraph.Reachable.refl v)
    have hself := SimpleGraph.vertexDist_self hw0 v
    have hle : rR v ≤ rR (optC v) - SimpleGraph.vertexDist G wR v (optC v) := by
      simp only [mpxScore_eq_sub, hself, sub_zero] at hsp
      rcases hsp with h | ⟨h, _⟩ <;> linarith
    rw [hdToC v] at hle
    have hleN : (r v).val + dToC v ≤ (r (optC v)).val := by
      have : ((r v).val : ℝ) + (dToC v : ℝ) ≤ ((r (optC v)).val : ℝ) := by
        dsimp only [rR] at hle; linarith
      exact_mod_cast this
    have hrm : (r (optC v)).val ≤ M := Nat.le_of_lt_succ (r (optC v)).isLt
    omega
  let optA : V → ℕ := fun v ↦ M - (r (optC v)).val + dToC v
  have hoptA_le : ∀ v : V, optA v ≤ M := fun v ↦ (hopt_le_init v).trans (Nat.sub_le M _)
  have hoptA_real : ∀ v : V, (optA v : ℝ) = (M : ℝ) - mpxScore G wR rR v (optC v) := by
    intro v
    have hrm : (r (optC v)).val ≤ M := Nat.le_of_lt_succ (r (optC v)).isLt
    simp only [optA, mpxScore_eq_sub, hdToC v, rR]
    rw [Nat.cast_add, Nat.cast_sub hrm]; ring
  let opt : V → Option (Fin (M + 1) × V) := fun v ↦
    some (⟨optA v, Nat.lt_succ_of_le (hoptA_le v)⟩, optC v)
  let init : V → Option (Fin (M + 1) × V) := fun v ↦ some (⟨M - (r v).val, by omega⟩, v)
  let cur : ℕ → V → Option (Fin (M + 1) × V) := fun t ↦ ((lddRelaxSpec wInt M).step G)^[t] init
  -- Step 1: `opt v ≤ cur t v` for all `t` and `v`.
  have hlower : ∀ (t : ℕ) (v : V), lddLe (opt v) (cur t v) := by
    intro t
    induction t with
    | zero =>
      intro v
      change lddLe (some (⟨optA v, _⟩, optC v)) (some (⟨M - (r v).val, _⟩, v))
      have hsp := mpxCenter_spec (G := G) (w := wR) (r := rR) v v (SimpleGraph.Reachable.refl v)
      have hself := SimpleGraph.vertexDist_self hw0 v
      simp only [mpxScore_eq_sub, hself, sub_zero] at hsp
      have hsub : ((M - (r v).val : ℕ) : ℝ) = (M : ℝ) - rR v :=
        Nat.cast_sub (Nat.le_of_lt_succ (r v).isLt)
      rcases hsp with hlt | ⟨heq, hle⟩
      · left
        have hR : (optA v : ℝ) < ((M - (r v).val : ℕ) : ℝ) := by
          rw [hoptA_real v, hsub]; simp only [mpxScore_eq_sub] at hlt ⊢; linarith
        exact_mod_cast hR
      · right
        refine ⟨Fin.ext ?_, hle⟩
        have hR : (optA v : ℝ) = ((M - (r v).val : ℕ) : ℝ) := by
          rw [hoptA_real v, hsub]; simp only [mpxScore_eq_sub] at heq ⊢; linarith
        exact_mod_cast hR
    | succ t ih =>
      intro v
      dsimp only [cur]
      rw [Function.iterate_succ_apply', MPCRelaxSpec.step_eq]
      refine le_lddBest (ih v) (le_lddRelaxSpec_finsetFold wInt M _ _ _ fun b hb ↦ ?_)
      have hadj : G.Adj v b := (G.mem_neighborFinset v b).mp hb
      refine lddLe_trans ?_ (lddRelaxSpec_relax_mono wInt M v b (ih b))
      -- Show `opt v ≤ relax v b (opt b)`.
      dsimp only [lddRelaxSpec, opt]
      split_ifs with hleM
      · have hreach : G.Reachable v (optC b) :=
          hadj.reachable.trans (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) b)
        have hsp := mpxCenter_spec (G := G) (w := wR) (r := rR) v (optC b) hreach
        have htri : SimpleGraph.vertexDist G wR v (optC b) ≤
            wR s(v, b) + SimpleGraph.vertexDist G wR b (optC b) :=
          (SimpleGraph.vertexDist_triangle hw0 hadj.reachable
            (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) b)).trans
            (add_le_add (SimpleGraph.vertexDist_adj_le hw0 hadj) le_rfl)
        have hscore : mpxScore G wR rR b (optC b) - wR s(v, b) ≤ mpxScore G wR rR v (optC b) := by
          rw [mpxScore_eq_sub, mpxScore_eq_sub]; linarith
        have hsumR : ((optA b + wInt s(v, b) : ℕ) : ℝ) =
            (M : ℝ) - (mpxScore G wR rR b (optC b) - wR s(v, b)) := by
          rw [Nat.cast_add, hoptA_real b]; dsimp only [wR]; ring
        rcases hsp with hlt | ⟨heq, hle⟩
        · left
          have hR : (optA v : ℝ) < ((optA b + wInt s(v, b) : ℕ) : ℝ) := by
            rw [hoptA_real v, hsumR]; linarith
          exact_mod_cast hR
        · by_cases hlt' : (optA v : ℝ) < ((optA b + wInt s(v, b) : ℕ) : ℝ)
          · left; exact_mod_cast hlt'
          · right
            have hleR : (optA v : ℝ) ≤ ((optA b + wInt s(v, b) : ℕ) : ℝ) := by
              rw [hoptA_real v, hsumR]; linarith
            have heqR : (optA v : ℝ) = ((optA b + wInt s(v, b) : ℕ) : ℝ) :=
              le_antisymm hleR (le_of_not_gt hlt')
            exact ⟨Fin.ext (by exact_mod_cast heqR), hle⟩
      · trivial
  -- Step 2: `cur (t + 1) v ≤ cur t v` (monotonicity in `t`).
  have hcur_mono : ∀ (t₁ t₂ : ℕ), t₁ ≤ t₂ → ∀ v, lddLe (cur t₂ v) (cur t₁ v) := by
    intro t₁ t₂ hle
    induction hle with
    | refl => intro v; exact lddLe_refl _
    | @step k _ ih =>
      intro v
      dsimp only [cur]
      rw [Function.iterate_succ_apply', MPCRelaxSpec.step_eq]
      exact lddLe_trans (lddBest_le_left _ _) (ih v)
  -- Step 3: `optA v ≤ t → cur t v ≤ opt v`.
  have hupper : ∀ (t : ℕ) (v : V), optA v ≤ t → lddLe (cur t v) (opt v) := by
    have hwalk0 : ∀ (x y : V) (p : G.Walk x y), SimpleGraph.walkLength wR p = 0 → x = y := by
      intro x y p hp
      cases p with
      | nil => rfl
      | @cons _ b _ hadj q =>
        rw [SimpleGraph.walkLength_cons] at hp
        have h1 : (1 : ℝ) ≤ wR s(x, b) := by dsimp only [wR]; exact_mod_cast hw hadj
        have h2 : 0 ≤ SimpleGraph.walkLength wR q := SimpleGraph.walkLength_nonneg wR hw0 q
        linarith
    have hwalk_step : ∀ (x y : V) (p : G.Walk x y), x ≠ y →
        ∃ (b : V) (hadj : G.Adj x b) (q : G.Walk b y),
          SimpleGraph.walkLength wR p = wR s(x, b) + SimpleGraph.walkLength wR q := by
      intro x y p hne
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ b _ hadj q => exact ⟨b, hadj, q, SimpleGraph.walkLength_cons wR hadj q⟩
    have hzero_eq : ∀ v : V, dToC v = 0 → v = optC v := by
      intro v hdv0
      have hdist0 : SimpleGraph.vertexDist G wR v (optC v) = 0 := by rw [hdToC v, hdv0]; simp
      obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw0
        (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) v)
      exact hwalk0 v (optC v) p (hp.trans hdist0)
    have hzero_init : ∀ v : V, dToC v = 0 → cur 0 v = opt v := by
      intro v hdv0
      have hv_eq : v = optC v := hzero_eq v hdv0
      dsimp only [cur, init, opt]
      refine congrArg some (Prod.ext (Fin.ext ?_) hv_eq)
      dsimp only [optA]; rw [← hv_eq, hdv0]; omega
    intro t
    induction t with
    | zero =>
      intro v hv0
      have hdv0 : dToC v = 0 := by dsimp only [optA] at hv0; omega
      rw [hzero_init v hdv0]; exact lddLe_refl _
    | succ t ih =>
      intro v hvt
      by_cases hdv0 : dToC v = 0
      · rw [← hzero_init v hdv0]; exact hcur_mono 0 (t + 1) (Nat.zero_le _) v
      · have hne : v ≠ optC v := by
          intro heq
          have h0 : SimpleGraph.vertexDist G wR v (optC v) = 0 := by
            rw [← heq]; exact SimpleGraph.vertexDist_self hw0 v
          rw [hdToC v] at h0
          exact hdv0 (by exact_mod_cast h0)
        obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw0
          (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) v)
        obtain ⟨b, hadj, q, hplen⟩ := hwalk_step v (optC v) p hne
        rw [hplen] at hp
        have hdist_b : SimpleGraph.vertexDist G wR b (optC v) =
            SimpleGraph.vertexDist G wR v (optC v) - wR s(v, b) := by
          have hle1 : SimpleGraph.vertexDist G wR b (optC v) ≤
              SimpleGraph.walkLength wR q := SimpleGraph.vertexDist_le hw0 q
          have htri : SimpleGraph.vertexDist G wR v (optC v) ≤
              wR s(v, b) + SimpleGraph.vertexDist G wR b (optC v) :=
            (SimpleGraph.vertexDist_triangle hw0 hadj.reachable q.reachable).trans
              (add_le_add (SimpleGraph.vertexDist_adj_le hw0 hadj) le_rfl)
          linarith
        have hoptC_b : optC b = optC v := by
          have hsp_b := mpxCenter_spec (G := G) (w := wR) (r := rR) b (optC v) q.reachable
          have hsp_v := mpxCenter_spec (G := G) (w := wR) (r := rR) v (optC b)
            (hadj.reachable.trans (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) b))
          have htri_vb : SimpleGraph.vertexDist G wR v (optC b) ≤
              wR s(v, b) + SimpleGraph.vertexDist G wR b (optC b) :=
            (SimpleGraph.vertexDist_triangle hw0 hadj.reachable
              (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) b)).trans
              (add_le_add (SimpleGraph.vertexDist_adj_le hw0 hadj) le_rfl)
          have hscore_eq : mpxScore G wR rR b (optC v) =
              mpxScore G wR rR v (optC v) + wR s(v, b) := by
            rw [mpxScore_eq_sub, mpxScore_eq_sub]; linarith
          have hscore_vb : mpxScore G wR rR b (optC b) ≤
              mpxScore G wR rR v (optC b) + wR s(v, b) := by
            rw [mpxScore_eq_sub, mpxScore_eq_sub]; linarith
          rcases hsp_b with h1 | ⟨h1, h2⟩ <;> rcases hsp_v with h3 | ⟨h3, h4⟩
          · linarith
          · linarith
          · linarith
          · exact le_antisymm h4 h2
        have hdToC_b : dToC b + wInt s(v, b) = dToC v := by
          have hR : (dToC b : ℝ) + (wInt s(v, b) : ℝ) = (dToC v : ℝ) := by
            rw [← hdToC b, hoptC_b, hdist_b, hdToC v]; dsimp only [wR]; ring
          exact_mod_cast hR
        have hoptA_b : optA b + wInt s(v, b) = optA v := by
          dsimp only [optA]; rw [hoptC_b]; omega
        have hw1 : 1 ≤ wInt s(v, b) := hw hadj
        have hbt : optA b ≤ t := by omega
        have hstep_b : lddLe (cur (t + 1) v) ((lddRelaxSpec wInt M).relax v b (cur t b)) := by
          dsimp only [cur]
          rw [Function.iterate_succ_apply', MPCRelaxSpec.step_eq]
          exact lddLe_trans (lddBest_le_right _ _)
            (lddRelaxSpec_finsetFold_le wInt M _ _ ((G.mem_neighborFinset v b).mpr hadj))
        have hrel_opt : (lddRelaxSpec wInt M).relax v b (opt b) = opt v := by
          dsimp only [lddRelaxSpec, opt]
          have hleM : optA b + wInt s(v, b) ≤ M := hoptA_b.symm ▸ hoptA_le v
          rw [dite_eq_left_of_eq_true (eq_true hleM)]
          exact congrArg some (Prod.ext (Fin.ext hoptA_b) hoptC_b)
        exact lddLe_trans hstep_b
          (hrel_opt ▸ lddRelaxSpec_relax_mono wInt M v b (ih b hbt))
  have heq : cur M u = opt u := lddLe_antisymm (hupper M u (hoptA_le u)) (hlower M u)
  change (cur M u).map Prod.snd = _
  rw [heq]; rfl

/-! ### `lem:MPC_covers`: Limited Neighborhood Covers in Sublinear-Memory MPC (`main.tex:305`) -/

/-- **MPC Limited Neighborhood Cover (`lem:MPC_covers`, single scale)** (`main.tex:304-307`):
For any weighted graph `(G, w)` with `n = |V| ≥ 2` and positive edge weights, hop limit `ℓ ≥ 1`,
distance threshold `W > 0`, failure exponent `c ≥ 1`, and sublinear memory exponent `0 < γ ≤ 1`:
running `T = ⌈4(c + 1) log n⌉` parallel copies of `mpcTreeRelaxProto G (lddRelaxSpec wInt M) B`
with `B = max 2 ⌈n^γ⌉` and `wInt = roundedIntWeight w (W / ℓ)` executes in
`R = M * (2 * d + 1) ≤ M * (2 * ⌈2 / γ⌉ + 1) = O((ℓ / γ) log n)` MPC rounds with per-machine
memory `S = 4 * B = O(n^γ)` and total memory `≤ 12 * T * (2 * m + n + B) = O((m + n + n^γ) log n)`,
and w.h.p. (`≥ 1 - n⁻ᶜ`) outputs an `ℓ`-limited `W`-neighborhood cover of strong diameter
`≤ 2 * (W / ℓ) * M ≤ 12 * W * (log n + 3)` and overlap `≤ T`. -/
theorem mpc_limited_neighborhood_cover {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (hn : 2 ≤ Fintype.card V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {W : ℝ} (hW : 0 < W) {c : ℕ} (hc : 1 ≤ c) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let n : ℕ := Fintype.card V
    let B : ℕ := mpcBlockSize n γ
    let hB : 2 ≤ B := two_le_mpcBlockSize n γ
    let hn1 : 1 ≤ n := by omega
    let L : ℕ := ((mpcSortedItems G).length + B - 1) / B
    let d : ℕ := mpcTreeHeight B L
    let η : ℝ := W / (ℓ : ℝ)
    let α : ℝ := 1 / ((4 * ℓ + 1 : ℕ) : ℝ)
    let M : ℕ := Nat.ceil (((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3))
    let T : ℕ := Nat.ceil (4 * ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ))
    let hα : 0 < α := by positivity
    let P := mpcParallelCopy T (mpcTreeRelaxProto G (lddRelaxSpec (roundedIntWeight w η) M)
      B hB hn1)
    let R : ℕ := M * (2 * d + 1)
    let inpOf : (Fin T → V → Fin (M + 1)) →
        Fin (T * mpcTreeMachines B L) →
        List (MPCTreeWord V (Option (Fin (M + 1) × V)) (mpcSortedItems G).length) :=
      fun rs ↦ mpcCopyInput fun s ↦ mpcTreeInitInput G B fun v ↦
        some (⟨M - (rs s v).val, by omega⟩, v)
    ((4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8) ∧
    (∀ rs, P.ValidMPC (4 * B) (inpOf rs) R) ∧
    (MPCProtocol.totalMemory (T * mpcTreeMachines B L) (4 * B) ≤
      12 * T * (2 * edgeCount G + n + B)) ∧
    ((R : ℝ) ≤ 60 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ) ∧
    (2 * η * (M : ℝ) ≤ 12 * W * (Real.log (n : ℝ) + 3)) ∧
    ((multiRunMPXPMF V α hα M T).toOuterMeasure
      { rs | IsLimitedNeighborhoodCover G w ℓ W (2 * η * (M : ℝ)) T
          (clustersOfMultiCenters fun u s ↦
            ((P.run (inpOf rs) R s u).map Prod.snd).getD u) }).toReal ≥
      1 - (n : ℝ)⁻¹ ^ c := by
  classical
  intro n B hB hn1 L d η α M T hα P R inpOf
  have hS : (4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8 := by
    have := mpcBlockSize_le n γ; linarith
  have hvalid : ∀ rs, P.ValidMPC (4 * B) (inpOf rs) R := fun rs ↦
    mpcParallelCopy_valid _ (4 * B) _ R fun s ↦
      mpcTreeRelaxProto_valid G _ B hB hn1 _ M
  have hmem : MPCProtocol.totalMemory (T * mpcTreeMachines B L) (4 * B) ≤
      12 * T * (2 * edgeCount G + n + B) :=
    mpcParallelCopy_tree_totalMemory_le G T B hB hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hM_le : (M : ℝ) ≤ 6 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) := by
    have hlt := Nat.ceil_lt_add_one
      (show 0 ≤ ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) by positivity)
    have h41 : ((4 * ℓ + 1 : ℕ) : ℝ) ≤ 5 * (ℓ : ℝ) := by push_cast; linarith
    have hprod : ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) ≤
        5 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right h41 (by linarith)
    nlinarith
  have hd_le : (2 * d + 1 : ℝ) ≤ 10 / γ := by
    have hdN : d ≤ Nat.ceil (2 / γ) := mpcTreeHeight_le_of_blockSize G hn hγ0
    have hdR : (d : ℝ) ≤ 2 / γ + 1 :=
      (Nat.cast_le.mpr hdN).trans (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
    have h2d : 2 * (d : ℝ) + 1 ≤ 2 * (2 / γ) + 3 := by linarith
    have h3 : (3 : ℝ) ≤ 3 / γ := by linarith [show 3 / γ = 3 * (1 / γ) by ring]
    have hsum : 2 * (2 / γ) + 3 / γ ≤ 10 / γ := by
      have : 0 < 1 / γ := one_div_pos.mpr hγ0
      nlinarith [show 2 / γ = 2 * (1 / γ) by ring, show 3 / γ = 3 * (1 / γ) by ring,
        show 10 / γ = 10 * (1 / γ) by ring]
    linarith
  have hR_le : (R : ℝ) ≤ 60 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ := by
    have hRcast : (R : ℝ) = (M : ℝ) * (2 * (d : ℝ) + 1) := by dsimp only [R]; push_cast; ring
    rw [hRcast]
    calc (M : ℝ) * (2 * (d : ℝ) + 1)
        ≤ (6 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3)) * (10 / γ) :=
          mul_le_mul hM_le hd_le (by positivity) (by positivity)
      _ = 60 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ := by ring
  obtain ⟨_, _, hdiam, hprob⟩ := congest_limited_neighborhood_cover hw hn hℓ hW hc
  have hη : 0 < η := div_pos hW (by positivity)
  have hwInt_pos : ∀ ⦃a b : V⦄, G.Adj a b → 1 ≤ roundedIntWeight w η s(a, b) :=
    roundedIntWeight_pos hw hη
  have hM_pos : 1 ≤ M := by
    have hgt : (0 : ℝ) < ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hgt).ne'
  have hout_eq : ∀ rs,
      (fun u s ↦ ((P.run (inpOf rs) R s u).map Prod.snd).getD u) =
        (multiRunLDD (roundedIntWeight w η) M T).run G (fun v s ↦ rs s v) (T * M) := by
    intro rs; funext u s
    rw [mpcParallelCopy_run, mpcTreeRelaxProto_correct,
      lddRelaxSpec_iter_eq_mpxCenter hwInt_pos M (rs s) u,
      multiRunLDD_run_eq hwInt_pos hM_pos T rs u s]
    rfl
  refine ⟨hS, hvalid, hmem, hR_le, hdiam, ?_⟩
  simpa only [hout_eq] using hprob

/-- **Multi-Scale Parallel MPC Limited Neighborhood Covers (`lem:MPC_covers`, `K` scales in
parallel)** (`main.tex:304-307`): running `K` distance thresholds `W : Fin K → ℝ` in parallel
preserves the exact `O((ℓ / γ) log n)` round complexity and `O(n^γ)` per-machine memory while
scaling total memory by `K` (`O(K * T * (m + n + n^γ)) = O((m + n + n^γ) log² n)` for
`K = O(log n)`). -/
theorem mpc_multi_scale_neighborhood_cover {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (hn : 2 ≤ Fintype.card V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {K : ℕ} (W : Fin K → ℝ) (hW : ∀ i, 0 < W i)
    {c : ℕ} (hc : 1 ≤ c) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let n : ℕ := Fintype.card V
    let B : ℕ := mpcBlockSize n γ
    let L : ℕ := ((mpcSortedItems G).length + B - 1) / B
    let d : ℕ := mpcTreeHeight B L
    let M : ℕ := Nat.ceil (((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3))
    let T : ℕ := Nat.ceil (4 * ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ))
    let α : ℝ := 1 / ((4 * ℓ + 1 : ℕ) : ℝ)
    let hα : 0 < α := by positivity
    let R : ℕ := M * (2 * d + 1)
    ((4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8) ∧
    (MPCProtocol.totalMemory (K * (T * mpcTreeMachines B L)) (4 * B) ≤
      12 * K * T * (2 * edgeCount G + n + B)) ∧
    ((R : ℝ) ≤ 60 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ) ∧
    ∀ i : Fin K,
      let η := W i / (ℓ : ℝ)
      let P := mpcParallelCopy T (mpcTreeRelaxProto G (lddRelaxSpec (roundedIntWeight w η) M)
        B (two_le_mpcBlockSize n γ) (by omega))
      let inpOf : (Fin T → V → Fin (M + 1)) →
          Fin (T * mpcTreeMachines B L) →
          List (MPCTreeWord V (Option (Fin (M + 1) × V)) (mpcSortedItems G).length) :=
        fun rs ↦ mpcCopyInput fun s ↦ mpcTreeInitInput G B fun v ↦
          some (⟨M - (rs s v).val, by omega⟩, v)
      (∀ rs, P.ValidMPC (4 * B) (inpOf rs) R) ∧
      ((multiRunMPXPMF V α hα M T).toOuterMeasure
        { rs | IsLimitedNeighborhoodCover G w ℓ (W i) (2 * η * (M : ℝ)) T
            (clustersOfMultiCenters fun u s ↦
              ((P.run (inpOf rs) R s u).map Prod.snd).getD u) }).toReal ≥
        1 - (n : ℝ)⁻¹ ^ c := by
  intro n B L d M T α hα R
  have hS : (4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8 := by
    have := mpcBlockSize_le n γ; linarith
  have hmem : MPCProtocol.totalMemory (K * (T * mpcTreeMachines B L)) (4 * B) ≤
      12 * K * T * (2 * edgeCount G + n + B) := by
    have h1 := mpcParallelCopy_tree_totalMemory_le G (K * T) B (two_le_mpcBlockSize n γ) (by omega)
    dsimp only at h1
    rw [MPCProtocol.totalMemory_eq_mul] at h1 ⊢
    calc K * (T * mpcTreeMachines B L) * (4 * B)
        = (K * T) * mpcTreeMachines B L * (4 * B) := by ring
      _ ≤ 12 * (K * T) * (2 * edgeCount G + n + B) := h1
      _ = 12 * K * T * (2 * edgeCount G + n + B) := by ring
  have hR : (R : ℝ) ≤ 60 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ := by
    have hsingle := mpc_limited_neighborhood_cover (G := G) hw hn hℓ
      (W := 1) one_pos hc hγ0 hγ1
    exact hsingle.2.2.2.1
  refine ⟨hS, hmem, hR, fun i ↦ ?_⟩
  have hi := mpc_limited_neighborhood_cover (G := G) hw hn hℓ (hW i) hc hγ0 hγ1
  exact ⟨hi.2.1, hi.2.2.2.2.2⟩

/-! ### Case-1 Counterexample: Sparse-Graph Total Memory on Augmented `G ⊔ H` (`main.tex:312,
  318`) -/

/-- **Case-1 Counterexample (`main.tex:312, 318`)**:
On a sparse connected graph (`m = n - 1`, e.g., a path on `n` vertices) augmented with a hopset `H`
having `|E(H)| ≥ c_H * n^{3/2}` edges (`c_H > 0`), storing `⌊√n⌋` parallel Bellman–Ford copies on
`G ⊔ H` (each requiring `2 * (m + |E(H)|)` directed edge records) uses
`2 * (m + |E(H)|) * ⌊√n⌋ ≥ c_H * n²` words, which strictly exceeds `C * m * √n` for EVERY constant
`C > 0` for sufficiently large `n`. Thus the sharp total memory bound for `Θ(√n)`-source MPC
Bellman–Ford on `G ⊔ H` is `Õ((m + |E(H)|) √n) = Õ(m √n + n²)`, matching `Õ(m √n)` when
`m = Ω(n^{3/2})` (while SSSP uses `Õ(m + n^{3/2}) = Õ(m √n)` on every connected graph). -/
theorem mpc_augmented_bellman_ford_memory_exceeds_sparse {cH C : ℝ} (hcH : 0 < cH) (hC : 0 < C) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)),
      edgeCount G = n - 1 ∧
      ∀ (H : SimpleGraph (Fin n)),
        cH * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (edgeCount H : ℝ) →
        C * (edgeCount G : ℝ) * Real.sqrt (n : ℝ) <
          (2 * (edgeCount G + edgeCount H) * Nat.sqrt n : ℝ) := by
  let k : ℕ := max 2 (Nat.ceil (C / cH) + 1)
  let n : ℕ := k * k
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hn2 : 2 ≤ n := by dsimp only [n]; nlinarith
  -- Construct the path graph `P_n` on `Fin n` with `edgeCount = n - 1`.
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ by omega⟩ }
  have hG_edges : edgeCount G = n - 1 := by
    classical
    rw [edgeCount_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    let f : Fin (n - 1) → Sym2 (Fin n) := fun i ↦
      s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
    have hbij : G.edgeFinset = Finset.univ.image f := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, Finset.mem_univ, true_and]
        constructor
        · rintro (hab | hba)
          · refine ⟨⟨a.val, by omega⟩, ?_⟩
            dsimp only [f]; rw [Sym2.eq_iff]; exact Or.inl ⟨Fin.ext rfl, Fin.ext hab⟩
          · refine ⟨⟨b.val, by omega⟩, ?_⟩
            rw [Sym2.eq_swap]; dsimp only [f]; rw [Sym2.eq_iff]
            exact Or.inl ⟨Fin.ext rfl, Fin.ext hba⟩
        · rintro ⟨i, hi⟩
          rw [Sym2.eq_iff] at hi
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp only at *; omega
          · right; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp only at *; omega
    have hinj : Function.Injective f := by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp only at *; omega
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨n, hn2, G, hG_edges, fun H hH ↦ ?_⟩
  have hsqrt_nat : Nat.sqrt n = k := Nat.sqrt_eq k
  have hsqrt_real : Real.sqrt (n : ℝ) = (k : ℝ) := by
    dsimp only [n]; push_cast
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg k)]
  have hn_rpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) ^ 3 := by
    have hkn : (n : ℝ) = (k : ℝ) ^ 2 := by dsimp only [n]; push_cast; ring
    rw [hkn, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have hk_gt : C / cH < (k : ℝ) := by
    have h1 : C / cH ≤ (Nat.ceil (C / cH) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C / cH) + 1 : ℕ) ≤ k := le_max_right 2 _
    have h3 : (Nat.ceil (C / cH) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hCk : C < cH * (k : ℝ) := by
    have h1 := (div_lt_iff₀ hcH).mp hk_gt; linarith
  have hG_lt : (edgeCount G : ℝ) < (k : ℝ) ^ 2 := by
    rw [hG_edges]
    have h1 : (n - 1 : ℕ) < n := by omega
    have h2 : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h1
    have h3 : (n : ℝ) = (k : ℝ) ^ 2 := by dsimp only [n]; push_cast; ring
    linarith
  rw [hsqrt_real, hsqrt_nat]
  rw [hn_rpow] at hH
  have hLHS : C * (edgeCount G : ℝ) * (k : ℝ) < C * (k : ℝ) ^ 3 := by
    have : C * (edgeCount G : ℝ) * (k : ℝ) < C * (k : ℝ) ^ 2 * (k : ℝ) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hG_lt hC) hk_pos
    linarith [show C * (k : ℝ) ^ 2 * (k : ℝ) = C * (k : ℝ) ^ 3 by ring]
  have hRHS : cH * (k : ℝ) ^ 4 ≤ (2 * (edgeCount G + edgeCount H) * k : ℝ) := by
    have hG_nn : (0 : ℝ) ≤ (edgeCount G : ℝ) := Nat.cast_nonneg _
    have hH' : cH * (k : ℝ) ^ 3 ≤ (edgeCount G : ℝ) + (edgeCount H : ℝ) := by linarith
    have h2 : 2 * (cH * (k : ℝ) ^ 3) * (k : ℝ) ≤
        2 * ((edgeCount G : ℝ) + (edgeCount H : ℝ)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    nlinarith [pow_pos hk_pos 3]
  have hmid : C * (k : ℝ) ^ 3 < cH * (k : ℝ) ^ 4 := by
    have : C * (k : ℝ) ^ 3 < (cH * (k : ℝ)) * (k : ℝ) ^ 3 :=
      mul_lt_mul_of_pos_right hCk (pow_pos hk_pos 3)
    linarith [show (cH * (k : ℝ)) * (k : ℝ) ^ 3 = cH * (k : ℝ) ^ 4 by ring]
  linarith

/-! ### MPC Multi-Source & Single-Source Shortest-Path Queries (`main.tex:119, 122-124, 315-317`) -/

/-- **MPC Multi-Source Shortest-Path Query (`main.tex:122-124, 315-317`)**:
Given a `(β, ε)`-hopset `(H, wH)` of `(G, w)` (`n = |V| ≥ 2`), any `k_src` source vertices
`src : Fin k_src → V`, and sublinear memory exponent `0 < γ ≤ 1`, running `k_src` parallel copies
of `mpcTreeRelaxProto (G ⊔ H) (bellmanFordRelaxSpec (unionWeight G H w wH)) B` for
`R = β * (2 * d + 1) ≤ β * (2 * ⌈2 / γ⌉ + 1) = O(β / γ)` MPC rounds satisfies `ValidMPC` with:
- per-machine memory `S = 4 * B ≤ 4 * n^γ + 8 = O(n^γ)`,
- total memory `≤ 12 * k_src * (2 * (edgeCount G + edgeCount H) + n + B)`,
and outputs exact `(1 + ε)`-approximate shortest-path distances from every `src i` to every `u`. -/
theorem mpc_mssp {V : Type u} [Fintype V] [LinearOrder V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {w wH : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hwH : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ wH s(a, b))
    (hn : 2 ≤ Fintype.card V) {β : ℕ} {ε : ℝ}
    (hHop : IsHopset G w H wH β ε)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {k_src : ℕ} (src : Fin k_src → V) :
    let n : ℕ := Fintype.card V
    let B : ℕ := mpcBlockSize n γ
    let hB : 2 ≤ B := two_le_mpcBlockSize n γ
    let hn1 : 1 ≤ n := by omega
    let G' := G ⊔ H
    let w' := unionWeight G H w wH
    let L : ℕ := ((mpcSortedItems G').length + B - 1) / B
    let d : ℕ := mpcTreeHeight B L
    let P := mpcParallelCopy k_src (mpcTreeRelaxProto G' (bellmanFordRelaxSpec w') B hB hn1)
    let inp := mpcCopyInput fun i ↦ mpcTreeInitInput G' B fun v ↦
      if v = src i then (0 : ℝ≥0∞) else ⊤
    let R : ℕ := β * (2 * d + 1)
    ((4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8) ∧
    P.ValidMPC (4 * B) inp R ∧
    (MPCProtocol.totalMemory (k_src * mpcTreeMachines B L) (4 * B) ≤
      12 * k_src * (2 * (edgeCount G + edgeCount H) + n + B)) ∧
    ((R : ℝ) ≤ 10 * (β : ℝ) / γ) ∧
    (∀ (i : Fin k_src) (u : V),
      graphDist G w u (src i) ≤ P.run inp R i u ∧
      P.run inp R i u ≤ ENNReal.ofReal (1 + ε) * graphDist G w u (src i)) := by
  intro n B hB hn1 G' w' L d P inp R
  have hS : (4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8 := by
    have := mpcBlockSize_le n γ; linarith
  have hvalid : P.ValidMPC (4 * B) inp R :=
    mpcParallelCopy_valid _ (4 * B) _ R fun i ↦
      mpcTreeRelaxProto_valid G' _ B hB hn1 _ β
  have hmem : MPCProtocol.totalMemory (k_src * mpcTreeMachines B L) (4 * B) ≤
      12 * k_src * (2 * (edgeCount G + edgeCount H) + n + B) := by
    have h1 := mpcParallelCopy_tree_totalMemory_le G' k_src B hB hn1
    have hsup : edgeCount G' ≤ edgeCount G + edgeCount H := by
      rw [edgeCount_eq, edgeCount_eq, edgeCount_eq, SimpleGraph.edgeSet_sup]
      exact Set.ncard_union_le _ _
    exact h1.trans (by gcongr)
  have hR_le : (R : ℝ) ≤ 10 * (β : ℝ) / γ := by
    have hdN : d ≤ Nat.ceil (2 / γ) := mpcTreeHeight_le_of_blockSize G' hn hγ0
    have hdR : (d : ℝ) ≤ 2 / γ + 1 :=
      (Nat.cast_le.mpr hdN).trans (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
    have h2d : (2 * d + 1 : ℝ) ≤ 10 / γ := by
      have : 0 < 1 / γ := one_div_pos.mpr hγ0
      nlinarith [show 2 / γ = 2 * (1 / γ) by ring, show 10 / γ = 10 * (1 / γ) by ring]
    have hRcast : (R : ℝ) = (β : ℝ) * (2 * (d : ℝ) + 1) := by dsimp only [R]; push_cast; ring
    rw [hRcast]
    calc (β : ℝ) * (2 * (d : ℝ) + 1)
        ≤ (β : ℝ) * (10 / γ) := mul_le_mul_of_nonneg_left h2d (Nat.cast_nonneg β)
      _ = 10 * (β : ℝ) / γ := by ring
  refine ⟨hS, hvalid, hmem, hR_le, fun i u ↦ ?_⟩
  rw [mpcParallelCopy_run, mpcTreeRelaxProto_correct,
    bellmanFordRelaxSpec_iter (unionWeight_nonneg hw hwH) (src i) β u]
  exact hHop.2 u (src i)

/-- **MPC Single-Source Shortest-Path Query with Genuine `Õ(m √n)` Total Memory (`main.tex:119`)**:
On any connected graph (`m ≥ n - 1`, `n ≥ 2`) with a `(β, ε)`-hopset of size `|E(H)| ≤ C_H n^{3/2}`,
single-source Bellman–Ford (`k_src = 1`) executes in `O(β / γ)` MPC rounds with per-machine memory
`O(n^γ)` and total memory `≤ 12 * (2 * m + 2 * C_H * n^{3/2} + n + n^γ + 2) = O((1 + C_H) m √n)`.
-/
theorem mpc_sssp_sparse_memory {V : Type u} [Fintype V] [LinearOrder V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {w wH : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hwH : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ wH s(a, b))
    (hn : 2 ≤ Fintype.card V) (hconn : Fintype.card V - 1 ≤ edgeCount G)
    {β : ℕ} {ε C_H : ℝ} (hCH : 0 ≤ C_H)
    (hHop : IsHopset G w H wH β ε)
    (hHsz : (edgeCount H : ℝ) ≤ C_H * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (s : V) :
    let n : ℕ := Fintype.card V
    let B : ℕ := mpcBlockSize n γ
    let G' := G ⊔ H
    let w' := unionWeight G H w wH
    let L : ℕ := ((mpcSortedItems G').length + B - 1) / B
    let d : ℕ := mpcTreeHeight B L
    let P := mpcTreeRelaxProto G' (bellmanFordRelaxSpec w') B (two_le_mpcBlockSize n γ) (by omega)
    let inp := mpcTreeInitInput G' B fun v ↦ if v = s then (0 : ℝ≥0∞) else ⊤
    let R : ℕ := β * (2 * d + 1)
    P.ValidMPC (4 * B) inp R ∧
    ((MPCProtocol.totalMemory (mpcTreeMachines B L) (4 * B) : ℝ) ≤
      (96 + 48 * C_H) * (edgeCount G : ℝ) * Real.sqrt (n : ℝ)) ∧
    ((R : ℝ) ≤ 10 * (β : ℝ) / γ) ∧
    (∀ u : V, graphDist G w u s ≤ P.run inp R u ∧
      P.run inp R u ≤ ENNReal.ofReal (1 + ε) * graphDist G w u s) := by
  intro n B G' w' L d P inp R
  have hmssp := mpc_mssp hw hwH hn hHop hγ0 hγ1 (k_src := 1) (fun _ ↦ s)
  have hvalid : P.ValidMPC (4 * B) inp R :=
    mpcTreeRelaxProto_valid G' _ B (two_le_mpcBlockSize n γ) (by omega) _ β
  have hmemN : MPCProtocol.totalMemory (mpcTreeMachines B L) (4 * B) ≤
      12 * (2 * (edgeCount G + edgeCount H) + n + B) := by
    have h1 := hmssp.2.2.1
    simpa [MPCProtocol.totalMemory_eq_mul] using h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
  have hm_ge : (n : ℝ) / 2 ≤ (edgeCount G : ℝ) := by
    have h1 : (n - 1 : ℕ) ≤ edgeCount G := hconn
    have h2 : (n : ℝ) - 1 ≤ (edgeCount G : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) ≤ (edgeCount G : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (edgeCount G : ℝ) := by
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
    norm_num
  have hB_le : (B : ℝ) ≤ (n : ℝ) + 2 := by
    have h1 : (B : ℝ) ≤ (n : ℝ) ^ γ + 2 := mpcBlockSize_le n γ
    have h2 : (n : ℝ) ^ γ ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hγ1
    rw [Real.rpow_one] at h2
    linarith
  have hmemR : (MPCProtocol.totalMemory (mpcTreeMachines B L) (4 * B) : ℝ) ≤
      (96 + 48 * C_H) * (edgeCount G : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : (MPCProtocol.totalMemory (mpcTreeMachines B L) (4 * B) : ℝ) ≤
        12 * (2 * ((edgeCount G : ℝ) + (edgeCount H : ℝ)) + (n : ℝ) + (B : ℝ)) := by
      exact_mod_cast hmemN
    have hH_le' : (edgeCount H : ℝ) ≤ 2 * C_H * (edgeCount G : ℝ) * Real.sqrt (n : ℝ) := by
      calc (edgeCount H : ℝ) ≤ C_H * (n : ℝ) ^ ((3 : ℝ) / 2) := hHsz
        _ = C_H * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hn32]; ring
        _ ≤ C_H * (2 * (edgeCount G : ℝ)) * Real.sqrt (n : ℝ) := by
            have hcs : 0 ≤ C_H * Real.sqrt (n : ℝ) := mul_nonneg hCH (Real.sqrt_nonneg _)
            nlinarith
        _ = 2 * C_H * (edgeCount G : ℝ) * Real.sqrt (n : ℝ) := by ring
    have hrest : 2 * (edgeCount G : ℝ) + (n : ℝ) + (B : ℝ) ≤
        8 * (edgeCount G : ℝ) * Real.sqrt (n : ℝ) := by
      have hm_le_ms : (edgeCount G : ℝ) ≤ (edgeCount G : ℝ) * Real.sqrt (n : ℝ) :=
        le_mul_of_one_le_right (by linarith) hsqrt_ge1
      nlinarith
    nlinarith
  refine ⟨hvalid, hmemR, hmssp.2.2.2.1, fun u ↦ ?_⟩
  rw [mpcTreeRelaxProto_correct,
    bellmanFordRelaxSpec_iter (unionWeight_nonneg hw hwH) s β u]
  exact hHop.2 u s

end Papers.arxiv_1911_07154

end
