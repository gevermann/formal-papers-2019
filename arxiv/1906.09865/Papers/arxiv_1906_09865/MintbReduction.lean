module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Nickerl, "The Minimum Tollbooth
   Problem in Atomic Network Congestion Games with Unsplittable Flows", arXiv:1906.09865,
   https://arxiv.org/abs/1906.09865. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09865.MintbHelpers
import Mathlib.Tactic.Linarith

/-!
# Hitting Set to Atomic MINTB Graph Construction and Structural Lemmas

This module defines the undirected network congestion game `hsGame n sets`, the reductions
`hittingSetToMINTB` and `hittingSetToSocialOpt`, and proves vertex bounds, latency uniqueness,
well-formedness, neighborhood classifications, and cut-edge classifications for `hsGame`.

## Main definitions

* `Papers.arxiv_1906_09865.hsGame`
* `Papers.arxiv_1906_09865.hittingSetToMINTB`
* `Papers.arxiv_1906_09865.hittingSetToSocialOpt`
* `Papers.arxiv_1906_09865.inLeftCut`

## Main results

* `Papers.arxiv_1906_09865.hsGame_lookupLatency_of_mem`
* `Papers.arxiv_1906_09865.hsGame_wellFormed`
* `Papers.arxiv_1906_09865.hsGame_adj_vS`
* `Papers.arxiv_1906_09865.hsGame_adj_vT`
* `Papers.arxiv_1906_09865.hsGame_adj_vA`
* `Papers.arxiv_1906_09865.hsGame_adj_vD`
* `Papers.arxiv_1906_09865.hsGame_cut_inLeft`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.GameTheory

/-! ### Undirected Hitting Set to Atomic MINTB Network Reduction -/

/-- Block stride `2m + 4` for each variable gadget when there are `m` clauses. -/
abbrev hsBlock (m : ℕ) : ℕ := 2 * m + 4

/-- Vertex `a_u` of variable gadget `u`. -/
abbrev vA (m u : ℕ) : ℕ := u * hsBlock m

/-- Vertex `b_u` of variable gadget `u`. -/
abbrev vB (m u : ℕ) : ℕ := u * hsBlock m + 1

/-- Vertex `d_u` of variable gadget `u`. -/
abbrev vD (m u : ℕ) : ℕ := u * hsBlock m + 2

/-- Vertex `w_u` (entry of blocker chain `P_u^0`) of variable gadget `u`. -/
abbrev vW (m u : ℕ) : ℕ := u * hsBlock m + 3

/-- Vertex `l_{u, j}` on blocker chain `P_u^0` for clause `j`. -/
abbrev vL (m u j : ℕ) : ℕ := u * hsBlock m + 4 + 2 * j

/-- Vertex `r_{u, j}` on blocker chain `P_u^0` for clause `j`. -/
abbrev vR (m u j : ℕ) : ℕ := u * hsBlock m + 5 + 2 * j

/-- Source vertex `s_j` of clause player `q_j`. -/
abbrev vS (n m j : ℕ) : ℕ := n * hsBlock m + 2 * j

/-- Sink vertex `t_j` of clause player `q_j`. -/
abbrev vT (n m j : ℕ) : ℕ := n * hsBlock m + 2 * j + 1

/-- Total number of vertices in the Hitting Set reduction network. -/
abbrev hsNumVertices (n m : ℕ) : ℕ := n * hsBlock m + 2 * m

/-- Capacity overflow penalty `M = 20 m + 9 n + 10`, exceeding any valid hitting-set state's
social cost `≤ 20 m + 9 n`. -/
abbrev hsBigM (n m : ℕ) : ℕ := 20 * m + 9 * n + 10

/-- Decidable check that every set in `x.sets` contains at least one element `< x.numElements`. -/
@[expose] def hsValid (x : HittingSetInstance) : Bool :=
  x.sets.all fun C => C.any fun u => decide (u < x.numElements)

theorem hsValid_eq_all (x : HittingSetInstance) :
    hsValid x = x.sets.all (fun C => C.any fun u => decide (u < x.numElements)) := rfl

theorem hsValid_eq_true_iff (x : HittingSetInstance) :
    hsValid x = true ↔ ∀ C ∈ x.sets, ∃ u ∈ C, u < x.numElements := by
  simp [hsValid, List.all_eq_true, List.any_eq_true]

/-- Variable gadget edges for a single variable `u < n` with `m` clauses and overflow penalty `M`.
-/
@[expose] def hsVarEdges (m M u : ℕ) : List EncodedEdge :=
  [ ⟨vA m u, vB m u, EncodedLatency.cap1 7 M⟩,
    ⟨vA m u, vD m u, EncodedLatency.cap1 2 M⟩,
    ⟨vD m u, vB m u, EncodedLatency.linear 2⟩,
    ⟨vA m u, vW m u, EncodedLatency.cap1 6 M⟩ ] ++
  if m = 0 then
    [ ⟨vW m u, vB m u, EncodedLatency.cap1 0 M⟩ ]
  else
    [ ⟨vW m u, vL m u 0, EncodedLatency.cap1 0 M⟩,
      ⟨vR m u (m - 1), vB m u, EncodedLatency.cap1 0 M⟩ ] ++
    (List.range m).map (fun j => ⟨vL m u j, vR m u j, EncodedLatency.cap1 0 M⟩) ++
    (List.range (m - 1)).map (fun j => ⟨vR m u j, vL m u (j + 1), EncodedLatency.cap1 0 M⟩)

theorem hsVarEdges_eq_append (m M u : ℕ) :
    hsVarEdges m M u =
      [ ⟨vA m u, vB m u, EncodedLatency.cap1 7 M⟩,
        ⟨vA m u, vD m u, EncodedLatency.cap1 2 M⟩,
        ⟨vD m u, vB m u, EncodedLatency.linear 2⟩,
        ⟨vA m u, vW m u, EncodedLatency.cap1 6 M⟩ ] ++
      if m = 0 then
        [ ⟨vW m u, vB m u, EncodedLatency.cap1 0 M⟩ ]
      else
        [ ⟨vW m u, vL m u 0, EncodedLatency.cap1 0 M⟩,
          ⟨vR m u (m - 1), vB m u, EncodedLatency.cap1 0 M⟩ ] ++
        (List.range m).map (fun j => ⟨vL m u j, vR m u j, EncodedLatency.cap1 0 M⟩) ++
        (List.range (m - 1)).map
          (fun j => ⟨vR m u j, vL m u (j + 1), EncodedLatency.cap1 0 M⟩) := rfl

/-- Clause attachment edges for all `j < sets.length` and `u < n` with `u ∈ sets[j]`. -/
@[expose] def hsClauseEdges (n : ℕ) (sets : List (List ℕ)) : List EncodedEdge :=
  let m := sets.length
  let M := hsBigM n m
  (List.range m).flatMap fun j =>
    (List.range n).flatMap fun u =>
      if (sets.getD j []).contains u then
        [ ⟨vS n m j, vL m u j, EncodedLatency.cap1 10 M⟩,
          ⟨vR m u j, vT n m j, EncodedLatency.cap1 10 M⟩ ]
      else []

theorem hsClauseEdges_eq_flatMap (n : ℕ) (sets : List (List ℕ)) :
    hsClauseEdges n sets =
      (List.range sets.length).flatMap fun j =>
        (List.range n).flatMap fun u =>
          if (sets.getD j []).contains u then
            [ ⟨vS n sets.length j, vL sets.length u j,
                EncodedLatency.cap1 10 (hsBigM n sets.length)⟩,
              ⟨vR sets.length u j, vT n sets.length j,
                EncodedLatency.cap1 10 (hsBigM n sets.length)⟩ ]
          else [] := rfl

/-- All edges of the Hitting Set reduction network. -/
@[expose] def hsEdges (n : ℕ) (sets : List (List ℕ)) : List EncodedEdge :=
  let m := sets.length
  let M := hsBigM n m
  ((List.range n).flatMap (hsVarEdges m M)) ++ hsClauseEdges n sets

/-- All `2n + m` players of the Hitting Set reduction network:
`0 .. n-1` are `v_u : d_u → b_u`, `n .. 2n-1` are `p_u : a_u → b_u`, and
`2n .. 2n+m-1` are `q_j : s_j → t_j`. -/
@[expose] def hsPlayers (n m : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (fun u => (vD m u, vB m u)) ++
  (List.range n).map (fun u => (vA m u, vB m u)) ++
  (List.range m).map (fun j => (vS n m j, vT n m j))

theorem hsPlayers_eq_append (n m : ℕ) :
    hsPlayers n m =
      (List.range n).map (fun u => (vD m u, vB m u)) ++
      (List.range n).map (fun u => (vA m u, vB m u)) ++
      (List.range m).map (fun j => (vS n m j, vT n m j)) := rfl

/-- The encoded undirected atomic network congestion game associated with a valid Hitting Set
instance `(n, sets)`. -/
abbrev hsGame (n : ℕ) (sets : List (List ℕ)) : EncodedNetworkGame where
  numVertices := hsNumVertices n sets.length
  edges := hsEdges n sets
  players := hsPlayers n sets.length

/-- Polynomial-time & FPT reduction `HittingSet → AtomicMINTB`. -/
@[expose] def hittingSetToMINTB (x : HittingSetInstance) : AtomicMINTBInstance :=
  if hsValid x then
    ⟨hsGame x.numElements x.sets, x.bound⟩
  else
    ⟨forcedTriangleGame, 0⟩

theorem hittingSetToMINTB_eq_ite (x : HittingSetInstance) :
    hittingSetToMINTB x =
      if hsValid x then ⟨hsGame x.numElements x.sets, x.bound⟩ else ⟨forcedTriangleGame, 0⟩ := rfl

/-- Polynomial-time reduction `HittingSet → SocialOptimumDecision`. -/
@[expose] def hittingSetToSocialOpt (x : HittingSetInstance) : SocialOptimumInstance :=
  if hsValid x then
    ⟨hsGame x.numElements x.sets, 20 * x.sets.length + 8 * x.numElements + x.bound⟩
  else
    ⟨forcedTriangleGame, 0⟩

theorem hittingSetToSocialOpt_eq_ite (x : HittingSetInstance) :
    hittingSetToSocialOpt x =
      if hsValid x then
        ⟨hsGame x.numElements x.sets, 20 * x.sets.length + 8 * x.numElements + x.bound⟩
      else ⟨forcedTriangleGame, 0⟩ := rfl

/-! ### Coordinate Arithmetic and Vertex Bounds -/

theorem block_inj {B u₁ r₁ u₂ r₂ : ℕ} (h1 : r₁ < B) (h2 : r₂ < B)
    (heq : u₁ * B + r₁ = u₂ * B + r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  have hB : 0 < B := by omega
  have hdiv : (u₁ * B + r₁) / B = (u₂ * B + r₂) / B := congrArg (· / B) heq
  have hmod : (u₁ * B + r₁) % B = (u₂ * B + r₂) % B := congrArg (· % B) heq
  rw [Nat.mul_comm u₁ B, Nat.mul_comm u₂ B, Nat.mul_add_div hB, Nat.mul_add_div hB,
    Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_comm u₁ B, Nat.mul_comm u₂ B, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact ⟨hdiv, hmod⟩

theorem vBlock_lt_clauseBase (m : ℕ) {n u r : ℕ} (hu : u < n) (hr : r < hsBlock m) :
    u * hsBlock m + r < n * hsBlock m := by
  have hle : (u + 1) * hsBlock m ≤ n * hsBlock m := Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

theorem vA_lt {n m u : ℕ} (hu : u < n) : vA m u < hsNumVertices n m := by
  have h := vBlock_lt_clauseBase m (r := 0) hu (by unfold hsBlock; omega)
  unfold vA hsNumVertices; omega

theorem vB_lt {n m u : ℕ} (hu : u < n) : vB m u < hsNumVertices n m := by
  have h := vBlock_lt_clauseBase m (r := 1) hu (by unfold hsBlock; omega)
  unfold vB hsNumVertices; omega

theorem vD_lt {n m u : ℕ} (hu : u < n) : vD m u < hsNumVertices n m := by
  have h := vBlock_lt_clauseBase m (r := 2) hu (by unfold hsBlock; omega)
  unfold vD hsNumVertices; omega

theorem vW_lt {n m u : ℕ} (hu : u < n) : vW m u < hsNumVertices n m := by
  have h := vBlock_lt_clauseBase m (r := 3) hu (by unfold hsBlock; omega)
  unfold vW hsNumVertices; omega

theorem vL_lt {n m u j : ℕ} (hu : u < n) (hj : j < m) : vL m u j < hsNumVertices n m := by
  have h := vBlock_lt_clauseBase m (r := 4 + 2 * j) hu (by unfold hsBlock; omega)
  unfold vL hsNumVertices; omega

theorem vR_lt {n m u j : ℕ} (hu : u < n) (hj : j < m) : vR m u j < hsNumVertices n m := by
  have h := vBlock_lt_clauseBase m (r := 5 + 2 * j) hu (by unfold hsBlock; omega)
  unfold vR hsNumVertices; omega

theorem vS_lt {n m j : ℕ} (hj : j < m) : vS n m j < hsNumVertices n m := by
  unfold vS hsNumVertices; omega

theorem vT_lt {n m j : ℕ} (hj : j < m) : vT n m j < hsNumVertices n m := by
  unfold vT hsNumVertices; omega

/-- Vertex `vA m u` as a `Fin (hsNumVertices n m)`. -/
abbrev fA {n m : ℕ} (u : ℕ) (hu : u < n) : Fin (hsNumVertices n m) := ⟨vA m u, vA_lt hu⟩
/-- Vertex `vB m u` as a `Fin (hsNumVertices n m)`. -/
abbrev fB {n m : ℕ} (u : ℕ) (hu : u < n) : Fin (hsNumVertices n m) := ⟨vB m u, vB_lt hu⟩
/-- Vertex `vD m u` as a `Fin (hsNumVertices n m)`. -/
abbrev fD {n m : ℕ} (u : ℕ) (hu : u < n) : Fin (hsNumVertices n m) := ⟨vD m u, vD_lt hu⟩
/-- Vertex `vW m u` as a `Fin (hsNumVertices n m)`. -/
abbrev fW {n m : ℕ} (u : ℕ) (hu : u < n) : Fin (hsNumVertices n m) := ⟨vW m u, vW_lt hu⟩
/-- Vertex `vL m u j` as a `Fin (hsNumVertices n m)`. -/
abbrev fL {n m : ℕ} (u j : ℕ) (hu : u < n) (hj : j < m) : Fin (hsNumVertices n m) :=
  ⟨vL m u j, vL_lt hu hj⟩
/-- Vertex `vR m u j` as a `Fin (hsNumVertices n m)`. -/
abbrev fR {n m : ℕ} (u j : ℕ) (hu : u < n) (hj : j < m) : Fin (hsNumVertices n m) :=
  ⟨vR m u j, vR_lt hu hj⟩
/-- Vertex `vS n m j` as a `Fin (hsNumVertices n m)`. -/
abbrev fS {n m : ℕ} (j : ℕ) (hj : j < m) : Fin (hsNumVertices n m) := ⟨vS n m j, vS_lt hj⟩
/-- Vertex `vT n m j` as a `Fin (hsNumVertices n m)`. -/
abbrev fT {n m : ℕ} (j : ℕ) (hj : j < m) : Fin (hsNumVertices n m) := ⟨vT n m j, vT_lt hj⟩

/-- Adjacency characterization specialized to `hsGame n sets` (aligning `Fin (hsNumVertices ...)`
with `Fin (hsGame n sets).numVertices`). -/
theorem hsGame_adj_iff {n : ℕ} {sets : List (List ℕ)}
    {a b : Fin (hsNumVertices n sets.length)} :
    (hsGame n sets).toSimpleGraph.Adj a b ↔
      a ≠ b ∧ ∃ ed ∈ hsEdges n sets, (ed.u = a.1 ∧ ed.v = b.1) ∨ (ed.u = b.1 ∧ ed.v = a.1) :=
  EncodedNetworkGame.toSimpleGraph_adj (g := hsGame n sets) (a := a) (b := b)

/-! ### Edge Classification and Unique Latencies in `hsGame` -/

/-- Expected latency of any edge in `hsEdges n sets` as a function of its unordered endpoints. -/
private def hsEdgeLatOfPair (n m M a b : ℕ) : EncodedLatency :=
  let B := hsBlock m
  if n * B ≤ a ∨ n * B ≤ b then
    EncodedLatency.cap1 10 M
  else
    let ra := a % B
    let rb := b % B
    if (ra = 0 ∧ rb = 1) ∨ (ra = 1 ∧ rb = 0) then EncodedLatency.cap1 7 M
    else if (ra = 0 ∧ rb = 2) ∨ (ra = 2 ∧ rb = 0) then EncodedLatency.cap1 2 M
    else if (ra = 2 ∧ rb = 1) ∨ (ra = 1 ∧ rb = 2) then EncodedLatency.linear 2
    else if (ra = 0 ∧ rb = 3) ∨ (ra = 3 ∧ rb = 0) then EncodedLatency.cap1 6 M
    else EncodedLatency.cap1 0 M

private theorem hsEdgeLatOfPair_symm (n m M a b : ℕ) :
    hsEdgeLatOfPair n m M a b = hsEdgeLatOfPair n m M b a := by
  unfold hsEdgeLatOfPair
  have h1 : (n * hsBlock m ≤ a ∨ n * hsBlock m ≤ b) ↔ (n * hsBlock m ≤ b ∨ n * hsBlock m ≤ a) :=
    or_comm
  simp only [h1]
  split_ifs <;> try rfl
  all_goals omega

private theorem hsEdgeLatOfPair_eq_of_sym2 {n m M a b c d : ℕ}
    (h : s(a, b) = s(c, d)) : hsEdgeLatOfPair n m M a b = hsEdgeLatOfPair n m M c d := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hsEdgeLatOfPair_symm n m M _ _

private theorem mod_block_add {m u r : ℕ} (hr : r < hsBlock m) :
    (u * hsBlock m + r) % hsBlock m = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem hsVarEdges_lat_eq {n m M u : ℕ} (hu : u < n) {ed : EncodedEdge}
    (hed : ed ∈ hsVarEdges m M u) :
    ed.lat = hsEdgeLatOfPair n m M ed.u ed.v := by
  have hB : 4 ≤ hsBlock m := by unfold hsBlock; omega
  have hlt0 : vA m u < n * hsBlock m := by
    simpa [vA] using vBlock_lt_clauseBase m (r := 0) hu (by unfold hsBlock; omega)
  have hlt1 : vB m u < n * hsBlock m :=
    vBlock_lt_clauseBase m (r := 1) hu (by unfold hsBlock; omega)
  have hlt2 : vD m u < n * hsBlock m :=
    vBlock_lt_clauseBase m (r := 2) hu (by unfold hsBlock; omega)
  have hlt3 : vW m u < n * hsBlock m :=
    vBlock_lt_clauseBase m (r := 3) hu (by unfold hsBlock; omega)
  have hm0 : vA m u % hsBlock m = 0 := by simp [vA]
  have hm1 : vB m u % hsBlock m = 1 := mod_block_add (by omega)
  have hm2 : vD m u % hsBlock m = 2 := mod_block_add (by omega)
  have hm3 : vW m u % hsBlock m = 3 := mod_block_add (by omega)
  unfold hsVarEdges at hed
  rw [List.mem_append] at hed
  rcases hed with h4 | hchain
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl <;>
      unfold hsEdgeLatOfPair <;> simp [not_le.2 hlt0, not_le.2 hlt1, not_le.2 hlt2,
        not_le.2 hlt3, hm0, hm1, hm2, hm3]
  · split_ifs at hchain with hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchain
      subst hchain
      unfold hsEdgeLatOfPair
      simp [not_le.2 hlt3, not_le.2 hlt1, hm3, hm1]
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hchain
      rcases hchain with ((rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · have hltL : vL m u 0 < n * hsBlock m :=
          vBlock_lt_clauseBase m (r := 4) hu (by unfold hsBlock; omega)
        have hmL : vL m u 0 % hsBlock m = 4 := mod_block_add (by unfold hsBlock; omega)
        unfold hsEdgeLatOfPair
        simp [not_le.2 hlt3, not_le.2 hltL, hm3, hmL]
      · have hltR : vR m u (m - 1) < n * hsBlock m := by
          have h := vBlock_lt_clauseBase m (r := 5 + 2 * (m - 1)) hu (by unfold hsBlock; omega)
          unfold vR; omega
        have hmR : vR m u (m - 1) % hsBlock m = 5 + 2 * (m - 1) := by
          have h := mod_block_add (m := m) (u := u) (r := 5 + 2 * (m - 1))
            (by unfold hsBlock; omega)
          simpa [vR, Nat.add_assoc] using h
        unfold hsEdgeLatOfPair
        simp only [not_le.2 hltR, not_le.2 hlt1, or_self, ↓reduceIte, hmR, hm1]
        split_ifs <;> try rfl
        all_goals omega
      · have hltL : vL m u j < n * hsBlock m := by
          have h := vBlock_lt_clauseBase m (r := 4 + 2 * j) hu (by unfold hsBlock; omega)
          unfold vL; omega
        have hltR : vR m u j < n * hsBlock m := by
          have h := vBlock_lt_clauseBase m (r := 5 + 2 * j) hu (by unfold hsBlock; omega)
          unfold vR; omega
        have hmL : vL m u j % hsBlock m = 4 + 2 * j := by
          simpa [vL, Nat.add_assoc] using
            mod_block_add (m := m) (u := u) (r := 4 + 2 * j) (by unfold hsBlock; omega)
        have hmR : vR m u j % hsBlock m = 5 + 2 * j := by
          simpa [vR, Nat.add_assoc] using
            mod_block_add (m := m) (u := u) (r := 5 + 2 * j) (by unfold hsBlock; omega)
        unfold hsEdgeLatOfPair
        simp only [not_le.2 hltL, not_le.2 hltR, or_self, ↓reduceIte, hmL, hmR]
        split_ifs <;> try rfl
        all_goals omega
      · have hltR : vR m u j < n * hsBlock m := by
          have h := vBlock_lt_clauseBase m (r := 5 + 2 * j) hu (by unfold hsBlock; omega)
          unfold vR; omega
        have hltL : vL m u (j + 1) < n * hsBlock m := by
          have h := vBlock_lt_clauseBase m (r := 4 + 2 * (j + 1)) hu (by unfold hsBlock; omega)
          unfold vL; omega
        have hmR : vR m u j % hsBlock m = 5 + 2 * j := by
          simpa [vR, Nat.add_assoc] using
            mod_block_add (m := m) (u := u) (r := 5 + 2 * j) (by unfold hsBlock; omega)
        have hmL : vL m u (j + 1) % hsBlock m = 4 + 2 * (j + 1) := by
          simpa [vL, Nat.add_assoc] using
            mod_block_add (m := m) (u := u) (r := 4 + 2 * (j + 1)) (by unfold hsBlock; omega)
        unfold hsEdgeLatOfPair
        simp only [not_le.2 hltR, not_le.2 hltL, or_self, ↓reduceIte, hmR, hmL]
        split_ifs <;> try rfl
        all_goals omega

/-- Every edge `ed ∈ hsEdges n sets` satisfies `ed.lat = hsEdgeLatOfPair n m M ed.u ed.v`. -/
private theorem hsEdges_lat_eq {n : ℕ} {sets : List (List ℕ)} {ed : EncodedEdge}
    (hmem : ed ∈ hsEdges n sets) :
    ed.lat = hsEdgeLatOfPair n sets.length (hsBigM n sets.length) ed.u ed.v := by
  unfold hsEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hvar | hcl
  · rw [List.mem_flatMap] at hvar
    obtain ⟨u, hu, hed⟩ := hvar
    exact hsVarEdges_lat_eq (List.mem_range.1 hu) hed
  · unfold hsClauseEdges at hcl
    simp only [List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨j, _, u, _, hed⟩ := hcl
    split_ifs at hed with hcontains
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl
      · unfold hsEdgeLatOfPair vS
        have hge : n * hsBlock sets.length ≤ n * hsBlock sets.length + 2 * j := by omega
        simp [hge]
      · unfold hsEdgeLatOfPair vT
        have hge : n * hsBlock sets.length ≤ n * hsBlock sets.length + 2 * j + 1 := by omega
        simp [hge]
    · simp at hed

/-- Direct latency lookup for any edge present in `hsEdges n sets`. -/
theorem hsGame_lookupLatency_of_mem {n : ℕ} {sets : List (List ℕ)} {ed : EncodedEdge}
    (hmem : ed ∈ hsEdges n sets)
    (hu : ed.u < hsNumVertices n sets.length) (hv : ed.v < hsNumVertices n sets.length) :
    (hsGame n sets).lookupLatency s(⟨ed.u, hu⟩, ⟨ed.v, hv⟩) = ed.lat := by
  refine lookupLatency_eq_of_mem_of_unique (hsGame n sets) ed hmem hu hv fun ed' hmem' hsym => ?_
  rw [hsEdges_lat_eq hmem', hsEdges_lat_eq hmem]
  exact hsEdgeLatOfPair_eq_of_sym2 hsym

/-! ### Explicit Adjacency and Latency Lemmas for `hsGame` -/

theorem hsGame_mem_eA1 {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    ⟨vA sets.length u, vB sets.length u, EncodedLatency.cap1 7 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  simp [hsVarEdges]

theorem hsGame_mem_eStep {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    ⟨vA sets.length u, vD sets.length u, EncodedLatency.cap1 2 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  simp [hsVarEdges]

theorem hsGame_mem_eVar {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    ⟨vD sets.length u, vB sets.length u, EncodedLatency.linear 2⟩ ∈ hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  simp [hsVarEdges]

theorem hsGame_mem_eAW {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    ⟨vA sets.length u, vW sets.length u, EncodedLatency.cap1 6 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  simp [hsVarEdges]

theorem hsGame_mem_eWB {n : ℕ} {sets : List (List ℕ)} (hm : sets.length = 0) {u : ℕ} (hu : u < n) :
    ⟨vW sets.length u, vB sets.length u, EncodedLatency.cap1 0 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  simp [hsVarEdges, hm]

theorem hsGame_mem_eWL0 {n : ℕ} {sets : List (List ℕ)} (hm : 0 < sets.length) {u : ℕ} (hu : u < n) :
    ⟨vW sets.length u, vL sets.length u 0, EncodedLatency.cap1 0 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  simp [hsVarEdges, Nat.ne_of_gt hm]

theorem hsGame_mem_eRlastB {n : ℕ} {sets : List (List ℕ)} (hm : 0 < sets.length)
    {u : ℕ} (hu : u < n) :
    ⟨vR sets.length u (sets.length - 1), vB sets.length u,
        EncodedLatency.cap1 0 (hsBigM n sets.length)⟩ ∈ hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  simp [hsVarEdges, Nat.ne_of_gt hm]

theorem hsGame_mem_eLR {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) :
    ⟨vL sets.length u j, vR sets.length u j, EncodedLatency.cap1 0 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  have hm : sets.length ≠ 0 := by omega
  simp only [hsVarEdges, hm, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr (Or.inl (Or.inr ⟨j, hj, rfl⟩))

theorem hsGame_mem_eRL {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j + 1 < sets.length) :
    ⟨vR sets.length u j, vL sets.length u (j + 1), EncodedLatency.cap1 0 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩)
  have hm : sets.length ≠ 0 := by omega
  simp only [hsVarEdges, hm, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)

theorem hsGame_mem_eSL {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) (hmem : u ∈ sets.getD j []) :
    ⟨vS n sets.length j, vL sets.length u j, EncodedLatency.cap1 10 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_right _ ?_
  unfold hsClauseEdges
  refine List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩⟩
  have hcont : (sets.getD j []).contains u = true := by
    simpa [List.getD_eq_getElem?_getD] using hmem
  rw [hcont]; simp

theorem hsGame_mem_eRT {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) (hmem : u ∈ sets.getD j []) :
    ⟨vR sets.length u j, vT n sets.length j, EncodedLatency.cap1 10 (hsBigM n sets.length)⟩ ∈
      hsEdges n sets := by
  unfold hsEdges
  refine List.mem_append_right _ ?_
  unfold hsClauseEdges
  refine List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, ?_⟩⟩
  have hcont : (sets.getD j []).contains u = true := by
    simpa [List.getD_eq_getElem?_getD] using hmem
  rw [hcont]; simp

theorem hsGame_adj_of_mem {n : ℕ} {sets : List (List ℕ)} {ed : EncodedEdge}
    (hmem : ed ∈ hsEdges n sets)
    (hu : ed.u < hsNumVertices n sets.length) (hv : ed.v < hsNumVertices n sets.length)
    (hne : ed.u ≠ ed.v) :
    (hsGame n sets).toSimpleGraph.Adj ⟨ed.u, hu⟩ ⟨ed.v, hv⟩ :=
  (hsGame_adj_iff (a := ⟨ed.u, hu⟩) (b := ⟨ed.v, hv⟩)).2
    ⟨fun h => hne (congrArg Fin.val h), ed, hmem, Or.inl ⟨rfl, rfl⟩⟩

theorem hsGame_adj_eA1 {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    (hsGame n sets).toSimpleGraph.Adj (fA u hu) (fB u hu) :=
  hsGame_adj_of_mem (hsGame_mem_eA1 hu) (vA_lt hu) (vB_lt hu) (by dsimp only; unfold vA vB; omega)

theorem hsGame_adj_eStep {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    (hsGame n sets).toSimpleGraph.Adj (fA u hu) (fD u hu) :=
  hsGame_adj_of_mem (hsGame_mem_eStep hu) (vA_lt hu) (vD_lt hu) (by dsimp only; unfold vA vD; omega)

theorem hsGame_adj_eVar {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    (hsGame n sets).toSimpleGraph.Adj (fD u hu) (fB u hu) :=
  hsGame_adj_of_mem (hsGame_mem_eVar hu) (vD_lt hu) (vB_lt hu) (by dsimp only; unfold vD vB; omega)

theorem hsGame_adj_eAW {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    (hsGame n sets).toSimpleGraph.Adj (fA u hu) (fW u hu) :=
  hsGame_adj_of_mem (hsGame_mem_eAW hu) (vA_lt hu) (vW_lt hu) (by dsimp only; unfold vA vW; omega)

theorem hsGame_adj_eWB {n : ℕ} {sets : List (List ℕ)} (hm : sets.length = 0) {u : ℕ} (hu : u < n) :
    (hsGame n sets).toSimpleGraph.Adj (fW u hu) (fB u hu) :=
  hsGame_adj_of_mem (hsGame_mem_eWB hm hu) (vW_lt hu) (vB_lt hu)
    (by dsimp only; unfold vW vB; omega)

theorem hsGame_adj_eWL0 {n : ℕ} {sets : List (List ℕ)} (hm : 0 < sets.length)
    {u : ℕ} (hu : u < n) :
    (hsGame n sets).toSimpleGraph.Adj (fW u hu) (fL u 0 hu hm) :=
  hsGame_adj_of_mem (hsGame_mem_eWL0 hm hu) (vW_lt hu) (vL_lt hu hm)
    (by dsimp only; unfold vW vL; omega)

theorem hsGame_adj_eRlastB {n : ℕ} {sets : List (List ℕ)} (hm : 0 < sets.length)
    {u : ℕ} (hu : u < n) :
    (hsGame n sets).toSimpleGraph.Adj (fR u (sets.length - 1) hu (by omega)) (fB u hu) :=
  hsGame_adj_of_mem (hsGame_mem_eRlastB hm hu) (vR_lt hu (by omega)) (vB_lt hu)
    (by dsimp only; unfold vR vB; omega)

theorem hsGame_adj_eLR {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) :
    (hsGame n sets).toSimpleGraph.Adj (fL u j hu hj) (fR u j hu hj) :=
  hsGame_adj_of_mem (hsGame_mem_eLR hu hj) (vL_lt hu hj) (vR_lt hu hj)
    (by dsimp only; unfold vL vR; omega)

theorem hsGame_adj_eRL {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j + 1 < sets.length) :
    (hsGame n sets).toSimpleGraph.Adj (fR u j hu (by omega)) (fL u (j + 1) hu hj) :=
  hsGame_adj_of_mem (hsGame_mem_eRL hu hj) (vR_lt hu (by omega)) (vL_lt hu hj)
    (by dsimp only; unfold vR vL; omega)

theorem hsGame_adj_eSL {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) (hmem : u ∈ sets.getD j []) :
    (hsGame n sets).toSimpleGraph.Adj (fS j hj) (fL u j hu hj) :=
  hsGame_adj_of_mem (hsGame_mem_eSL hu hj hmem) (vS_lt hj) (vL_lt hu hj) (by
    dsimp only
    have h := vBlock_lt_clauseBase sets.length (r := 4 + 2 * j) hu (by unfold hsBlock; omega)
    unfold vS vL; omega)

theorem hsGame_adj_eRT {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) (hmem : u ∈ sets.getD j []) :
    (hsGame n sets).toSimpleGraph.Adj (fR u j hu hj) (fT j hj) :=
  hsGame_adj_of_mem (hsGame_mem_eRT hu hj hmem) (vR_lt hu hj) (vT_lt hj) (by
    dsimp only
    have h := vBlock_lt_clauseBase sets.length (r := 5 + 2 * j) hu (by unfold hsBlock; omega)
    unfold vR vT; omega)

theorem hsGame_lat_eA1 {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    (hsGame n sets).lookupLatency s(fA u hu, fB u hu) =
      EncodedLatency.cap1 7 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eA1 hu) (vA_lt hu) (vB_lt hu)

theorem hsGame_lat_eStep {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    (hsGame n sets).lookupLatency s(fA u hu, fD u hu) =
      EncodedLatency.cap1 2 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eStep hu) (vA_lt hu) (vD_lt hu)

theorem hsGame_lat_eVar {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    (hsGame n sets).lookupLatency s(fD u hu, fB u hu) = EncodedLatency.linear 2 :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eVar hu) (vD_lt hu) (vB_lt hu)

theorem hsGame_lat_eAW {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    (hsGame n sets).lookupLatency s(fA u hu, fW u hu) =
      EncodedLatency.cap1 6 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eAW hu) (vA_lt hu) (vW_lt hu)

theorem hsGame_lat_eWB {n : ℕ} {sets : List (List ℕ)} (hm : sets.length = 0) {u : ℕ} (hu : u < n) :
    (hsGame n sets).lookupLatency s(fW u hu, fB u hu) =
      EncodedLatency.cap1 0 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eWB hm hu) (vW_lt hu) (vB_lt hu)

theorem hsGame_lat_eWL0 {n : ℕ} {sets : List (List ℕ)} (hm : 0 < sets.length)
    {u : ℕ} (hu : u < n) :
    (hsGame n sets).lookupLatency s(fW u hu, fL u 0 hu hm) =
      EncodedLatency.cap1 0 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eWL0 hm hu) (vW_lt hu) (vL_lt hu hm)

theorem hsGame_lat_eRlastB {n : ℕ} {sets : List (List ℕ)} (hm : 0 < sets.length)
    {u : ℕ} (hu : u < n) :
    (hsGame n sets).lookupLatency s(fR u (sets.length - 1) hu (by omega), fB u hu) =
      EncodedLatency.cap1 0 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eRlastB hm hu) (vR_lt hu (by omega)) (vB_lt hu)

theorem hsGame_lat_eLR {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) :
    (hsGame n sets).lookupLatency s(fL u j hu hj, fR u j hu hj) =
      EncodedLatency.cap1 0 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eLR hu hj) (vL_lt hu hj) (vR_lt hu hj)

theorem hsGame_lat_eRL {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j + 1 < sets.length) :
    (hsGame n sets).lookupLatency s(fR u j hu (by omega), fL u (j + 1) hu hj) =
      EncodedLatency.cap1 0 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eRL hu hj) (vR_lt hu (by omega)) (vL_lt hu hj)

theorem hsGame_lat_eSL {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) (hmem : u ∈ sets.getD j []) :
    (hsGame n sets).lookupLatency s(fS j hj, fL u j hu hj) =
      EncodedLatency.cap1 10 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eSL hu hj hmem) (vS_lt hj) (vL_lt hu hj)

theorem hsGame_lat_eRT {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length) (hmem : u ∈ sets.getD j []) :
    (hsGame n sets).lookupLatency s(fR u j hu hj, fT j hj) =
      EncodedLatency.cap1 10 (hsBigM n sets.length) :=
  hsGame_lookupLatency_of_mem (hsGame_mem_eRT hu hj hmem) (vR_lt hu hj) (vT_lt hj)

theorem hsPlayers_length (n m : ℕ) : (hsPlayers n m).length = n + n + m := by
  simp [hsPlayers]; omega

theorem hsPlayers_getElem_v (n m i : ℕ) (hi : i < n)
    (hlt : i < (hsPlayers n m).length := by rw [hsPlayers_length]; omega) :
    (hsPlayers n m)[i]'hlt = (vD m i, vB m i) := by
  unfold hsPlayers at hlt ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
  simp

theorem hsPlayers_getElem_p (n m u : ℕ) (hu : u < n)
    (hlt : n + u < (hsPlayers n m).length := by rw [hsPlayers_length]; omega) :
    (hsPlayers n m)[n + u]'hlt = (vA m u, vB m u) := by
  unfold hsPlayers at hlt ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
  simp

theorem hsPlayers_getElem_q (n m j : ℕ) (_hj : j < m)
    (hlt : n + n + j < (hsPlayers n m).length := by rw [hsPlayers_length]; omega) :
    (hsPlayers n m)[n + n + j]'hlt = (vS n m j, vT n m j) := by
  unfold hsPlayers at hlt ⊢
  rw [List.getElem_append_right (by simp)]
  simp

theorem hsGame_wellFormed (x : HittingSetInstance) (hval : hsValid x = true) :
    (hsGame x.numElements x.sets).WellFormed := by
  rw [hsValid_eq_true_iff] at hval
  intro i
  have hi : i.1 < x.numElements + x.numElements + x.sets.length := by
    rw [← hsPlayers_length]; exact i.2
  by_cases h1 : i.1 < x.numElements
  · have hget : (hsGame x.numElements x.sets).players[i] =
        (vD x.sets.length i.1, vB x.sets.length i.1) :=
      hsPlayers_getElem_v x.numElements x.sets.length i.1 h1 i.2
    rw [hget]
    refine ⟨vD_lt h1, vB_lt h1, ?_⟩
    exact SimpleGraph.Adj.reachable (hsGame_adj_of_mem (hsGame_mem_eVar h1)
      (vD_lt h1) (vB_lt h1) (by dsimp only; unfold vD vB; omega))
  · by_cases h2 : i.1 < x.numElements + x.numElements
    · set u := i.1 - x.numElements
      have hu : u < x.numElements := by omega
      have hidx : i.1 = x.numElements + u := by omega
      have hget : (hsGame x.numElements x.sets).players[i] =
          (vA x.sets.length u, vB x.sets.length u) := by
        change (hsPlayers x.numElements x.sets.length)[i.1]'(i.2) = _
        simp only [hidx]
        exact hsPlayers_getElem_p x.numElements x.sets.length u hu (hidx ▸ i.2)
      rw [hget]
      refine ⟨vA_lt hu, vB_lt hu, ?_⟩
      exact SimpleGraph.Adj.reachable (hsGame_adj_of_mem (hsGame_mem_eA1 hu)
        (vA_lt hu) (vB_lt hu) (by dsimp only; unfold vA vB; omega))
    · set j := i.1 - (x.numElements + x.numElements)
      have hj : j < x.sets.length := by omega
      have hidx : i.1 = x.numElements + x.numElements + j := by omega
      have hget : (hsGame x.numElements x.sets).players[i] =
          (vS x.numElements x.sets.length j, vT x.numElements x.sets.length j) := by
        change (hsPlayers x.numElements x.sets.length)[i.1]'(i.2) = _
        simp only [hidx]
        exact hsPlayers_getElem_q x.numElements x.sets.length j hj (hidx ▸ i.2)
      rw [hget]
      have hCj : x.sets[j] ∈ x.sets := List.getElem_mem hj
      obtain ⟨u, huC, hun⟩ := hval x.sets[j] hCj
      have huD : u ∈ x.sets.getD j [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact huC
      refine ⟨vS_lt hj, vT_lt hj, ?_⟩
      have hSL := hsGame_adj_of_mem (hsGame_mem_eSL hun hj huD) (vS_lt hj) (vL_lt hun hj)
        (by
          dsimp only
          have h := vBlock_lt_clauseBase x.sets.length (r := 4 + 2 * j) hun
            (by unfold hsBlock; omega)
          unfold vS vL; omega)
      have hLR := hsGame_adj_of_mem (hsGame_mem_eLR hun hj) (vL_lt hun hj) (vR_lt hun hj)
        (by dsimp only; unfold vL vR; omega)
      have hRT := hsGame_adj_of_mem (hsGame_mem_eRT hun hj huD) (vR_lt hun hj) (vT_lt hj)
        (by
          dsimp only
          have h := vBlock_lt_clauseBase x.sets.length (r := 5 + 2 * j) hun
            (by unfold hsBlock; omega)
          unfold vR vT; omega)
      exact (hSL.reachable.trans hLR.reachable).trans hRT.reachable

/-! ### Neighborhood and Cut Classifications in `hsGame` -/

private theorem hsVarEdges_lt_base {n m M u : ℕ} (hu : u < n) {ed : EncodedEdge}
    (hed : ed ∈ hsVarEdges m M u) :
    ed.u < n * hsBlock m ∧ ed.v < n * hsBlock m := by
  unfold hsVarEdges at hed
  rw [List.mem_append] at hed
  rcases hed with h4 | hchain
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl
    · exact ⟨by simpa [vA] using vBlock_lt_clauseBase m (r := 0) hu (by unfold hsBlock; omega),
        vBlock_lt_clauseBase m (r := 1) hu (by unfold hsBlock; omega)⟩
    · exact ⟨by simpa [vA] using vBlock_lt_clauseBase m (r := 0) hu (by unfold hsBlock; omega),
        vBlock_lt_clauseBase m (r := 2) hu (by unfold hsBlock; omega)⟩
    · exact ⟨vBlock_lt_clauseBase m (r := 2) hu (by unfold hsBlock; omega),
        vBlock_lt_clauseBase m (r := 1) hu (by unfold hsBlock; omega)⟩
    · exact ⟨by simpa [vA] using vBlock_lt_clauseBase m (r := 0) hu (by unfold hsBlock; omega),
        vBlock_lt_clauseBase m (r := 3) hu (by unfold hsBlock; omega)⟩
  · split_ifs at hchain with hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchain; subst hchain
      exact ⟨vBlock_lt_clauseBase m (r := 3) hu (by unfold hsBlock; omega),
        vBlock_lt_clauseBase m (r := 1) hu (by unfold hsBlock; omega)⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hchain
      rcases hchain with ((rfl | rfl) | ⟨j', hj', rfl⟩) | ⟨j', hj', rfl⟩
      · exact ⟨vBlock_lt_clauseBase m (r := 3) hu (by unfold hsBlock; omega),
          vBlock_lt_clauseBase m (r := 4) hu (by unfold hsBlock; omega)⟩
      · refine ⟨?_, vBlock_lt_clauseBase m (r := 1) hu (by unfold hsBlock; omega)⟩
        dsimp only
        have h := vBlock_lt_clauseBase m (r := 5 + 2 * (m - 1)) hu (by unfold hsBlock; omega)
        unfold vR; omega
      · refine ⟨?_, ?_⟩
        · dsimp only
          have h := vBlock_lt_clauseBase m (r := 4 + 2 * j') hu (by unfold hsBlock; omega)
          unfold vL; omega
        · dsimp only
          have h := vBlock_lt_clauseBase m (r := 5 + 2 * j') hu (by unfold hsBlock; omega)
          unfold vR; omega
      · refine ⟨?_, ?_⟩
        · dsimp only
          have h := vBlock_lt_clauseBase m (r := 5 + 2 * j') hu (by unfold hsBlock; omega)
          unfold vR; omega
        · dsimp only
          have h := vBlock_lt_clauseBase m (r := 4 + 2 * (j' + 1)) hu (by unfold hsBlock; omega)
          unfold vL; omega

/-- Neighbors of `vS n m j` in `hsGame` are precisely `vL m u j` for `u < n` with `u ∈ sets[j]`. -/
theorem hsGame_adj_vS {n : ℕ} {sets : List (List ℕ)} {j : ℕ} (hj : j < sets.length)
    {b : Fin (hsNumVertices n sets.length)}
    (hadj : (hsGame n sets).toSimpleGraph.Adj (fS j hj) b) :
    ∃ (u : ℕ) (hu : u < n), u ∈ sets.getD j [] ∧ b = fL u j hu hj := by
  rw [hsGame_adj_iff] at hadj
  obtain ⟨_, ed, hmem, hpair⟩ := hadj
  unfold hsEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hvar | hcl
  · exfalso
    rw [List.mem_flatMap] at hvar
    obtain ⟨u, hu, hed⟩ := hvar
    have hlt_all := hsVarEdges_lt_base (List.mem_range.1 hu) hed
    rcases hpair with ⟨heq, _⟩ | ⟨_, heq⟩ <;> simp [vS] at heq <;> omega
  · unfold hsClauseEdges at hcl
    simp only [List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨j', hj', u, hu, hed⟩ := hcl
    split_ifs at hed with hcont
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      have hLlt : vL sets.length u j' < n * hsBlock sets.length := by
        have h := vBlock_lt_clauseBase sets.length (r := 4 + 2 * j') hu (by unfold hsBlock; omega)
        unfold vL; omega
      have hRlt : vR sets.length u j' < n * hsBlock sets.length := by
        have h := vBlock_lt_clauseBase sets.length (r := 5 + 2 * j') hu (by unfold hsBlock; omega)
        unfold vR; omega
      rcases hed with rfl | rfl
      · rcases hpair with ⟨h1, h2⟩ | ⟨_, h2⟩
        · dsimp only at h1 h2; simp only [vS] at h1
          have hjeq : j' = j := by omega
          rcases hjeq with rfl
          exact ⟨u, hu, by simpa using hcont, Fin.ext h2.symm⟩
        · dsimp only at h2; simp only [vS] at h2; omega
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1; simp only [vS] at h1; omega
        · dsimp only at h2; simp only [vS, vT] at h2; omega
    · simp at hed

/-- Neighbors of `vT n m j` in `hsGame` are precisely `vR m u j` for `u < n` with `u ∈ sets[j]`. -/
theorem hsGame_adj_vT {n : ℕ} {sets : List (List ℕ)} {j : ℕ} (hj : j < sets.length)
    {b : Fin (hsNumVertices n sets.length)}
    (hadj : (hsGame n sets).toSimpleGraph.Adj (fT j hj) b) :
    ∃ (u : ℕ) (hu : u < n), u ∈ sets.getD j [] ∧ b = fR u j hu hj := by
  rw [hsGame_adj_iff] at hadj
  obtain ⟨_, ed, hmem, hpair⟩ := hadj
  unfold hsEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hvar | hcl
  · exfalso
    rw [List.mem_flatMap] at hvar
    obtain ⟨u, hu, hed⟩ := hvar
    have hlt_all := hsVarEdges_lt_base (List.mem_range.1 hu) hed
    rcases hpair with ⟨heq, _⟩ | ⟨_, heq⟩ <;> simp [vT] at heq <;> omega
  · unfold hsClauseEdges at hcl
    simp only [List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨j', hj', u, hu, hed⟩ := hcl
    split_ifs at hed with hcont
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      have hLlt : vL sets.length u j' < n * hsBlock sets.length := by
        have h := vBlock_lt_clauseBase sets.length (r := 4 + 2 * j') hu (by unfold hsBlock; omega)
        unfold vL; omega
      have hRlt : vR sets.length u j' < n * hsBlock sets.length := by
        have h := vBlock_lt_clauseBase sets.length (r := 5 + 2 * j') hu (by unfold hsBlock; omega)
        unfold vR; omega
      rcases hed with rfl | rfl
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1; simp only [vT, vS] at h1; omega
        · dsimp only at h2; simp only [vT] at h2; omega
      · rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
        · dsimp only at h1; simp only [vT] at h1; omega
        · dsimp only at h1 h2; simp only [vT] at h2
          have hjeq : j' = j := by omega
          rcases hjeq with rfl
          exact ⟨u, hu, by simpa using hcont, Fin.ext h1.symm⟩
    · simp at hed

private theorem mem_hsEdges_cases {n : ℕ} {sets : List (List ℕ)} {ed : EncodedEdge}
    (hmem : ed ∈ hsEdges n sets) :
    (∃ u' < n,
      ed ∈ [⟨vA sets.length u', vB sets.length u', EncodedLatency.cap1 7 (hsBigM n sets.length)⟩,
        ⟨vA sets.length u', vD sets.length u', EncodedLatency.cap1 2 (hsBigM n sets.length)⟩,
        ⟨vD sets.length u', vB sets.length u', EncodedLatency.linear 2⟩,
        ⟨vA sets.length u', vW sets.length u', EncodedLatency.cap1 6 (hsBigM n sets.length)⟩] ∨
      ed ∈ (if sets.length = 0 then
          [⟨vW sets.length u', vB sets.length u', EncodedLatency.cap1 0 (hsBigM n sets.length)⟩]
        else
          [⟨vW sets.length u', vL sets.length u' 0, EncodedLatency.cap1 0 (hsBigM n sets.length)⟩,
            ⟨vR sets.length u' (sets.length - 1), vB sets.length u',
              EncodedLatency.cap1 0 (hsBigM n sets.length)⟩] ++
          (List.range sets.length).map
            (fun j => ⟨vL sets.length u' j, vR sets.length u' j,
              EncodedLatency.cap1 0 (hsBigM n sets.length)⟩) ++
          (List.range (sets.length - 1)).map
            (fun j => ⟨vR sets.length u' j, vL sets.length u' (j + 1),
              EncodedLatency.cap1 0 (hsBigM n sets.length)⟩))) ∨
    ed ∈ hsClauseEdges n sets := by
  unfold hsEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hvar | hcl
  · left
    rw [List.mem_flatMap] at hvar
    obtain ⟨u', hu', hed⟩ := hvar
    rw [List.mem_range] at hu'
    unfold hsVarEdges at hed
    rw [List.mem_append] at hed
    exact ⟨u', hu', hed⟩
  · exact Or.inr hcl

/-- Neighbors of `vA m u` in `hsGame` are exclusively `vB m u`, `vD m u`, and `vW m u`. -/
theorem hsGame_adj_vA {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n)
    {b : Fin (hsNumVertices n sets.length)}
    (hadj : (hsGame n sets).toSimpleGraph.Adj (fA u hu) b) :
    b = fB u hu ∨ b = fD u hu ∨ b = fW u hu := by
  rw [hsGame_adj_iff] at hadj
  obtain ⟨_, ed, hmem, hpair⟩ := hadj
  have hB : 4 ≤ hsBlock sets.length := by unfold hsBlock; omega
  have hAlt : vA sets.length u < n * hsBlock sets.length := by
    simpa [vA] using vBlock_lt_clauseBase sets.length (r := 0) hu (by omega)
  have hAmod : vA sets.length u % hsBlock sets.length = 0 := by simp [vA]
  rcases mem_hsEdges_cases hmem with ⟨u', hu', hvar⟩ | hcl
  · rcases hvar with h4 | hchain
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with rfl | rfl | rfl | rfl
      · rcases hpair with ⟨h1, h2⟩ | ⟨_, h2⟩
        · dsimp only at h1 h2
          have hu_eq : u' = u := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 0)
            (by omega) (by omega) (by simpa [vA] using h1)).1
          rcases hu_eq with rfl; exact Or.inl (Fin.ext h2.symm)
        · dsimp only at h2
          have hmod := congrArg (· % hsBlock sets.length) h2
          simp only [hAmod, vB, mod_block_add (by omega : 1 < hsBlock sets.length)] at hmod
          omega
      · rcases hpair with ⟨h1, h2⟩ | ⟨_, h2⟩
        · dsimp only at h1 h2
          have hu_eq : u' = u := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 0)
            (by omega) (by omega) (by simpa [vA] using h1)).1
          rcases hu_eq with rfl; exact Or.inr (Or.inl (Fin.ext h2.symm))
        · dsimp only at h2
          have hmod := congrArg (· % hsBlock sets.length) h2
          simp only [hAmod, vD, mod_block_add (by omega : 2 < hsBlock sets.length)] at hmod
          omega
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have hmod := congrArg (· % hsBlock sets.length) h1
          simp only [hAmod, vD, mod_block_add (by omega : 2 < hsBlock sets.length)] at hmod
          omega
        · dsimp only at h2
          have hmod := congrArg (· % hsBlock sets.length) h2
          simp only [hAmod, vB, mod_block_add (by omega : 1 < hsBlock sets.length)] at hmod
          omega
      · rcases hpair with ⟨h1, h2⟩ | ⟨_, h2⟩
        · dsimp only at h1 h2
          have hu_eq : u' = u := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 0)
            (by omega) (by omega) (by simpa [vA] using h1)).1
          rcases hu_eq with rfl; exact Or.inr (Or.inr (Fin.ext h2.symm))
        · dsimp only at h2
          have hmod := congrArg (· % hsBlock sets.length) h2
          simp only [hAmod, vW, mod_block_add (by omega : 3 < hsBlock sets.length)] at hmod
          omega
    · exfalso
      have hne0 : ed.u % hsBlock sets.length ≠ 0 ∧ ed.v % hsBlock sets.length ≠ 0 := by
        split_ifs at hchain with hm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchain; subst hchain
          dsimp only; rw [vW, mod_block_add (by omega), vB, mod_block_add (by omega)]; omega
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range] at hchain
          rcases hchain with ((rfl | rfl) | ⟨j', hj', rfl⟩) | ⟨j', hj', rfl⟩
          · dsimp only; rw [vW, mod_block_add (by omega), vL]
            have h4 : (u' * hsBlock sets.length + 4 + 2 * 0) % hsBlock sets.length = 4 := by
              simpa using mod_block_add (m := sets.length) (u := u') (r := 4)
                (by unfold hsBlock; omega)
            omega
          · dsimp only
            have hR : vR sets.length u' (sets.length - 1) % hsBlock sets.length =
                5 + 2 * (sets.length - 1) := by
              simpa [vR, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 5 + 2 * (sets.length - 1))
                  (by unfold hsBlock; omega)
            rw [hR, vB, mod_block_add (by omega)]; omega
          · dsimp only
            have hL : vL sets.length u' j' % hsBlock sets.length = 4 + 2 * j' := by
              simpa [vL, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 4 + 2 * j')
                  (by unfold hsBlock; omega)
            have hR : vR sets.length u' j' % hsBlock sets.length = 5 + 2 * j' := by
              simpa [vR, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 5 + 2 * j')
                  (by unfold hsBlock; omega)
            omega
          · dsimp only
            have hR : vR sets.length u' j' % hsBlock sets.length = 5 + 2 * j' := by
              simpa [vR, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 5 + 2 * j')
                  (by unfold hsBlock; omega)
            have hL : vL sets.length u' (j' + 1) % hsBlock sets.length = 4 + 2 * (j' + 1) := by
              simpa [vL, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 4 + 2 * (j' + 1))
                  (by unfold hsBlock; omega)
            omega
      rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne0.1 (by rw [h1]; exact hAmod)
      · exact hne0.2 (by rw [h2]; exact hAmod)
  · exfalso
    unfold hsClauseEdges at hcl
    simp only [List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨j', hj', u', hu', hed⟩ := hcl
    split_ifs at hed with hcont
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      have hL : vL sets.length u' j' % hsBlock sets.length = 4 + 2 * j' := by
        simpa [vL, Nat.add_assoc] using
          mod_block_add (m := sets.length) (u := u') (r := 4 + 2 * j') (by unfold hsBlock; omega)
      have hR : vR sets.length u' j' % hsBlock sets.length = 5 + 2 * j' := by
        simpa [vR, Nat.add_assoc] using
          mod_block_add (m := sets.length) (u := u') (r := 5 + 2 * j') (by unfold hsBlock; omega)
      rcases hed with rfl | rfl
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1; simp only [vS] at h1; omega
        · dsimp only at h2
          have := congrArg (· % hsBlock sets.length) h2; simp only [hAmod, hL] at this; omega
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have := congrArg (· % hsBlock sets.length) h1; simp only [hAmod, hR] at this; omega
        · dsimp only at h2; simp only [vT] at h2; omega
    · simp at hed

/-- Neighbors of `vD m u` in `hsGame` are exclusively `vA m u` and `vB m u`. -/
theorem hsGame_adj_vD {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n)
    {b : Fin (hsNumVertices n sets.length)}
    (hadj : (hsGame n sets).toSimpleGraph.Adj (fD u hu) b) :
    b = fA u hu ∨ b = fB u hu := by
  rw [hsGame_adj_iff] at hadj
  obtain ⟨_, ed, hmem, hpair⟩ := hadj
  have hB : 4 ≤ hsBlock sets.length := by unfold hsBlock; omega
  have hDlt : vD sets.length u < n * hsBlock sets.length :=
    vBlock_lt_clauseBase sets.length (r := 2) hu (by omega)
  have hDmod : vD sets.length u % hsBlock sets.length = 2 := mod_block_add (by omega)
  rcases mem_hsEdges_cases hmem with ⟨u', hu', hvar⟩ | hcl
  · rcases hvar with h4 | hchain
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with rfl | rfl | rfl | rfl
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have := congrArg (· % hsBlock sets.length) h1
          have h0 : vA sets.length u' % hsBlock sets.length = 0 := by simp [vA]
          simp only [hDmod, h0] at this; omega
        · dsimp only at h2
          have := congrArg (· % hsBlock sets.length) h2
          simp only [hDmod, vB, mod_block_add (by omega : 1 < hsBlock sets.length)] at this
          omega
      · rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
        · dsimp only at h1
          have := congrArg (· % hsBlock sets.length) h1
          have h0 : vA sets.length u' % hsBlock sets.length = 0 := by simp [vA]
          simp only [hDmod, h0] at this; omega
        · dsimp only at h1 h2
          have hu_eq : u' = u := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 2)
            (by omega) (by omega) (by simpa [vD] using h2)).1
          rcases hu_eq with rfl; exact Or.inl (Fin.ext h1.symm)
      · rcases hpair with ⟨h1, h2⟩ | ⟨_, h2⟩
        · dsimp only at h1 h2
          have hu_eq : u' = u := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 2)
            (by omega) (by omega) (by simpa [vD] using h1)).1
          rcases hu_eq with rfl; exact Or.inr (Fin.ext h2.symm)
        · dsimp only at h2
          have := congrArg (· % hsBlock sets.length) h2
          simp only [hDmod, vB, mod_block_add (by omega : 1 < hsBlock sets.length)] at this
          omega
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have := congrArg (· % hsBlock sets.length) h1
          have h0 : vA sets.length u' % hsBlock sets.length = 0 := by simp [vA]
          simp only [hDmod, h0] at this; omega
        · dsimp only at h2
          have := congrArg (· % hsBlock sets.length) h2
          simp only [hDmod, vW, mod_block_add (by omega : 3 < hsBlock sets.length)] at this
          omega
    · exfalso
      have hne2 : ed.u % hsBlock sets.length ≠ 2 ∧ ed.v % hsBlock sets.length ≠ 2 := by
        split_ifs at hchain with hm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchain; subst hchain
          dsimp only; rw [vW, mod_block_add (by omega), vB, mod_block_add (by omega)]; omega
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range] at hchain
          rcases hchain with ((rfl | rfl) | ⟨j', hj', rfl⟩) | ⟨j', hj', rfl⟩
          · dsimp only; rw [vW, mod_block_add (by omega)]
            have h4 : vL sets.length u' 0 % hsBlock sets.length = 4 := by
              simpa [vL] using mod_block_add (m := sets.length) (u := u') (r := 4)
                (by unfold hsBlock; omega)
            omega
          · dsimp only
            have hR : vR sets.length u' (sets.length - 1) % hsBlock sets.length =
                5 + 2 * (sets.length - 1) := by
              simpa [vR, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 5 + 2 * (sets.length - 1))
                  (by unfold hsBlock; omega)
            rw [hR, vB, mod_block_add (by omega)]; omega
          · dsimp only
            have hL : vL sets.length u' j' % hsBlock sets.length = 4 + 2 * j' := by
              simpa [vL, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 4 + 2 * j')
                  (by unfold hsBlock; omega)
            have hR : vR sets.length u' j' % hsBlock sets.length = 5 + 2 * j' := by
              simpa [vR, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 5 + 2 * j')
                  (by unfold hsBlock; omega)
            omega
          · dsimp only
            have hR : vR sets.length u' j' % hsBlock sets.length = 5 + 2 * j' := by
              simpa [vR, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 5 + 2 * j')
                  (by unfold hsBlock; omega)
            have hL : vL sets.length u' (j' + 1) % hsBlock sets.length = 4 + 2 * (j' + 1) := by
              simpa [vL, Nat.add_assoc] using
                mod_block_add (m := sets.length) (u := u') (r := 4 + 2 * (j' + 1))
                  (by unfold hsBlock; omega)
            omega
      rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne2.1 (by rw [h1]; exact hDmod)
      · exact hne2.2 (by rw [h2]; exact hDmod)
  · exfalso
    unfold hsClauseEdges at hcl
    simp only [List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨j', hj', u', hu', hed⟩ := hcl
    split_ifs at hed with hcont
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      have hL : vL sets.length u' j' % hsBlock sets.length = 4 + 2 * j' := by
        simpa [vL, Nat.add_assoc] using
          mod_block_add (m := sets.length) (u := u') (r := 4 + 2 * j') (by unfold hsBlock; omega)
      have hR : vR sets.length u' j' % hsBlock sets.length = 5 + 2 * j' := by
        simpa [vR, Nat.add_assoc] using
          mod_block_add (m := sets.length) (u := u') (r := 5 + 2 * j') (by unfold hsBlock; omega)
      rcases hed with rfl | rfl
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1; simp only [vS] at h1; omega
        · dsimp only at h2
          have := congrArg (· % hsBlock sets.length) h2; simp only [hDmod, hL] at this; omega
      · rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have := congrArg (· % hsBlock sets.length) h1; simp only [hDmod, hR] at this; omega
        · dsimp only at h2; simp only [vT] at h2; omega
    · simp at hed

/-- Left cut prefix of blocker chain `P_u^0` up to and including `l_{u, j}`. -/
abbrev inLeftCut (m u j : ℕ) (v : ℕ) : Prop :=
  u * hsBlock m + 3 ≤ v ∧ v ≤ u * hsBlock m + 4 + 2 * j

/-- Classification of every edge crossing the cut `inLeftCut m u j` in `hsGame n sets`:
it is either `{a_u, w_u}` (cost `≥ 6`), the blocker edge `{l_{u, j}, r_{u, j}}`, or a clause edge
incident to some `s_{j'}` (`j' ≤ j`) or `t_{j'}` (`j' < j`) (cost `≥ 10`). -/
theorem hsGame_cut_inLeft {n : ℕ} {sets : List (List ℕ)} {u j : ℕ}
    (hu : u < n) (hj : j < sets.length)
    {a b : Fin (hsNumVertices n sets.length)}
    (ha : inLeftCut sets.length u j a.1) (hb : ¬ inLeftCut sets.length u j b.1)
    (hadj : (hsGame n sets).toSimpleGraph.Adj a b) :
    s(a, b) = s(fA u hu, fW u hu) ∨
    s(a, b) = s(fL u j hu hj, fR u j hu hj) ∨
    (∃ (j' : ℕ) (hj' : j' < sets.length), j' ≤ j ∧
      s(a, b) = s(fS j' hj', fL u j' hu hj') ∧
      (hsGame n sets).lookupLatency s(a, b) = EncodedLatency.cap1 10 (hsBigM n sets.length)) ∨
    (∃ (j' : ℕ) (hj' : j' < sets.length), j' < j ∧
      s(a, b) = s(fR u j' hu hj', fT j' hj') ∧
      (hsGame n sets).lookupLatency s(a, b) = EncodedLatency.cap1 10 (hsBigM n sets.length)) := by
  have hB : hsBlock sets.length = 2 * sets.length + 4 := rfl
  rw [hsGame_adj_iff] at hadj
  obtain ⟨_, ed, hmem, hpair⟩ := hadj
  have ha_lt : a.1 < (u + 1) * hsBlock sets.length := by
    rw [Nat.add_mul, Nat.one_mul]; unfold inLeftCut at ha; omega
  have ha_ge : u * hsBlock sets.length + 3 ≤ a.1 := ha.1
  have ha_le : a.1 ≤ u * hsBlock sets.length + 4 + 2 * j := ha.2
  have ha_block : ∀ {u' r : ℕ}, r < hsBlock sets.length →
      u' * hsBlock sets.length + r = a.1 → u' = u := by
    intro u' r hr heq
    have har : a.1 - u * hsBlock sets.length < hsBlock sets.length := by omega
    have heq' : u' * hsBlock sets.length + r =
        u * hsBlock sets.length + (a.1 - u * hsBlock sets.length) := by omega
    exact (block_inj hr har heq').1
  rcases mem_hsEdges_cases hmem with ⟨u', hu', hvar⟩ | hcl
  · rcases hvar with h4 | hchain
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with rfl | rfl | rfl | rfl
      · exfalso
        rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have := ha_block (u' := u') (r := 0) (by omega) (by simpa [vA] using h1)
          rcases this with rfl; unfold vA at h1; omega
        · dsimp only at h2
          have := ha_block (u' := u') (r := 1) (by omega) h2
          rcases this with rfl; unfold vB at h2; omega
      · exfalso
        rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have := ha_block (u' := u') (r := 0) (by omega) (by simpa [vA] using h1)
          rcases this with rfl; unfold vA at h1; omega
        · dsimp only at h2
          have := ha_block (u' := u') (r := 2) (by omega) h2
          rcases this with rfl; unfold vD at h2; omega
      · exfalso
        rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have := ha_block (u' := u') (r := 2) (by omega) h1
          rcases this with rfl; unfold vD at h1; omega
        · dsimp only at h2
          have := ha_block (u' := u') (r := 1) (by omega) h2
          rcases this with rfl; unfold vB at h2; omega
      · rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exfalso; dsimp only at h1
          have := ha_block (u' := u') (r := 0) (by omega) (by simpa [vA] using h1)
          rcases this with rfl; unfold vA at h1; omega
        · dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 3) (by omega) h2
          rcases hu_eq.symm with rfl
          left
          have hba : b = fA u hu := Fin.ext h1.symm
          have haw : a = fW u hu := Fin.ext h2.symm
          rw [haw, hba, Sym2.eq_swap]
    · have hm0 : sets.length ≠ 0 := by omega
      simp only [hm0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hchain
      rcases hchain with ((rfl | rfl) | ⟨j', hj', rfl⟩) | ⟨j', hj', rfl⟩
      · exfalso
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 3) (by omega) h1
          rcases hu_eq.symm with rfl
          exact hb ⟨by unfold vL at h2; omega, by unfold vL at h2; omega⟩
        · dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 4) (by omega) (by simpa [vL] using h2)
          rcases hu_eq.symm with rfl
          exact hb ⟨by unfold vW at h1; omega, by unfold vW at h1; omega⟩
      · exfalso
        rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          have hu_eq := ha_block (u' := u') (r := 5 + 2 * (sets.length - 1)) (by omega)
            (by simpa [vR, Nat.add_assoc] using h1)
          rcases hu_eq.symm with rfl; unfold vR at h1; omega
        · dsimp only at h2
          have hu_eq := ha_block (u' := u') (r := 1) (by omega) h2
          rcases hu_eq.symm with rfl; unfold vB at h2; omega
      · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 4 + 2 * j') (by omega)
            (by simpa [vL, Nat.add_assoc] using h1)
          rcases hu_eq.symm with rfl
          by_cases hjeq : j' = j
          · rcases hjeq.symm with rfl
            right; left
            have haL : a = fL u j hu hj := Fin.ext h1.symm
            have hbR : b = fR u j hu hj := Fin.ext h2.symm
            rw [haL, hbR]
          · exfalso
            unfold vL at h1; unfold vR at h2
            exact hb ⟨by omega, by omega⟩
        · exfalso; dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 5 + 2 * j') (by omega)
            (by simpa [vR, Nat.add_assoc] using h2)
          rcases hu_eq.symm with rfl
          unfold vL at h1; unfold vR at h2
          exact hb ⟨by omega, by omega⟩
      · exfalso
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 5 + 2 * j') (by omega)
            (by simpa [vR, Nat.add_assoc] using h1)
          rcases hu_eq.symm with rfl
          unfold vR at h1; unfold vL at h2
          exact hb ⟨by omega, by omega⟩
        · dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 4 + 2 * (j' + 1)) (by omega)
            (by simpa [vL, Nat.add_assoc] using h2)
          rcases hu_eq.symm with rfl
          unfold vR at h1; unfold vL at h2
          exact hb ⟨by omega, by omega⟩
  · unfold hsClauseEdges at hcl
    simp only [List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨j', hj', u', hu', hed⟩ := hcl
    split_ifs at hed with hcont
    · have hu'mem : u' ∈ sets.getD j' [] := by simpa using hcont
      have ha_lt_base : a.1 < n * hsBlock sets.length := by
        have hle : (u + 1) * hsBlock sets.length ≤ n * hsBlock sets.length :=
          Nat.mul_le_mul_right _ hu
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl
      · rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exfalso; dsimp only at h1; unfold vS at h1; omega
        · dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 4 + 2 * j') (by omega)
            (by simpa [vL, Nat.add_assoc] using h2)
          rcases hu_eq.symm with rfl
          have hj'le : j' ≤ j := by unfold vL at h2; omega
          right; right; left
          have hba : b = fS j' hj' := Fin.ext h1.symm
          have haL : a = fL u j' hu hj' := Fin.ext h2.symm
          have heq_ab : s(a, b) = s(fS j' hj', fL u j' hu hj') := by
            rw [haL, hba, Sym2.eq_swap]
          refine ⟨j', hj', hj'le, heq_ab, ?_⟩
          have hlat := hsGame_lookupLatency_of_mem (hsGame_mem_eSL hu hj' hu'mem)
            (vS_lt hj') (vL_lt hu hj')
          exact (congrArg (hsGame n sets).lookupLatency heq_ab).trans hlat
      · rcases hpair with ⟨h1, h2⟩ | ⟨_, h2⟩
        · dsimp only at h1 h2
          have hu_eq := ha_block (u' := u') (r := 5 + 2 * j') (by omega)
            (by simpa [vR, Nat.add_assoc] using h1)
          rcases hu_eq.symm with rfl
          have hj'lt : j' < j := by unfold vR at h1; omega
          right; right; right
          have haR : a = fR u j' hu hj' := Fin.ext h1.symm
          have hbT : b = fT j' hj' := Fin.ext h2.symm
          refine ⟨j', hj', hj'lt, ?_, ?_⟩
          · rw [haR, hbT]
          · rw [haR, hbT]
            exact hsGame_lookupLatency_of_mem (hsGame_mem_eRT hu hj' hu'mem)
              (vR_lt hu hj') (vT_lt hj')
        · exfalso; dsimp only at h2; unfold vT at h2; omega
    · simp at hed

end Papers.arxiv_1906_09865
