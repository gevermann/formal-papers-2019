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

public import Papers.arxiv_1906_09865.MintbReduction
import Mathlib.Tactic.Linarith

/-!
# Upper Bound: Canonical Hitting-Set State and Implementing Tolls

This module constructs, for every valid Hitting Set instance `(n, sets)` and every hitting set
`X ⊆ {0, ..., n - 1}`, the canonical strategy profile `hsState` of `hsGame n sets` and the toll
vector `hsToll X` levying toll `1` on `{a_u, d_u}` for each `u ∈ X`.

## Main results

* `Papers.arxiv_1906_09865.hsState_socialCost`: `socialCost (hsState X) = 20 * m + 8 * n + |X|`.
* `Papers.arxiv_1906_09865.hsToll_tolledCount_le`: `tolledCount (hsToll X) ≤ |X|`.
* `Papers.arxiv_1906_09865.hsToll_implements_of_minHS`: if `X` is a minimum-cardinality hitting
  set, then `hsToll X` implements `hsState X` as a pure Nash equilibrium.
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.GameTheory

/-! ### Path Endpoint Casting and Player Indexing -/

private theorem list_getElem_eq_of_eq {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem hsPlayer_lt {n : ℕ} {sets : List (List ℕ)}
    (i : Fin (hsGame n sets).players.length) : i.1 < n + n + sets.length := by
  have h1 : i.1 < (hsPlayers n sets.length).length := i.2
  have h2 : (hsPlayers n sets.length).length = n + n + sets.length := hsPlayers_length n sets.length
  omega

/-- Variable player `v_u` (`d_u → b_u`). -/
abbrev pV {n : ℕ} {sets : List (List ℕ)} (u : ℕ) (hu : u < n) :
    Fin (hsGame n sets).players.length :=
  ⟨u, by
    have h := hsPlayers_length n sets.length
    change u < (hsPlayers n sets.length).length; omega⟩

/-- Gadget player `p_u` (`a_u → b_u`). -/
abbrev pP {n : ℕ} {sets : List (List ℕ)} (u : ℕ) (hu : u < n) :
    Fin (hsGame n sets).players.length :=
  ⟨n + u, by
    have h := hsPlayers_length n sets.length
    change n + u < (hsPlayers n sets.length).length; omega⟩

/-- Clause player `q_j` (`s_j → t_j`). -/
abbrev pQ {n : ℕ} {sets : List (List ℕ)} (j : ℕ) (hj : j < sets.length) :
    Fin (hsGame n sets).players.length :=
  ⟨n + n + j, by
    have h := hsPlayers_length n sets.length
    change n + n + j < (hsPlayers n sets.length).length; omega⟩

private theorem hsPlayer_cases {n : ℕ} {sets : List (List ℕ)}
    (i : Fin (hsGame n sets).players.length) :
    (∃ u hu, i = pV u hu) ∨ (∃ u hu, i = pP u hu) ∨ (∃ j hj, i = pQ j hj) := by
  have hi := hsPlayer_lt i
  by_cases ha : i.1 < n
  · exact Or.inl ⟨i.1, ha, Fin.ext rfl⟩
  · by_cases hb : i.1 < n + n
    · exact Or.inr (Or.inl ⟨i.1 - n, by omega, Fin.ext (by grind)⟩)
    · exact Or.inr (Or.inr ⟨i.1 - (n + n), by omega, Fin.ext (by grind)⟩)

private theorem hsGame_source_of_lt {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (i : Fin (hsGame n sets).players.length) (h1 : i.1 < n) :
    ((hsGame n sets).toGame hwf).source i = fD i.1 h1 :=
  Fin.ext (congrArg Prod.fst (hsPlayers_getElem_v n sets.length i.1 h1 i.2))

private theorem hsGame_sink_of_lt {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (i : Fin (hsGame n sets).players.length) (h1 : i.1 < n) :
    ((hsGame n sets).toGame hwf).sink i = fB i.1 h1 :=
  Fin.ext (congrArg Prod.snd (hsPlayers_getElem_v n sets.length i.1 h1 i.2))

private theorem hsGame_source_of_mid {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (i : Fin (hsGame n sets).players.length)
    (h1 : ¬ i.1 < n) (h2 : i.1 < n + n) :
    ((hsGame n sets).toGame hwf).source i = fA (i.1 - n) (by omega) := by
  apply Fin.ext
  have hlen := hsPlayers_length n sets.length
  have hlt : n + (i.1 - n) < (hsPlayers n sets.length).length := by omega
  have hget := (list_getElem_eq_of_eq _ i.2 hlt (by omega)).trans
    (hsPlayers_getElem_p n sets.length (i.1 - n) (by omega) hlt)
  exact congrArg Prod.fst hget

private theorem hsGame_sink_of_mid {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (i : Fin (hsGame n sets).players.length)
    (h1 : ¬ i.1 < n) (h2 : i.1 < n + n) :
    ((hsGame n sets).toGame hwf).sink i = fB (i.1 - n) (by omega) := by
  apply Fin.ext
  have hlen := hsPlayers_length n sets.length
  have hlt : n + (i.1 - n) < (hsPlayers n sets.length).length := by omega
  have hget := (list_getElem_eq_of_eq _ i.2 hlt (by omega)).trans
    (hsPlayers_getElem_p n sets.length (i.1 - n) (by omega) hlt)
  exact congrArg Prod.snd hget

private theorem hsGame_source_of_hi {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (i : Fin (hsGame n sets).players.length)
    (h2 : ¬ i.1 < n + n) :
    ((hsGame n sets).toGame hwf).source i =
      fS (i.1 - (n + n)) (by have := hsPlayer_lt i; omega) := by
  apply Fin.ext
  have hi := hsPlayer_lt i
  have hlen := hsPlayers_length n sets.length
  have hlt : n + n + (i.1 - (n + n)) < (hsPlayers n sets.length).length := by omega
  have hget := (list_getElem_eq_of_eq _ i.2 hlt (by omega)).trans
    (hsPlayers_getElem_q n sets.length (i.1 - (n + n)) (by omega) hlt)
  exact congrArg Prod.fst hget

private theorem hsGame_sink_of_hi {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (i : Fin (hsGame n sets).players.length)
    (h2 : ¬ i.1 < n + n) :
    ((hsGame n sets).toGame hwf).sink i =
      fT (i.1 - (n + n)) (by have := hsPlayer_lt i; omega) := by
  apply Fin.ext
  have hi := hsPlayer_lt i
  have hlen := hsPlayers_length n sets.length
  have hlt : n + n + (i.1 - (n + n)) < (hsPlayers n sets.length).length := by omega
  have hget := (list_getElem_eq_of_eq _ i.2 hlt (by omega)).trans
    (hsPlayers_getElem_q n sets.length (i.1 - (n + n)) (by omega) hlt)
  exact congrArg Prod.snd hget

theorem hsGame_source_pV {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (u : ℕ) (hu : u < n) :
    ((hsGame n sets).toGame hwf).source (pV u hu) = fD u hu :=
  hsGame_source_of_lt hwf (pV u hu) hu

theorem hsGame_sink_pV {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (u : ℕ) (hu : u < n) :
    ((hsGame n sets).toGame hwf).sink (pV u hu) = fB u hu :=
  hsGame_sink_of_lt hwf (pV u hu) hu

theorem hsGame_source_pP {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (u : ℕ) (hu : u < n) :
    ((hsGame n sets).toGame hwf).source (pP u hu) = fA u hu :=
  Fin.ext (congrArg Prod.fst (hsPlayers_getElem_p n sets.length u hu (pP u hu).2))

theorem hsGame_sink_pP {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (u : ℕ) (hu : u < n) :
    ((hsGame n sets).toGame hwf).sink (pP u hu) = fB u hu :=
  Fin.ext (congrArg Prod.snd (hsPlayers_getElem_p n sets.length u hu (pP u hu).2))

theorem hsGame_source_pQ {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (j : ℕ) (hj : j < sets.length) :
    ((hsGame n sets).toGame hwf).source (pQ j hj) = fS j hj :=
  Fin.ext (congrArg Prod.fst (hsPlayers_getElem_q n sets.length j hj (pQ j hj).2))

theorem hsGame_sink_pQ {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (j : ℕ) (hj : j < sets.length) :
    ((hsGame n sets).toGame hwf).sink (pQ j hj) = fT j hj :=
  Fin.ext (congrArg Prod.snd (hsPlayers_getElem_q n sets.length j hj (pQ j hj).2))

theorem sum_hsPlayers {M : Type*} [AddCommMonoid M] {n : ℕ} {sets : List (List ℕ)}
    (f : Fin (hsGame n sets).players.length → M) :
    ∑ i, f i =
      (∑ u : Fin n, (f (pV u.1 u.2) + f (pP u.1 u.2))) +
      (∑ j : Fin sets.length, f (pQ j.1 j.2)) := by
  let e : (Fin n ⊕ Fin n) ⊕ Fin sets.length ≃ Fin (hsGame n sets).players.length :=
    { toFun := fun
        | .inl (.inl u) => pV u.1 u.2
        | .inl (.inr u) => pP u.1 u.2
        | .inr j => pQ j.1 j.2
      invFun := fun i =>
        have hi := hsPlayer_lt i
        if h1 : i.1 < n then .inl (.inl ⟨i.1, h1⟩)
        else if h2 : i.1 < n + n then .inl (.inr ⟨i.1 - n, by omega⟩)
        else .inr ⟨i.1 - (n + n), by omega⟩
      left_inv := fun
        | .inl (.inl u) => by simp [u.2]
        | .inl (.inr u) => by
          have h1 : ¬ (n + u.1 < n) := by omega
          have h2 : n + u.1 < n + n := by omega
          simp [h1, h2]
        | .inr j => by
          have h1 : ¬ (n + n + j.1 < n) := by omega
          have h2 : ¬ (n + n + j.1 < n + n) := by omega
          simp [h1, h2]
      right_inv := fun i => by
        dsimp only
        split_ifs with h1 h2
        · exact Fin.ext rfl
        · exact Fin.ext (by grind)
        · exact Fin.ext (by grind) }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

/-! ### Blocker Chain Path `P_u^0` -/

private def chainWalkAux {n : ℕ} {sets : List (List ℕ)} (u : ℕ) (hu : u < n) :
    ∀ (k : ℕ) (hk : k < sets.length),
      (hsGame n sets).toSimpleGraph.Walk (fL u (sets.length - 1 - k) hu (by omega)) (fB u hu)
  | 0, hk =>
    SimpleGraph.Walk.cons (hsGame_adj_eLR hu (by omega))
      (SimpleGraph.Walk.cons (hsGame_adj_eRlastB (by omega) hu) .nil)
  | k + 1, hk =>
    have hRL : (hsGame n sets).toSimpleGraph.Adj
        (fR u (sets.length - 1 - (k + 1)) hu (by omega))
        (fL u (sets.length - 1 - k) hu (by omega)) := by
      have heq : fL (n := n) (m := sets.length) u (sets.length - 1 - (k + 1) + 1) hu (by omega) =
          fL u (sets.length - 1 - k) hu (by omega) :=
        Fin.ext (by grind)
      exact heq ▸ hsGame_adj_eRL hu (j := sets.length - 1 - (k + 1)) (by omega)
    SimpleGraph.Walk.cons (hsGame_adj_eLR hu (by omega))
      (SimpleGraph.Walk.cons hRL (chainWalkAux u hu k (by omega)))

private theorem chainWalkAux_support_bound {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    ∀ (k : ℕ) (hk : k < sets.length) (x : Fin (hsNumVertices n sets.length)),
      x ∈ (chainWalkAux (sets := sets) u hu k hk).support →
        x = fB u hu ∨
        (u * hsBlock sets.length + 4 + 2 * (sets.length - 1 - k) ≤ x.1 ∧
          x.1 < (u + 1) * hsBlock sets.length)
  | 0, hk, x, hx => by
    simp only [chainWalkAux, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    have hB : hsBlock sets.length = 2 * sets.length + 4 := rfl
    rcases hx with rfl | rfl | rfl
    · right; rw [Nat.add_mul, Nat.one_mul]; grind
    · right; rw [Nat.add_mul, Nat.one_mul]; grind
    · left; rfl
  | k + 1, hk, x, hx => by
    simp only [chainWalkAux, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    have hB : hsBlock sets.length = 2 * sets.length + 4 := rfl
    rcases hx with rfl | rfl | hx'
    · right; rw [Nat.add_mul, Nat.one_mul]; grind
    · right; rw [Nat.add_mul, Nat.one_mul]; grind
    · rcases chainWalkAux_support_bound (sets := sets) hu k (by omega) x hx' with rfl | ⟨h1, h2⟩
      · left; rfl
      · right; exact ⟨by omega, h2⟩

private theorem chainWalkAux_isPath {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    ∀ (k : ℕ) (hk : k < sets.length), (chainWalkAux (sets := sets) u hu k hk).IsPath
  | 0, hk => by
    refine SimpleGraph.Walk.IsPath.cons
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil ?_) ?_
    · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
      intro h; have := congrArg Fin.val h; grind
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      constructor
      · intro h; have := congrArg Fin.val h; grind
      · intro h; have := congrArg Fin.val h; grind
  | k + 1, hk => by
    have ih := chainWalkAux_isPath (sets := sets) hu k (by omega)
    refine SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons ih ?_) ?_
    · intro hmem
      rcases chainWalkAux_support_bound (sets := sets) hu k (by omega) _ hmem with heq | ⟨h1, _⟩
      · have := congrArg Fin.val heq; grind
      · grind
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      constructor
      · intro h; have := congrArg Fin.val h; grind
      · intro hmem
        rcases chainWalkAux_support_bound (sets := sets) hu k (by omega) _ hmem with heq | ⟨h1, _⟩
        · have := congrArg Fin.val heq; grind
        · grind

private theorem chainWalkAux_edges_prop {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    ∀ (k : ℕ) (hk : k < sets.length) (e : Sym2 (Fin (hsNumVertices n sets.length))),
      e ∈ (chainWalkAux (sets := sets) u hu k hk).edges →
        (hsGame n sets).lookupLatency e = EncodedLatency.cap1 0 (hsBigM n sets.length) ∧
        ∀ a b : Fin (hsNumVertices n sets.length), e = s(a, b) →
          u * hsBlock sets.length + 1 ≤ a.1 ∧ a.1 < (u + 1) * hsBlock sets.length ∧
          u * hsBlock sets.length + 1 ≤ b.1 ∧ b.1 < (u + 1) * hsBlock sets.length
  | 0, hk, e, he => by
    simp only [chainWalkAux, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    have hB : hsBlock sets.length = 2 * sets.length + 4 := rfl
    rcases he with rfl | rfl
    · refine ⟨hsGame_lat_eLR hu (by omega), fun a b hab => ?_⟩
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [Nat.add_mul, Nat.one_mul]; grind)
    · refine ⟨hsGame_lat_eRlastB (by omega) hu, fun a b hab => ?_⟩
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [Nat.add_mul, Nat.one_mul]; grind)
  | k + 1, hk, e, he => by
    simp only [chainWalkAux, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    have hB : hsBlock sets.length = 2 * sets.length + 4 := rfl
    rcases he with rfl | rfl | he'
    · refine ⟨hsGame_lat_eLR hu (by omega), fun a b hab => ?_⟩
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [Nat.add_mul, Nat.one_mul]; grind)
    · have hEq : fL (n := n) (m := sets.length) u (sets.length - 1 - (k + 1) + 1) hu (by omega) =
          fL u (sets.length - 1 - k) hu (by omega) :=
        Fin.ext (by grind)
      have hlat : (hsGame n sets).lookupLatency
          s(fR u (sets.length - 1 - (k + 1)) hu (by omega),
            fL u (sets.length - 1 - k) hu (by omega)) =
          EncodedLatency.cap1 0 (hsBigM n sets.length) :=
        hEq ▸ hsGame_lat_eRL hu (j := sets.length - 1 - (k + 1)) (by omega)
      refine ⟨hlat, fun a b hab => ?_⟩
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [Nat.add_mul, Nat.one_mul]; grind)
    · exact chainWalkAux_edges_prop (sets := sets) hu k (by omega) e he'

/-- The blocker-chain path `P_u^0` from `a_u` to `b_u` in `hsGame n sets`. -/
private def p0Path {n : ℕ} {sets : List (List ℕ)} (u : ℕ) (hu : u < n) :
    (hsGame n sets).toSimpleGraph.Path (fA u hu) (fB u hu) :=
  if hm : sets.length = 0 then
    twoEdgePath (hsGame_adj_eAW hu) (hsGame_adj_eWB hm hu)
      (by intro h; have := congrArg Fin.val h; grind)
  else
    have hmpos : 0 < sets.length := Nat.pos_of_ne_zero hm
    have hL0 :
        fL (n := n) (m := sets.length) u (sets.length - 1 - (sets.length - 1)) hu (by omega) =
        fL u 0 hu hmpos :=
      Fin.ext (by grind)
    let wTail : (hsGame n sets).toSimpleGraph.Walk (fL u 0 hu hmpos) (fB u hu) :=
      walkCast hL0 rfl (chainWalkAux (sets := sets) u hu (sets.length - 1) (by omega))
    have hTailPath : wTail.IsPath :=
      walkCast_isPath hL0 rfl (chainWalkAux_isPath (sets := sets) hu (sets.length - 1) (by omega))
    have hTailSup : ∀ x ∈ wTail.support,
        x = fB u hu ∨
        (u * hsBlock sets.length + 4 ≤ x.1 ∧ x.1 < (u + 1) * hsBlock sets.length) := by
      intro x hx
      rw [walkCast_support] at hx
      rcases chainWalkAux_support_bound (sets := sets) hu (sets.length - 1) (by omega) x hx with
        rfl | ⟨h1, h2⟩
      · left; rfl
      · right; exact ⟨by omega, h2⟩
    ⟨SimpleGraph.Walk.cons (hsGame_adj_eAW hu)
      (SimpleGraph.Walk.cons (hsGame_adj_eWL0 hmpos hu) wTail),
      SimpleGraph.Walk.IsPath.cons
        (SimpleGraph.Walk.IsPath.cons hTailPath fun hmem => by
          rcases hTailSup _ hmem with heq | ⟨h1, _⟩
          · have := congrArg Fin.val heq; grind
          · grind)
        (by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
          constructor
          · intro h; have := congrArg Fin.val h; grind
          · intro hmem
            rcases hTailSup _ hmem with heq | ⟨h1, _⟩
            · have := congrArg Fin.val heq; grind
            · grind)⟩

private theorem p0Path_mem_eAW {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n) :
    s(fA u hu, fW u hu) ∈ (p0Path (sets := sets) u hu).1.edges := by
  unfold p0Path; split_ifs with hm
  · simp [twoEdgePath_edges]
  · simp [SimpleGraph.Walk.edges_cons]

private theorem p0Path_pair_prop {n m u : ℕ} (hu : u < n) {x y a b : Fin (hsNumVertices n m)}
    (hx1 : u * hsBlock m ≤ x.1) (hx2 : x.1 < (u + 1) * hsBlock m)
    (hy1 : u * hsBlock m ≤ y.1) (hy2 : y.1 < (u + 1) * hsBlock m)
    (hxD : x ≠ fD u hu) (hyD : y ≠ fD u hu) (hxyAB : s(x, y) ≠ s(fA u hu, fB u hu))
    (hab : s(x, y) = s(a, b)) :
    u * hsBlock m ≤ a.1 ∧ a.1 < (u + 1) * hsBlock m ∧
    u * hsBlock m ≤ b.1 ∧ b.1 < (u + 1) * hsBlock m ∧
    a ≠ fD u hu ∧ b ≠ fD u hu ∧ s(a, b) ≠ s(fA u hu, fB u hu) := by
  have hab' : s(a, b) ≠ s(fA u hu, fB u hu) := fun h => hxyAB (hab.trans h)
  rw [Sym2.eq_iff] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx1, hx2, hy1, hy2, hxD, hyD, hab'⟩
  · exact ⟨hy1, hy2, hx1, hx2, hyD, hxD, hab'⟩

private theorem p0Path_edges_prop {n : ℕ} {sets : List (List ℕ)} {u : ℕ} (hu : u < n)
    {e : Sym2 (Fin (hsNumVertices n sets.length))}
    (he : e ∈ (p0Path (sets := sets) u hu).1.edges) :
    (e = s(fA u hu, fW u hu) ∨
      (hsGame n sets).lookupLatency e = EncodedLatency.cap1 0 (hsBigM n sets.length)) ∧
    ∀ a b : Fin (hsNumVertices n sets.length), e = s(a, b) →
      u * hsBlock sets.length ≤ a.1 ∧ a.1 < (u + 1) * hsBlock sets.length ∧
      u * hsBlock sets.length ≤ b.1 ∧ b.1 < (u + 1) * hsBlock sets.length ∧
      a ≠ fD u hu ∧ b ≠ fD u hu ∧ s(a, b) ≠ s(fA u hu, fB u hu) := by
  have hB : hsBlock sets.length = 2 * sets.length + 4 := rfl
  have hAW_prop : ∀ a b, s(fA (n := n) (m := sets.length) u hu, fW u hu) = s(a, b) →
      u * hsBlock sets.length ≤ a.1 ∧ a.1 < (u + 1) * hsBlock sets.length ∧
      u * hsBlock sets.length ≤ b.1 ∧ b.1 < (u + 1) * hsBlock sets.length ∧
      a ≠ fD u hu ∧ b ≠ fD u hu ∧ s(a, b) ≠ s(fA u hu, fB u hu) := fun a b hab =>
    p0Path_pair_prop hu (by grind)
      (by rw [Nat.add_mul, Nat.one_mul]; grind)
      (by grind)
      (by rw [Nat.add_mul, Nat.one_mul]; grind)
      (by intro h; have := congrArg Fin.val h; grind)
      (by intro h; have := congrArg Fin.val h; grind)
      (by intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val h2; grind
          · have := congrArg Fin.val h1; grind)
      hab
  unfold p0Path at he; split_ifs at he with hm
  · simp only [twoEdgePath_edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨Or.inl rfl, hAW_prop⟩
    · refine ⟨Or.inr (hsGame_lat_eWB hm hu), fun a b hab => p0Path_pair_prop hu
        (by grind)
        (by rw [Nat.add_mul, Nat.one_mul]; grind)
        (by grind)
        (by rw [Nat.add_mul, Nat.one_mul]; grind)
        (by intro h; have := congrArg Fin.val h; grind)
        (by intro h; have := congrArg Fin.val h; grind)
        (by intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val h1; grind
            · have := congrArg Fin.val h1; grind)
        hab⟩
  · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | rfl | he'
    · exact ⟨Or.inl rfl, hAW_prop⟩
    · have hmpos : 0 < sets.length := Nat.pos_of_ne_zero hm
      refine ⟨Or.inr (hsGame_lat_eWL0 hmpos hu), fun a b hab => p0Path_pair_prop hu
        (by grind)
        (by rw [Nat.add_mul, Nat.one_mul]; grind)
        (by grind)
        (by rw [Nat.add_mul, Nat.one_mul]; grind)
        (by intro h; have := congrArg Fin.val h; grind)
        (by intro h; have := congrArg Fin.val h; grind)
        (by intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val h1; grind
            · have := congrArg Fin.val h1; grind)
        hab⟩
    · rw [walkCast_edges] at he'
      obtain ⟨hlat, hbounds⟩ :=
        chainWalkAux_edges_prop (sets := sets) hu (sets.length - 1) (by omega) e he'
      refine ⟨Or.inr hlat, fun a b hab => ?_⟩
      obtain ⟨ha1, ha2, hb1, hb2⟩ := hbounds a b hab
      refine ⟨by omega, ha2, by omega, hb2, ?_, ?_, ?_⟩
      · intro h; subst h
        have hsup : fD u hu ∈
            (chainWalkAux (sets := sets) u hu (sets.length - 1) (by omega)).support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (hab ▸ he')
        rcases chainWalkAux_support_bound (sets := sets) hu (sets.length - 1) (by omega) _ hsup with
          hEq | ⟨hge, _⟩
        · have := congrArg Fin.val hEq; grind
        · grind
      · intro h; subst h
        have hsup : fD u hu ∈
            (chainWalkAux (sets := sets) u hu (sets.length - 1) (by omega)).support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges _ (hab ▸ he')
        rcases chainWalkAux_support_bound (sets := sets) hu (sets.length - 1) (by omega) _ hsup with
          hEq | ⟨hge, _⟩
        · have := congrArg Fin.val hEq; grind
        · grind
      · intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · grind
        · grind

/-! ### Canonical Hitting-Set State `hsState` and Toll Vector `hsToll` -/

/-- Chosen hitter `u_j ∈ X ∩ sets[j]` used by `hsState` for clause `j`. -/
private noncomputable def hsChosen {sets : List (List ℕ)} {X : Finset ℕ}
    (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C) (j : ℕ) (hj : j < sets.length) : ℕ :=
  Classical.choose (hhit sets[j] (List.getElem_mem hj))

private theorem hsChosen_mem_X {sets : List (List ℕ)} {X : Finset ℕ}
    (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C) (j : ℕ) (hj : j < sets.length) :
    hsChosen hhit j hj ∈ X :=
  (Classical.choose_spec (hhit sets[j] (List.getElem_mem hj))).1

private theorem hsChosen_mem_set {sets : List (List ℕ)} {X : Finset ℕ}
    (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C) (j : ℕ) (hj : j < sets.length) :
    hsChosen hhit j hj ∈ sets.getD j [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact (Classical.choose_spec (hhit sets[j] (List.getElem_mem hj))).2

/-- Canonical strategy profile induced by a hitting set `X ⊆ {0, ..., n - 1}`:
- `v_u` takes `{d_u, b_u}`,
- `p_u` takes `{a_u, b_u}` if `u ∈ X`, else `P_u^0`,
- `q_j` takes `s_j - l_{u_j, j} - r_{u_j, j} - t_j` for a chosen `u_j ∈ X ∩ sets[j]`. -/
noncomputable def hsState {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C) :
    ((hsGame n sets).toGame hwf).State := fun i =>
  (if h1 : i.1 < n then
    pathCast (G := (hsGame n sets).toSimpleGraph)
      (hsGame_source_of_lt hwf i h1).symm (hsGame_sink_of_lt hwf i h1).symm
      (edgePath (hsGame_adj_eVar h1))
  else if h2 : i.1 < n + n then
    if i.1 - n ∈ X then
      pathCast (G := (hsGame n sets).toSimpleGraph)
        (hsGame_source_of_mid hwf i h1 h2).symm (hsGame_sink_of_mid hwf i h1 h2).symm
        (edgePath (hsGame_adj_eA1 (by omega)))
    else
      pathCast (G := (hsGame n sets).toSimpleGraph)
        (hsGame_source_of_mid hwf i h1 h2).symm (hsGame_sink_of_mid hwf i h1 h2).symm
        (p0Path (i.1 - n) (by omega))
  else
    have hi := hsPlayer_lt i
    have hj : i.1 - (n + n) < sets.length := by omega
    let uj := hsChosen hhit (i.1 - (n + n)) hj
    have huj_lt : uj < n := hX uj (hsChosen_mem_X hhit (i.1 - (n + n)) hj)
    have hujD : uj ∈ sets.getD (i.1 - (n + n)) [] := hsChosen_mem_set hhit (i.1 - (n + n)) hj
    have hsy : fS (n := n) (i.1 - (n + n)) hj ≠ fR uj (i.1 - (n + n)) huj_lt hj := by
      intro h; have := congrArg Fin.val h
      have hb := vBlock_lt_clauseBase sets.length (r := 5 + 2 * (i.1 - (n + n))) huj_lt
        (by grind)
      grind
    have hst : fS (n := n) (i.1 - (n + n)) hj ≠ fT (i.1 - (n + n)) hj := by
      intro h; have := congrArg Fin.val h; grind
    have hxt : fL (n := n) uj (i.1 - (n + n)) huj_lt hj ≠ fT (i.1 - (n + n)) hj := by
      intro h; have := congrArg Fin.val h
      have hb := vBlock_lt_clauseBase sets.length (r := 4 + 2 * (i.1 - (n + n))) huj_lt
        (by grind)
      grind
    pathCast (G := (hsGame n sets).toSimpleGraph)
      (hsGame_source_of_hi hwf i h2).symm (hsGame_sink_of_hi hwf i h2).symm
      (threeEdgePath (hsGame_adj_eSL huj_lt hj hujD) (hsGame_adj_eLR huj_lt hj)
        (hsGame_adj_eRT huj_lt hj hujD) hsy hst hxt) :
    (hsGame n sets).toSimpleGraph.Path
      (((hsGame n sets).toGame hwf).source i) (((hsGame n sets).toGame hwf).sink i))

private theorem hsState_pathEdges_pV {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (u : ℕ) (hu : u < n) :
    ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit (pV u hu)) =
      {s(fD u hu, fB u hu)} := by
  dsimp only [hsState]
  rw [dite_eq_left hu, toGame_pathEdges_pathCast]
  ext e
  simp only [edgePath_edges, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, Finset.mem_singleton]

private theorem hsState_pathEdges_pP_mem {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (u : ℕ) (hu : u < n) (huX : u ∈ X) :
    ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit (pP u hu)) =
      {s(fA u hu, fB u hu)} := by
  have h1 : ¬ (n + u < n) := by omega
  have h2 : n + u < n + n := by omega
  have hsub : n + u - n = u := by omega
  have hmem : n + u - n ∈ X := by rwa [hsub]
  dsimp only [hsState]
  rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left_iff.2 (fun h => absurd hmem h),
    toGame_pathEdges_pathCast]
  have heq : (edgePath (hsGame_adj_eA1 (n := n) (sets := sets)
      (u := n + u - n) (by omega))).1.edges =
      [s(fA u hu, fB u hu)] := by
    have : ∀ k (hk : k < n), k = u →
        (edgePath (hsGame_adj_eA1 (n := n) (sets := sets) hk)).1.edges = [s(fA u hu, fB u hu)] := by
      rintro k hk rfl; rfl
    exact this _ _ hsub
  rw [heq]; ext e; simp

private theorem hsState_pathEdges_pP_not_mem {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (u : ℕ) (hu : u < n) (huX : u ∉ X) :
    ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit (pP u hu)) =
      (p0Path u hu).1.edges.toFinset := by
  have h1 : ¬ (n + u < n) := by omega
  have h2 : n + u < n + n := by omega
  have hsub : n + u - n = u := by omega
  have hnot : n + u - n ∉ X := by rwa [hsub]
  dsimp only [hsState]
  rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right_iff.2 (fun h => absurd h hnot),
    toGame_pathEdges_pathCast]
  have hpeq : (p0Path (sets := sets) (n + u - n) (by omega)).1.edges =
      (p0Path (sets := sets) u hu).1.edges := by
    have : ∀ k (hk : k < n), k = u →
        (p0Path (sets := sets) k hk).1.edges = (p0Path (sets := sets) u hu).1.edges := by
      rintro k hk rfl; rfl
    exact this _ _ hsub
  rw [hpeq]

private theorem hsState_pathEdges_pQ {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (j : ℕ) (hj : j < sets.length) :
    ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit (pQ j hj)) =
      { s(fS j hj, fL (hsChosen hhit j hj) j (hX _ (hsChosen_mem_X hhit j hj)) hj),
        s(fL (hsChosen hhit j hj) j (hX _ (hsChosen_mem_X hhit j hj)) hj,
          fR (hsChosen hhit j hj) j (hX _ (hsChosen_mem_X hhit j hj)) hj),
        s(fR (hsChosen hhit j hj) j (hX _ (hsChosen_mem_X hhit j hj)) hj, fT j hj) } := by
  have h1 : ¬ (n + n + j < n) := by omega
  have h2 : ¬ (n + n + j < n + n) := by omega
  have hsub : n + n + j - (n + n) = j := by omega
  dsimp only [hsState]
  rw [dite_eq_right h1, dite_eq_right h2, toGame_pathEdges_pathCast]
  have hgen : ∀ k (hk : k < sets.length), k = j →
      (threeEdgePath
        (hsGame_adj_eSL (hX _ (hsChosen_mem_X hhit k hk)) hk (hsChosen_mem_set hhit k hk))
        (hsGame_adj_eLR (hX _ (hsChosen_mem_X hhit k hk)) hk)
        (hsGame_adj_eRT (hX _ (hsChosen_mem_X hhit k hk)) hk (hsChosen_mem_set hhit k hk))
        (by intro h; have := congrArg Fin.val h
            have hb := vBlock_lt_clauseBase sets.length (r := 5 + 2 * k)
              (hX _ (hsChosen_mem_X hhit k hk)) (by grind)
            grind)
        (by intro h; have := congrArg Fin.val h; grind)
        (by intro h; have := congrArg Fin.val h
            have hb := vBlock_lt_clauseBase sets.length (r := 4 + 2 * k)
              (hX _ (hsChosen_mem_X hhit k hk)) (by grind)
            grind)).1.edges.toFinset =
      { s(fS j hj, fL (hsChosen hhit j hj) j (hX _ (hsChosen_mem_X hhit j hj)) hj),
        s(fL (hsChosen hhit j hj) j (hX _ (hsChosen_mem_X hhit j hj)) hj,
          fR (hsChosen hhit j hj) j (hX _ (hsChosen_mem_X hhit j hj)) hj),
        s(fR (hsChosen hhit j hj) j (hX _ (hsChosen_mem_X hhit j hj)) hj, fT j hj) } := by
    rintro k hk rfl
    ext e
    simp only [threeEdgePath_edges, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, Finset.mem_singleton]
  exact hgen _ _ hsub

private theorem hsClauseEdge_idx_eq {n m : ℕ} {u₁ u₂ j₁ j₂ : ℕ}
    (hu₁ : u₁ < n) (hu₂ : u₂ < n) (hj₁ : j₁ < m) (hj₂ : j₂ < m)
    {e : Sym2 (Fin (hsNumVertices n m))}
    (h1 : e = s(fS j₁ hj₁, fL u₁ j₁ hu₁ hj₁) ∨ e = s(fL u₁ j₁ hu₁ hj₁, fR u₁ j₁ hu₁ hj₁) ∨
      e = s(fR u₁ j₁ hu₁ hj₁, fT j₁ hj₁))
    (h2 : e = s(fS j₂ hj₂, fL u₂ j₂ hu₂ hj₂) ∨ e = s(fL u₂ j₂ hu₂ hj₂, fR u₂ j₂ hu₂ hj₂) ∨
      e = s(fR u₂ j₂ hu₂ hj₂, fT j₂ hj₂)) :
    j₁ = j₂ := by
  have hB : hsBlock m = 2 * m + 4 := rfl
  have hkey : ∀ {u j : ℕ} (hu : u < n) (hj : j < m) {x : Fin (hsNumVertices n m)},
      (x = fS j hj ∨ x = fL u j hu hj ∨ x = fR u j hu hj ∨ x = fT j hj) →
      (x.1 < n * hsBlock m → (x.1 % hsBlock m - 4) / 2 = j) ∧
      (n * hsBlock m ≤ x.1 → (x.1 - n * hsBlock m) / 2 = j) := by
    intro u j hu hj x hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨fun h => by grind, fun _ => ?_⟩
      grind
    · have hlt : vL m u j < n * hsBlock m := by
        have := vBlock_lt_clauseBase m (r := 4 + 2 * j) hu (by grind); grind
      have hmod : vL m u j % hsBlock m = 4 + 2 * j := by
        change (u * hsBlock m + 4 + 2 * j) % hsBlock m = 4 + 2 * j
        rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by grind)]
      exact ⟨fun _ => by dsimp only; rw [hmod]; omega, fun h => by grind⟩
    · have hlt : vR m u j < n * hsBlock m := by
        have := vBlock_lt_clauseBase m (r := 5 + 2 * j) hu (by grind); grind
      have hmod : vR m u j % hsBlock m = 5 + 2 * j := by
        change (u * hsBlock m + 5 + 2 * j) % hsBlock m = 5 + 2 * j
        rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by grind)]
      exact ⟨fun _ => by dsimp only; rw [hmod]; omega, fun h => by grind⟩
    · refine ⟨fun h => by grind, fun _ => ?_⟩
      grind
  rcases e with ⟨a, b⟩
  have ha1 : a = fS j₁ hj₁ ∨ a = fL u₁ j₁ hu₁ hj₁ ∨ a = fR u₁ j₁ hu₁ hj₁ ∨ a = fT j₁ hj₁ := by
    rcases h1 with h | h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have ha2 : a = fS j₂ hj₂ ∨ a = fL u₂ j₂ hu₂ hj₂ ∨ a = fR u₂ j₂ hu₂ hj₂ ∨ a = fT j₂ hj₂ := by
    rcases h2 with h | h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  obtain ⟨h1l, h1g⟩ := hkey hu₁ hj₁ ha1
  obtain ⟨h2l, h2g⟩ := hkey hu₂ hj₂ ha2
  by_cases hlt : a.1 < n * hsBlock m
  · exact (h1l hlt).symm.trans (h2l hlt)
  · exact (h1g (Nat.le_of_not_lt hlt)).symm.trans (h2g (Nat.le_of_not_lt hlt))

private theorem hsClauseEdge_triple_ne {n m u j : ℕ} (hu : u < n) (hj : j < m) :
    let e1 := s(fS (n := n) (m := m) j hj, fL u j hu hj)
    let e2 := s(fL (n := n) (m := m) u j hu hj, fR u j hu hj)
    let e3 := s(fR (n := n) (m := m) u j hu hj, fT j hj)
    e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 := by
  have hB : hsBlock m = 2 * m + 4 := rfl
  have hLlt : vL m u j < n * hsBlock m := by
    have h := vBlock_lt_clauseBase m (r := 4 + 2 * j) hu (by grind); grind
  have hRlt : vR m u j < n * hsBlock m := by
    have h := vBlock_lt_clauseBase m (r := 5 + 2 * j) hu (by grind); grind
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      (have := congrArg Fin.val ha; grind)
  · intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrArg Fin.val ha; grind
    · have := congrArg Fin.val ha; grind
  · intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hb⟩ | ⟨ha, _⟩
    · have := congrArg Fin.val hb; grind
    · have := congrArg Fin.val ha; grind

/-- In `hsState`, any two distinct players have disjoint edge sets, so every used edge has
congestion `1`. -/
private theorem hsState_disjoint_edges {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    {i₁ i₂ : Fin (hsGame n sets).players.length} (hne : i₁ ≠ i₂)
    {e : Sym2 (Fin (hsNumVertices n sets.length))}
    (h1 : e ∈ ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit i₁))
    (h2 : e ∈ ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit i₂)) :
    False := by
  let Γ := (hsGame n sets).toGame hwf
  let S := hsState hwf X hX hhit
  have hB : 4 ≤ hsBlock sets.length := by grind
  have hblock_ne : ∀ {u₁ u₂ : ℕ} {a : Fin (hsNumVertices n sets.length)},
      u₁ ≠ u₂ →
      u₁ * hsBlock sets.length ≤ a.1 → a.1 < (u₁ + 1) * hsBlock sets.length →
      u₂ * hsBlock sets.length ≤ a.1 → a.1 < (u₂ + 1) * hsBlock sets.length → False := by
    intro u₁ u₂ a hne' ha1 ha2 hb1 hb2
    rw [Nat.add_mul, Nat.one_mul] at ha2 hb2
    have hr1 : a.1 - u₁ * hsBlock sets.length < hsBlock sets.length := by omega
    have hr2 : a.1 - u₂ * hsBlock sets.length < hsBlock sets.length := by omega
    have heq : u₁ * hsBlock sets.length + (a.1 - u₁ * hsBlock sets.length) =
        u₂ * hsBlock sets.length + (a.1 - u₂ * hsBlock sets.length) := by omega
    exact hne' (block_inj hr1 hr2 heq).1
  have h_owner_V : ∀ {u hu} {i} (hi : i ≠ pV u hu),
      s(fD u hu, fB u hu) ∈ Γ.pathEdges (S i) → False := by
    intro u hu i hi hmem
    rcases hsPlayer_cases i with ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩ | ⟨j', hj', rfl⟩
    · rw [hsState_pathEdges_pV] at hmem
      simp only [Finset.mem_singleton, Sym2.eq_iff] at hmem
      rcases hmem with ⟨hD, _⟩ | ⟨hDB, _⟩
      · have hu_eq := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 2)
          (by omega) (by omega) (congrArg Fin.val hD)).1
        exact hi (Fin.ext (by dsimp only; exact hu_eq.symm))
      · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 1)
          (by omega) (by omega) (congrArg Fin.val hDB)).2; omega
    · by_cases hu'X : u' ∈ X
      · rw [hsState_pathEdges_pP_mem _ _ _ _ _ _ hu'X] at hmem
        simp only [Finset.mem_singleton, Sym2.eq_iff] at hmem
        rcases hmem with ⟨hDA, _⟩ | ⟨hDB, _⟩
        · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 0)
            (by omega) (by omega) (by simpa using congrArg Fin.val hDA)).2; omega
        · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 1)
            (by omega) (by omega) (congrArg Fin.val hDB)).2; omega
      · rw [hsState_pathEdges_pP_not_mem _ _ _ _ _ _ hu'X, List.mem_toFinset] at hmem
        obtain ⟨_, hprop⟩ := p0Path_edges_prop hu' hmem
        obtain ⟨ha1, ha2, _, _, haD, _, _⟩ := hprop (fD u hu) (fB u hu) rfl
        have hu_eq : u = u' := by
          by_contra hne'
          exact hblock_ne hne' (by grind)
            (by rw [Nat.add_mul, Nat.one_mul]; grind) ha1 ha2
        subst hu_eq; exact haD rfl
    · rw [hsState_pathEdges_pQ] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
      have hDlt := vBlock_lt_clauseBase sets.length (r := 2) hu (by omega)
      have hBlt := vBlock_lt_clauseBase sets.length (r := 1) hu (by omega)
      rcases hmem with (⟨h1', _⟩ | ⟨_, h2'⟩) | (⟨h1', _⟩ | ⟨h1', _⟩) | (⟨_, h2'⟩ | ⟨h1', _⟩)
      · have := congrArg Fin.val h1'; grind
      · have := congrArg Fin.val h2'; grind
      · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 4 + 2 * j')
          (by grind) (by grind)
          (by simpa [Nat.add_assoc] using congrArg Fin.val h1')).2; omega
      · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 5 + 2 * j')
          (by grind) (by grind)
          (by simpa [Nat.add_assoc] using congrArg Fin.val h1')).2; omega
      · have := congrArg Fin.val h2'; grind
      · have := congrArg Fin.val h1'; grind
  have h_owner_Pmem : ∀ {u hu} (huX : u ∈ X) {i} (hi : i ≠ pP u hu),
      s(fA u hu, fB u hu) ∈ Γ.pathEdges (S i) → False := by
    intro u hu huX i hi hmem
    rcases hsPlayer_cases i with ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩ | ⟨j', hj', rfl⟩
    · rw [hsState_pathEdges_pV] at hmem
      exact h_owner_V (u := u') (hu := hu') (i := pP u hu)
        (by intro h; have := congrArg Fin.val h; grind)
        (by rw [← Finset.mem_singleton.1 hmem, hsState_pathEdges_pP_mem _ _ _ _ _ _ huX]; simp)
    · by_cases hu'X : u' ∈ X
      · rw [hsState_pathEdges_pP_mem _ _ _ _ _ _ hu'X] at hmem
        simp only [Finset.mem_singleton, Sym2.eq_iff] at hmem
        rcases hmem with ⟨hA, _⟩ | ⟨hAB, _⟩
        · have hu_eq := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 0)
            (by omega) (by omega) (by simpa using congrArg Fin.val hA)).1
          exact hi (Fin.ext (by grind))
        · have := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 1)
            (by omega) (by omega) (by simpa using congrArg Fin.val hAB)).2; omega
      · rw [hsState_pathEdges_pP_not_mem _ _ _ _ _ _ hu'X, List.mem_toFinset] at hmem
        obtain ⟨_, hprop⟩ := p0Path_edges_prop hu' hmem
        obtain ⟨ha1, ha2, _, _, _, _, hab⟩ := hprop (fA u hu) (fB u hu) rfl
        have hu_eq : u = u' := by
          by_contra hne'
          exact hblock_ne hne' (by grind)
            (by rw [Nat.add_mul, Nat.one_mul]; grind) ha1 ha2
        subst hu_eq; exact hab rfl
    · rw [hsState_pathEdges_pQ] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
      have hAlt : vA sets.length u < n * hsBlock sets.length := by
        simpa using vBlock_lt_clauseBase sets.length (r := 0) hu (by omega)
      have hBlt := vBlock_lt_clauseBase sets.length (r := 1) hu (by omega)
      rcases hmem with (⟨h1', _⟩ | ⟨_, h2'⟩) | (⟨h1', _⟩ | ⟨h1', _⟩) | (⟨_, h2'⟩ | ⟨h1', _⟩)
      · have := congrArg Fin.val h1'; grind
      · have := congrArg Fin.val h2'; grind
      · have := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 4 + 2 * j')
          (by grind) (by grind)
          (by simpa [Nat.add_assoc] using congrArg Fin.val h1')).2; omega
      · have := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 5 + 2 * j')
          (by grind) (by grind)
          (by simpa [Nat.add_assoc] using congrArg Fin.val h1')).2; omega
      · have := congrArg Fin.val h2'; grind
      · have := congrArg Fin.val h1'; grind
  have h_p0_q : ∀ {u hu} (huX : u ∉ X) {j hj} {e'},
      e' ∈ (p0Path (sets := sets) u hu).1.edges → e' ∈ Γ.pathEdges (S (pQ j hj)) → False := by
    intro u hu huX j hj e' hp hq
    obtain ⟨_, hprop⟩ := p0Path_edges_prop hu hp
    rw [hsState_pathEdges_pQ] at hq
    set uc := hsChosen hhit j hj
    have hucX : uc ∈ X := hsChosen_mem_X hhit j hj
    have huc : uc < n := hX uc hucX
    have hune : u ≠ uc := fun heq => huX (heq ▸ hucX)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · obtain ⟨_, ha2, _, _, _, _, _⟩ := hprop (fS j hj) (fL uc j huc hj) rfl
      have hle : (u + 1) * hsBlock sets.length ≤ n * hsBlock sets.length :=
        Nat.mul_le_mul_right _ hu
      grind
    · obtain ⟨ha1, ha2, _, _, _, _, _⟩ := hprop (fL uc j huc hj) (fR uc j huc hj) rfl
      exact hblock_ne hune ha1 ha2 (by grind)
        (by rw [Nat.add_mul, Nat.one_mul]; grind)
    · obtain ⟨_, _, _, hb2, _, _, _⟩ := hprop (fR uc j huc hj) (fT j hj) rfl
      have hle : (u + 1) * hsBlock sets.length ≤ n * hsBlock sets.length :=
        Nat.mul_le_mul_right _ hu
      grind
  rcases hsPlayer_cases i₁ with ⟨u₁, hu₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩
  · rw [hsState_pathEdges_pV] at h1
    rw [Finset.mem_singleton.1 h1] at h2
    exact h_owner_V hne.symm h2
  · by_cases hu₁X : u₁ ∈ X
    · rw [hsState_pathEdges_pP_mem _ _ _ _ _ _ hu₁X] at h1
      rw [Finset.mem_singleton.1 h1] at h2
      exact h_owner_Pmem hu₁X hne.symm h2
    · rw [hsState_pathEdges_pP_not_mem _ _ _ _ _ _ hu₁X, List.mem_toFinset] at h1
      rcases hsPlayer_cases i₂ with ⟨u₂, hu₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
      · rw [hsState_pathEdges_pV] at h2
        rw [Finset.mem_singleton.1 h2] at h1
        exact h_owner_V hne
          (by rw [hsState_pathEdges_pP_not_mem _ _ _ _ _ _ hu₁X, List.mem_toFinset]; exact h1)
      · by_cases hu₂X : u₂ ∈ X
        · rw [hsState_pathEdges_pP_mem _ _ _ _ _ _ hu₂X] at h2
          rw [Finset.mem_singleton.1 h2] at h1
          exact h_owner_Pmem hu₂X hne
            (by rw [hsState_pathEdges_pP_not_mem _ _ _ _ _ _ hu₁X, List.mem_toFinset]; exact h1)
        · rw [hsState_pathEdges_pP_not_mem _ _ _ _ _ _ hu₂X, List.mem_toFinset] at h2
          obtain ⟨_, hprop1⟩ := p0Path_edges_prop hu₁ h1
          obtain ⟨_, hprop2⟩ := p0Path_edges_prop hu₂ h2
          rcases e with ⟨a, b⟩
          obtain ⟨ha1, ha2, _, _, _, _, _⟩ := hprop1 a b rfl
          obtain ⟨hb1, hb2, _, _, _, _, _⟩ := hprop2 a b rfl
          exact hblock_ne (fun heq => hne (Fin.ext (by grind))) ha1 ha2 hb1 hb2
      · exact h_p0_q hu₁X h1 h2
  · rcases hsPlayer_cases i₂ with ⟨u₂, hu₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · rw [hsState_pathEdges_pV] at h2
      rw [Finset.mem_singleton.1 h2] at h1
      exact h_owner_V hne h1
    · by_cases hu₂X : u₂ ∈ X
      · rw [hsState_pathEdges_pP_mem _ _ _ _ _ _ hu₂X] at h2
        rw [Finset.mem_singleton.1 h2] at h1
        exact h_owner_Pmem hu₂X hne h1
      · rw [hsState_pathEdges_pP_not_mem _ _ _ _ _ _ hu₂X, List.mem_toFinset] at h2
        exact h_p0_q hu₂X h2 h1
    · rw [hsState_pathEdges_pQ] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hjeq := hsClauseEdge_idx_eq (hX _ (hsChosen_mem_X hhit j₁ hj₁))
        (hX _ (hsChosen_mem_X hhit j₂ hj₂)) hj₁ hj₂ h1 h2
      exact hne (Fin.ext (by grind))

private theorem hsState_congestion_eq_one {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    {i : Fin (hsGame n sets).players.length} {e : Sym2 (Fin (hsNumVertices n sets.length))}
    (he : e ∈ ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit i)) :
    ((hsGame n sets).toGame hwf).congestion (hsState hwf X hX hhit) e = 1 := by
  classical
  change (Finset.univ.filter fun r =>
    e ∈ ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit r)).card = 1
  have hfilt : (Finset.univ.filter fun r =>
      e ∈ ((hsGame n sets).toGame hwf).pathEdges (hsState hwf X hX hhit r)) = {i} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr
      by_contra hne
      exact hsState_disjoint_edges hwf X hX hhit hne hr he
    · rintro rfl; exact he
  rw [hfilt, Finset.card_singleton]

theorem hsState_socialCost {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C) :
    ((hsGame n sets).toGame hwf).socialCost (hsState hwf X hX hhit) =
      (20 * sets.length + 8 * n + X.card : ℝ) := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  let S := hsState hwf X hX hhit
  change Γ.socialCost S = _
  rw [AtomicNetworkCongestionGame.socialCost_eq_sum_playerCost, sum_hsPlayers]
  have hpV_cost : ∀ u : Fin n, Γ.playerCost (pV u.1 u.2) S = 2 := fun u => by
    have he := hsState_pathEdges_pV hwf X hX hhit u.1 u.2
    rw [AtomicNetworkCongestionGame.playerCost_eq, he, Finset.sum_singleton]
    have hc := hsState_congestion_eq_one hwf X hX hhit (i := pV u.1 u.2)
      (e := s(fD u.1 u.2, fB u.1 u.2)) (by rw [he]; simp)
    rw [hc]
    change (((hsGame n sets).lookupLatency s(fD u.1 u.2, fB u.1 u.2)).eval 1 : ℝ) = 2
    rw [hsGame_lat_eVar u.2]; norm_num
  have hpP_cost : ∀ u : Fin n,
      Γ.playerCost (pP u.1 u.2) S = if u.1 ∈ X then 7 else 6 := fun u => by
    by_cases huX : u.1 ∈ X
    · simp only [huX, ↓reduceIte]
      have he := hsState_pathEdges_pP_mem hwf X hX hhit u.1 u.2 huX
      rw [AtomicNetworkCongestionGame.playerCost_eq, he, Finset.sum_singleton]
      have hc := hsState_congestion_eq_one hwf X hX hhit (i := pP u.1 u.2)
        (e := s(fA u.1 u.2, fB u.1 u.2)) (by rw [he]; simp)
      rw [hc]
      change (((hsGame n sets).lookupLatency s(fA u.1 u.2, fB u.1 u.2)).eval 1 : ℝ) = 7
      rw [hsGame_lat_eA1 u.2, EncodedLatency.eval_cap1_one]; norm_num
    · simp only [huX, ↓reduceIte]
      have he := hsState_pathEdges_pP_not_mem hwf X hX hhit u.1 u.2 huX
      rw [AtomicNetworkCongestionGame.playerCost_eq, he]
      have hAW_mem :
          s(fA u.1 u.2, fW u.1 u.2) ∈ (p0Path (sets := sets) u.1 u.2).1.edges.toFinset :=
        List.mem_toFinset.2 (p0Path_mem_eAW u.2)
      rw [Finset.sum_eq_single (s(fA u.1 u.2, fW u.1 u.2))]
      · have hc := hsState_congestion_eq_one hwf X hX hhit (i := pP u.1 u.2)
          (e := s(fA u.1 u.2, fW u.1 u.2)) (by rw [he]; exact hAW_mem)
        rw [hc]
        change (((hsGame n sets).lookupLatency s(fA u.1 u.2, fW u.1 u.2)).eval 1 : ℝ) = 6
        rw [hsGame_lat_eAW u.2, EncodedLatency.eval_cap1_one]; norm_num
      · intro e' he' hne'
        have hc := hsState_congestion_eq_one hwf X hX hhit (i := pP u.1 u.2) (e := e')
          (by rw [he]; exact he')
        rw [hc]
        rcases (p0Path_edges_prop u.2 (List.mem_toFinset.1 he')).1 with hEq | hlat0
        · exact absurd hEq hne'
        · change (((hsGame n sets).lookupLatency e').eval 1 : ℝ) = 0
          rw [hlat0, EncodedLatency.eval_cap1_one]; norm_num
      · intro hnot; exact absurd hAW_mem hnot
  have hpQ_cost : ∀ j : Fin sets.length, Γ.playerCost (pQ j.1 j.2) S = 20 := fun j => by
    have he := hsState_pathEdges_pQ hwf X hX hhit j.1 j.2
    set uc := hsChosen hhit j.1 j.2
    have huc : uc < n := hX uc (hsChosen_mem_X hhit j.1 j.2)
    have hucD : uc ∈ sets.getD j.1 [] := hsChosen_mem_set hhit j.1 j.2
    set e1 := s(fS (n := n) j.1 j.2, fL uc j.1 huc j.2)
    set e2 := s(fL (n := n) uc j.1 huc j.2, fR uc j.1 huc j.2)
    set e3 := s(fR (n := n) uc j.1 huc j.2, fT j.1 j.2)
    obtain ⟨h12, h13, h23⟩ := hsClauseEdge_triple_ne (n := n) (m := sets.length) huc j.2
    have hc1 := hsState_congestion_eq_one hwf X hX hhit (i := pQ j.1 j.2) (e := e1)
      (by rw [he]; simp [e1])
    have hc2 := hsState_congestion_eq_one hwf X hX hhit (i := pQ j.1 j.2) (e := e2)
      (by rw [he]; simp [e2])
    have hc3 := hsState_congestion_eq_one hwf X hX hhit (i := pQ j.1 j.2) (e := e3)
      (by rw [he]; simp [e3])
    rw [AtomicNetworkCongestionGame.playerCost_eq, he]
    have hnot : e1 ∉ ({e2, e3} : Finset _) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact not_or.2 ⟨h12, h13⟩
    rw [Finset.sum_insert hnot, Finset.sum_pair h23, hc1, hc2, hc3]
    change (((hsGame n sets).lookupLatency e1).eval 1 : ℝ) +
      ((((hsGame n sets).lookupLatency e2).eval 1 : ℝ) +
        (((hsGame n sets).lookupLatency e3).eval 1 : ℝ)) = 20
    rw [hsGame_lat_eSL huc j.2 hucD, hsGame_lat_eLR huc j.2, hsGame_lat_eRT huc j.2 hucD,
      EncodedLatency.eval_cap1_one, EncodedLatency.eval_cap1_one]
    norm_num
  have hsum_var : ∑ u : Fin n, (Γ.playerCost (pV u.1 u.2) S + Γ.playerCost (pP u.1 u.2) S) =
      8 * (n : ℝ) + (X.card : ℝ) := by
    have hstep : ∀ u : Fin n,
        Γ.playerCost (pV u.1 u.2) S + Γ.playerCost (pP u.1 u.2) S =
          (8 : ℝ) + if u.1 ∈ X then 1 else 0 := fun u => by
      rw [hpV_cost u, hpP_cost u]; split_ifs <;> norm_num
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun u : Fin n => u.1 ∈ X).card = X.card := by
      refine Finset.card_bij (fun (u : Fin n) _ => u.1) (fun u hu => (Finset.mem_filter.1 hu).2)
        (fun _ _ _ _ h => Fin.ext h) fun v hv =>
        ⟨⟨v, hX v hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
    rw [hcard]; ring
  have hsum_cl : ∑ j : Fin sets.length, Γ.playerCost (pQ j.1 j.2) S = 20 * (sets.length : ℝ) := by
    simp_rw [hpQ_cost, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_var, hsum_cl]; ring

/-- Toll vector levying toll `1` on `{a_u, d_u}` for each `u ∈ X` and `0` everywhere else. -/
noncomputable def hsToll {n m : ℕ} (X : Finset ℕ) :
    TollVector (Fin (hsNumVertices n m)) where
  toll e := by
    classical
    exact if ∃ (u : ℕ) (hu : u < n), u ∈ X ∧ e = s(fA u hu, fD u hu) then 1 else 0
  nonneg e := by classical split_ifs <;> norm_num

theorem hsToll_tolledCount_le {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) :
    ((hsGame n sets).toGame hwf).tolledCount (hsToll X) ≤ X.card := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  rw [Γ.tolledCount_eq_card]
  let img : Finset (Sym2 (Fin (hsNumVertices n sets.length))) :=
    X.attach.image fun u => s(fA u.1 (hX u.1 u.2), fD u.1 (hX u.1 u.2))
  have hsub : Γ.tolledEdges (hsToll X) ⊆ img := by
    intro e he
    rw [Γ.mem_tolledEdges_iff] at he
    have hex : ∃ (u : ℕ) (hu : u < n), u ∈ X ∧ e = s(fA u hu, fD u hu) := by
      by_contra hno
      have h0 : (hsToll (n := n) (m := sets.length) X).toll e = 0 := by
        dsimp only [hsToll]; split_ifs with h
        · exact absurd h hno
        · rfl
      linarith [he.2]
    obtain ⟨u, hu, huX, rfl⟩ := hex
    exact Finset.mem_image.2 ⟨⟨u, huX⟩, Finset.mem_attach _ _, rfl⟩
  calc (Γ.tolledEdges (hsToll X)).card ≤ img.card := Finset.card_le_card hsub
    _ ≤ X.attach.card := Finset.card_image_le
    _ = X.card := Finset.card_attach

private theorem hsToll_apply_eStep {n m : ℕ} {X : Finset ℕ} {u : ℕ} (hu : u < n) (huX : u ∈ X) :
    (hsToll (n := n) (m := m) X).toll s(fA u hu, fD u hu) = 1 := by
  classical
  dsimp only [hsToll]
  split_ifs with h
  · rfl
  · exact absurd ⟨u, hu, huX, rfl⟩ h

private theorem hsToll_apply_eq_zero_of_ne_eStep {n m : ℕ} {X : Finset ℕ}
    {e : Sym2 (Fin (hsNumVertices n m))}
    (hne : ∀ (u : ℕ) (hu : u < n), e ≠ s(fA u hu, fD u hu)) :
    (hsToll (n := n) (m := m) X).toll e = 0 := by
  classical
  dsimp only [hsToll]
  split_ifs with h
  · obtain ⟨u, hu, _, heq⟩ := h; exact absurd heq (hne u hu)
  · rfl

private theorem hsToll_nash_pV {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (u : ℕ) (hu : u < n) (p' : ((hsGame n sets).toGame hwf).Path (pV u hu)) :
    (((hsGame n sets).toGame hwf).withTolls (hsToll X)).playerCost (pV u hu)
      (hsState hwf X hX hhit) ≤
    (((hsGame n sets).toGame hwf).withTolls (hsToll X)).playerCost (pV u hu)
      (Function.update (hsState hwf X hX hhit) (pV u hu) p') := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  let S := hsState hwf X hX hhit
  let θ := hsToll (n := n) (m := sets.length) X
  let S' : Γ.State := Function.update S (pV u hu) p'
  change (Γ.withTolls θ).playerCost (pV u hu) S ≤ (Γ.withTolls θ).playerCost (pV u hu) S'
  have hB : 4 ≤ hsBlock sets.length := by grind
  have hcur : (Γ.withTolls θ).playerCost (pV u hu) S = 2 := by
    have he := hsState_pathEdges_pV hwf X hX hhit u hu
    rw [AtomicNetworkCongestionGame.withTolls_playerCost, he, Finset.sum_singleton]
    have hc := hsState_congestion_eq_one hwf X hX hhit (i := pV u hu)
      (e := s(fD u hu, fB u hu)) (by rw [he]; simp)
    have ht0 : θ.toll s(fD u hu, fB u hu) = 0 :=
      hsToll_apply_eq_zero_of_ne_eStep fun u' hu' h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨ha, _⟩ | ⟨_, hb⟩
        · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 0)
            (by omega) (by omega) (by simpa using congrArg Fin.val ha)).2; omega
        · have := (block_inj (B := hsBlock sets.length) (r₁ := 1) (r₂ := 0)
            (by omega) (by omega) (by simpa using congrArg Fin.val hb)).2; omega
    rw [hc, ht0]
    change (((hsGame n sets).lookupLatency s(fD u hu, fB u hu)).eval 1 : ℝ) + 0 = 2
    rw [hsGame_lat_eVar hu]; norm_num
  rw [hcur]
  let w' : (hsGame n sets).toSimpleGraph.Walk (fD u hu) (fB u hu) :=
    (pathCast (hsGame_source_pV hwf u hu) (hsGame_sink_pV hwf u hu) p').1
  have hw'_edges : w'.edges = p'.1.edges := pathCast_edges _ _ _
  have hneDB : fD (n := n) (m := sets.length) u hu ≠ fB u hu := by
    intro h; have := congrArg Fin.val h; grind
  obtain ⟨b, hadj, w1, hw⟩ := walk_ne_cases hneDB w'
  have hfirst : s(fD u hu, b) ∈ Γ.pathEdges (S' (pV u hu)) := by
    dsimp only [S']
    rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw'_edges, hw]
    exact List.mem_cons_self
  have hc := one_le_congestion_of_mem Γ S' hfirst
  have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' (pV u hu) hfirst
  rcases hsGame_adj_vD hu hadj with rfl | rfl
  · have hsym : s(fD (n := n) (m := sets.length) u hu, fA u hu) = s(fA u hu, fD u hu) :=
      Sym2.eq_swap
    have hm := Γ.latency_mono s(fD u hu, fA u hu) hc
    have ht := θ.nonneg s(fD u hu, fA u hu)
    have hlat1 : Γ.latency s(fD u hu, fA u hu) 1 = 2 := by
      rw [hsym]
      change (((hsGame n sets).lookupLatency s(fA u hu, fD u hu)).eval 1 : ℝ) = 2
      rw [hsGame_lat_eStep hu, EncodedLatency.eval_cap1_one]; norm_num
    change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle; linarith
  · have hm := Γ.latency_mono s(fD u hu, fB u hu) hc
    have ht := θ.nonneg s(fD u hu, fB u hu)
    have hlat1 : Γ.latency s(fD u hu, fB u hu) 1 = 2 := by
      change (((hsGame n sets).lookupLatency s(fD u hu, fB u hu)).eval 1 : ℝ) = 2
      rw [hsGame_lat_eVar hu]; norm_num
    change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle; linarith

private theorem hsToll_nash_pP_via_D {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (u : ℕ) (hu : u < n) (p' : ((hsGame n sets).toGame hwf).Path (pP u hu))
    (w1 : (hsGame n sets).toSimpleGraph.Walk (fD u hu) (fB u hu))
    (hadj : (hsGame n sets).toSimpleGraph.Adj (fA u hu) (fD u hu))
    (hw' : (SimpleGraph.Walk.cons hadj w1).IsPath)
    (hw'_edges : (SimpleGraph.Walk.cons hadj w1).edges = p'.1.edges) :
    6 + (hsToll (n := n) (m := sets.length) X).toll s(fA u hu, fD u hu) ≤
      (((hsGame n sets).toGame hwf).withTolls (hsToll X)).playerCost (pP u hu)
        (Function.update (hsState hwf X hX hhit) (pP u hu) p') := by
  let Γ := (hsGame n sets).toGame hwf
  let S := hsState hwf X hX hhit
  let θ := hsToll (n := n) (m := sets.length) X
  let S' : Γ.State := Function.update S (pP u hu) p'
  change 6 + θ.toll _ ≤ (Γ.withTolls θ).playerCost (pP u hu) S'
  have hfirst : s(fA u hu, fD u hu) ∈ Γ.pathEdges (S' (pP u hu)) := by
    dsimp only [S']
    rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw'_edges]
    exact List.mem_cons_self
  have hneDB : fD (n := n) (m := sets.length) u hu ≠ fB u hu := by
    intro h; have := congrArg Fin.val h; grind
  obtain ⟨c, hbc, w2, rfl⟩ := walk_ne_cases hneDB w1
  have hsecond : s(fD u hu, c) ∈ Γ.pathEdges (S' (pP u hu)) := by
    dsimp only [S']
    rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw'_edges]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  rcases hsGame_adj_vD hu hbc with rfl | rfl
  · exfalso
    have hnd := hw'.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
    exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support w2))
  · have hne12 : s(fA (n := n) (m := sets.length) u hu, fD u hu) ≠ s(fD u hu, fB u hu) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
      · have := congrArg Fin.val ha; grind
      · have := congrArg Fin.val ha; grind
    have hc1 := one_le_congestion_of_mem Γ S' hfirst
    have hneVP : pV (sets := sets) u hu ≠ pP u hu := by
      intro h; have := congrArg Fin.val h; grind
    have hv_mem : s(fD u hu, fB u hu) ∈ Γ.pathEdges (S' (pV u hu)) := by
      dsimp only [S']; rw [Function.update_of_ne hneVP, hsState_pathEdges_pV]; simp
    have hc2 := two_le_congestion_of_mem Γ S' (i := pV u hu) (j := pP u hu) hneVP hv_mem hsecond
    have hle := add_latency_le_playerCost (Γ.withTolls θ) S' (pP u hu) hne12 hfirst hsecond
    have hm1 := Γ.latency_mono s(fA u hu, fD u hu) hc1
    have hm2 := Γ.latency_mono s(fD u hu, fB u hu) hc2
    have ht2 := θ.nonneg s(fD u hu, fB u hu)
    have hl1 : Γ.latency s(fA u hu, fD u hu) 1 = 2 := by
      change (((hsGame n sets).lookupLatency s(fA u hu, fD u hu)).eval 1 : ℝ) = 2
      rw [hsGame_lat_eStep hu, EncodedLatency.eval_cap1_one]; norm_num
    have hl2 : Γ.latency s(fD u hu, fB u hu) 2 = 4 := by
      change (((hsGame n sets).lookupLatency s(fD u hu, fB u hu)).eval 2 : ℝ) = 4
      rw [hsGame_lat_eVar hu]; norm_num
    change (Γ.latency _ (Γ.congestion S' _) + θ.toll _) +
      (Γ.latency _ (Γ.congestion S' _) + θ.toll _) ≤ _ at hle
    linarith

private theorem hsToll_nash_pP {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (hmin : ∀ X' : Finset ℕ, (∀ u ∈ X', u < n) → (∀ C ∈ sets, ∃ u ∈ X', u ∈ C) →
      X.card ≤ X'.card)
    (u : ℕ) (hu : u < n) (p' : ((hsGame n sets).toGame hwf).Path (pP u hu)) :
    (((hsGame n sets).toGame hwf).withTolls (hsToll X)).playerCost (pP u hu)
      (hsState hwf X hX hhit) ≤
    (((hsGame n sets).toGame hwf).withTolls (hsToll X)).playerCost (pP u hu)
      (Function.update (hsState hwf X hX hhit) (pP u hu) p') := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  let S := hsState hwf X hX hhit
  let θ := hsToll (n := n) (m := sets.length) X
  let S' : Γ.State := Function.update S (pP u hu) p'
  change (Γ.withTolls θ).playerCost (pP u hu) S ≤ (Γ.withTolls θ).playerCost (pP u hu) S'
  have hB : 4 ≤ hsBlock sets.length := by grind
  have hMge10 : 10 ≤ hsBigM n sets.length := by grind
  let p'c := pathCast (hsGame_source_pP hwf u hu) (hsGame_sink_pP hwf u hu) p'
  have hw'_edges : p'c.1.edges = p'.1.edges := pathCast_edges _ _ _
  have hneAB : fA (n := n) (m := sets.length) u hu ≠ fB u hu := by
    intro h; have := congrArg Fin.val h; grind
  obtain ⟨b, hadj, w1, hw1_eq, hw'⟩ := path_ne_cases hneAB p'c
  have hw1_edges : (SimpleGraph.Walk.cons hadj w1).edges = p'.1.edges := by
    rw [← hw1_eq]; exact hw'_edges
  have hfirst : s(fA u hu, b) ∈ Γ.pathEdges (S' (pP u hu)) := by
    dsimp only [S']
    rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw1_edges]
    exact List.mem_cons_self
  by_cases huX : u ∈ X
  · have hcur : (Γ.withTolls θ).playerCost (pP u hu) S = 7 := by
      have he := hsState_pathEdges_pP_mem hwf X hX hhit u hu huX
      rw [AtomicNetworkCongestionGame.withTolls_playerCost, he, Finset.sum_singleton]
      have hc := hsState_congestion_eq_one hwf X hX hhit (i := pP u hu)
        (e := s(fA u hu, fB u hu)) (by rw [he]; simp)
      have ht0 : θ.toll s(fA u hu, fB u hu) = 0 :=
        hsToll_apply_eq_zero_of_ne_eStep fun u' hu' h => by
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, hb⟩ | ⟨ha, _⟩
          · have := (block_inj (B := hsBlock sets.length) (r₁ := 1) (r₂ := 2)
              (by omega) (by omega) (congrArg Fin.val hb)).2; omega
          · have := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 2)
              (by omega) (by omega) (by simpa using congrArg Fin.val ha)).2; omega
      rw [hc, ht0]
      change (((hsGame n sets).lookupLatency s(fA u hu, fB u hu)).eval 1 : ℝ) + 0 = 7
      rw [hsGame_lat_eA1 hu, EncodedLatency.eval_cap1_one]; norm_num
    rw [hcur]
    rcases hsGame_adj_vA hu hadj with rfl | rfl | rfl
    · have hc := one_le_congestion_of_mem Γ S' hfirst
      have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' (pP u hu) hfirst
      have hm := Γ.latency_mono s(fA u hu, fB u hu) hc
      have ht := θ.nonneg s(fA u hu, fB u hu)
      have hl1 : Γ.latency s(fA u hu, fB u hu) 1 = 7 := by
        change (((hsGame n sets).lookupLatency s(fA u hu, fB u hu)).eval 1 : ℝ) = 7
        rw [hsGame_lat_eA1 hu, EncodedLatency.eval_cap1_one]; norm_num
      change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle; linarith
    · have hD := hsToll_nash_pP_via_D hwf X hX hhit u hu p' w1 hadj hw' hw1_edges
      have ht1 : θ.toll s(fA u hu, fD u hu) = 1 := hsToll_apply_eStep hu huX
      change 6 + θ.toll s(fA u hu, fD u hu) ≤ (Γ.withTolls θ).playerCost (pP u hu) S' at hD
      linarith
    · have hpriv : ∃ (j : ℕ) (hj : j < sets.length), hsChosen hhit j hj = u := by
        by_contra hnone; push Not at hnone
        have hhit' : ∀ C ∈ sets, ∃ u' ∈ X.erase u, u' ∈ C := by
          intro C hC; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
          refine ⟨hsChosen hhit j hj,
            Finset.mem_erase.2 ⟨hnone j hj, hsChosen_mem_X hhit j hj⟩, ?_⟩
          have hD := hsChosen_mem_set hhit j hj
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hD
        have hcard_le := hmin (X.erase u)
          (fun u' hu' => hX u' (Finset.mem_of_mem_erase hu')) hhit'
        have hcard_lt : (X.erase u).card < X.card := Finset.card_erase_lt_of_mem huX
        omega
      obtain ⟨j, hj, hju⟩ := hpriv
      have hwIn : inLeftCut sets.length u j (fW (m := sets.length) u hu).1 := by
        grind
      have hbOut : ¬ inLeftCut sets.length u j (fB (m := sets.length) u hu).1 := by
        grind
      obtain ⟨a, b, haIn, hbNot, he_cut⟩ :=
        exists_cut_edge_of_walk (fun v => inLeftCut sets.length u j v.1) w1 hwIn hbOut
      have hadj_ab := SimpleGraph.Walk.adj_of_mem_edges _ he_cut
      have he_mem : s(a, b) ∈ Γ.pathEdges (S' (pP u hu)) := by
        dsimp only [S']
        rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw1_edges]
        exact List.mem_cons_of_mem _ he_cut
      have hne_aw : s(a, b) ≠ s(fA u hu, fW u hu) := by
        intro hEq
        have hA_in : fA u hu ∈ w1.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (hEq ▸ he_cut)
        have hnd := hw'.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hA_in
      have hc1 := one_le_congestion_of_mem Γ S' hfirst
      have hle := add_latency_le_playerCost (Γ.withTolls θ) S' (pP u hu) hne_aw.symm hfirst he_mem
      have hm1 := Γ.latency_mono s(fA u hu, fW u hu) hc1
      have ht1 := θ.nonneg s(fA u hu, fW u hu)
      have ht2 := θ.nonneg s(a, b)
      have hl1 : Γ.latency s(fA u hu, fW u hu) 1 = 6 := by
        change (((hsGame n sets).lookupLatency s(fA u hu, fW u hu)).eval 1 : ℝ) = 6
        rw [hsGame_lat_eAW hu, EncodedLatency.eval_cap1_one]; norm_num
      have hcut_cost : (10 : ℝ) ≤ Γ.latency s(a, b) (Γ.congestion S' s(a, b)) := by
        rcases hsGame_cut_inLeft hu hj haIn hbNot hadj_ab with
          hEq | hEq | ⟨_, _, _, _, hlat⟩ | ⟨_, _, _, _, hlat⟩
        · exact absurd hEq hne_aw
        · have hneQP : pQ (n := n) j hj ≠ pP u hu := by
            intro h; have := congrArg Fin.val h; grind
          have hq_mem : s(a, b) ∈ Γ.pathEdges (S' (pQ j hj)) := by
            dsimp only [S']; rw [Function.update_of_ne hneQP, hsState_pathEdges_pQ, hEq]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            right; left; congr 1 <;> exact Fin.ext (by dsimp only; rw [hju])
          have hc2 := two_le_congestion_of_mem Γ S' (i := pQ j hj) (j := pP u hu)
            hneQP hq_mem he_mem
          have hm2 := Γ.latency_mono s(a, b) hc2
          have hl2 : Γ.latency s(a, b) 2 = (hsBigM n sets.length : ℝ) := by
            rw [hEq]
            change (((hsGame n sets).lookupLatency s(fL u j hu hj, fR u j hu hj)).eval 2 : ℝ) = _
            rw [hsGame_lat_eLR hu hj, EncodedLatency.eval_cap1_ge_two (Nat.zero_le _) le_rfl]
          have hMreal : (10 : ℝ) ≤ (hsBigM n sets.length : ℝ) := by exact_mod_cast hMge10
          linarith
        · have hc2 := one_le_congestion_of_mem Γ S' he_mem
          have hm2 := Γ.latency_mono s(a, b) hc2
          have hl2 : Γ.latency s(a, b) 1 = 10 := by
            change (((hsGame n sets).lookupLatency s(a, b)).eval 1 : ℝ) = 10
            rw [hlat, EncodedLatency.eval_cap1_one]; norm_num
          linarith
        · have hc2 := one_le_congestion_of_mem Γ S' he_mem
          have hm2 := Γ.latency_mono s(a, b) hc2
          have hl2 : Γ.latency s(a, b) 1 = 10 := by
            change (((hsGame n sets).lookupLatency s(a, b)).eval 1 : ℝ) = 10
            rw [hlat, EncodedLatency.eval_cap1_one]; norm_num
          linarith
      change (Γ.latency _ (Γ.congestion S' _) + θ.toll _) +
        (Γ.latency _ (Γ.congestion S' _) + θ.toll _) ≤ _ at hle; linarith
  · have hcur : (Γ.withTolls θ).playerCost (pP u hu) S = 6 := by
      have he := hsState_pathEdges_pP_not_mem hwf X hX hhit u hu huX
      rw [AtomicNetworkCongestionGame.withTolls_playerCost, he]
      have hAW_mem :
          s(fA u hu, fW u hu) ∈ (p0Path (sets := sets) u hu).1.edges.toFinset :=
        List.mem_toFinset.2 (p0Path_mem_eAW hu)
      rw [Finset.sum_eq_single (s(fA u hu, fW u hu))]
      · have hc := hsState_congestion_eq_one hwf X hX hhit (i := pP u hu)
          (e := s(fA u hu, fW u hu)) (by rw [he]; exact hAW_mem)
        have ht0 : θ.toll s(fA u hu, fW u hu) = 0 :=
          hsToll_apply_eq_zero_of_ne_eStep fun u' hu' h => by
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, hb⟩ | ⟨ha, _⟩
            · have := (block_inj (B := hsBlock sets.length) (r₁ := 3) (r₂ := 2)
                (by omega) (by omega) (congrArg Fin.val hb)).2; omega
            · have := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 2)
                (by omega) (by omega) (by simpa using congrArg Fin.val ha)).2; omega
        rw [hc, ht0]
        change (((hsGame n sets).lookupLatency s(fA u hu, fW u hu)).eval 1 : ℝ) + 0 = 6
        rw [hsGame_lat_eAW hu, EncodedLatency.eval_cap1_one]; norm_num
      · intro e' he' hne'
        have hc := hsState_congestion_eq_one hwf X hX hhit (i := pP u hu) (e := e')
          (by rw [he]; exact he')
        obtain ⟨hlat0, hprop⟩ := p0Path_edges_prop hu (List.mem_toFinset.1 he')
        have hlat : (hsGame n sets).lookupLatency e' =
            EncodedLatency.cap1 0 (hsBigM n sets.length) :=
          hlat0.resolve_left hne'
        have ht0 : θ.toll e' = 0 := hsToll_apply_eq_zero_of_ne_eStep fun u' hu' h => by
          obtain ⟨ha1, ha2, _, _, _, hbD, _⟩ := hprop (fA u' hu') (fD u' hu') h
          have hu_eq : u' = u := by
            have hr : (fA (n := n) (m := sets.length) u' hu').1 - u * hsBlock sets.length <
                hsBlock sets.length := by rw [Nat.add_mul, Nat.one_mul] at ha2; omega
            have h1' : (fA (n := n) (m := sets.length) u' hu').1 =
                u * hsBlock sets.length +
                  ((fA (n := n) (m := sets.length) u' hu').1 - u * hsBlock sets.length) := by omega
            exact (block_inj (B := hsBlock sets.length) (r₁ := 0)
              (r₂ := (fA (n := n) (m := sets.length) u' hu').1 - u * hsBlock sets.length)
              (by omega) hr (by simpa using h1')).1
          subst hu_eq; exact hbD rfl
        rw [hc, ht0]
        change (((hsGame n sets).lookupLatency e').eval 1 : ℝ) + 0 = 0
        rw [hlat, EncodedLatency.eval_cap1_one]; norm_num
      · intro hnot; exact absurd hAW_mem hnot
    rw [hcur]
    rcases hsGame_adj_vA hu hadj with rfl | rfl | rfl
    · have hc := one_le_congestion_of_mem Γ S' hfirst
      have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' (pP u hu) hfirst
      have hm := Γ.latency_mono s(fA u hu, fB u hu) hc
      have ht := θ.nonneg s(fA u hu, fB u hu)
      have hl1 : Γ.latency s(fA u hu, fB u hu) 1 = 7 := by
        change (((hsGame n sets).lookupLatency s(fA u hu, fB u hu)).eval 1 : ℝ) = 7
        rw [hsGame_lat_eA1 hu, EncodedLatency.eval_cap1_one]; norm_num
      change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle; linarith
    · have hD := hsToll_nash_pP_via_D hwf X hX hhit u hu p' w1 hadj hw' hw1_edges
      have ht := θ.nonneg s(fA u hu, fD u hu)
      change 6 + θ.toll s(fA u hu, fD u hu) ≤ (Γ.withTolls θ).playerCost (pP u hu) S' at hD
      linarith
    · have hc := one_le_congestion_of_mem Γ S' hfirst
      have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' (pP u hu) hfirst
      have hm := Γ.latency_mono s(fA u hu, fW u hu) hc
      have ht := θ.nonneg s(fA u hu, fW u hu)
      have hl1 : Γ.latency s(fA u hu, fW u hu) 1 = 6 := by
        change (((hsGame n sets).lookupLatency s(fA u hu, fW u hu)).eval 1 : ℝ) = 6
        rw [hsGame_lat_eAW hu, EncodedLatency.eval_cap1_one]; norm_num
      change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle; linarith

private theorem hsToll_nash_pQ {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (j : ℕ) (hj : j < sets.length) (p' : ((hsGame n sets).toGame hwf).Path (pQ j hj)) :
    (((hsGame n sets).toGame hwf).withTolls (hsToll X)).playerCost (pQ j hj)
      (hsState hwf X hX hhit) ≤
    (((hsGame n sets).toGame hwf).withTolls (hsToll X)).playerCost (pQ j hj)
      (Function.update (hsState hwf X hX hhit) (pQ j hj) p') := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  let S := hsState hwf X hX hhit
  let θ := hsToll (n := n) (m := sets.length) X
  let S' : Γ.State := Function.update S (pQ j hj) p'
  change (Γ.withTolls θ).playerCost (pQ j hj) S ≤ (Γ.withTolls θ).playerCost (pQ j hj) S'
  have hB : 4 ≤ hsBlock sets.length := by grind
  have hcur : (Γ.withTolls θ).playerCost (pQ j hj) S = 20 := by
    have he := hsState_pathEdges_pQ hwf X hX hhit j hj
    set uc := hsChosen hhit j hj
    have huc : uc < n := hX uc (hsChosen_mem_X hhit j hj)
    have hucD : uc ∈ sets.getD j [] := hsChosen_mem_set hhit j hj
    set e1 := s(fS (n := n) j hj, fL uc j huc hj)
    set e2 := s(fL (n := n) uc j huc hj, fR uc j huc hj)
    set e3 := s(fR (n := n) uc j huc hj, fT j hj)
    obtain ⟨h12, h13, h23⟩ := hsClauseEdge_triple_ne (n := n) (m := sets.length) huc hj
    have ht1 : θ.toll e1 = 0 := hsToll_apply_eq_zero_of_ne_eStep fun u' hu' h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
      · have hlt : vA sets.length u' < n * hsBlock sets.length := by
          simpa using vBlock_lt_clauseBase sets.length (r := 0) hu' (by omega)
        have := congrArg Fin.val ha; grind
      · have hlt := vBlock_lt_clauseBase sets.length (r := 2) hu' (by omega)
        have := congrArg Fin.val ha; grind
    have ht2 : θ.toll e2 = 0 := hsToll_apply_eq_zero_of_ne_eStep fun u' hu' h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
      · have := (block_inj (B := hsBlock sets.length) (r₁ := 4 + 2 * j) (r₂ := 0)
          (by grind) (by grind)
          (by simpa [Nat.add_assoc] using congrArg Fin.val ha)).2; omega
      · have := (block_inj (B := hsBlock sets.length) (r₁ := 4 + 2 * j) (r₂ := 2)
          (by grind) (by grind)
          (by simpa [Nat.add_assoc] using congrArg Fin.val ha)).2; omega
    have ht3 : θ.toll e3 = 0 := hsToll_apply_eq_zero_of_ne_eStep fun u' hu' h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, hb⟩ | ⟨_, hb⟩
      · have hlt := vBlock_lt_clauseBase sets.length (r := 2) hu' (by omega)
        have := congrArg Fin.val hb; grind
      · have hlt : vA sets.length u' < n * hsBlock sets.length := by
          simpa using vBlock_lt_clauseBase sets.length (r := 0) hu' (by omega)
        have := congrArg Fin.val hb; grind
    have hc1 := hsState_congestion_eq_one hwf X hX hhit (i := pQ j hj) (e := e1)
      (by rw [he]; simp [e1])
    have hc2 := hsState_congestion_eq_one hwf X hX hhit (i := pQ j hj) (e := e2)
      (by rw [he]; simp [e2])
    have hc3 := hsState_congestion_eq_one hwf X hX hhit (i := pQ j hj) (e := e3)
      (by rw [he]; simp [e3])
    rw [AtomicNetworkCongestionGame.withTolls_playerCost, he]
    have hnot : e1 ∉ ({e2, e3} : Finset _) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact not_or.2 ⟨h12, h13⟩
    rw [Finset.sum_insert hnot, Finset.sum_pair h23, hc1, hc2, hc3, ht1, ht2, ht3]
    change (((hsGame n sets).lookupLatency e1).eval 1 : ℝ) + 0 +
      ((((hsGame n sets).lookupLatency e2).eval 1 : ℝ) + 0 +
        ((((hsGame n sets).lookupLatency e3).eval 1 : ℝ) + 0)) = 20
    rw [hsGame_lat_eSL huc hj hucD, hsGame_lat_eLR huc hj, hsGame_lat_eRT huc hj hucD,
      EncodedLatency.eval_cap1_one, EncodedLatency.eval_cap1_one]
    norm_num
  rw [hcur]
  let p'c := pathCast (hsGame_source_pQ hwf j hj) (hsGame_sink_pQ hwf j hj) p'
  have hw'_edges : p'c.1.edges = p'.1.edges := pathCast_edges _ _ _
  have hneST : fS (n := n) j hj ≠ fT j hj := by
    intro h; have := congrArg Fin.val h; grind
  obtain ⟨b₁, hadj1, _, hw1⟩ := walk_ne_cases hneST p'c.1
  have hmem1 : s(fS j hj, b₁) ∈ p'c.1.edges := by rw [hw1]; exact List.mem_cons_self
  obtain ⟨b₂, hadj2, _, hw2⟩ := walk_ne_cases hneST.symm p'c.1.reverse
  have hmem2 : s(b₂, fT j hj) ∈ p'c.1.edges := by
    have hrev := SimpleGraph.Walk.edges_reverse p'c.1
    have hmem : s(fT j hj, b₂) ∈ p'c.1.reverse.edges := by rw [hw2]; exact List.mem_cons_self
    rw [hrev, List.mem_reverse, Sym2.eq_swap] at hmem; exact hmem
  obtain ⟨u₁, hu₁, hu₁D, rfl⟩ := hsGame_adj_vS hj hadj1
  obtain ⟨u₂, hu₂, hu₂D, rfl⟩ := hsGame_adj_vT hj hadj2
  have hne12 : s(fS (n := n) j hj, fL u₁ j hu₁ hj) ≠ s(fR u₂ j hu₂ hj, fT j hj) := by
    intro h; rw [Sym2.eq_iff] at h
    have hRlt : vR sets.length u₂ j < n * hsBlock sets.length := by
      have hb := vBlock_lt_clauseBase sets.length (r := 5 + 2 * j) hu₂ (by grind)
      grind
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrArg Fin.val ha; grind
    · have := congrArg Fin.val ha; grind
  have hm1' : s(fS (n := n) j hj, fL u₁ j hu₁ hj) ∈ Γ.pathEdges (S' (pQ j hj)) := by
    dsimp only [S']
    rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw'_edges]
    exact hmem1
  have hm2' : s(fR (n := n) u₂ j hu₂ hj, fT j hj) ∈ Γ.pathEdges (S' (pQ j hj)) := by
    dsimp only [S']
    rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw'_edges]
    exact hmem2
  have hc1 := one_le_congestion_of_mem Γ S' hm1'
  have hc2 := one_le_congestion_of_mem Γ S' hm2'
  have hle := add_latency_le_playerCost (Γ.withTolls θ) S' (pQ j hj) hne12 hm1' hm2'
  have hmono1 := Γ.latency_mono s(fS (n := n) j hj, fL u₁ j hu₁ hj) hc1
  have hmono2 := Γ.latency_mono s(fR (n := n) u₂ j hu₂ hj, fT j hj) hc2
  have ht1 := θ.nonneg s(fS (n := n) j hj, fL u₁ j hu₁ hj)
  have ht2 := θ.nonneg s(fR (n := n) u₂ j hu₂ hj, fT j hj)
  have hl1 : Γ.latency s(fS (n := n) j hj, fL u₁ j hu₁ hj) 1 = 10 := by
    change (((hsGame n sets).lookupLatency s(fS j hj, fL u₁ j hu₁ hj)).eval 1 : ℝ) = 10
    rw [hsGame_lat_eSL hu₁ hj hu₁D, EncodedLatency.eval_cap1_one]; norm_num
  have hl2 : Γ.latency s(fR (n := n) u₂ j hu₂ hj, fT j hj) 1 = 10 := by
    change (((hsGame n sets).lookupLatency s(fR u₂ j hu₂ hj, fT j hj)).eval 1 : ℝ) = 10
    rw [hsGame_lat_eRT hu₂ hj hu₂D, EncodedLatency.eval_cap1_one]; norm_num
  change (Γ.latency _ (Γ.congestion S' _) + θ.toll _) +
    (Γ.latency _ (Γ.congestion S' _) + θ.toll _) ≤ _ at hle; linarith

/-- For a minimum-cardinality hitting set `X`, `hsToll X` implements `hsState X` as a pure Nash
equilibrium. -/
theorem hsToll_implements_of_minHS {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed)
    (X : Finset ℕ) (hX : ∀ u ∈ X, u < n) (hhit : ∀ C ∈ sets, ∃ u ∈ X, u ∈ C)
    (hmin : ∀ X' : Finset ℕ, (∀ u ∈ X', u < n) → (∀ C ∈ sets, ∃ u ∈ X', u ∈ C) →
      X.card ≤ X'.card) :
    ((hsGame n sets).toGame hwf).ImplementsState (hsToll X) (hsState hwf X hX hhit) := by
  rw [implementsState_iff]
  intro i p'
  rcases hsPlayer_cases i with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩
  · exact hsToll_nash_pV hwf X hX hhit u hu p'
  · exact hsToll_nash_pP hwf X hX hhit hmin u hu p'
  · exact hsToll_nash_pQ hwf X hX hhit j hj p'

end Papers.arxiv_1906_09865
