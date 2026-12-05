module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen R. Davtyan, Gevorg M. Minasyan,
   Petros A. Petrosyan, "On the deficiency of complete multipartite graphs", arXiv:1912.01546v1,
   https://arxiv.org/abs/1912.01546v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteBipartite
public import PaperLib.Combinatorics.IntervalEdgeColoring.Deficiency
public import Mathlib.Algebra.Order.Ring.Rat
public import Papers.arxiv_1912_01546.Defs

import PaperLib.Combinatorics.EdgeColoring.Factorization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Results for `arXiv:1912.01546v1`

This module formalizes all auxiliary results in Section 2 of Davtyan–Minasyan–Petrosyan
(*On the deficiency of complete multipartite graphs*, `arXiv:1912.01546v1`) under standard Lean
axioms:

- `lemma_2_1` (Lemma 2.1, `\label{Hayklemma}`, Tepanyan–Petrosyan): prescribed continuous lower
  spectral edge on balanced complete bipartite graphs `K_{n,n}`.
- `lemma_2_2` (Lemma 2.2, `\label{Kn,nmlemma}`, Kamalian): normalized interval `(n * m)`-coloring
  of `K_{n, n * m}` in which every vertex of the smaller part has incident spectrum `[1, n * m]`.
- `lemma_2_3_coloring` and `lemma_2_3` (Lemma 2.3, `\label{multipartite}`, Petrosyan): interval
  colorability characterization `K_r(n) ∈ 𝔑 ↔ Even (n * r)` and explicit normalized interval
  `((r - 1) * n)`-coloring with full incident spectrum `[1, (r - 1) * n]` at every vertex.
- `lemma_2_4_int` and `lemma_2_4` (Lemma 2.4, `\label{lbmultipartite}`): odd-order deficiency
  lower bound for complete multipartite graphs `K_{n_1, …, n_r}` (`r ≥ 3`).
- `theorem_2_5` (Theorem 2.5, `\label{mytheorem1.1}`, Casselgren–Khachatrian–Petrosyan):
  divisibility obstruction for interval colorability.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1912_01546

/-! ### Modular arithmetic helpers -/

private lemma add_mod_eq_ite {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · calc
      (a + b) % n = (a + b - n + n) % n := by congr 1; omega
      _ = (a + b - n) % n := Nat.add_mod_right _ _
      _ = a + b - n := Nat.mod_eq_of_lt (by omega)

private lemma add_mod_left_injective {a b₁ b₂ n : ℕ} (ha : a < n) (hb₁ : b₁ < n) (hb₂ : b₂ < n)
    (heq : (a + b₁) % n = (a + b₂) % n) : b₁ = b₂ := by
  rw [add_mod_eq_ite ha hb₁, add_mod_eq_ite ha hb₂] at heq
  split_ifs at heq <;> omega

private lemma exists_add_mod_eq {a r n : ℕ} (ha : a < n) (hr : r < n) :
    ∃ b < n, (a + b) % n = r := by
  refine ⟨if a ≤ r then r - a else r + n - a, by split_ifs <;> omega, ?_⟩
  rw [add_mod_eq_ite ha (by split_ifs <;> omega)]
  split_ifs <;> omega

private lemma mul_right_add_div_eq {q r m : ℕ} (hm : 0 < m) (hr : r < m) :
    (q * m + r) / m = q := by
  rw [Nat.mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]

private lemma mul_right_add_mod_eq {q r m : ℕ} (hr : r < m) :
    (q * m + r) % m = r :=
  Nat.mul_add_mod_of_lt hr

/-! ### Prescribed lower spectral edge on balanced complete bipartite graphs -/

/-- Every continuous sequence `L : List ℕ` is realized simultaneously as the lower spectral edge
of both bipartition parts of `completeBipartiteGraph U V` (`|U| = |V| = L.length`) under a proper
edge coloring whose incident color set at every vertex is order-connected. -/
theorem lemma_2_1 {U V : Type*} [Fintype U] [Fintype V] {L : List ℕ}
    (hU : Fintype.card U = L.length) (hV : Fintype.card V = L.length)
    (hL : L.IsContinuousSeq) :
    ∃ α : (completeBipartiteGraph U V).EdgeLabeling ℕ,
      (completeBipartiteGraph U V).IsProperEdgeColoring α ∧
      (∀ u : U, Set.OrdConnected (α.incidentColorSet (Sum.inl u))) ∧
      (∀ v : V, Set.OrdConnected (α.incidentColorSet (Sum.inr v))) ∧
      α.lowerSpectralEdge (Finset.univ.map Function.Embedding.inl) = L ∧
      α.lowerSpectralEdge (Finset.univ.map Function.Embedding.inr) = L := by
  obtain ⟨α, hα, hlse_l, hlse_r⟩ :=
    exists_isIntervalEdgeColoring_completeBipartiteGraph_lse_eq hU hV hL
  exact ⟨α, hα.isProperEdgeColoring, fun u ↦ hα.ordConnected_incidentColorSet (Sum.inl u),
    fun v ↦ hα.ordConnected_incidentColorSet (Sum.inr v), hlse_l, hlse_r⟩

/-! ### Interval `(n * m)`-coloring of `K_{n, n * m}` -/

/-- For positive `m, n : ℕ`, `completeBipartiteGraph (Fin n) (Fin (n * m))` admits a normalized
interval `(n * m)`-coloring in which every left-part vertex has incident color set
`Set.Icc 1 (n * m)`. -/
theorem lemma_2_2 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ α : (completeBipartiteGraph (Fin n) (Fin (n * m))).EdgeLabeling ℕ,
      (completeBipartiteGraph (Fin n) (Fin (n * m))).IsNormalizedIntervalEdgeColoring (n * m) α ∧
      ∀ u : Fin n, α.incidentColorSet (Sum.inl u) = Set.Icc 1 (n * m) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (n * m)) := ⟨⟨0, Nat.mul_pos hn hm⟩⟩
  have hgcd : Nat.gcd n (n * m) = n := Nat.gcd_eq_left (dvd_mul_right n m)
  obtain ⟨α, hα⟩ := exists_isNormalizedIntervalEdgeColoring_completeBipartiteGraph_of_bounds
    (U := Fin n) (V := Fin (n * m)) (t := n * m)
    (by simp only [Fintype.card_fin, hgcd]; omega)
    (by simp only [Fintype.card_fin]; omega)
  refine ⟨α, hα, fun u ↦ ?_⟩
  have hiso : ¬ (completeBipartiteGraph (Fin n) (Fin (n * m))).IsIsolated (Sum.inl u) :=
    not_isIsolated_completeBipartiteGraph_inl u
  have hinc := hα.isIntervalEdgeColoring.incidentColorSet_eq_Icc hiso
  have hmin := hα.one_le_minIncidentColor hiso
  have hmax := hα.maxIncidentColor_le (Sum.inl u)
  have hspan := hα.isIntervalEdgeColoring.maxIncidentColor_add_one_eq hiso
  have hdeg : (completeBipartiteGraph (Fin n) (Fin (n * m))).degree (Sum.inl u) = n * m := by
    have hnb : (completeBipartiteGraph (Fin n) (Fin (n * m))).neighborFinset (Sum.inl u) =
        Finset.univ.map Function.Embedding.inr := by
      ext x; cases x <;> simp
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hdeg] at hspan
  rw [hinc, show α.minIncidentColor (Sum.inl u) = 1 by omega,
    show α.maxIncidentColor (Sum.inl u) = n * m by omega]

/-! ### Blow-up of a `1`-factorization and complete equipartite graphs -/

/-- Blowing up a `1`-factorization of `G : SimpleGraph V` into `k` factors by a factor
`m > 0` yields a normalized interval `(k * m)`-coloring of `G.comap Prod.fst` in which every
vertex has incident color set `Set.Icc 1 (k * m)`. -/
private theorem exists_normalized_coloring_comap_fst_of_oneFactorization
    {V : Type*} [Nonempty V] {G : SimpleGraph V} {k m : ℕ} (hm : 0 < m)
    {H : Fin k → SimpleGraph V} (hH : G.IsKFactorization 1 H) :
    ∃ α : (G.comap (Prod.fst : V × Fin m → V)).EdgeLabeling ℕ,
      (G.comap (Prod.fst : V × Fin m → V)).IsNormalizedIntervalEdgeColoring (k * m) α ∧
      ∀ v : V × Fin m, α.incidentColorSet v = Set.Icc 1 (k * m) := by
  let f : G.lineGraph.Coloring (Fin k) := hH.lineGraphColoring
  let α : (G.comap (Prod.fst : V × Fin m → V)).EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v h ↦ 1 + (f ⟨s(u.1, v.1), h⟩).1 * m + (u.2.1 + v.2.1) % m)
    (fun u v h ↦ by
      have he : (⟨s(u.1, v.1), h⟩ : G.edgeSet) = ⟨s(v.1, u.1), h.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [he, Nat.add_comm u.2.1 v.2.1])
  have hprop : (G.comap (Prod.fst : V × Fin m → V)).IsProperEdgeColoring α := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    have h₁' : G.Adj v.1 w₁.1 := h₁
    have h₂' : G.Adj v.1 w₂.1 := h₂
    set c₁ : Fin k := f ⟨s(v.1, w₁.1), h₁'⟩
    set c₂ : Fin k := f ⟨s(v.1, w₂.1), h₂'⟩
    change 1 + c₁.1 * m + (v.2.1 + w₁.2.1) % m =
      1 + c₂.1 * m + (v.2.1 + w₂.2.1) % m at heq
    have hr₁ : (v.2.1 + w₁.2.1) % m < m := Nat.mod_lt _ hm
    have hr₂ : (v.2.1 + w₂.2.1) % m < m := Nat.mod_lt _ hm
    have hq : c₁.1 = c₂.1 := by
      have hsub : c₁.1 * m + (v.2.1 + w₁.2.1) % m = c₂.1 * m + (v.2.1 + w₂.2.1) % m := by omega
      rw [← mul_right_add_div_eq (q := c₁.1) hm hr₁, hsub, mul_right_add_div_eq hm hr₂]
    have hf_eq : c₁ = c₂ := Fin.ext hq
    have hedge_eq : (⟨s(v.1, w₁.1), h₁'⟩ : G.edgeSet) = ⟨s(v.1, w₂.1), h₂'⟩ := by
      by_contra hne
      have hline : G.lineGraph.Adj ⟨s(v.1, w₁.1), h₁'⟩ ⟨s(v.1, w₂.1), h₂'⟩ :=
        lineGraph_adj_iff_exists.mpr ⟨hne, v.1, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      exact f.valid hline hf_eq
    have hw1_eq : w₁.1 = w₂.1 := by
      have hs : s(v.1, w₁.1) = s(v.1, w₂.1) := congrArg Subtype.val hedge_eq
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (G.ne_of_adj h₂' h)
    have hrem : (v.2.1 + w₁.2.1) % m = (v.2.1 + w₂.2.1) % m := by rw [hq] at heq; omega
    have hw2_eq : w₁.2 = w₂.2 := Fin.ext (add_mod_left_injective v.2.2 w₁.2.2 w₂.2.2 hrem)
    exact Prod.ext hw1_eq hw2_eq
  have hspec : ∀ v : V × Fin m, α.incidentColorSet v = Set.Icc 1 (k * m) := by
    intro v
    ext c
    rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change 1 ≤ 1 + (f ⟨s(v.1, w.1), hw⟩).1 * m + (v.2.1 + w.2.1) % m ∧
        1 + (f ⟨s(v.1, w.1), hw⟩).1 * m + (v.2.1 + w.2.1) % m ≤ k * m
      have hf_lt := (f ⟨s(v.1, w.1), hw⟩).2
      have hle : ((f ⟨s(v.1, w.1), hw⟩).1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hf_lt
      rw [Nat.add_mul, Nat.one_mul] at hle
      have hr := Nat.mod_lt (v.2.1 + w.2.1) hm
      omega
    · rintro ⟨hc1, hckm⟩
      set q := (c - 1) / m
      set r := (c - 1) % m
      have hq : q < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hr : r < m := Nat.mod_lt _ hm
      have hne_nb : ((H ⟨q, hq⟩).neighborSet v.1).Nonempty := by
        rw [← Set.encard_ne_zero, (hH.isKFactor ⟨q, hq⟩).encard_neighborSet v.1]
        simp
      obtain ⟨u, hu⟩ := hne_nb
      have huv_G : G.Adj v.1 u := (hH.isKFactor ⟨q, hq⟩).le hu
      have hf_val : f ⟨s(v.1, u), huv_G⟩ = ⟨q, hq⟩ :=
        (hH.lineGraphColoring_eq_iff ⟨s(v.1, u), huv_G⟩ ⟨q, hq⟩).mpr hu
      obtain ⟨y, hy, hmod⟩ := exists_add_mod_eq v.2.2 hr
      refine ⟨(u, ⟨y, hy⟩), huv_G, ?_⟩
      change 1 + (f ⟨s(v.1, u), huv_G⟩).1 * m + (v.2.1 + y) % m = c
      rw [hf_val, hmod]
      change 1 + q * m + r = c
      have hcd : m * q + r = c - 1 := Nat.div_add_mod (c - 1) m
      have hmul : m * q = q * m := Nat.mul_comm m q
      omega
  have hrange : Set.range α = Set.Ico 1 (1 + k * m) := by
    ext c
    rw [Set.mem_Ico]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hmem : α.get u w he ∈ Set.Icc 1 (k * m) := by
          rw [← hspec u]; exact α.mem_incidentColorSet_of_adj he
        rw [Set.mem_Icc] at hmem
        change 1 ≤ α.get u w he ∧ α.get u w he < 1 + k * m
        omega
    · rintro ⟨hc1, hckm⟩
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hmem : c ∈ α.incidentColorSet (v₀, ⟨0, hm⟩) := by
        rw [hspec]; exact ⟨hc1, by omega⟩
      obtain ⟨w, hw, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
      exact ⟨⟨s((v₀, ⟨0, hm⟩), w), hw⟩, hcol⟩
  refine ⟨α, isNormalizedIntervalEdgeColoring_iff.mpr ⟨hprop, hrange, fun v ↦ ?_⟩, hspec⟩
  rw [hspec v]
  exact Set.ordConnected_Icc

/-- Explicit bijection `Fin (m + 1) × Fin 2 ≃ Option (ZMod (2 * m + 1))` mapping each pair
`{(a, 0), (a, 1)}` to an edge of the round-robin `1`-factor `roundRobinFactor m 0`. -/
private def equipartiteTwoEquiv (m : ℕ) :
    Fin (m + 1) × Fin 2 ≃ Option (ZMod (2 * m + 1)) where
  toFun p :=
    if p.1.1 = 0 then
      if p.2.1 = 0 then none else some 0
    else
      if p.2.1 = 0 then some (p.1.1 : ZMod (2 * m + 1))
      else some ((2 * m + 1 - p.1.1 : ℕ) : ZMod (2 * m + 1))
  invFun
    | none => (⟨0, Nat.succ_pos m⟩, ⟨0, by decide⟩)
    | some z =>
      if z.val = 0 then (⟨0, Nat.succ_pos m⟩, ⟨1, by decide⟩)
      else if h : z.val ≤ m then (⟨z.val, by omega⟩, ⟨0, by decide⟩)
      else (⟨2 * m + 1 - z.val, by have := z.val_lt; omega⟩, ⟨1, by decide⟩)
  left_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; simp
      · have hb1 : b = 1 := by omega
        subst hb1; simp
    · by_cases hb0 : b = 0
      · subst hb0
        have hlt : a < 2 * m + 1 := by omega
        have hval : ((a : ZMod (2 * m + 1)).val) = a := ZMod.val_natCast_of_lt hlt
        have hle : a ≤ m := by omega
        simp [ha0, hval, hle]
      · have hb1 : b = 1 := by omega
        subst hb1
        have hlt : 2 * m + 1 - a < 2 * m + 1 := by omega
        have hval : (((2 * m + 1 - a : ℕ) : ZMod (2 * m + 1)).val) = 2 * m + 1 - a :=
          ZMod.val_natCast_of_lt hlt
        have hne0 : 2 * m + 1 - a ≠ 0 := by omega
        have hnotle : ¬ (2 * m + 1 - a ≤ m) := by omega
        have hback : 2 * m + 1 - (2 * m + 1 - a) = a := by omega
        simp [ha0, hval, hne0, hnotle, hback]
  right_inv x := by
    rcases x with _ | z
    · simp
    · by_cases hz0 : z.val = 0
      · have hz : z = 0 := by
          rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero]
        simp [hz]
      · by_cases hle : z.val ≤ m
        · simp [hz0, hle]
        · have hzlt := z.val_lt
          have hne0 : 2 * m + 1 - z.val ≠ 0 := by omega
          have hback : 2 * m + 1 - (2 * m + 1 - z.val) = z.val := by omega
          simp [hz0, hle, hne0, hback]

private lemma roundRobinPartner_zero_equipartiteTwoEquiv (m : ℕ) (a : Fin (m + 1)) (b : Fin 2) :
    roundRobinPartner m 0 (equipartiteTwoEquiv m (a, b)) =
      equipartiteTwoEquiv m (a, ⟨1 - b.1, by omega⟩) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp [equipartiteTwoEquiv]
    · have hb1 : b = 1 := by omega
      subst hb1; simp [equipartiteTwoEquiv]
  · have hlt1 : a < 2 * m + 1 := by omega
    have hlt2 : 2 * m + 1 - a < 2 * m + 1 := by omega
    have hne1 : (a : ZMod (2 * m + 1)) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_zero] at hv
      exact ha0 hv
    have hne2 : ((2 * m + 1 - a : ℕ) : ZMod (2 * m + 1)) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt2, ZMod.val_zero] at hv
      omega
    have hneg : -((a : ZMod (2 * m + 1))) = ((2 * m + 1 - a : ℕ) : ZMod (2 * m + 1)) := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← Nat.cast_add, show a + (2 * m + 1 - a) = 2 * m + 1 by omega, ZMod.natCast_self]
    by_cases hb0 : b = 0
    · subst hb0
      change roundRobinPartner m 0 (if a = 0 then none else some (a : ZMod (2 * m + 1))) =
        if a = 0 then some 0 else some ((2 * m + 1 - a : ℕ) : ZMod (2 * m + 1))
      simp [ha0, roundRobinPartner_some_of_ne m hne1, hneg]
    · have hb1 : b = 1 := by omega
      subst hb1
      have hneg' : -((2 * m + 1 - a : ℕ) : ZMod (2 * m + 1)) = (a : ZMod (2 * m + 1)) := by
        rw [← hneg, neg_neg]
      change roundRobinPartner m 0
          (if a = 0 then some 0 else some ((2 * m + 1 - a : ℕ) : ZMod (2 * m + 1))) =
        if a = 0 then none else some (a : ZMod (2 * m + 1))
      simp [ha0, roundRobinPartner_some_of_ne m hne2, hneg']

/-- The complete equipartite graph `completeEquipartiteGraph (m + 1) 2` admits a `1`-factorization
into `2 * m` factors (obtained by removing the `0`-th round-robin factor from `K_{2m+2}`). -/
private theorem exists_oneFactorization_completeEquipartiteGraph_two (m : ℕ) :
    ∃ H : Fin (2 * m) → SimpleGraph (Fin (m + 1) × Fin 2),
      (completeEquipartiteGraph (m + 1) 2).IsKFactorization 1 H := by
  let e := equipartiteTwoEquiv m
  let cOf : Fin (2 * m) → ZMod (2 * m + 1) := fun i ↦ ((i.1 + 1 : ℕ) : ZMod (2 * m + 1))
  have hcOf_val : ∀ i : Fin (2 * m), (cOf i).val = i.1 + 1 := fun i ↦
    ZMod.val_natCast_of_lt (by omega)
  have hcOf_ne_zero : ∀ i : Fin (2 * m), cOf i ≠ 0 := fun i h ↦ by
    have := congrArg ZMod.val h
    rw [hcOf_val i, ZMod.val_zero] at this
    omega
  have hcOf_inj : Function.Injective cOf := fun i j h ↦ by
    have := congrArg ZMod.val h
    rw [hcOf_val i, hcOf_val j] at this
    exact Fin.ext (by omega)
  let H : Fin (2 * m) → SimpleGraph (Fin (m + 1) × Fin 2) :=
    fun i ↦ (roundRobinFactor m (cOf i)).comap e
  have hrr := isKFactorization_top_option_zmod m
  have hle_eq : ∀ i : Fin (2 * m), H i ≤ completeEquipartiteGraph (m + 1) 2 := by
    intro i u v huv
    rw [completeEquipartiteGraph_adj]
    intro hfst
    have hrr_c : (roundRobinFactor m (cOf i)).Adj (e u) (e v) := huv
    by_cases hsnd : u.2 = v.2
    · have heq : u = v := Prod.ext hfst hsnd
      subst heq
      exact (roundRobinFactor m (cOf i)).loopless.irrefl (e u) hrr_c
    · have hne2 : u.2.1 ≠ v.2.1 := fun h ↦ hsnd (Fin.ext h)
      have hv_eq : v = (u.1, ⟨1 - u.2.1, by omega⟩) :=
        Prod.ext hfst.symm
          (Fin.ext (by change v.2.1 = 1 - u.2.1; have := u.2.2; have := v.2.2; omega))
      have hrr_0 : (roundRobinFactor m 0).Adj (e u) (e v) := by
        rw [roundRobinFactor_adj, hv_eq]
        exact roundRobinPartner_zero_equipartiteTwoEquiv m u.1 u.2
      exact (SimpleGraph.disjoint_left.mp (hrr.pairwise_disjoint (hcOf_ne_zero i)))
        (e u) (e v) hrr_c hrr_0
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hle_eq i, fun u ↦ ?_⟩
    have hbij : (H i).neighborSet u ≃ (roundRobinFactor m (cOf i)).neighborSet (e u) :=
      { toFun := fun w ↦ ⟨e w.1, w.2⟩
        invFun := fun w ↦ ⟨e.symm w.1, by
          change (roundRobinFactor m (cOf i)).Adj (e u) (e (e.symm w.1))
          rw [e.apply_symm_apply]
          exact w.2⟩
        left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
    rw [← ENat.card_coe_set_eq, ENat.card_congr hbij, ENat.card_coe_set_eq]
    exact (hrr.isKFactor (cOf i)).encard_neighborSet (e u)
  · intro i j hij
    rw [SimpleGraph.disjoint_left]
    intro u v hiu hjv
    exact (SimpleGraph.disjoint_left.mp (hrr.pairwise_disjoint (fun h ↦ hij (hcOf_inj h))))
      (e u) (e v) hiu hjv
  · refine le_antisymm (iSup_le hle_eq) fun u v huv ↦ ?_
    rw [completeEquipartiteGraph_adj] at huv
    have hne : e u ≠ e v := fun h ↦ huv (congrArg Prod.fst (e.injective h))
    have htop : (⨆ c : ZMod (2 * m + 1), roundRobinFactor m c).Adj (e u) (e v) := by
      rw [hrr.iSup_eq]; exact hne
    rw [iSup_adj] at htop ⊢
    obtain ⟨c, hc⟩ := htop
    have hc0 : c ≠ 0 := by
      intro h0
      subst h0
      rw [roundRobinFactor_adj] at hc
      have hpartner : e (u.1, ⟨1 - u.2.1, by omega⟩) = e v :=
        (roundRobinPartner_zero_equipartiteTwoEquiv m u.1 u.2).symm.trans hc
      have hp : (u.1, (⟨1 - u.2.1, by omega⟩ : Fin 2)) = v := e.injective hpartner
      exact huv (Prod.ext_iff.mp hp).1
    have hval_pos : 0 < c.val := by
      by_contra h0
      have hv0 : c.val = 0 := by omega
      apply hc0
      rw [← ZMod.natCast_zmod_val c, hv0, Nat.cast_zero]
    have hval_lt : c.val < 2 * m + 1 := c.val_lt
    refine ⟨⟨c.val - 1, by omega⟩, ?_⟩
    change (roundRobinFactor m (((c.val - 1 + 1 : ℕ) : ZMod (2 * m + 1)))).Adj (e u) (e v)
    have hc_eq : ((c.val - 1 + 1 : ℕ) : ZMod (2 * m + 1)) = c := by
      rw [show c.val - 1 + 1 = c.val by omega, ZMod.natCast_zmod_val]
    rwa [hc_eq]

/-- When `2 ≤ r`, `0 < n`, and `n * r` is even, `completeEquipartiteGraph r n` admits a normalized
interval `((r - 1) * n)`-coloring in which every vertex has incident color set
`Set.Icc 1 ((r - 1) * n)`. -/
theorem lemma_2_3_coloring {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (heven : Even (n * r)) :
    ∃ α : (completeEquipartiteGraph r n).EdgeLabeling ℕ,
      (completeEquipartiteGraph r n).IsNormalizedIntervalEdgeColoring ((r - 1) * n) α ∧
      ∀ v : Fin r × Fin n, α.incidentColorSet v = Set.Icc 1 ((r - 1) * n) := by
  have hpar : Even n ∨ Even r := Nat.even_mul.mp heven
  rcases hpar with ⟨m, hm_eq⟩ | heven_r
  · have hm : 0 < m := by omega
    have hn_eq : n = 2 * m := by omega
    obtain ⟨H, hH⟩ := exists_oneFactorization_completeEquipartiteGraph_two (r - 1)
    have : Nonempty (Fin (r - 1 + 1) × Fin 2) := ⟨(⟨0, by omega⟩, ⟨0, by decide⟩)⟩
    obtain ⟨α₀, hα₀, hspec₀⟩ :=
      exists_normalized_coloring_comap_fst_of_oneFactorization hm hH
    let iso : completeEquipartiteGraph r n ≃g
        (completeEquipartiteGraph (r - 1 + 1) 2).comap
          (Prod.fst : (Fin (r - 1 + 1) × Fin 2) × Fin m → Fin (r - 1 + 1) × Fin 2) :=
      { toFun := fun p ↦
          ((⟨p.1.1, by omega⟩, ⟨p.2.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩),
           ⟨p.2.1 % m, Nat.mod_lt _ hm⟩)
        invFun := fun q ↦
          (⟨q.1.1.1, by omega⟩,
           ⟨q.1.2.1 * m + q.2.1, by
             have h1 := q.1.2.2; have h2 := q.2.2
             have hle : (q.1.2.1 + 1) * m ≤ 2 * m := Nat.mul_le_mul_right m h1
             rw [Nat.add_mul, Nat.one_mul] at hle; omega⟩)
        left_inv := fun p ↦ by
          rcases p with ⟨⟨a, ha⟩, ⟨x, hx⟩⟩
          apply Prod.ext
          · exact Fin.ext rfl
          · apply Fin.ext
            dsimp only
            have hdm := Nat.div_add_mod x m
            have hmul : m * (x / m) = (x / m) * m := Nat.mul_comm m (x / m)
            omega
        right_inv := fun q ↦ by
          rcases q with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨y, hy⟩⟩
          apply Prod.ext
          · apply Prod.ext
            · exact Fin.ext rfl
            · exact Fin.ext (mul_right_add_div_eq hm hy)
          · exact Fin.ext (mul_right_add_mod_eq hy)
        map_rel_iff' := by
          intro p₁ p₂
          simp only [Equiv.coe_fn_mk, comap_adj, top_adj, ne_eq, Fin.ext_iff] }
    have hcol_eq : 2 * (r - 1) * m = (r - 1) * n := by
      rw [hn_eq]; ring
    refine ⟨α₀.pullback iso.toHom, ?_, fun v ↦ ?_⟩
    · rw [← hcol_eq]
      exact hα₀.pullback_iso iso
    · rw [EdgeLabeling.incidentColorSet_pullback_iso, hspec₀, hcol_eq]
  · have hcard : Even (Fintype.card (Fin r)) := by simpa using heven_r
    obtain ⟨H, hH⟩ := exists_isKFactorization_top_of_even_card hcard
    have hcard_fin : Fintype.card (Fin r) - 1 = r - 1 := by simp
    let H' : Fin (r - 1) → SimpleGraph (Fin r) := fun i ↦ H ⟨i.1, by omega⟩
    have hH' : (⊤ : SimpleGraph (Fin r)).IsKFactorization 1 H' := by
      refine ⟨fun i ↦ hH.isKFactor ⟨i.1, by omega⟩, fun i j hij ↦ hH.pairwise_disjoint (fun h ↦ by
        have hv : i.1 = j.1 := congrArg (fun x : Fin (Fintype.card (Fin r) - 1) ↦ x.1) h
        exact hij (Fin.ext hv)), ?_⟩
      refine le_antisymm (iSup_le fun i ↦ le_top) fun u v huv ↦ ?_
      have htop : (⨆ i : Fin (Fintype.card (Fin r) - 1), H i).Adj u v := by
        rw [hH.iSup_eq]; exact huv
      rw [iSup_adj] at htop ⊢
      obtain ⟨i, hi⟩ := htop
      exact ⟨⟨i.1, by omega⟩, hi⟩
    have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    exact exists_normalized_coloring_comap_fst_of_oneFactorization hn hH'

/-- For `2 ≤ r` and `0 < n`, the complete equipartite graph `completeEquipartiteGraph r n` is
interval colorable if and only if `n * r` is even. -/
theorem lemma_2_3 {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    (completeEquipartiteGraph r n).IsIntervalColorable ↔ Even (n * r) := by
  constructor
  · intro hIC
    by_contra hnot_even
    set d : ℕ := (r - 1) * n
    have hd_pos : 0 < d := Nat.mul_pos (by omega) hn
    have hdeg : ∀ v : Fin r × Fin n, d ∣ (completeEquipartiteGraph r n).degree v := fun v ↦ by
      rw [degree_completeEquipartiteGraph]
    have hnot_dvd : ¬ d ∣ (completeEquipartiteGraph r n).edgeFinset.card := by
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      have hsum := (completeEquipartiteGraph r n).sum_degrees_eq_twice_card_edges
      have hdeg_sum : ∑ v : Fin r × Fin n, (completeEquipartiteGraph r n).degree v =
          (n * r) * d := by
        calc
          ∑ v : Fin r × Fin n, (completeEquipartiteGraph r n).degree v
            = ∑ _v : Fin r × Fin n, d :=
                Finset.sum_congr rfl fun v _ ↦ degree_completeEquipartiteGraph v
          _ = Fintype.card (Fin r × Fin n) * d := by simp
          _ = (n * r) * d := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
                Nat.mul_comm r n]
      rw [hdeg_sum, hk] at hsum
      have heq : (n * r) * d = (2 * k) * d := by linarith
      have hnr : n * r = 2 * k := Nat.eq_of_mul_eq_mul_right hd_pos heq
      exact hnot_even ⟨k, by omega⟩
    exact not_isIntervalColorable_of_dvd_degree_not_dvd_edgeCard
      (completeEquipartiteGraph r n) d hdeg hnot_dvd hIC
  · intro heven
    obtain ⟨α, hα, _⟩ := lemma_2_3_coloring hr hn heven
    exact isIntervalColorable_iff.mpr
      ⟨(r - 1) * n, Nat.mul_pos (by omega) hn, α, hα.isIntervalEdgeColoring⟩

/-! ### Odd-order deficiency lower bound for complete multipartite graphs -/

/-- Integer form of the odd-order deficiency lower bound for complete multipartite graphs with
`r ≥ 3` nonempty parts ordered `p 0 ≤ p 1 ≤ ⋯ ≤ p (r - 1)` and odd total vertex count. -/
theorem lemma_2_4_int {r : ℕ} (hr : 3 ≤ r) (p : Fin r → ℕ)
    (hpos : ∀ i : Fin r, 0 < p i) (hmono : Monotone p) (hodd : Odd (∑ i : Fin r, p i)) :
    (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
        (((p ⟨0, by omega⟩ : ℤ) + 1) * (p i : ℤ) - (p i : ℤ) ^ 2)) ≤
      2 * ((completeMultipartiteGraphFin p).deficiency : ℤ) := by
  let i₀ : Fin r := ⟨0, by omega⟩
  have hodd_card : Odd (Fintype.card (Σ i : Fin r, Fin (p i))) := by
    rwa [card_completeMultipartiteGraphFin]
  have hlb := odd_card_deficiency_lower_bound (completeMultipartiteGraphFin p) hodd_card
  rw [card_completeMultipartiteGraphFin,
    twice_card_edgeFinset_completeMultipartiteGraphFin,
    maxDegree_completeMultipartiteGraphFin p hpos i₀
      (fun i ↦ hmono (show i₀ ≤ i from Nat.zero_le i.1))] at hlb
  set S : ℕ := ∑ i : Fin r, p i
  set T : ℕ := ∑ i ∈ Finset.univ.erase i₀, p i
  have hST : p i₀ + T = S := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
  have hS_pos : 1 ≤ S := by have := hpos i₀; omega
  have hpi_le : ∀ i : Fin r, p i ≤ S := fun i ↦
    Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hlb_z : ((∑ i : Fin r, p i * (S - p i) : ℕ) : ℤ) ≤
      (((S - 1) * (S - p i₀) + 2 * (completeMultipartiteGraphFin p).deficiency : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hlb
  have hlhs_eq : ((∑ i : Fin r, p i * (S - p i) : ℕ) : ℤ) =
      (S : ℤ) ^ 2 - (p i₀ : ℤ) ^ 2 - ∑ i ∈ Finset.univ.erase i₀, (p i : ℤ) ^ 2 := by
    rw [Nat.cast_sum]
    have hterm : ∑ i : Fin r, ((p i * (S - p i) : ℕ) : ℤ) =
        ∑ i : Fin r, ((p i : ℤ) * (S : ℤ) - (p i : ℤ) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, Nat.cast_sub (hpi_le i)]
      ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_cast : (∑ i : Fin r, (p i : ℤ)) = (S : ℤ) := by
      rw [← Nat.cast_sum]
    have hsq_split : (∑ i : Fin r, (p i : ℤ) ^ 2) =
        (p i₀ : ℤ) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (p i : ℤ) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ (p i : ℤ) ^ 2) (Finset.mem_univ i₀)).symm
    rw [hsum_cast, hsq_split]
    ring
  have hrhs_eq :
      (((S - 1) * (S - p i₀) + 2 * (completeMultipartiteGraphFin p).deficiency : ℕ) : ℤ) =
        ((S : ℤ) - 1) * (T : ℤ) + 2 * ((completeMultipartiteGraphFin p).deficiency : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hS_pos, Nat.cast_one, show S - p i₀ = T by omega]
  have hST_z : (S : ℤ) = (p i₀ : ℤ) + (T : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hST
    push_cast at this
    omega
  have htarget_eq : (∑ i ∈ Finset.univ.erase i₀,
        (((p i₀ : ℤ) + 1) * (p i : ℤ) - (p i : ℤ) ^ 2)) =
      ((p i₀ : ℤ) + 1) * (T : ℤ) - ∑ i ∈ Finset.univ.erase i₀, (p i : ℤ) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hT_cast : (∑ i ∈ Finset.univ.erase i₀, (p i : ℤ)) = (T : ℤ) := by
      rw [← Nat.cast_sum]
    rw [hT_cast]
  rw [hlhs_eq, hrhs_eq] at hlb_z
  rw [htarget_eq]
  nlinarith

/-- Odd-order deficiency lower bound for complete multipartite graphs with `r ≥ 3` nonempty
parts ordered `p 0 ≤ p 1 ≤ ⋯ ≤ p (r - 1)` and odd total vertex count. -/
theorem lemma_2_4 {r : ℕ} (hr : 3 ≤ r) (p : Fin r → ℕ)
    (hpos : ∀ i : Fin r, 0 < p i) (hmono : Monotone p) (hodd : Odd (∑ i : Fin r, p i)) :
    (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
        (((p ⟨0, by omega⟩ + 1 : ℚ) * (p i : ℚ) - (p i : ℚ) ^ 2) / 2)) ≤
      ((completeMultipartiteGraphFin p).deficiency : ℚ) := by
  have hint := lemma_2_4_int hr p hpos hmono hodd
  have hq : ((∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
      (((p ⟨0, by omega⟩ : ℤ) + 1) * (p i : ℤ) - (p i : ℤ) ^ 2) : ℤ) : ℚ) ≤
      ((2 * ((completeMultipartiteGraphFin p).deficiency : ℤ) : ℤ) : ℚ) :=
    Int.cast_le.mpr hint
  rw [← Finset.sum_div]
  push_cast at hq
  linarith

/-! ### Divisibility obstruction for interval colorability -/

/-- Divisibility obstruction for interval colorability (Casselgren–Khachatrian–Petrosyan):
if `d` divides `G.degree v` for every vertex `v`, and `d` does not divide `|E(G)|`, then `G` is
not interval colorable. -/
theorem theorem_2_5 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : ∀ v : V, d ∣ G.degree v) (hE : ¬ d ∣ G.edgeFinset.card) :
    ¬ G.IsIntervalColorable :=
  not_isIntervalColorable_of_dvd_degree_not_dvd_edgeCard G d hd hE

end Papers.arxiv_1912_01546
