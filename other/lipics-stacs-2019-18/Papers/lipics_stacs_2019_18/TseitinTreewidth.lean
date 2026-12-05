module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_18.BinarizeTreeDecomp
public import Papers.lipics_stacs_2019_18.Preliminaries

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Incidence Treewidth to Primal Treewidth 3-CNF Transformation (Proposition 8)

This module formalizes **Proposition 8** of `lipics-stacs-2019-18`: given any CNF formula `φ`
whose incidence graph has treewidth at most `k`, `tseitinIncidenceToPrimal` constructs a 3-CNF
formula `φ'` over `ι ⊕ Fin M` whose primal graph has treewidth at most `4 * k + 3` (`O(k)`)
such that `φ ≡ ∃ Z φ'` and every `.inl v ∈ cnfVars φ'` satisfies `v ∈ cnfVars φ`.
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib.Logic.PL

section Proposition8

private inductive TseitinAux (B : Type*) (m : ℕ) (litsLen : B → Fin m → ℕ) where
  | node (u : B) (i : Fin m)
  | loc (u : B) (i : Fin m)
  | step (u : B) (i : Fin m) (p : Fin (litsLen u i))
  deriving DecidableEq

private noncomputable instance instFintypeTseitinAux {B : Type*} [Fintype B] {m : ℕ}
    {litsLen : B → Fin m → ℕ} : Fintype (TseitinAux B m litsLen) := by
  classical
  let e : TseitinAux B m litsLen ↪
      (B × Fin m) ⊕ (B × Fin m) ⊕ (Σ p : B × Fin m, Fin (litsLen p.1 p.2)) :=
    { toFun := fun
        | .node u i => .inl (u, i)
        | .loc u i => .inr (.inl (u, i))
        | .step u i p => .inr (.inr ⟨(u, i), p⟩)
      inj' := fun a b h => by cases a <;> cases b <;> simp_all }
  exact Fintype.ofInjective e e.injective

private structure TseitinEnv {ι : Type*} (φ : CNF ι) (k : ℕ)
    (BT : BinTD (incidenceGraph φ) k) where
  home : (i : Fin φ.length) → Fin φ[i].length → BT.B
  hhome_mem : ∀ i idx,
    Sum.inl (φ[i][idx].1) ∈ BT.bag (home i idx) ∧ Sum.inr i ∈ BT.bag (home i idx)
  top : Fin φ.length → BT.B
  htop_mem : ∀ i, Sum.inr i ∈ BT.bag (top i)
  htop_min : ∀ i u, Sum.inr i ∈ BT.bag u → BT.rank (top i) ≤ BT.rank u

private noncomputable def mkTseitinEnv {ι : Type*} (φ : CNF ι) (k : ℕ)
    (BT : BinTD (incidenceGraph φ) k) : TseitinEnv φ k BT := by
  classical
  let _ := BT.fintypeB
  let _ := BT.decEqB
  have hne : ∀ i : Fin φ.length,
      (Finset.univ.filter fun u : BT.B => Sum.inr i ∈ BT.bag u).Nonempty :=
    fun i => let ⟨u, hu⟩ := BT.hcov (Sum.inr i); ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  exact
    { home := fun i idx =>
        (BT.hedge (show (incidenceGraph φ).Adj (Sum.inl (φ[i][idx].1)) (Sum.inr i) from
          ⟨φ[i][idx].2, List.getElem_mem idx.2⟩)).choose
      hhome_mem := fun i idx =>
        (BT.hedge (show (incidenceGraph φ).Adj (Sum.inl (φ[i][idx].1)) (Sum.inr i) from
          ⟨φ[i][idx].2, List.getElem_mem idx.2⟩)).choose_spec
      top := fun i => (Finset.exists_min_image _ BT.rank (hne i)).choose
      htop_mem := fun i =>
        (Finset.mem_filter.mp (Finset.exists_min_image _ BT.rank (hne i)).choose_spec.1).2
      htop_min := fun i u hu =>
        (Finset.exists_min_image _ BT.rank (hne i)).choose_spec.2 u
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) }

namespace TseitinEnv

private def binTree {ι : Type*} {φ : CNF ι} {k : ℕ} (BT : BinTD (incidenceGraph φ) k) :
    SimpleGraph BT.B :=
  parentTree BT.parent BT.rank BT.hrank

private theorem binIsTree {ι : Type*} {φ : CNF ι} {k : ℕ} (BT : BinTD (incidenceGraph φ) k) :
    (binTree BT).IsTree :=
  parentTree_isTree BT.root BT.parent BT.rank BT.hroot BT.hrank

private theorem mem_sector_top {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) (i : Fin φ.length) (u : BT.B)
    (hu : Sum.inr i ∈ BT.bag u) : (binIsTree BT).IsAncestor BT.root (E.top i) u := by
  suffices ∀ m (y : BT.B), BT.rank y ≤ m → Sum.inr i ∈ BT.bag y →
      (binIsTree BT).IsAncestor BT.root (E.top i) y from this (BT.rank u) u le_rfl hu
  intro m
  induction m with
  | zero =>
    intro y hym hy
    have hy0 : y = BT.root := (BT.hroot y).mp (by
      cases hpy : BT.parent y with
      | none => rfl
      | some q => have := BT.hrank y q hpy; omega)
    subst hy0; rw [BT.hroot_empty] at hy; exact (Set.notMem_empty _ hy).elim
  | succ m ih =>
    intro y hym hy
    by_cases hy_top : y = E.top i
    · subst hy_top; exact (binIsTree BT).isAncestor_refl BT.root _
    · cases hpy : BT.parent y with
      | none =>
        have hy0 : y = BT.root := (BT.hroot y).mp hpy
        subst hy0; rw [BT.hroot_empty] at hy; exact (Set.notMem_empty _ hy).elim
      | some q =>
        have hlt : BT.rank q < BT.rank y := BT.hrank y q hpy
        have hqy : (binIsTree BT).IsChild BT.root q y :=
          (parentTree_isChild_iff BT.hroot BT.hrank q y).mpr hpy
        have htop_not_sec : E.top i ∉ (binIsTree BT).sector BT.root y := fun hsec => by
          have hlt_top := parentTree_rank_lt_of_isAncestor_ne BT.hroot BT.hrank hsec hy_top
          have hge := E.htop_min i y hy
          omega
        have hq_path : q ∈ ((binIsTree BT).uniquePath y (E.top i)).support :=
          parentTree_mem_walk_of_cross_sector BT.hroot BT.hrank hpy
            ((binIsTree BT).uniquePath y (E.top i)) ((binIsTree BT).self_mem_sector BT.root y)
            htop_not_sec
        have hq_mem : Sum.inr i ∈ BT.bag q :=
          ((binIsTree BT).preconnected_induce_iff_forall_isPath_subset.mp
            (BT.hfiber (Sum.inr i))) hy (E.htop_mem i)
            ((binIsTree BT).uniquePath_isPath y (E.top i)) hq_path
        exact (binIsTree BT).isAncestor_trans (ih q (by omega) hq_mem) hqy.isAncestor

private noncomputable def litsIdxAt {ι : Type*} {φ : CNF ι} {k : ℕ}
    {BT : BinTD (incidenceGraph φ) k} (E : TseitinEnv φ k BT) (u : BT.B) (i : Fin φ.length) :
    List (Fin φ[i].length) := by
  let _ := BT.decEqB
  exact (List.finRange φ[i].length).filter (fun idx => decide (E.home i idx = u))

private noncomputable def litsAt {ι : Type*} {φ : CNF ι} {k : ℕ}
    {BT : BinTD (incidenceGraph φ) k} (E : TseitinEnv φ k BT) (u : BT.B) (i : Fin φ.length) :
    List (Literal ι) :=
  (E.litsIdxAt u i).map (fun idx => φ[i][idx])

private noncomputable def litsLen {ι : Type*} {φ : CNF ι} {k : ℕ}
    {BT : BinTD (incidenceGraph φ) k} (E : TseitinEnv φ k BT) (u : BT.B) (i : Fin φ.length) : ℕ :=
  (E.litsAt u i).length

private theorem litsAt_mem {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) (u : BT.B) (i : Fin φ.length) (lit : Literal ι)
    (hmem : lit ∈ E.litsAt u i) :
    lit ∈ φ[i] ∧ Sum.inl lit.1 ∈ BT.bag u ∧ Sum.inr i ∈ BT.bag u := by
  let _ := BT.decEqB
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hmem
  have hEq : E.home i idx = u := of_decide_eq_true (List.mem_filter.mp hidx).2
  have hm := E.hhome_mem i idx
  rw [hEq] at hm
  exact ⟨List.getElem_mem idx.2, hm.1, hm.2⟩

private noncomputable def clauseChildren {ι : Type*} {φ : CNF ι} {k : ℕ}
    (BT : BinTD (incidenceGraph φ) k) (u : BT.B) (i : Fin φ.length) : List BT.B := by
  classical
  exact (BT.children u).filter (fun c => decide (Sum.inr i ∈ BT.bag c))

private theorem clauseChildren_len {ι : Type*} {φ : CNF ι} {k : ℕ}
    (BT : BinTD (incidenceGraph φ) k) (u : BT.B) (i : Fin φ.length) :
    (clauseChildren BT u i).length ≤ 2 :=
  (List.length_filter_le _ _).trans (BT.hch_len u)

private noncomputable def chainVar {ι : Type*} {φ : CNF ι} {k : ℕ}
    {BT : BinTD (incidenceGraph φ) k} (E : TseitinEnv φ k BT) (u : BT.B) (i : Fin φ.length)
    (p : ℕ) : TseitinAux BT.B φ.length E.litsLen :=
  if p = 0 then .node u i
  else if hp : p < E.litsLen u i then .step u i ⟨p, hp⟩
  else .loc u i

private theorem chainVar_eq_node {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) {u w : BT.B} {i j : Fin φ.length} {p : ℕ}
    (h : E.chainVar u i p = .node w j) : p = 0 ∧ u = w ∧ i = j := by
  unfold chainVar at h
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte, TseitinAux.node.injEq] at h; exact ⟨hp0, h⟩
  · simp only [hp0, ↓reduceIte] at h
    split_ifs at h

private theorem chainVar_eq_loc {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) {u w : BT.B} {i j : Fin φ.length} {p : ℕ}
    (h : E.chainVar u i p = .loc w j) : u = w ∧ i = j := by
  unfold chainVar at h
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte] at h; cases h
  · simp only [hp0, ↓reduceIte] at h
    by_cases hlt : p < E.litsLen u i
    · rw [dite_eq_left hlt] at h; cases h
    · rw [dite_eq_right hlt] at h; cases h; exact ⟨rfl, rfl⟩

private theorem chainVar_eq_step {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) {u w : BT.B} {i j : Fin φ.length} {p : ℕ} {q : Fin (E.litsLen w j)}
    (h : E.chainVar u i p = .step w j q) :
    0 < p ∧ u = w ∧ i = j ∧ q.val = p := by
  unfold chainVar at h
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte] at h; cases h
  · simp only [hp0, ↓reduceIte] at h
    by_cases hlt : p < E.litsLen u i
    · rw [dite_eq_left hlt] at h; cases h; exact ⟨Nat.pos_of_ne_zero hp0, rfl, rfl, rfl⟩
    · rw [dite_eq_right hlt] at h; cases h

private abbrev finalBagAux {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) :
    BT.B ⊕ (Σ (u : BT.B) (i : Fin φ.length), Fin (E.litsLen u i)) →
      Set (ι ⊕ TseitinAux BT.B φ.length E.litsLen)
  | .inl u => {x |
      match x with
      | .inl v => Sum.inl v ∈ BT.bag u
      | .inr a =>
          match a with
          | .node w i =>
              Sum.inr i ∈ BT.bag w ∧
                (w = u ∨ (Sum.inr i ∈ BT.bag u ∧ w ∈ clauseChildren BT u i))
          | .loc w i => w = u ∧ Sum.inr i ∈ BT.bag u
          | .step _ _ _ => False}
  | .inr ⟨u, i, p⟩ => {x |
      match x with
      | .inl v => Sum.inl v ∈ BT.bag u
      | .inr a =>
          Sum.inr i ∈ BT.bag u ∧
            (a = .loc u i ∨ a = E.chainVar u i p.val ∨ a = E.chainVar u i (p.val + 1))}

private noncomputable def nodeClauses {ι : Type*} {φ : CNF ι} {k : ℕ}
    {BT : BinTD (incidenceGraph φ) k} (E : TseitinEnv φ k BT) (u : BT.B) (i : Fin φ.length) :
    CNF (ι ⊕ TseitinAux BT.B φ.length E.litsLen) := by
  classical
  exact
    if Sum.inr i ∈ BT.bag u then
      (if u = E.top i then [[(Sum.inr (.node u i), true)]] else []) ++
      (if h0 : E.litsLen u i = 0 then
        [[(Sum.inr (.node u i), false), (Sum.inr (.loc u i), true)]]
      else
        (List.finRange (E.litsLen u i)).map fun p =>
          let lit := (E.litsAt u i)[p]
          [(Sum.inr (E.chainVar u i p.val), false),
           (Sum.inr (E.chainVar u i (p.val + 1)), true),
           (Sum.inl lit.1, lit.2)]) ++
      (match clauseChildren BT u i with
       | [] => [[(Sum.inr (.loc u i), false)]]
       | [c] => [[(Sum.inr (.loc u i), false), (Sum.inr (.node c i), true)]]
       | c₁ :: c₂ :: _ =>
           [[(Sum.inr (.loc u i), false), (Sum.inr (.node c₁ i), true),
             (Sum.inr (.node c₂ i), true)]])
    else []

private noncomputable def φAux {ι : Type*} {φ : CNF ι} {k : ℕ}
    {BT : BinTD (incidenceGraph φ) k} (E : TseitinEnv φ k BT) :
    CNF (ι ⊕ TseitinAux BT.B φ.length E.litsLen) := by
  let _ := BT.fintypeB
  exact ((Finset.univ : Finset BT.B).toList.product (List.finRange φ.length)).flatMap
    (fun ui => E.nodeClauses ui.1 ui.2)

private theorem isKCNF_φAux {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) : IsKCNF 3 E.φAux := by
  classical
  intro cl hcl
  obtain ⟨⟨u, i⟩, -, hcl_in⟩ := List.mem_flatMap.mp hcl
  unfold nodeClauses at hcl_in
  by_cases hui : Sum.inr i ∈ BT.bag u
  · simp only [hui, ↓reduceIte, List.mem_append] at hcl_in
    rcases hcl_in with (h1 | h2) | h3
    · by_cases hut : u = E.top i
      · simp only [hut, ↓reduceIte, List.mem_singleton] at h1; subst h1; simp
      · simp only [hut, ↓reduceIte, List.not_mem_nil] at h1
    · by_cases hlen : E.litsLen u i = 0
      · rw [dite_eq_left hlen] at h2; simp only [List.mem_singleton] at h2; subst h2; simp
      · rw [dite_eq_right hlen] at h2
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp h2; simp
    · cases hcc : clauseChildren BT u i with
      | nil => rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3; simp
      | cons c₁ rest =>
        cases rest with
        | nil => rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3; simp
        | cons c₂ rest₂ => rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3; simp
  · simp only [hui, ↓reduceIte, List.not_mem_nil] at hcl_in

private theorem equiv_φAux_fwd {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) (σ : ι → Bool) (hφ : φ.eval σ = true) :
    ∃ τ : ι ⊕ TseitinAux BT.B φ.length E.litsLen → Bool,
      (∀ v, τ (.inl v) = σ v) ∧ E.φAux.eval τ = true := by
  classical
  rw [CNF.eval_eq_true_iff] at hφ
  let τ : ι ⊕ TseitinAux BT.B φ.length E.litsLen → Bool
    | .inl v => σ v
    | .inr (.node u i) =>
        decide (∃ idx : Fin φ[i].length,
          (binIsTree BT).IsAncestor BT.root u (E.home i idx) ∧ σ (φ[i][idx].1) = φ[i][idx].2)
    | .inr (.loc u i) =>
        decide (∃ idx : Fin φ[i].length,
          (binIsTree BT).IsAncestor BT.root u (E.home i idx) ∧ E.home i idx ≠ u ∧
          σ (φ[i][idx].1) = φ[i][idx].2)
    | .inr (.step u i p) =>
        decide (
          (∃ idx : Fin φ[i].length,
            (binIsTree BT).IsAncestor BT.root u (E.home i idx) ∧ E.home i idx ≠ u ∧
            σ (φ[i][idx].1) = φ[i][idx].2) ∨
          (∃ q : Fin (E.litsLen u i), p.val ≤ q.val ∧
            σ ((E.litsAt u i)[q].1) = (E.litsAt u i)[q].2))
  have hchain_iff : ∀ (u : BT.B) (i : Fin φ.length) (p : ℕ), p ≤ E.litsLen u i →
      (τ (.inr (E.chainVar u i p)) = true ↔
        (∃ idx : Fin φ[i].length,
          (binIsTree BT).IsAncestor BT.root u (E.home i idx) ∧ E.home i idx ≠ u ∧
          σ (φ[i][idx].1) = φ[i][idx].2) ∨
        (∃ q : Fin (E.litsLen u i), p ≤ q.val ∧
          σ ((E.litsAt u i)[q].1) = (E.litsAt u i)[q].2)) := by
    intro u i p hp
    by_cases hp0 : p = 0
    · subst hp0
      simp only [chainVar, ↓reduceIte, τ, decide_eq_true_eq, Nat.zero_le, true_and]
      constructor
      · rintro ⟨idx, hanc, hsat⟩
        by_cases hEq : E.home i idx = u
        · right
          let _ := BT.decEqB
          have hidx_mem : idx ∈ E.litsIdxAt u i :=
            List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true hEq⟩
          obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hidx_mem
          refine ⟨⟨q, by simpa [litsLen, litsAt] using hq_lt⟩, ?_⟩
          simpa [litsAt, hq_eq] using hsat
        · exact .inl ⟨idx, hanc, hEq, hsat⟩
      · rintro (⟨idx, hanc, -, hsat⟩ | ⟨q, hsat⟩)
        · exact ⟨idx, hanc, hsat⟩
        · let _ := BT.decEqB
          have hq_lt : q.val < (E.litsIdxAt u i).length := by simpa [litsLen, litsAt] using q.2
          let idx := (E.litsIdxAt u i)[q.val]'hq_lt
          have hhome : E.home i idx = u :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hq_lt)).2
          exact ⟨idx, hhome ▸ (binIsTree BT).isAncestor_refl BT.root u,
            by simpa [litsAt, idx] using hsat⟩
    · by_cases hplt : p < E.litsLen u i
      · simp only [chainVar, hp0, ↓reduceIte, dite_eq_left hplt, τ, decide_eq_true_eq]
      · simp only [chainVar, hp0, ↓reduceIte, dite_eq_right hplt, τ, decide_eq_true_eq]
        exact ⟨Or.inl, fun h => h.elim id fun ⟨q, hle, _⟩ => by omega⟩
  refine ⟨τ, fun _ => rfl, (CNF.eval_eq_true_iff τ E.φAux).mpr ?_⟩
  intro cl hcl
  obtain ⟨⟨u, i⟩, -, hcl_in⟩ := List.mem_flatMap.mp hcl
  unfold nodeClauses at hcl_in
  by_cases hui : Sum.inr i ∈ BT.bag u
  · simp only [hui, ↓reduceIte, List.mem_append] at hcl_in
    rcases hcl_in with (h1 | h2) | h3
    · by_cases hut : u = E.top i
      · simp only [hut, ↓reduceIte, List.mem_singleton] at h1; subst h1; subst hut
        obtain ⟨lit, hlit_mem, hlit_sat⟩ :=
          (Clause.eval_eq_true_iff σ φ[i]).mp (hφ φ[i] (List.getElem_mem i.2))
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hlit_mem
        rw [Clause.eval_eq_true_iff]
        refine ⟨(Sum.inr (.node (E.top i) i), true), by simp, ?_⟩
        simp only [τ, decide_eq_true_eq]
        exact ⟨⟨idx, hidx_lt⟩, E.mem_sector_top i _ (E.hhome_mem i ⟨idx, hidx_lt⟩).2,
          by change σ φ[i][idx].1 = φ[i][idx].2; rw [hidx_eq]; exact hlit_sat⟩
      · simp only [hut, ↓reduceIte, List.not_mem_nil] at h1
    · by_cases hlen0 : E.litsLen u i = 0
      · rw [dite_eq_left hlen0] at h2; simp only [List.mem_singleton] at h2; subst h2
        rw [Clause.eval_eq_true_iff]
        by_cases hn : τ (.inr (.node u i)) = true
        · refine ⟨(Sum.inr (.loc u i), true), by simp, ?_⟩
          simp only [τ, decide_eq_true_eq] at hn ⊢
          obtain ⟨idx, hanc, hsat⟩ := hn
          refine ⟨idx, hanc, fun hEq => ?_, hsat⟩
          let _ := BT.decEqB
          have hidx_mem : idx ∈ E.litsIdxAt u i :=
            List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true hEq⟩
          have hpos : 0 < (E.litsAt u i).length := by
            simp only [litsAt, List.length_map]; exact List.length_pos_of_mem hidx_mem
          exact Nat.ne_of_gt hpos hlen0
        · exact ⟨(Sum.inr (.node u i), false), by simp,
            by cases h : τ (.inr (.node u i)) <;> simp_all⟩
      · rw [dite_eq_right hlen0] at h2
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp h2
        rw [Clause.eval_eq_true_iff]
        by_cases hp_t : τ (.inr (E.chainVar u i p.val)) = true
        · rw [hchain_iff u i p.val (Nat.le_of_lt p.2)] at hp_t
          rcases hp_t with hloc | ⟨q, hpq, hqsat⟩
          · refine ⟨(Sum.inr (E.chainVar u i (p.val + 1)), true), by simp, ?_⟩
            rw [hchain_iff u i (p.val + 1) p.2]; exact .inl hloc
          · by_cases hEq : q.val = p.val
            · refine ⟨(Sum.inl ((E.litsAt u i)[p].1), (E.litsAt u i)[p].2), by simp, ?_⟩
              have hqp : q = p := Fin.ext hEq
              simpa [τ, hqp] using hqsat
            · refine ⟨(Sum.inr (E.chainVar u i (p.val + 1)), true), by simp, ?_⟩
              rw [hchain_iff u i (p.val + 1) p.2]; exact .inr ⟨q, by omega, hqsat⟩
        · exact ⟨(Sum.inr (E.chainVar u i p.val), false), by simp,
            by cases h : τ (.inr (E.chainVar u i p.val)) <;> simp_all⟩
    · have hloc_children : τ (.inr (.loc u i)) = true →
          ∃ c ∈ clauseChildren BT u i, τ (.inr (.node c i)) = true := by
        intro hloc
        simp only [τ, decide_eq_true_eq] at hloc
        obtain ⟨idx, hanc, hne, hsat⟩ := hloc
        obtain ⟨c, ⟨huc, hch_anc⟩, -⟩ :=
          ((binIsTree BT).mem_sector_ne_iff_existsUnique_child (o := BT.root)).mp ⟨hanc, hne⟩
        have hc_in_ch : c ∈ BT.children u :=
          (BT.hpar_iff c u).mp ((parentTree_isChild_iff BT.hroot BT.hrank u c).mp huc)
        have hc_bag : Sum.inr i ∈ BT.bag c := by
          have h1 := (binIsTree BT).notMem_sector_of_isChild huc
          let w := ((binIsTree BT).uniquePath (E.home i idx) u).append
            ((binIsTree BT).uniquePath u BT.root)
          have hp_eq : w.toPath.1 = (binIsTree BT).uniquePath (E.home i idx) BT.root :=
            (binIsTree BT).uniquePath_eq_of_isPath w.toPath.2
          have hc_mem_p : c ∈ w.toPath.1.support := by
            rw [hp_eq, ← (binIsTree BT).uniquePath_reverse BT.root (E.home i idx),
              SimpleGraph.Walk.support_reverse, List.mem_reverse]
            exact hch_anc
          have hc_path : c ∈ ((binIsTree BT).uniquePath (E.home i idx) u).support := by
            have hsub := SimpleGraph.Walk.support_toPath_subset_support w hc_mem_p
            rw [SimpleGraph.Walk.support_append] at hsub
            rcases List.mem_append.mp hsub with hmem | hmem
            · exact hmem
            · have hmem' := List.mem_of_mem_tail hmem
              rw [← (binIsTree BT).uniquePath_reverse BT.root u,
                SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem'
              exact absurd hmem' h1
          exact ((binIsTree BT).preconnected_induce_iff_forall_isPath_subset.mp
            (BT.hfiber (Sum.inr i))) (E.hhome_mem i idx).2 hui
            ((binIsTree BT).uniquePath_isPath (E.home i idx) u) hc_path
        exact ⟨c, List.mem_filter.mpr ⟨hc_in_ch, decide_eq_true hc_bag⟩,
          by simp only [τ, decide_eq_true_eq]; exact ⟨idx, hch_anc, hsat⟩⟩
      have hlen_cc := clauseChildren_len BT u i
      cases hcc : clauseChildren BT u i with
      | nil =>
        rw [hcc] at h3 hloc_children; simp only [List.mem_singleton] at h3; subst h3
        rw [Clause.eval_eq_true_iff]
        refine ⟨(Sum.inr (.loc u i), false), by simp, ?_⟩
        by_cases hl : τ (.inr (.loc u i)) = true
        · obtain ⟨c, hc, -⟩ := hloc_children hl; simp at hc
        · cases h : τ (.inr (.loc u i)) <;> simp_all
      | cons c₁ rest =>
        cases rest with
        | nil =>
          rw [hcc] at h3 hloc_children; simp only [List.mem_singleton] at h3; subst h3
          rw [Clause.eval_eq_true_iff]
          by_cases hl : τ (.inr (.loc u i)) = true
          · obtain ⟨c, hc, hct⟩ := hloc_children hl
            simp only [List.mem_singleton] at hc; subst hc
            exact ⟨(Sum.inr (.node c i), true), by simp, hct⟩
          · exact ⟨(Sum.inr (.loc u i), false), by simp,
              by cases h : τ (.inr (.loc u i)) <;> simp_all⟩
        | cons c₂ rest₂ =>
          rw [hcc] at h3 hloc_children hlen_cc
          have hrest_nil : rest₂ = [] := by
            cases rest₂ with
            | nil => rfl
            | cons _ _ => simp only [List.length_cons] at hlen_cc; omega
          subst hrest_nil; simp only [List.mem_singleton] at h3; subst h3
          rw [Clause.eval_eq_true_iff]
          by_cases hl : τ (.inr (.loc u i)) = true
          · obtain ⟨c, hc, hct⟩ := hloc_children hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> exact ⟨(Sum.inr (.node c i), true), by simp, hct⟩
          · exact ⟨(Sum.inr (.loc u i), false), by simp,
              by cases h : τ (.inr (.loc u i)) <;> simp_all⟩
  · simp only [hui, ↓reduceIte, List.not_mem_nil] at hcl_in

private theorem equiv_φAux_bwd {ι : Type*} {φ : CNF ι} {k : ℕ} {BT : BinTD (incidenceGraph φ) k}
    (E : TseitinEnv φ k BT) (σ : ι → Bool)
    (τ : ι ⊕ TseitinAux BT.B φ.length E.litsLen → Bool) (hτ : ∀ v, τ (.inl v) = σ v)
    (hφAux : E.φAux.eval τ = true) : φ.eval σ = true := by
  classical
  let _ := BT.fintypeB
  rw [CNF.eval_eq_true_iff] at hφAux ⊢
  have hnode_cl : ∀ u i cl, cl ∈ E.nodeClauses u i → cl.eval τ = true := fun u i cl hcl =>
    hφAux cl (List.mem_flatMap.mpr ⟨(u, i),
      List.mem_product.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ u), List.mem_finRange i⟩, hcl⟩)
  have hloc_or_sat : ∀ (i : Fin φ.length) (u : BT.B),
      Sum.inr i ∈ BT.bag u → τ (.inr (.node u i)) = true →
      τ (.inr (.loc u i)) = true ∨ φ[i].eval σ = true := by
    intro i u hui hnt
    by_cases hlen0 : E.litsLen u i = 0
    · have hcl : [(Sum.inr (.node u i), false), (Sum.inr (.loc u i), true)] ∈
          E.nodeClauses u i := by
        unfold nodeClauses; simp only [hui, ↓reduceIte, dite_eq_left hlen0]; simp
      obtain ⟨lit, hlit, hsat⟩ := (Clause.eval_eq_true_iff τ _).mp (hnode_cl u i _ hcl)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · simp [hnt] at hsat
      · exact .inl hsat
    · suffices ∀ p (hp : p ≤ E.litsLen u i),
          τ (.inr (E.chainVar u i p)) = true ∨ φ[i].eval σ = true by
        have h := this (E.litsLen u i) le_rfl
        simpa [chainVar, hlen0] using h
      intro p
      induction p with
      | zero => intro _; exact .inl (by simpa [chainVar] using hnt)
      | succ p ihp =>
        intro hp
        rcases ihp (by omega) with hpt | hsat
        · have hp_lt : p < (E.litsAt u i).length := by change p < E.litsLen u i; omega
          have hcl : [(Sum.inr (E.chainVar u i p), false),
              (Sum.inr (E.chainVar u i (p + 1)), true),
              (Sum.inl ((E.litsAt u i)[p]'hp_lt).1, ((E.litsAt u i)[p]'hp_lt).2)] ∈
              E.nodeClauses u i := by
            unfold nodeClauses; simp only [hui, ↓reduceIte, dite_eq_right hlen0, List.mem_append]
            exact .inl (.inr (List.mem_map.mpr ⟨⟨p, hp_lt⟩, List.mem_finRange _, rfl⟩))
          obtain ⟨lit, hlit, hsat⟩ := (Clause.eval_eq_true_iff τ _).mp (hnode_cl u i _ hcl)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl
          · simp [hpt] at hsat
          · exact .inl hsat
          · right
            rw [Clause.eval_eq_true_iff]
            have hm := E.litsAt_mem u i ((E.litsAt u i)[p]'hp_lt) (List.getElem_mem _)
            exact ⟨_, hm.1, by simpa [hτ] using hsat⟩
        · exact .inr hsat
  have hne_B : (Finset.univ : Finset BT.B).Nonempty := ⟨BT.root, Finset.mem_univ _⟩
  let maxR : ℕ := (Finset.univ.image BT.rank).max' (hne_B.image _)
  have hle_maxR : ∀ u : BT.B, BT.rank u ≤ maxR := fun u =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  have hback : ∀ d (i : Fin φ.length) (u : BT.B), maxR - BT.rank u ≤ d →
      Sum.inr i ∈ BT.bag u → τ (.inr (.node u i)) = true → φ[i].eval σ = true := by
    intro d
    induction d with
    | zero =>
      intro i u hd hui hnt
      rcases hloc_or_sat i u hui hnt with hloct | hsat
      · have hcc_nil : clauseChildren BT u i = [] := by
          cases hcc : clauseChildren BT u i with
          | nil => rfl
          | cons c rest =>
            have hc_ch := (List.mem_filter.mp (hcc ▸ List.mem_cons_self ..)).1
            have hlt := BT.hrank c u ((BT.hpar_iff c u).mpr hc_ch)
            have := hle_maxR c; omega
        have hcl : [(Sum.inr (.loc u i), false)] ∈ E.nodeClauses u i := by
          unfold nodeClauses; simp only [hui, ↓reduceIte, hcc_nil]; simp
        have hev := hnode_cl u i _ hcl
        simp [Clause.eval, hloct] at hev
      · exact hsat
    | succ d ihd =>
      intro i u hd hui hnt
      rcases hloc_or_sat i u hui hnt with hloct | hsat
      · cases hcc : clauseChildren BT u i with
        | nil =>
          have hcl : [(Sum.inr (.loc u i), false)] ∈ E.nodeClauses u i := by
            unfold nodeClauses; simp only [hui, ↓reduceIte, hcc]; simp
          have hev := hnode_cl u i _ hcl
          simp [Clause.eval, hloct] at hev
        | cons c₁ rest =>
          have hstep_c : ∀ c, c ∈ clauseChildren BT u i → τ (.inr (.node c i)) = true →
              φ[i].eval σ = true := fun c hc hct => by
            have hc_ch := (List.mem_filter.mp hc).1
            have hc_bag : Sum.inr i ∈ BT.bag c := of_decide_eq_true (List.mem_filter.mp hc).2
            have hlt := BT.hrank c u ((BT.hpar_iff c u).mpr hc_ch)
            have := hle_maxR c
            exact ihd i c (by omega) hc_bag hct
          cases rest with
          | nil =>
            have hcl : [(Sum.inr (.loc u i), false), (Sum.inr (.node c₁ i), true)] ∈
                E.nodeClauses u i := by
              unfold nodeClauses; simp only [hui, ↓reduceIte, hcc]; simp
            obtain ⟨lit, hlit, hsat⟩ := (Clause.eval_eq_true_iff τ _).mp (hnode_cl u i _ hcl)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
            rcases hlit with rfl | rfl
            · simp [hloct] at hsat
            · exact hstep_c c₁ (hcc ▸ List.mem_cons_self ..) hsat
          | cons c₂ rest₂ =>
            have hcl : [(Sum.inr (.loc u i), false), (Sum.inr (.node c₁ i), true),
                (Sum.inr (.node c₂ i), true)] ∈ E.nodeClauses u i := by
              unfold nodeClauses; simp only [hui, ↓reduceIte, hcc]; simp
            obtain ⟨lit, hlit, hsat⟩ := (Clause.eval_eq_true_iff τ _).mp (hnode_cl u i _ hcl)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
            rcases hlit with rfl | rfl | rfl
            · simp [hloct] at hsat
            · exact hstep_c c₁ (hcc ▸ List.mem_cons_self ..) hsat
            · exact hstep_c c₂ (hcc ▸ List.mem_cons_of_mem c₁ (List.mem_cons_self ..)) hsat
      · exact hsat
  intro cl hcl
  obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hcl
  have hunit : [(Sum.inr (.node (E.top ⟨i, hi_lt⟩) ⟨i, hi_lt⟩), true)] ∈
      E.nodeClauses (E.top ⟨i, hi_lt⟩) ⟨i, hi_lt⟩ := by
    unfold nodeClauses; simp [E.htop_mem ⟨i, hi_lt⟩]
  have hnt : τ (.inr (.node (E.top ⟨i, hi_lt⟩) ⟨i, hi_lt⟩)) = true := by
    simpa [Clause.eval] using hnode_cl (E.top ⟨i, hi_lt⟩) ⟨i, hi_lt⟩ _ hunit
  exact hback (maxR - BT.rank (E.top ⟨i, hi_lt⟩)) ⟨i, hi_lt⟩ (E.top ⟨i, hi_lt⟩) le_rfl
    (E.htop_mem ⟨i, hi_lt⟩) hnt

end TseitinEnv

/-- **Proposition 8 (Incidence Treewidth to Primal Treewidth 3-CNF)**:
given any CNF formula `φ` whose incidence graph has treewidth at most `k`, there exist `M : ℕ`
and a 3-CNF formula `φ'` over `ι ⊕ Fin M` whose primal graph has treewidth at most `4 * k + 3`
such that `φ ≡ ∃ Z φ'` and every `.inl v ∈ cnfVars φ'` satisfies `v ∈ cnfVars φ`. -/
theorem tseitinIncidenceToPrimal {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ)
    (htw : (incidenceGraph φ).HasTreewidthLe k) :
    ∃ (M : ℕ) (φ' : CNF (ι ⊕ Fin M)),
      IsKCNF 3 φ' ∧
      (∀ v : ι, .inl v ∈ cnfVars φ' → v ∈ cnfVars φ) ∧
      (primalGraph φ').HasTreewidthLe (4 * k + 3) ∧
      (∀ σ : ι → Bool, φ.eval σ = true ↔
        ∃ τ : ι ⊕ Fin M → Bool, (∀ v, τ (.inl v) = σ v) ∧ φ'.eval τ = true) := by
  classical
  let BT := binarizeTD htw
  let _ := BT.fintypeB
  let _ := BT.decEqB
  let E := mkTseitinEnv φ k BT
  let Aux := TseitinAux BT.B φ.length E.litsLen
  let FinalNode := BT.B ⊕ (Σ (u : BT.B) (i : Fin φ.length), Fin (E.litsLen u i))
  have hne_B : (Finset.univ : Finset BT.B).Nonempty := ⟨BT.root, Finset.mem_univ _⟩
  let maxB : ℕ := (Finset.univ.image BT.rank).max' (hne_B.image _)
  have hle_maxB : ∀ u : BT.B, BT.rank u ≤ maxB := fun u =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  let finalParent : FinalNode → Option FinalNode
    | .inl u => (BT.parent u).map .inl
    | .inr ⟨u, _, ⟨0, _⟩⟩ => some (.inl u)
    | .inr ⟨u, i, ⟨p + 1, hp⟩⟩ => some (.inr ⟨u, i, ⟨p, by omega⟩⟩)
  let finalRank : FinalNode → ℕ
    | .inl u => BT.rank u
    | .inr ⟨_, _, p⟩ => maxB + 1 + p.val
  have hfinal_root : ∀ x : FinalNode, finalParent x = none ↔ x = .inl BT.root := fun x => by
    cases x with
    | inl u =>
      simp only [finalParent, Option.map_eq_none_iff]
      exact (BT.hroot u).trans ⟨congrArg Sum.inl, Sum.inl.inj⟩
    | inr s => rcases s with ⟨_, _, ⟨p, _⟩⟩; cases p <;> simp [finalParent]
  have hfinal_rank : ∀ x y : FinalNode, finalParent x = some y → finalRank y < finalRank x := by
    intro x y hxy
    cases x with
    | inl u =>
      simp only [finalParent, Option.map_eq_some_iff] at hxy
      obtain ⟨q, hq, rfl⟩ := hxy; exact BT.hrank u q hq
    | inr s =>
      rcases s with ⟨u, i, ⟨p, hp⟩⟩
      cases p with
      | zero =>
        simp only [finalParent, Option.some.injEq] at hxy; subst hxy
        have := hle_maxB u; simp only [finalRank]; omega
      | succ p =>
        simp only [finalParent, Option.some.injEq] at hxy; subst hxy
        simp only [finalRank]; omega
  let finalTree : SimpleGraph FinalNode := parentTree finalParent finalRank hfinal_rank
  have hFinalIsTree : finalTree.IsTree :=
    parentTree_isTree (.inl BT.root) finalParent finalRank hfinal_root hfinal_rank
  let AuxAct := {a : Aux // ∃ f : FinalNode, .inr a ∈ E.finalBagAux f}
  have _ : Finite AuxAct := Subtype.finite
  let _ : Fintype AuxAct := Fintype.ofFinite AuxAct
  let M : ℕ := Fintype.card AuxAct
  let eAux : AuxAct ≃ Fin M := Fintype.equivFin AuxAct
  have hcl_in_bag : ∀ cl ∈ E.φAux, ∃ f : FinalNode, ∀ lit ∈ cl, lit.1 ∈ E.finalBagAux f := by
    intro cl hcl
    obtain ⟨⟨u, i⟩, -, hcl_in⟩ := List.mem_flatMap.mp hcl
    unfold TseitinEnv.nodeClauses at hcl_in
    by_cases hui : Sum.inr i ∈ BT.bag u
    · simp only [hui, ↓reduceIte, List.mem_append] at hcl_in
      rcases hcl_in with (h1 | h2) | h3
      · by_cases hut : u = E.top i
        · simp only [hut, ↓reduceIte, List.mem_singleton] at h1; subst h1; subst hut
          exact ⟨.inl (E.top i), fun lit hlit => by
            simp only [List.mem_singleton] at hlit; subst hlit; exact ⟨hui, .inl rfl⟩⟩
        · simp only [hut, ↓reduceIte, List.not_mem_nil] at h1
      · by_cases hlen0 : E.litsLen u i = 0
        · rw [dite_eq_left hlen0] at h2; simp only [List.mem_singleton] at h2; subst h2
          refine ⟨.inl u, fun lit hlit => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl
          · exact ⟨hui, .inl rfl⟩
          · exact ⟨rfl, hui⟩
        · rw [dite_eq_right hlen0] at h2
          obtain ⟨p, -, rfl⟩ := List.mem_map.mp h2
          refine ⟨.inr ⟨u, i, p⟩, fun lit hlit => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl
          · exact ⟨hui, .inr (.inl rfl)⟩
          · exact ⟨hui, .inr (.inr rfl)⟩
          · exact (E.litsAt_mem u i ((E.litsAt u i)[p]) (List.getElem_mem p.2)).2.1
      · cases hcc : TseitinEnv.clauseChildren BT u i with
        | nil =>
          rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3
          exact ⟨.inl u, fun lit hlit => by
            simp only [List.mem_singleton] at hlit; subst hlit; exact ⟨rfl, hui⟩⟩
        | cons c₁ rest =>
          cases rest with
          | nil =>
            rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3
            refine ⟨.inl u, fun lit hlit => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
            rcases hlit with rfl | rfl
            · exact ⟨rfl, hui⟩
            · have hc1 : c₁ ∈ TseitinEnv.clauseChildren BT u i := hcc ▸ List.mem_cons_self ..
              exact ⟨of_decide_eq_true (List.mem_filter.mp hc1).2, .inr ⟨hui, hc1⟩⟩
          | cons c₂ rest₂ =>
            rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3
            refine ⟨.inl u, fun lit hlit => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
            rcases hlit with rfl | rfl | rfl
            · exact ⟨rfl, hui⟩
            · have hc1 : c₁ ∈ TseitinEnv.clauseChildren BT u i := hcc ▸ List.mem_cons_self ..
              exact ⟨of_decide_eq_true (List.mem_filter.mp hc1).2, .inr ⟨hui, hc1⟩⟩
            · have hc2 : c₂ ∈ TseitinEnv.clauseChildren BT u i :=
                hcc ▸ List.mem_cons_of_mem c₁ (List.mem_cons_self ..)
              exact ⟨of_decide_eq_true (List.mem_filter.mp hc2).2, .inr ⟨hui, hc2⟩⟩
    · simp only [hui, ↓reduceIte, List.not_mem_nil] at hcl_in
  let mapLitOpt : Literal (ι ⊕ Aux) → Option (Literal (ι ⊕ Fin M)) := fun lit =>
    match lit.1 with
    | .inl v => some (.inl v, lit.2)
    | .inr a =>
        if h : ∃ f : FinalNode, .inr a ∈ E.finalBagAux f then some (.inr (eAux ⟨a, h⟩), lit.2)
        else none
  let φ' : CNF (ι ⊕ Fin M) := E.φAux.map (List.filterMap mapLitOpt)
  have h3cnf : IsKCNF 3 φ' := by
    intro cl hcl
    obtain ⟨cl₀, hcl₀, rfl⟩ := List.mem_map.mp hcl
    exact (List.length_filterMap_le _ _).trans (E.isKCNF_φAux cl₀ hcl₀)
  have hvars_inl : ∀ v : ι, .inl v ∈ cnfVars φ' → v ∈ cnfVars φ := by
    intro v hv
    obtain ⟨cl', hcl', b, hlit'⟩ := mem_cnfVars.mp hv
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hcl'
    obtain ⟨lit, hlit, hopt⟩ := List.mem_filterMap.mp hlit'
    have hlit_inl : lit = (.inl v, b) := by
      cases h1 : lit.1 with
      | inl w =>
        simp only [mapLitOpt, h1, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at hopt
        exact Prod.ext (h1.trans (congrArg Sum.inl hopt.1)) hopt.2
      | inr a =>
        simp only [mapLitOpt, h1] at hopt; split_ifs at hopt; simp at hopt
    rw [hlit_inl] at hlit
    obtain ⟨⟨u, i⟩, -, hcl_in⟩ := List.mem_flatMap.mp hcl
    unfold TseitinEnv.nodeClauses at hcl_in
    by_cases hui : Sum.inr i ∈ BT.bag u
    · simp only [hui, ↓reduceIte, List.mem_append] at hcl_in
      rcases hcl_in with (h1 | h2) | h3
      · by_cases hut : u = E.top i
        · simp only [hut, ↓reduceIte, List.mem_singleton] at h1; subst h1; simp at hlit
        · simp only [hut, ↓reduceIte, List.not_mem_nil] at h1
      · by_cases hlen0 : E.litsLen u i = 0
        · rw [dite_eq_left hlen0] at h2
          simp only [List.mem_singleton] at h2; subst h2; simp at hlit
        · rw [dite_eq_right hlen0] at h2
          obtain ⟨p, -, rfl⟩ := List.mem_map.mp h2
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            Sum.inl.injEq] at hlit
          rcases hlit with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl⟩
          · cases h
          · cases h
          · have hm := E.litsAt_mem u i ((E.litsAt u i)[p]) (List.getElem_mem p.2)
            exact mem_cnfVars.mpr ⟨φ[i], List.getElem_mem i.2, _, hm.1⟩
      · cases hcc : TseitinEnv.clauseChildren BT u i with
        | nil => rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3; simp at hlit
        | cons c₁ rest =>
          cases rest with
          | nil => rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3; simp at hlit
          | cons c₂ rest₂ =>
            rw [hcc] at h3; simp only [List.mem_singleton] at h3; subst h3; simp at hlit
    · simp only [hui, ↓reduceIte, List.not_mem_nil] at hcl_in
  have hmapLit_active : ∀ cl ∈ E.φAux, ∀ lit ∈ cl,
      ∃ lit' : Literal (ι ⊕ Fin M), mapLitOpt lit = some lit' ∧
        ∀ (τ' : ι ⊕ Fin M → Bool) (τ : ι ⊕ Aux → Bool),
          (∀ v, τ (.inl v) = τ' (.inl v)) →
          (∀ a (ha : ∃ f, .inr a ∈ E.finalBagAux f), τ (.inr a) = τ' (.inr (eAux ⟨a, ha⟩))) →
          (τ' lit'.1 == lit'.2) = (τ lit.1 == lit.2) := by
    intro cl hcl lit hlit
    obtain ⟨f, hf⟩ := hcl_in_bag cl hcl
    cases h1 : lit.1 with
    | inl v =>
      exact ⟨(.inl v, lit.2), by simp [mapLitOpt, h1], fun τ' τ hL _ => by simp [hL]⟩
    | inr a =>
      have ha : ∃ f, .inr a ∈ E.finalBagAux f := ⟨f, h1 ▸ hf lit hlit⟩
      exact ⟨(.inr (eAux ⟨a, ha⟩), lit.2),
        by dsimp only [mapLitOpt]; rw [h1]; dsimp only; rw [dite_eq_left ha],
        fun τ' τ _ hR => by simp [hR a ha]⟩
  have hequiv : ∀ σ : ι → Bool, φ.eval σ = true ↔
      ∃ τ' : ι ⊕ Fin M → Bool, (∀ v, τ' (.inl v) = σ v) ∧ φ'.eval τ' = true := by
    intro σ
    constructor
    · intro hφ
      obtain ⟨τ, hτ, hφA⟩ := E.equiv_φAux_fwd σ hφ
      let τ' : ι ⊕ Fin M → Bool
        | .inl v => σ v
        | .inr j => τ (.inr (eAux.symm j).1)
      refine ⟨τ', fun _ => rfl, (CNF.eval_eq_true_iff τ' φ').mpr ?_⟩
      intro cl' hcl'
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hcl'
      obtain ⟨lit, hlit, hsat⟩ :=
        (Clause.eval_eq_true_iff τ cl).mp ((CNF.eval_eq_true_iff τ E.φAux).mp hφA cl hcl)
      obtain ⟨lit', hopt, hval⟩ := hmapLit_active cl hcl lit hlit
      rw [Clause.eval_eq_true_iff]
      refine ⟨lit', List.mem_filterMap.mpr ⟨lit, hlit, hopt⟩, ?_⟩
      exact beq_iff_eq.mp ((hval τ' τ hτ fun a ha => by simp [τ']).trans (beq_iff_eq.mpr hsat))
    · rintro ⟨τ', hτ', hφ'⟩
      let τ : ι ⊕ Aux → Bool
        | .inl v => σ v
        | .inr a =>
            if h : ∃ f, .inr a ∈ E.finalBagAux f then τ' (.inr (eAux ⟨a, h⟩)) else false
      apply E.equiv_φAux_bwd σ τ (fun _ => rfl)
      refine (CNF.eval_eq_true_iff τ E.φAux).mpr ?_
      intro cl hcl
      obtain ⟨lit', hlit', hsat'⟩ := (Clause.eval_eq_true_iff τ' _).mp
        ((CNF.eval_eq_true_iff τ' φ').mp hφ' _ (List.mem_map.mpr ⟨cl, hcl, rfl⟩))
      obtain ⟨lit, hlit, hopt⟩ := List.mem_filterMap.mp hlit'
      obtain ⟨lit'', hopt'', hval⟩ := hmapLit_active cl hcl lit hlit
      have hEq_lit : lit'' = lit' := Option.some.inj (hopt''.symm.trans hopt)
      subst hEq_lit
      rw [Clause.eval_eq_true_iff]
      exact ⟨lit, hlit, beq_iff_eq.mp ((hval τ' τ (fun v => (hτ' v).symm)
        (fun a ha => by dsimp only [τ]; rw [dite_eq_left ha])).symm.trans (beq_iff_eq.mpr hsat'))⟩
  let finalBag : FinalNode → Set (ι ⊕ Fin M) := fun f =>
    {x | match x with
      | .inl v => .inl v ∈ E.finalBagAux f
      | .inr j => .inr (eAux.symm j).1 ∈ E.finalBagAux f}
  have hFinalTD : (primalGraph φ').IsTreeDecomposition finalTree finalBag := by
    refine ⟨hFinalIsTree, Set.iUnion_eq_univ_iff.mpr ?_, ?_, ?_⟩
    · intro x
      cases x with
      | inl v => let ⟨u, hu⟩ := BT.hcov (Sum.inl v); exact ⟨.inl u, hu⟩
      | inr j => exact (eAux.symm j).2
    · intro x y hadj
      obtain ⟨_, cl', hcl', ⟨b₁, h1⟩, ⟨b₂, h2⟩⟩ := hadj
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hcl'
      obtain ⟨f, hf⟩ := hcl_in_bag cl hcl
      have hmem_f : ∀ (z : ι ⊕ Fin M) (b : Bool),
          (z, b) ∈ cl.filterMap mapLitOpt → z ∈ finalBag f := by
        intro z b hzb
        obtain ⟨lit, hlit, hopt⟩ := List.mem_filterMap.mp hzb
        have hm := hf lit hlit
        cases hl : lit.1 with
        | inl v =>
          simp only [mapLitOpt, hl, Option.some.injEq, Prod.mk.injEq] at hopt
          rcases hopt with ⟨rfl, _⟩; simpa [finalBag, hl] using hm
        | inr a =>
          simp only [mapLitOpt, hl] at hopt
          by_cases ha : ∃ g : FinalNode, .inr a ∈ E.finalBagAux g
          · rw [dite_eq_left ha] at hopt
            simp only [Option.some.injEq, Prod.mk.injEq] at hopt
            rcases hopt with ⟨rfl, _⟩; simpa [finalBag, hl] using hm
          · rw [dite_eq_right ha] at hopt; cases hopt
      exact ⟨f, hmem_f x b₁ h1, hmem_f y b₂ h2⟩
    · intro x
      have hliftB : ∀ {S : Set FinalNode} {u v : BT.B} (hu : .inl u ∈ S) (hv : .inl v ∈ S),
          ((TseitinEnv.binTree BT).induce {b : BT.B | .inl b ∈ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
          (finalTree.induce S).Reachable ⟨.inl u, hu⟩ ⟨.inl v, hv⟩ := by
        intro S u v hu hv ⟨w⟩
        have hwalk : ∀ {a b : {b : BT.B | .inl b ∈ S}},
            ((TseitinEnv.binTree BT).induce {b : BT.B | .inl b ∈ S}).Walk a b →
            (finalTree.induce S).Reachable ⟨.inl a.1, a.2⟩ ⟨.inl b.1, b.2⟩ := by
          intro a b w'
          induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p q r hpq _ ih =>
            have hadj : (finalTree.induce S).Adj ⟨.inl p.1, p.2⟩ ⟨.inl q.1, q.2⟩ := by
              rcases hpq with h | h
              · exact .inl (by
                  change (BT.parent p.1).map Sum.inl = some (.inl q.1)
                  rw [show BT.parent p.1 = some q.1 from h]; rfl)
              · exact .inr (by
                  change (BT.parent q.1).map Sum.inl = some (.inl p.1)
                  rw [show BT.parent q.1 = some p.1 from h]; rfl)
            exact hadj.reachable.trans ih
        exact hwalk w
      have hchain_down : ∀ {S : Set FinalNode} (u : BT.B) (i : Fin φ.length)
          (hu : .inl u ∈ S) (hstep : ∀ q : Fin (E.litsLen u i), .inr ⟨u, i, q⟩ ∈ S)
          (p : Fin (E.litsLen u i)),
          (finalTree.induce S).Reachable ⟨.inr ⟨u, i, p⟩, hstep p⟩ ⟨.inl u, hu⟩ := by
        intro S u i hu hstep ⟨p, hp⟩
        induction p with
        | zero =>
          have hadj : (finalTree.induce S).Adj
              ⟨.inr ⟨u, i, ⟨0, hp⟩⟩, hstep ⟨0, hp⟩⟩ ⟨.inl u, hu⟩ := Or.inl rfl
          exact hadj.reachable
        | succ p ihp =>
          have hadj : (finalTree.induce S).Adj
              ⟨.inr ⟨u, i, ⟨p + 1, hp⟩⟩, hstep ⟨p + 1, hp⟩⟩
              ⟨.inr ⟨u, i, ⟨p, by omega⟩⟩, hstep ⟨p, by omega⟩⟩ := Or.inl rfl
          exact hadj.reachable.trans (ihp (by omega))
      cases x with
      | inl v =>
        intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
        have htoB : ∀ (f : FinalNode) (hf : .inl v ∈ finalBag f),
            ∃ (u : BT.B) (hu : Sum.inl v ∈ BT.bag u),
              (finalTree.induce {g | .inl v ∈ finalBag g}).Reachable ⟨f, hf⟩ ⟨.inl u, hu⟩ := by
          intro f hf
          cases f with
          | inl u => exact ⟨u, hf, SimpleGraph.Reachable.refl _⟩
          | inr s => rcases s with ⟨u, i, p⟩; exact ⟨u, hf, hchain_down u i hf (fun _ => hf) p⟩
        obtain ⟨u₁, hu₁, hr₁⟩ := htoB f₁ hf₁
        obtain ⟨u₂, hu₂, hr₂⟩ := htoB f₂ hf₂
        exact hr₁.trans
          ((hliftB hu₁ hu₂ (BT.hfiber (Sum.inl v) ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)).trans hr₂.symm)
      | inr j =>
        let a := (eAux.symm j).1
        cases ha_eq : a with
        | node w i =>
          have hwi : Sum.inr i ∈ BT.bag w := by
            obtain ⟨f₀, hf₀⟩ := (eAux.symm j).2
            change .inr a ∈ E.finalBagAux f₀ at hf₀; rw [ha_eq] at hf₀
            cases f₀ with
            | inl u => exact hf₀.1
            | inr s =>
              rcases s with ⟨u, i', p⟩
              rcases hf₀.2 with h | h | h
              · cases h
              · obtain ⟨-, rfl, rfl⟩ := E.chainVar_eq_node h.symm; exact hf₀.1
              · obtain ⟨-, rfl, rfl⟩ := E.chainVar_eq_node h.symm; exact hf₀.1
          have hcenter : .inr j ∈ finalBag (.inl w) := by
            change .inr a ∈ E.finalBagAux (.inl w); rw [ha_eq]; exact ⟨hwi, .inl rfl⟩
          have htoCenter : ∀ (f : FinalNode) (hf : .inr j ∈ finalBag f),
              (finalTree.induce {g | .inr j ∈ finalBag g}).Reachable ⟨f, hf⟩ ⟨.inl w, hcenter⟩ := by
            intro f hf
            have hf' : .inr (TseitinAux.node w i) ∈ E.finalBagAux f := ha_eq ▸ hf
            cases f with
            | inl u =>
              rcases hf'.2 with rfl | ⟨_, hwc⟩
              · exact SimpleGraph.Reachable.refl _
              · have hbp : BT.parent w = some u :=
                  (BT.hpar_iff w u).mpr (List.mem_filter.mp hwc).1
                have hadj : (finalTree.induce {g | .inr j ∈ finalBag g}).Adj
                    ⟨.inl u, hf⟩ ⟨.inl w, hcenter⟩ := Or.inr (by simp [finalParent, hbp])
                exact hadj.reachable
            | inr s =>
              rcases s with ⟨u, i', ⟨p, hp⟩⟩
              rcases hf'.2 with h | h | h
              · cases h
              · obtain ⟨hp0, rfl, rfl⟩ := E.chainVar_eq_node h.symm
                subst hp0
                have hadj : (finalTree.induce {g | .inr j ∈ finalBag g}).Adj
                    ⟨.inr ⟨u, i', ⟨0, hp⟩⟩, hf⟩ ⟨.inl u, hcenter⟩ := Or.inl rfl
                exact hadj.reachable
              · obtain ⟨hp1, -, -⟩ := E.chainVar_eq_node h.symm; omega
          intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
          exact (htoCenter f₁ hf₁).trans (htoCenter f₂ hf₂).symm
        | loc w i =>
          have hwi : Sum.inr i ∈ BT.bag w := by
            obtain ⟨f₀, hf₀⟩ := (eAux.symm j).2
            change .inr a ∈ E.finalBagAux f₀ at hf₀; rw [ha_eq] at hf₀
            cases f₀ with
            | inl u => exact hf₀.1 ▸ hf₀.2
            | inr s =>
              rcases s with ⟨u, i', p⟩
              rcases hf₀.2 with h | h | h
              · cases h; exact hf₀.1
              · obtain ⟨rfl, rfl⟩ := E.chainVar_eq_loc h.symm; exact hf₀.1
              · obtain ⟨rfl, rfl⟩ := E.chainVar_eq_loc h.symm; exact hf₀.1
          have hcenter : .inr j ∈ finalBag (.inl w) := by
            change .inr a ∈ E.finalBagAux (.inl w); rw [ha_eq]; exact ⟨rfl, hwi⟩
          have hstep_mem :
              ∀ q : Fin (E.litsLen w i), .inr j ∈ finalBag (.inr ⟨w, i, q⟩) := fun q => by
            change .inr a ∈ E.finalBagAux (.inr ⟨w, i, q⟩); rw [ha_eq]; exact ⟨hwi, .inl rfl⟩
          have htoCenter : ∀ (f : FinalNode) (hf : .inr j ∈ finalBag f),
              (finalTree.induce {g | .inr j ∈ finalBag g}).Reachable ⟨f, hf⟩ ⟨.inl w, hcenter⟩ := by
            intro f hf
            have hf' : .inr (TseitinAux.loc w i) ∈ E.finalBagAux f := ha_eq ▸ hf
            cases f with
            | inl u => rcases hf' with ⟨rfl, _⟩; exact SimpleGraph.Reachable.refl _
            | inr s =>
              rcases s with ⟨u, i', p⟩
              have hEq : u = w ∧ i' = i := by
                rcases hf'.2 with h | h | h
                · cases h; exact ⟨rfl, rfl⟩
                · exact E.chainVar_eq_loc h.symm
                · exact E.chainVar_eq_loc h.symm
              rcases hEq with ⟨rfl, rfl⟩
              exact hchain_down u i' hcenter hstep_mem p
          intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
          exact (htoCenter f₁ hf₁).trans (htoCenter f₂ hf₂).symm
        | step w i p =>
          have hp_pos : 0 < p.val ∧ Sum.inr i ∈ BT.bag w := by
            obtain ⟨f₀, hf₀⟩ := (eAux.symm j).2
            change .inr a ∈ E.finalBagAux f₀ at hf₀; rw [ha_eq] at hf₀
            cases f₀ with
            | inl u => exact hf₀.elim
            | inr s =>
              rcases s with ⟨u, i', q⟩
              rcases hf₀.2 with h | h | h
              · cases h
              · obtain ⟨hpos, rfl, rfl, hq⟩ := E.chainVar_eq_step h.symm
                exact ⟨hq ▸ hpos, hf₀.1⟩
              · obtain ⟨hpos, rfl, rfl, hq⟩ := E.chainVar_eq_step h.symm
                exact ⟨hq ▸ hpos, hf₀.1⟩
          have hcenter : .inr j ∈ finalBag (.inr ⟨w, i, p⟩) := by
            change .inr a ∈ E.finalBagAux (.inr ⟨w, i, p⟩); rw [ha_eq]
            exact ⟨hp_pos.2, .inr (.inl (by
              simp [TseitinEnv.chainVar, Nat.ne_of_gt hp_pos.1, p.2]))⟩
          have htoCenter : ∀ (f : FinalNode) (hf : .inr j ∈ finalBag f),
              (finalTree.induce {g | .inr j ∈ finalBag g}).Reachable
                ⟨f, hf⟩ ⟨.inr ⟨w, i, p⟩, hcenter⟩ := by
            intro f hf
            have hf' : .inr (TseitinAux.step w i p) ∈ E.finalBagAux f := ha_eq ▸ hf
            cases f with
            | inl u => exact hf'.elim
            | inr s =>
              rcases s with ⟨u, i', q⟩
              rcases hf'.2 with h | h | h
              · cases h
              · obtain ⟨-, rfl, rfl, hq⟩ := E.chainVar_eq_step h.symm
                have hqp : q = p := Fin.ext hq.symm
                subst hqp; exact SimpleGraph.Reachable.refl _
              · obtain ⟨-, rfl, rfl, hq⟩ := E.chainVar_eq_step h.symm
                have hp_eq : p = ⟨q.val + 1, hq ▸ p.2⟩ := Fin.ext hq
                have hadj : (finalTree.induce {g | .inr j ∈ finalBag g}).Adj
                    ⟨.inr ⟨u, i', q⟩, hf⟩ ⟨.inr ⟨u, i', p⟩, hcenter⟩ :=
                  Or.inr (by simp [finalParent, hp_eq])
                exact hadj.reachable
          intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
          exact (htoCenter f₁ hf₁).trans (htoCenter f₂ hf₂).symm
  have hFinalBags : ∀ f : FinalNode, (finalBag f).Finite ∧ (finalBag f).ncard ≤ 4 * k + 3 + 1 := by
    intro f
    cases f with
    | inl u =>
      obtain ⟨hu_fin, hu_card⟩ := BT.hbags u
      let S₀ : Finset (ι ⊕ Fin φ.length) := hu_fin.toFinset
      have hS₀_card : S₀.card ≤ k + 1 := by
        simpa [S₀, Set.ncard_eq_toFinset_card _ hu_fin] using hu_card
      let fBag : ι ⊕ Fin φ.length → Finset (ι ⊕ Fin M) := fun x =>
        match x with
        | .inl v => {.inl v}
        | .inr i =>
            let raw : List Aux :=
              [.node u i, .loc u i] ++ (TseitinEnv.clauseChildren BT u i).map (fun c => .node c i)
            (raw.filterMap fun a =>
              if h : ∃ g, .inr a ∈ E.finalBagAux g then some (.inr (eAux ⟨a, h⟩))
              else none).toFinset
      have hsub : finalBag (.inl u) ⊆ ↑(S₀.biUnion fBag) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_biUnion]
        cases x with
        | inl v => exact ⟨.inl v, hu_fin.mem_toFinset.mpr hx, by simp [fBag]⟩
        | inr j =>
          change .inr (eAux.symm j).1 ∈ E.finalBagAux (.inl u) at hx
          cases ha : (eAux.symm j).1 with
          | node w i =>
            rw [ha] at hx
            have hui : Sum.inr i ∈ BT.bag u := hx.2.elim (fun h => h ▸ hx.1) And.left
            refine ⟨.inr i, hu_fin.mem_toFinset.mpr hui, ?_⟩
            dsimp only [fBag]
            rw [List.mem_toFinset, List.mem_filterMap]
            refine ⟨.node w i, ?_, ?_⟩
            · rcases hx.2 with rfl | ⟨_, hwc⟩
              · simp
              · exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hwc, rfl⟩)
            · have hex : ∃ g, .inr (TseitinAux.node w i) ∈ E.finalBagAux g := ⟨.inl u, ha ▸ hx⟩
              rw [dite_eq_left hex]; congr 2
              have hsub_eq : (⟨TseitinAux.node w i, hex⟩ : AuxAct) = eAux.symm j :=
                Subtype.ext ha.symm
              rw [hsub_eq, eAux.apply_symm_apply]
          | loc w i =>
            rw [ha] at hx
            rcases hx with ⟨rfl, hui⟩
            refine ⟨.inr i, hu_fin.mem_toFinset.mpr hui, ?_⟩
            dsimp only [fBag]
            rw [List.mem_toFinset, List.mem_filterMap]
            refine ⟨.loc w i, by simp, ?_⟩
            have hex : ∃ g, .inr (TseitinAux.loc w i) ∈ E.finalBagAux g := ⟨.inl w, ⟨rfl, hui⟩⟩
            rw [dite_eq_left hex]; congr 2
            have hsub_eq : (⟨TseitinAux.loc w i, hex⟩ : AuxAct) = eAux.symm j :=
              Subtype.ext ha.symm
            rw [hsub_eq, eAux.apply_symm_apply]
          | step _ _ _ => rw [ha] at hx; exact hx.elim
      have hcard : (S₀.biUnion fBag).card ≤ 4 * S₀.card :=
        Finset.card_biUnion_le.trans <| (Finset.sum_le_sum (g := fun _ => 4) fun y _ => by
          cases y with
          | inl v => simp [fBag]
          | inr i =>
            dsimp only [fBag]
            refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans ?_)
            simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
            have := TseitinEnv.clauseChildren_len BT u i; omega).trans (by
              simp [Nat.mul_comm])
      refine ⟨(S₀.biUnion fBag).finite_toSet.subset hsub, ?_⟩
      calc (finalBag (.inl u)).ncard
          ≤ (↑(S₀.biUnion fBag) : Set (ι ⊕ Fin M)).ncard :=
            Set.ncard_le_ncard hsub (S₀.biUnion fBag).finite_toSet
        _ = (S₀.biUnion fBag).card := Set.ncard_coe_finset _
        _ ≤ 4 * S₀.card := hcard
        _ ≤ 4 * (k + 1) := Nat.mul_le_mul_left 4 hS₀_card
        _ = 4 * k + 3 + 1 := by omega
    | inr s =>
      rcases s with ⟨u, i, p⟩
      obtain ⟨hu_fin, hu_card⟩ := BT.hbags u
      let S₀ : Finset (ι ⊕ Fin φ.length) := hu_fin.toFinset
      have hS₀_card : S₀.card ≤ k + 1 := by
        simpa [S₀, Set.ncard_eq_toFinset_card _ hu_fin] using hu_card
      let S_v : Finset (ι ⊕ Fin M) :=
        S₀.biUnion fun x => match x with | .inl v => {.inl v} | .inr _ => ∅
      let S_a : Finset (ι ⊕ Fin M) :=
        (([.loc u i, E.chainVar u i p.val, E.chainVar u i (p.val + 1)] : List Aux).filterMap
          fun a =>
            if h : ∃ g, .inr a ∈ E.finalBagAux g then some (.inr (eAux ⟨a, h⟩))
            else none).toFinset
      have hsub : finalBag (.inr ⟨u, i, p⟩) ⊆ ↑(S_v ∪ S_a) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_union]
        cases x with
        | inl v => exact .inl (Finset.mem_biUnion.mpr ⟨.inl v, hu_fin.mem_toFinset.mpr hx, by simp⟩)
        | inr j =>
          right
          change .inr (eAux.symm j).1 ∈ E.finalBagAux (.inr ⟨u, i, p⟩) at hx
          rw [List.mem_toFinset, List.mem_filterMap]
          refine ⟨(eAux.symm j).1, ?_, by rw [dite_eq_left (eAux.symm j).2]; simp⟩
          rcases hx.2 with h | h | h <;> simp [h]
      have hSv_card : S_v.card ≤ S₀.card :=
        Finset.card_biUnion_le.trans <| (Finset.sum_le_sum (g := fun _ => 1) fun y _ => by
          cases y <;> simp).trans (by simp)
      have hSa_card : S_a.card ≤ 3 :=
        (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (by simp))
      refine ⟨(S_v ∪ S_a).finite_toSet.subset hsub, ?_⟩
      calc (finalBag (.inr ⟨u, i, p⟩)).ncard
          ≤ (↑(S_v ∪ S_a) : Set (ι ⊕ Fin M)).ncard :=
            Set.ncard_le_ncard hsub (S_v ∪ S_a).finite_toSet
        _ = (S_v ∪ S_a).card := Set.ncard_coe_finset _
        _ ≤ S_v.card + S_a.card := Finset.card_union_le _ _
        _ ≤ S₀.card + 3 := Nat.add_le_add hSv_card hSa_card
        _ ≤ (k + 1) + 3 := Nat.add_le_add_right hS₀_card 3
        _ ≤ 4 * k + 3 + 1 := by omega
  exact ⟨M, φ', h3cnf, hvars_inl,
    SimpleGraph.HasTreewidthLe.of_finite ⟨hFinalTD, hFinalBags⟩, hequiv⟩

end Proposition8

end Papers.lipics_stacs_2019_18
