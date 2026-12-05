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

public import PaperLib.Combinatorics.IntervalEdgeColoring.Deficiency
public import Papers.arxiv_1912_01546.Defs

import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteBipartite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1912_01546.AuxiliaryResults

/-!
# Deficiency Characterization for Complete `(r + 1)`-Partite Graphs with One Large Part

This module formalizes Section 3 (Theorems 3.3 and 3.4) of Davtyan--Minasyan--Petrosyan
(*On the deficiency of complete multipartite graphs*, `arXiv:1912.01546v1`), using only standard
Lean axioms:

- `Papers.arxiv_1912_01546.theorem_3_3`: Theorem 3.3 (`\label{multi_trn}`), proving
  `def(K_{n, ..., n, t * r * n}) = 0` for positive `n, r, t` when `n * r` is even.
- `Papers.arxiv_1912_01546.theorem_3_4`: Theorem 3.4 (`\label{multi_(tr+1)n}`), proving
  `def(K_{n, ..., n, (t * r + 1) * n}) = 0 ↔ Even (n * (r + 1))` for positive `n, r, t`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1912_01546

/-! ### Private gluing, isomorphism, and spectrum helpers -/

section Helpers

private theorem get_symm_eq {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K)
    {u v : V} (huv : G.Adj u v) (hvu : G.Adj v u) : C.get v u hvu = C.get u v huv := by
  rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
  congr 1
  exact Subtype.ext Sym2.eq_swap

private theorem ordConnected_image_add {S : Set ℕ} (hS : Set.OrdConnected S) (p : ℕ) :
    Set.OrdConnected ((· + p) '' S) := by
  refine ⟨fun a ha b hb k hk ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  rw [Set.mem_Icc] at hk
  dsimp only at hk
  refine ⟨k - p, hS.out hx hy ⟨by omega, by omega⟩, ?_⟩
  dsimp only
  omega

private theorem deficiency_eq_zero_of_ordConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    (hC : G.IsProperEdgeColoring C)
    (hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v)) :
    G.deficiency = 0 := by
  have hcol : C.coloringDeficiency = 0 := by
    rw [EdgeLabeling.coloringDeficiency_def]
    exact Finset.sum_eq_zero fun v _ ↦ (C.vertexDeficiency_eq_zero_iff v).mpr (hord v)
  exact Nat.eq_zero_of_le_zero (hcol ▸ deficiency_le_coloringDeficiency hC)

private noncomputable def isoCompleteMultipartiteGraphFin {V : Type*} [Fintype V]
    {M : ℕ} (p : Fin M → ℕ) (G : SimpleGraph V) (part : V → Fin M)
    (hadj : ∀ u v : V, G.Adj u v ↔ part u ≠ part v)
    (hcard : ∀ i : Fin M, Fintype.card {v : V // part v = i} = p i) :
    G ≃g completeMultipartiteGraphFin p := by
  classical
  let e : ∀ i : Fin M, {v : V // part v = i} ≃ Fin (p i) :=
    fun i ↦ Fintype.equivOfCardEq (by rw [hcard i, Fintype.card_fin])
  let equiv : V ≃ Σ i : Fin M, Fin (p i) :=
    (Equiv.sigmaFiberEquiv part).symm.trans (Equiv.sigmaCongrRight e)
  refine { toEquiv := equiv, map_rel_iff' := ?_ }
  intro u v
  rw [completeMultipartiteGraphFin_adj]
  exact (hadj u v).symm

private theorem card_fiber_sum {X Y β : Type*} [Fintype X] [Fintype Y] [DecidableEq β]
    (f : X → β) (h : Y → β) (q : β) :
    Fintype.card {v : X ⊕ Y // Sum.elim f h v = q} =
      Fintype.card {x : X // f x = q} + Fintype.card {y : Y // h y = q} := by
  classical
  let e : {v : X ⊕ Y // Sum.elim f h v = q} ≃
      {x : X // f x = q} ⊕ {y : Y // h y = q} :=
    { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | Sum.inl x, hv => Sum.inl ⟨x, hv⟩
        | Sum.inr y, hv => Sum.inr ⟨y, hv⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := by rintro ⟨x | y, _⟩ <;> rfl
      right_inv := by rintro (⟨x, _⟩ | ⟨y, _⟩) <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

private theorem card_fiber_prod_inj {k n M : ℕ} (f : Fin k → Fin M)
    (hf : Function.Injective f) (q : Fin M) :
    Fintype.card {x : Fin k × Fin n // f x.1 = q} =
      if ∃ i : Fin k, f i = q then n else 0 := by
  classical
  split_ifs with hq
  · obtain ⟨i₀, hi₀⟩ := hq
    let e : {x : Fin k × Fin n // f x.1 = q} ≃ Fin n :=
      { toFun := fun ⟨x, _⟩ ↦ x.2
        invFun := fun j ↦ ⟨(i₀, j), hi₀⟩
        left_inv := by
          rintro ⟨⟨i, j⟩, hi⟩
          exact Subtype.ext (Prod.ext (hf (hi₀.trans hi.symm)) rfl)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  · have : IsEmpty {x : Fin k × Fin n // f x.1 = q} := ⟨fun ⟨x, hx⟩ ↦ hq ⟨x.1, hx⟩⟩
    exact Fintype.card_eq_zero

private theorem card_fiber_const {m M : ℕ} (c q : Fin M) :
    Fintype.card {_y : Fin m // c = q} = if c = q then m else 0 := by
  classical
  split_ifs with hq
  · let e : {_y : Fin m // c = q} ≃ Fin m :=
      { toFun := fun y ↦ y.1
        invFun := fun y ↦ ⟨y, hq⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  · have : IsEmpty {_y : Fin m // c = q} := ⟨fun ⟨_, hy⟩ ↦ hq hy⟩
    exact Fintype.card_eq_zero

private theorem exists_bipartite_coloring_prod (r n t : ℕ) (hr : 0 < r) (hn : 0 < n)
    (ht : 0 < t) :
    ∃ β : (completeBipartiteGraph (Fin r × Fin n) (Fin (t * r * n))).EdgeLabeling ℕ,
      (completeBipartiteGraph (Fin r × Fin n) (Fin (t * r * n))).IsNormalizedIntervalEdgeColoring
        (r * n * t) β ∧
      ∀ a : Fin r × Fin n, β.incidentColorSet (Sum.inl a) = Set.Icc 1 (r * n * t) := by
  obtain ⟨β₀, hβ₀, hspec₀⟩ := lemma_2_2 ht (Nat.mul_pos hr hn)
  let eL : Fin r × Fin n ≃ Fin (r * n) := finProdFinEquiv
  let eR : Fin (t * r * n) ≃ Fin (r * n * t) := finCongr (by ring)
  let iso : completeBipartiteGraph (Fin r × Fin n) (Fin (t * r * n)) ≃g
      completeBipartiteGraph (Fin (r * n)) (Fin (r * n * t)) :=
    { toEquiv := Equiv.sumCongr eL eR
      map_rel_iff' := by rintro (u₁ | v₁) (u₂ | v₂) <;> simp }
  refine ⟨β₀.pullback iso.toHom, hβ₀.pullback_iso iso, fun a ↦ ?_⟩
  rw [EdgeLabeling.incidentColorSet_pullback_iso]
  exact hspec₀ (eL a)

private def gluedPart {r k : ℕ} (f : Fin k → Fin (r + 1)) (n trn : ℕ) :
    (Fin k × Fin n) ⊕ Fin trn → Fin (r + 1) :=
  Sum.elim (fun x : Fin k × Fin n ↦ f x.1) (fun _ : Fin trn ↦ Fin.last r)

private def gluedGraph {r k : ℕ} (f : Fin k → Fin (r + 1)) (n trn : ℕ) :
    SimpleGraph ((Fin k × Fin n) ⊕ Fin trn) where
  Adj u v := gluedPart f n trn u ≠ gluedPart f n trn v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private lemma gluedGraph_adj_inl_inl {r k : ℕ} {f : Fin k → Fin (r + 1)}
    (hf : Function.Injective f) (n trn : ℕ) (x y : Fin k × Fin n) :
    (gluedGraph f n trn).Adj (Sum.inl x) (Sum.inl y) ↔ x.1 ≠ y.1 := by
  change f x.1 ≠ f y.1 ↔ x.1 ≠ y.1
  exact hf.ne_iff

private lemma gluedGraph_adj_inl_inr {r k : ℕ} {f : Fin k → Fin (r + 1)}
    (hlast : ∀ i : Fin k, f i = Fin.last r ↔ ¬ i.1 < r)
    (n trn : ℕ) (x : Fin k × Fin n) (w : Fin trn) :
    (gluedGraph f n trn).Adj (Sum.inl x) (Sum.inr w) ↔ x.1.1 < r := by
  change f x.1 ≠ Fin.last r ↔ x.1.1 < r
  rw [ne_eq, hlast x.1, not_not]

private lemma gluedGraph_adj_inr_inl {r k : ℕ} {f : Fin k → Fin (r + 1)}
    (hlast : ∀ i : Fin k, f i = Fin.last r ↔ ¬ i.1 < r)
    (n trn : ℕ) (w : Fin trn) (x : Fin k × Fin n) :
    (gluedGraph f n trn).Adj (Sum.inr w) (Sum.inl x) ↔ x.1.1 < r := by
  change Fin.last r ≠ f x.1 ↔ x.1.1 < r
  rw [ne_comm, ne_eq, hlast x.1, not_not]

private lemma gluedGraph_adj_inr_inr {r k : ℕ} (f : Fin k → Fin (r + 1)) (n trn : ℕ)
    (w₁ w₂ : Fin trn) :
    ¬ (gluedGraph f n trn).Adj (Sum.inr w₁) (Sum.inr w₂) :=
  fun h ↦ h rfl

private noncomputable def gluedColor {r k n trn : ℕ}
    (α : (completeEquipartiteGraph k n).EdgeLabeling ℕ)
    (β : (completeBipartiteGraph (Fin r × Fin n) (Fin trn)).EdgeLabeling ℕ) :
    (Fin k × Fin n) ⊕ Fin trn → (Fin k × Fin n) ⊕ Fin trn → ℕ
  | Sum.inl (i, j), Sum.inl (i', j') =>
    if h : i ≠ i' then α.get (i, j) (i', j') (completeEquipartiteGraph_adj.mpr h) else 0
  | Sum.inl (i, j), Sum.inr w =>
    if hi : i.1 < r then
      β.get (Sum.inl (⟨i.1, hi⟩, j)) (Sum.inr w) (by simp) + (k - 1) * n
    else 0
  | Sum.inr w, Sum.inl (i, j) =>
    if hi : i.1 < r then
      β.get (Sum.inr w) (Sum.inl (⟨i.1, hi⟩, j)) (by simp) + (k - 1) * n
    else 0
  | Sum.inr _, Sum.inr _ => 0

private lemma gluedColor_inl_inl {r k n trn : ℕ}
    (α : (completeEquipartiteGraph k n).EdgeLabeling ℕ)
    (β : (completeBipartiteGraph (Fin r × Fin n) (Fin trn)).EdgeLabeling ℕ)
    {i i' : Fin k} (j j' : Fin n) (h : i ≠ i') :
    gluedColor α β (Sum.inl (i, j)) (Sum.inl (i', j')) =
      α.get (i, j) (i', j') (completeEquipartiteGraph_adj.mpr h) := by
  dsimp only [gluedColor]
  exact dite_eq_left h

private lemma gluedColor_inl_inr {r k n trn : ℕ}
    (α : (completeEquipartiteGraph k n).EdgeLabeling ℕ)
    (β : (completeBipartiteGraph (Fin r × Fin n) (Fin trn)).EdgeLabeling ℕ)
    {i : Fin k} (j : Fin n) (w : Fin trn) (hi : i.1 < r) :
    gluedColor α β (Sum.inl (i, j)) (Sum.inr w) =
      β.get (Sum.inl (⟨i.1, hi⟩, j)) (Sum.inr w) (by simp) + (k - 1) * n := by
  dsimp only [gluedColor]
  exact dite_eq_left hi

private lemma gluedColor_inr_inl {r k n trn : ℕ}
    (α : (completeEquipartiteGraph k n).EdgeLabeling ℕ)
    (β : (completeBipartiteGraph (Fin r × Fin n) (Fin trn)).EdgeLabeling ℕ)
    (w : Fin trn) {i : Fin k} (j : Fin n) (hi : i.1 < r) :
    gluedColor α β (Sum.inr w) (Sum.inl (i, j)) =
      β.get (Sum.inr w) (Sum.inl (⟨i.1, hi⟩, j)) (by simp) + (k - 1) * n := by
  dsimp only [gluedColor]
  exact dite_eq_left hi

private lemma gluedColor_symm {r k n trn : ℕ}
    (α : (completeEquipartiteGraph k n).EdgeLabeling ℕ)
    (β : (completeBipartiteGraph (Fin r × Fin n) (Fin trn)).EdgeLabeling ℕ)
    (u v : (Fin k × Fin n) ⊕ Fin trn) :
    gluedColor α β v u = gluedColor α β u v := by
  rcases u with ⟨i₁, j₁⟩ | w₁ <;> rcases v with ⟨i₂, j₂⟩ | w₂
  · dsimp only [gluedColor]
    by_cases h : i₂ ≠ i₁
    · have h' : i₁ ≠ i₂ := h.symm
      rw [dite_eq_left h, dite_eq_left h']
      exact get_symm_eq α (completeEquipartiteGraph_adj.mpr h')
        (completeEquipartiteGraph_adj.mpr h)
    · have h' : ¬ (i₁ ≠ i₂) := fun hne ↦ h hne.symm
      rw [dite_eq_right h, dite_eq_right h']
  · dsimp only [gluedColor]
    by_cases hi : i₁.1 < r
    · rw [dite_eq_left hi, dite_eq_left hi]
      congr 1
      exact get_symm_eq β (by simp) (by simp)
    · rw [dite_eq_right hi, dite_eq_right hi]
  · dsimp only [gluedColor]
    by_cases hi : i₂.1 < r
    · rw [dite_eq_left hi, dite_eq_left hi]
      congr 1
      exact get_symm_eq β (by simp) (by simp)
    · rw [dite_eq_right hi, dite_eq_right hi]
  · rfl

private theorem gluedGraph_deficiency_eq_zero {r k n t : ℕ} (hr : 0 < r) (hk : 2 ≤ k)
    (hrk : r ≤ k) (hn : 0 < n) (ht : 0 < t) (heven : Even (n * k))
    (f : Fin k → Fin (r + 1)) (hf_inj : Function.Injective f)
    (hf_last : ∀ i : Fin k, f i = Fin.last r ↔ ¬ i.1 < r) :
    (gluedGraph f n (t * r * n)).deficiency = 0 := by
  obtain ⟨α, hα, hα_spec⟩ := lemma_2_3_coloring hk hn heven
  obtain ⟨β, hβ, hβ_spec⟩ := exists_bipartite_coloring_prod r n t hr hn ht
  let G := gluedGraph f n (t * r * n)
  let γ : G.EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v _ ↦ gluedColor α β u v)
    (fun u v _ ↦ gluedColor_symm α β u v)
  have hγ_apply : ∀ {u v} (h : G.Adj u v), γ ⟨s(u, v), h⟩ = gluedColor α β u v :=
    fun _ ↦ rfl
  have hγ_get : ∀ {u v} (h : G.Adj u v), γ.get u v h = gluedColor α β u v :=
    fun _ ↦ rfl
  have hγ_prop : G.IsProperEdgeColoring γ := by
    rw [isProperEdgeColoring_iff_forall_adj]
    rintro (⟨i, j⟩ | w) (⟨i₁, j₁⟩ | w₁) (⟨i₂, j₂⟩ | w₂) h₁ h₂ heq
    · have hi₁ : i ≠ i₁ := (gluedGraph_adj_inl_inl hf_inj n _ (i, j) (i₁, j₁)).mp h₁
      have hi₂ : i ≠ i₂ := (gluedGraph_adj_inl_inl hf_inj n _ (i, j) (i₂, j₂)).mp h₂
      rw [hγ_apply h₁, hγ_apply h₂, gluedColor_inl_inl α β j j₁ hi₁,
        gluedColor_inl_inl α β j j₂ hi₂] at heq
      have hsub := (isProperEdgeColoring_iff_forall_adj.mp
        hα.isIntervalEdgeColoring.isProperEdgeColoring)
        (i, j) (i₁, j₁) (i₂, j₂) (completeEquipartiteGraph_adj.mpr hi₁)
        (completeEquipartiteGraph_adj.mpr hi₂) heq
      exact congrArg Sum.inl hsub
    · have hi₁ : i ≠ i₁ := (gluedGraph_adj_inl_inl hf_inj n _ (i, j) (i₁, j₁)).mp h₁
      have hir : i.1 < r := (gluedGraph_adj_inl_inr hf_last n _ (i, j) w₂).mp h₂
      rw [hγ_apply h₁, hγ_apply h₂, gluedColor_inl_inl α β j j₁ hi₁,
        gluedColor_inl_inr α β j w₂ hir] at heq
      have hα_le : α.get (i, j) (i₁, j₁) (completeEquipartiteGraph_adj.mpr hi₁) ≤ (k - 1) * n :=
        hα.apply_le ⟨s((i, j), (i₁, j₁)), completeEquipartiteGraph_adj.mpr hi₁⟩
      have hβ_ge : 1 ≤ β.get (Sum.inl (⟨i.1, hir⟩, j)) (Sum.inr w₂) (by simp) :=
        hβ.one_le_apply ⟨s(Sum.inl (⟨i.1, hir⟩, j), Sum.inr w₂), by simp⟩
      omega
    · have hir : i.1 < r := (gluedGraph_adj_inl_inr hf_last n _ (i, j) w₁).mp h₁
      have hi₂ : i ≠ i₂ := (gluedGraph_adj_inl_inl hf_inj n _ (i, j) (i₂, j₂)).mp h₂
      rw [hγ_apply h₁, hγ_apply h₂, gluedColor_inl_inr α β j w₁ hir,
        gluedColor_inl_inl α β j j₂ hi₂] at heq
      have hα_le : α.get (i, j) (i₂, j₂) (completeEquipartiteGraph_adj.mpr hi₂) ≤ (k - 1) * n :=
        hα.apply_le ⟨s((i, j), (i₂, j₂)), completeEquipartiteGraph_adj.mpr hi₂⟩
      have hβ_ge : 1 ≤ β.get (Sum.inl (⟨i.1, hir⟩, j)) (Sum.inr w₁) (by simp) :=
        hβ.one_le_apply ⟨s(Sum.inl (⟨i.1, hir⟩, j), Sum.inr w₁), by simp⟩
      omega
    · have hir : i.1 < r := (gluedGraph_adj_inl_inr hf_last n _ (i, j) w₁).mp h₁
      rw [hγ_apply h₁, hγ_apply h₂, gluedColor_inl_inr α β j w₁ hir,
        gluedColor_inl_inr α β j w₂ hir] at heq
      have hcol : β ⟨s(Sum.inl (⟨i.1, hir⟩, j), Sum.inr w₁), by simp⟩ =
          β ⟨s(Sum.inl (⟨i.1, hir⟩, j), Sum.inr w₂), by simp⟩ := by
        change β.get (Sum.inl (⟨i.1, hir⟩, j)) (Sum.inr w₁) (by simp) =
          β.get (Sum.inl (⟨i.1, hir⟩, j)) (Sum.inr w₂) (by simp)
        omega
      have hsub := (isProperEdgeColoring_iff_forall_adj.mp
        hβ.isIntervalEdgeColoring.isProperEdgeColoring)
        (Sum.inl (⟨i.1, hir⟩, j)) (Sum.inr w₁) (Sum.inr w₂) (by simp) (by simp) hcol
      injection hsub with hw
      exact congrArg Sum.inr hw
    · have hi₁ : i₁.1 < r := (gluedGraph_adj_inr_inl hf_last n _ w (i₁, j₁)).mp h₁
      have hi₂ : i₂.1 < r := (gluedGraph_adj_inr_inl hf_last n _ w (i₂, j₂)).mp h₂
      rw [hγ_apply h₁, hγ_apply h₂, gluedColor_inr_inl α β w j₁ hi₁,
        gluedColor_inr_inl α β w j₂ hi₂] at heq
      have hcol : β ⟨s(Sum.inr w, Sum.inl (⟨i₁.1, hi₁⟩, j₁)), by simp⟩ =
          β ⟨s(Sum.inr w, Sum.inl (⟨i₂.1, hi₂⟩, j₂)), by simp⟩ := by
        change β.get (Sum.inr w) (Sum.inl (⟨i₁.1, hi₁⟩, j₁)) (by simp) =
          β.get (Sum.inr w) (Sum.inl (⟨i₂.1, hi₂⟩, j₂)) (by simp)
        omega
      have hsub := (isProperEdgeColoring_iff_forall_adj.mp
        hβ.isIntervalEdgeColoring.isProperEdgeColoring)
        (Sum.inr w) (Sum.inl (⟨i₁.1, hi₁⟩, j₁)) (Sum.inl (⟨i₂.1, hi₂⟩, j₂))
        (by simp) (by simp) hcol
      injection hsub with hp
      have hi_eq : i₁ = i₂ := Fin.ext (congrArg (fun p : Fin r × Fin n ↦ p.1.1) hp)
      have hj_eq : j₁ = j₂ := congrArg Prod.snd hp
      exact congrArg Sum.inl (Prod.ext hi_eq hj_eq)
    · exact False.elim (gluedGraph_adj_inr_inr f n _ w w₂ h₂)
    · exact False.elim (gluedGraph_adj_inr_inr f n _ w w₁ h₁)
    · exact False.elim (gluedGraph_adj_inr_inr f n _ w w₁ h₁)
  have hγ_ord : ∀ u : (Fin k × Fin n) ⊕ Fin (t * r * n),
      Set.OrdConnected (γ.incidentColorSet u) := by
    rintro (⟨i, j⟩ | w)
    · by_cases hir : i.1 < r
      · have hinc : γ.incidentColorSet (Sum.inl (i, j)) =
            Set.Icc 1 ((k - 1) * n + r * n * t) := by
          ext c
          rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
          constructor
          · rintro ⟨⟨i', j'⟩ | w, hadj, rfl⟩
            · have hi' : i ≠ i' := (gluedGraph_adj_inl_inl hf_inj n _ (i, j) (i', j')).mp hadj
              rw [hγ_get hadj, gluedColor_inl_inl α β j j' hi']
              have hmem : α.get (i, j) (i', j') (completeEquipartiteGraph_adj.mpr hi') ∈
                  Set.Icc 1 ((k - 1) * n) := by
                rw [← hα_spec (i, j)]
                exact α.mem_incidentColorSet_of_adj (completeEquipartiteGraph_adj.mpr hi')
              rw [Set.mem_Icc] at hmem
              omega
            · rw [hγ_get hadj, gluedColor_inl_inr α β j w hir]
              have hmem : β.get (Sum.inl (⟨i.1, hir⟩, j)) (Sum.inr w) (by simp) ∈
                  Set.Icc 1 (r * n * t) :=
                hβ_spec (⟨i.1, hir⟩, j) ▸
                  β.mem_incidentColorSet_of_adj (u := Sum.inr w) (by simp)
              rw [Set.mem_Icc] at hmem
              omega
          · rintro ⟨hc1, hchi⟩
            by_cases hc_lo : c ≤ (k - 1) * n
            · have hmem : c ∈ α.incidentColorSet (i, j) := by
                rw [hα_spec, Set.mem_Icc]; exact ⟨hc1, hc_lo⟩
              obtain ⟨⟨i', j'⟩, hi', hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
              have hi'_ne : i ≠ i' := (completeEquipartiteGraph_adj.mp hi')
              have hadj : G.Adj (Sum.inl (i, j)) (Sum.inl (i', j')) :=
                (gluedGraph_adj_inl_inl hf_inj n _ (i, j) (i', j')).mpr hi'_ne
              refine ⟨Sum.inl (i', j'), hadj, ?_⟩
              rw [hγ_get hadj, gluedColor_inl_inl α β j j' hi'_ne]
              exact hcol
            · have hmem : c - (k - 1) * n ∈ β.incidentColorSet (Sum.inl (⟨i.1, hir⟩, j)) := by
                rw [hβ_spec, Set.mem_Icc]; omega
              obtain ⟨⟨a, b⟩ | w, hadj_β, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
              · simp at hadj_β
              · have hadj : G.Adj (Sum.inl (i, j)) (Sum.inr w) :=
                  (gluedGraph_adj_inl_inr hf_last n _ (i, j) w).mpr hir
                refine ⟨Sum.inr w, hadj, ?_⟩
                rw [hγ_get hadj, gluedColor_inl_inr α β j w hir]
                have hcol' : β.get (Sum.inl (⟨i.1, hir⟩, j)) (Sum.inr w) (by simp) =
                    c - (k - 1) * n := hcol
                omega
        rw [hinc]
        exact Set.ordConnected_Icc
      · have hinc : γ.incidentColorSet (Sum.inl (i, j)) = Set.Icc 1 ((k - 1) * n) := by
          ext c
          rw [EdgeLabeling.mem_incidentColorSet_iff]
          constructor
          · rintro ⟨⟨i', j'⟩ | w, hadj, rfl⟩
            · have hi' : i ≠ i' := (gluedGraph_adj_inl_inl hf_inj n _ (i, j) (i', j')).mp hadj
              rw [hγ_get hadj, gluedColor_inl_inl α β j j' hi']
              rw [← hα_spec (i, j)]
              exact α.mem_incidentColorSet_of_adj (completeEquipartiteGraph_adj.mpr hi')
            · exact False.elim (hir ((gluedGraph_adj_inl_inr hf_last n _ (i, j) w).mp hadj))
          · intro hc
            rw [← hα_spec (i, j)] at hc
            obtain ⟨⟨i', j'⟩, hi', hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
            have hi'_ne : i ≠ i' := completeEquipartiteGraph_adj.mp hi'
            have hadj : G.Adj (Sum.inl (i, j)) (Sum.inl (i', j')) :=
              (gluedGraph_adj_inl_inl hf_inj n _ (i, j) (i', j')).mpr hi'_ne
            refine ⟨Sum.inl (i', j'), hadj, ?_⟩
            rw [hγ_get hadj, gluedColor_inl_inl α β j j' hi'_ne]
            exact hcol
        rw [hinc]
        exact Set.ordConnected_Icc
    · have hinc : γ.incidentColorSet (Sum.inr w) =
          (· + (k - 1) * n) '' β.incidentColorSet (Sum.inr w) := by
        ext c
        rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image]
        constructor
        · rintro ⟨⟨i', j'⟩ | w', hadj, rfl⟩
          · have hir : i'.1 < r := (gluedGraph_adj_inr_inl hf_last n _ w (i', j')).mp hadj
            rw [hγ_get hadj, gluedColor_inr_inl α β w j' hir]
            exact ⟨β.get (Sum.inr w) (Sum.inl (⟨i'.1, hir⟩, j')) (by simp),
              β.mem_incidentColorSet_of_adj (u := Sum.inl (⟨i'.1, hir⟩, j')) (by simp), rfl⟩
          · exact False.elim (gluedGraph_adj_inr_inr f n _ w w' hadj)
        · rintro ⟨c₀, hc₀, rfl⟩
          obtain ⟨⟨a, b⟩ | w', hadj_β, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc₀
          · have ha : a.1 < r := a.isLt
            let i' : Fin k := ⟨a.1, lt_of_lt_of_le ha hrk⟩
            have hadj : G.Adj (Sum.inr w) (Sum.inl (i', b)) :=
              (gluedGraph_adj_inr_inl hf_last n _ w (i', b)).mpr ha
            refine ⟨Sum.inl (i', b), hadj, ?_⟩
            rw [hγ_get hadj]
            dsimp only [i']
            rw [gluedColor_inr_inl α β w b ha]
            change β.get (Sum.inr w) (Sum.inl (a, b)) (by simp) + (k - 1) * n = c₀ + (k - 1) * n
            rw [hcol]
          · simp at hadj_β
      rw [hinc]
      exact ordConnected_image_add
        (hβ.isIntervalEdgeColoring.ordConnected_incidentColorSet (Sum.inr w)) ((k - 1) * n)
  exact deficiency_eq_zero_of_ordConnected hγ_prop hγ_ord

end Helpers

/-! ### Main theorems -/

section MainTheorems

/-- For positive integers `n, r, t` with `n * r` even, the complete `(r + 1)`-partite graph
`K_{n, ..., n, t * r * n}` has deficiency `0`. -/
theorem theorem_3_3 (n r t : ℕ) (hn : 0 < n) (hr : 0 < r) (ht : 0 < t)
    (heven : Even (n * r)) :
    (completeMultipartiteGraphFin (almostBalancedSizes r n (t * r * n))).deficiency = 0 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
  · obtain ⟨α, hα, _⟩ := lemma_2_2 ht hn
    have hdef0 : (completeBipartiteGraph (Fin n) (Fin (n * t))).deficiency = 0 :=
      deficiency_eq_zero_of_ordConnected hα.isIntervalEdgeColoring.isProperEdgeColoring
        hα.isIntervalEdgeColoring.ordConnected_incidentColorSet
    let part : Fin n ⊕ Fin (n * t) → Fin 2
      | Sum.inl _ => 0
      | Sum.inr _ => 1
    have iso : completeBipartiteGraph (Fin n) (Fin (n * t)) ≃g
        completeMultipartiteGraphFin (almostBalancedSizes 1 n (t * 1 * n)) := by
      refine isoCompleteMultipartiteGraphFin (almostBalancedSizes 1 n (t * 1 * n)) _ part ?_ ?_
      · rintro (u₁ | v₁) (u₂ | v₂) <;> simp [part]
      · refine Fin.lastCases ?_ ?_
        · rw [almostBalancedSizes_last]
          have heq : {v : Fin n ⊕ Fin (n * t) // part v = Fin.last 1} ≃ Fin (n * t) :=
            { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
                | Sum.inl _, hv => False.elim (by simp [part] at hv)
                | Sum.inr y, _ => y
              invFun := fun y ↦ ⟨Sum.inr y, rfl⟩
              left_inv := by
                rintro ⟨x | y, hx⟩
                · simp [part] at hx
                · rfl
              right_inv := fun _ ↦ rfl }
          rw [Fintype.card_congr heq, Fintype.card_fin]
          ring
        · intro i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          rw [almostBalancedSizes_castSucc]
          have heq : {v : Fin n ⊕ Fin (n * t) // part v = (0 : Fin 1).castSucc} ≃ Fin n :=
            { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
                | Sum.inl x, _ => x
                | Sum.inr _, hv => False.elim (by simp [part] at hv)
              invFun := fun x ↦ ⟨Sum.inl x, rfl⟩
              left_inv := by
                rintro ⟨x | y, hx⟩
                · rfl
                · simp [part] at hx
              right_inv := fun _ ↦ rfl }
          rw [Fintype.card_congr heq, Fintype.card_fin]
    rw [← deficiency_congr iso, hdef0]
  · have hr2' : 2 ≤ r := hr2
    have hlast : ∀ i : Fin r, i.castSucc = Fin.last r ↔ ¬ i.1 < r := fun i ↦ by
      simp [Fin.ext_iff, i.isLt, Nat.ne_of_lt i.isLt]
    have hdef0 : (gluedGraph (Fin.castSucc : Fin r → Fin (r + 1)) n (t * r * n)).deficiency = 0 :=
      gluedGraph_deficiency_eq_zero hr hr2' le_rfl hn ht heven Fin.castSucc
        (Fin.castSucc_injective r) hlast
    have iso : gluedGraph (Fin.castSucc : Fin r → Fin (r + 1)) n (t * r * n) ≃g
        completeMultipartiteGraphFin (almostBalancedSizes r n (t * r * n)) := by
      refine isoCompleteMultipartiteGraphFin _ _
        (gluedPart (Fin.castSucc : Fin r → Fin (r + 1)) n (t * r * n))
        (fun _ _ ↦ Iff.rfl) ?_
      refine Fin.lastCases ?_ ?_
      · rw [almostBalancedSizes_last]
        change Fintype.card {v : (Fin r × Fin n) ⊕ Fin (t * r * n) //
            Sum.elim (fun x : Fin r × Fin n ↦ x.1.castSucc)
              (fun _ : Fin (t * r * n) ↦ Fin.last r) v = Fin.last r} = t * r * n
        rw [card_fiber_sum, card_fiber_prod_inj Fin.castSucc (Fin.castSucc_injective r),
          card_fiber_const]
        simp
      · intro i
        rw [almostBalancedSizes_castSucc]
        change Fintype.card {v : (Fin r × Fin n) ⊕ Fin (t * r * n) //
            Sum.elim (fun x : Fin r × Fin n ↦ x.1.castSucc)
              (fun _ : Fin (t * r * n) ↦ Fin.last r) v = i.castSucc} = n
        rw [card_fiber_sum, card_fiber_prod_inj Fin.castSucc (Fin.castSucc_injective r),
          card_fiber_const]
        have hne : Fin.last r ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
        simp [hne]
    rw [← deficiency_congr iso, hdef0]

/-- For positive integers `n, r, t`, the complete `(r + 1)`-partite graph
`K_{n, ..., n, (t * r + 1) * n}` has deficiency `0` if and only if `n * (r + 1)` is even. -/
theorem theorem_3_4 (n r t : ℕ) (hn : 0 < n) (hr : 0 < r) (ht : 0 < t) :
    (completeMultipartiteGraphFin (almostBalancedSizes r n ((t * r + 1) * n))).deficiency = 0 ↔
      Even (n * (r + 1)) := by
  constructor
  · intro hdef
    set p := almostBalancedSizes r n ((t * r + 1) * n)
    set G := completeMultipartiteGraphFin p
    have hsum : ∑ i : Fin (r + 1), p i = n * r + (t * r + 1) * n := by
      rw [Fin.sum_univ_castSucc]
      simp only [p, almostBalancedSizes_castSucc, almostBalancedSizes_last, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hne_bot : G ≠ ⊥ := by
      intro hbot
      let u : Σ i : Fin (r + 1), Fin (p i) :=
        ⟨(⟨0, hr⟩ : Fin r).castSucc, ⟨0, by simp only [p, almostBalancedSizes_castSucc]; exact hn⟩⟩
      let v : Σ i : Fin (r + 1), Fin (p i) :=
        ⟨Fin.last r, ⟨0, by
          simp only [p, almostBalancedSizes_last]
          exact Nat.mul_pos (Nat.succ_pos _) hn⟩⟩
      have hadj : G.Adj u v := by
        rw [completeMultipartiteGraphFin_adj]
        exact Fin.castSucc_ne_last _
      rw [hbot] at hadj
      exact hadj
    have hIC : G.IsIntervalColorable :=
      (deficiency_eq_zero_iff_isIntervalColorable_of_ne_bot hne_bot).mp hdef
    by_contra hnot_even
    set d := n * r
    have hd_pos : 0 < d := Nat.mul_pos hn hr
    have hdeg : ∀ v : Σ i : Fin (r + 1), Fin (p i), d ∣ G.degree v := by
      intro ⟨i, x⟩
      rw [degree_completeMultipartiteGraphFin, hsum]
      refine Fin.lastCases (motive := fun j ↦ d ∣ n * r + (t * r + 1) * n - p j) ?_ ?_ i
      · simp only [p, almostBalancedSizes_last]
        rw [Nat.add_sub_cancel]
      · intro j
        simp only [p, almostBalancedSizes_castSucc]
        have hcalc : n * r + (t * r + 1) * n - n = d * (t + 1) := by
          have h1 : n * r + (t * r + 1) * n = n * r * (t + 1) + n := by ring
          rw [h1, Nat.add_sub_cancel]
        rw [hcalc]
        exact dvd_mul_right d (t + 1)
    have hedges : 2 * G.edgeFinset.card = d * (2 * t * r * n + n * (r + 1)) := by
      rw [twice_card_edgeFinset_completeMultipartiteGraphFin, Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin r, p i.castSucc * ((∑ j : Fin (r + 1), p j) - p i.castSucc) =
          r * (n * (n * r * (t + 1))) := by
        have hterm : ∀ i : Fin r,
            p i.castSucc * ((∑ j : Fin (r + 1), p j) - p i.castSucc) =
              n * (n * r * (t + 1)) := by
          intro i
          rw [hsum]
          simp only [p, almostBalancedSizes_castSucc]
          have hcalc : n * r + (t * r + 1) * n = n * r * (t + 1) + n := by ring
          rw [hcalc, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      have h2 : p (Fin.last r) * ((∑ j : Fin (r + 1), p j) - p (Fin.last r)) =
          (t * r + 1) * n * (n * r) := by
        rw [hsum]
        simp only [p, almostBalancedSizes_last, Nat.add_sub_cancel]
        dsimp only [d]
      rw [h1, h2]
      dsimp only [d]
      ring
    have hnot_dvd : ¬ d ∣ G.edgeFinset.card := by
      rintro ⟨k, hk⟩
      have heq : d * (2 * k) = d * (2 * t * r * n + n * (r + 1)) := by
        calc
          d * (2 * k) = 2 * (d * k) := by ring
          _ = 2 * G.edgeFinset.card := by rw [hk]
          _ = d * (2 * t * r * n + n * (r + 1)) := hedges
      have hmul : 2 * k = 2 * (t * r * n) + n * (r + 1) := by
        have hmul0 := Nat.eq_of_mul_eq_mul_left hd_pos heq
        rw [show 2 * t * r * n = 2 * (t * r * n) by ring] at hmul0
        exact hmul0
      exact hnot_even ⟨k - t * r * n, by omega⟩
    exact theorem_2_5 G d hdeg hnot_dvd hIC
  · intro heven
    have hr1 : 2 ≤ r + 1 := by omega
    have hlast : ∀ i : Fin (r + 1), (id : Fin (r + 1) → Fin (r + 1)) i = Fin.last r ↔ ¬ i.1 < r :=
      fun i ↦ by
        simp only [id_eq, Fin.ext_iff, Fin.val_last]
        have := i.isLt
        omega
    have hdef0 :
        (gluedGraph (id : Fin (r + 1) → Fin (r + 1)) n (t * r * n)).deficiency = 0 :=
      gluedGraph_deficiency_eq_zero hr hr1 (Nat.le_succ r) hn ht heven id Function.injective_id
        hlast
    have iso : gluedGraph (id : Fin (r + 1) → Fin (r + 1)) n (t * r * n) ≃g
        completeMultipartiteGraphFin (almostBalancedSizes r n ((t * r + 1) * n)) := by
      refine isoCompleteMultipartiteGraphFin _ _
        (gluedPart (id : Fin (r + 1) → Fin (r + 1)) n (t * r * n))
        (fun _ _ ↦ Iff.rfl) ?_
      refine Fin.lastCases ?_ ?_
      · rw [almostBalancedSizes_last]
        change Fintype.card {v : (Fin (r + 1) × Fin n) ⊕ Fin (t * r * n) //
            Sum.elim (fun x : Fin (r + 1) × Fin n ↦ id x.1)
              (fun _ : Fin (t * r * n) ↦ Fin.last r) v = Fin.last r} = (t * r + 1) * n
        rw [card_fiber_sum, card_fiber_prod_inj id Function.injective_id, card_fiber_const]
        have hyes : ∃ i : Fin (r + 1), id i = Fin.last r := ⟨Fin.last r, rfl⟩
        simp only [hyes, ↓reduceIte]
        ring
      · intro i
        rw [almostBalancedSizes_castSucc]
        change Fintype.card {v : (Fin (r + 1) × Fin n) ⊕ Fin (t * r * n) //
            Sum.elim (fun x : Fin (r + 1) × Fin n ↦ id x.1)
              (fun _ : Fin (t * r * n) ↦ Fin.last r) v = i.castSucc} = n
        rw [card_fiber_sum, card_fiber_prod_inj id Function.injective_id, card_fiber_const]
        have hne : Fin.last r ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
        simp [hne]
    rw [← deficiency_congr iso, hdef0]

end MainTheorems

end Papers.arxiv_1912_01546
