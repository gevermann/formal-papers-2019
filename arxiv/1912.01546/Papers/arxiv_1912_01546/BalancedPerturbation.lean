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

import Papers.arxiv_1912_01546.BalancedColorings
import Papers.arxiv_1912_01546.BalancedExtensions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deficiency Bounds for Nearly Balanced Complete Multipartite Graphs

This module formalizes Section 3 (Theorems 3.5, 3.6, and 3.7) of Davtyan--Minasyan--Petrosyan
(*On the deficiency of complete multipartite graphs*, `arXiv:1912.01546v1`), establishing tight
deficiency bounds for complete `(r + 1)`-partite graphs obtained from balanced complete
multipartite graphs `K_{n, ..., n}` by adding one or two vertices, using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01546.theorem_3_5`: for `0 < n`, `0 < r`, and `Even (n * (r + 1))`,
  `n * (r - 1) / 2 ≤ def(K_{n, ..., n, n + 1}) ≤ n * (r - 1) / 2 + 1`.
- `Papers.arxiv_1912_01546.theorem_3_6`: for `0 < n`, `0 < r`, and `Even (n * (r + 1))`,
  `def(K_{n, ..., n, n + 2}) ≤ n * r + 2`.
- `Papers.arxiv_1912_01546.theorem_3_7`: for `0 < n`, `0 < r`, and `Odd r`,
  `def(K_{n, ..., n, n + 1, n + 1}) ≤ n * (r - 1)`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1912_01546

/-! ### Graph isomorphisms to `completeMultipartiteGraphFin` -/

section GraphIsos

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
  change (equiv u).1 ≠ (equiv v).1 ↔ G.Adj u v
  exact (hadj u v).symm

private theorem card_fiber_option {X β : Type*} [Fintype X] [DecidableEq β]
    (f : X → β) (q₀ q : β) :
    Fintype.card {v : Option X // Option.elim v q₀ f = q} =
      Fintype.card {x : X // f x = q} + if q₀ = q then 1 else 0 := by
  classical
  let e : {v : Option X // Option.elim v q₀ f = q} ≃
      {x : X // f x = q} ⊕ {u : Unit // q₀ = q} :=
    { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | none, hv => Sum.inr ⟨(), hv⟩
        | some x, hv => Sum.inl ⟨x, hv⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨x, hx⟩ => ⟨some x, hx⟩
        | Sum.inr ⟨(), hq⟩ => ⟨none, hq⟩
      left_inv := by rintro ⟨_ | x, _⟩ <;> rfl
      right_inv := by rintro (⟨x, _⟩ | ⟨⟨⟩, _⟩) <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_subtype]
  split_ifs with h
  · simp [h]
  · simp [h]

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

private def pairToFinTwoMul (k : ℕ) : Fin k × Bool ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.1 + p.2.toNat, by
    have hi := p.1.isLt
    cases p.2
    · simp [hi]
    · simp; omega⟩
  invFun x := (⟨x.1 / 2, by have := x.isLt; omega⟩, decide (x.1 % 2 = 1))
  left_inv := by
    rintro ⟨⟨i, hi⟩, b⟩
    cases b
    · ext <;> simp
    · ext
      · simp; omega
      · simp
  right_inv := by
    rintro ⟨x, hx⟩
    ext
    by_cases h : x % 2 = 1 <;> simp [h] <;> omega

private theorem pairToFinTwoMul_val_eq_last_iff {k : ℕ} (hk : 0 < k) (i : Fin k) (b : Bool) :
    (pairToFinTwoMul k (i, b)).1 = 2 * k - 1 ↔ ¬ (b = false ∨ i.1 < k - 1) := by
  have hi := i.isLt
  cases b <;> simp [pairToFinTwoMul] <;> omega

private theorem card_fiber_prod_equiv {W : Type*} [Fintype W] {M n : ℕ}
    (e : W ≃ Fin M) (q : Fin M) :
    Fintype.card {x : W × Fin n // e x.1 = q} = n := by
  let φ : {x : W × Fin n // e x.1 = q} ≃ Fin n :=
    { toFun := fun ⟨⟨_, j⟩, _⟩ ↦ j
      invFun := fun j ↦ ⟨(e.symm q, j), e.apply_symm_apply q⟩
      left_inv := by
        rintro ⟨⟨w, j⟩, hw⟩
        apply Subtype.ext
        exact Prod.ext (e.injective (by simp [hw])) rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr φ, Fintype.card_fin]

private noncomputable def isoAddOneOdd {k n : ℕ} (hk : 0 < k) :
    addOneGraph (blowup (⊤ : SimpleGraph (Fin k × Bool)) n) (k - 1) ≃g
      completeMultipartiteGraphFin (almostBalancedSizes (2 * k - 1) n (n + 1)) := by
  classical
  let e : Fin k × Bool ≃ Fin (2 * k - 1 + 1) :=
    (pairToFinTwoMul k).trans (finCongr (by omega))
  let basePart : (Fin k × Bool) × Fin n → Fin (2 * k - 1 + 1) := fun x ↦ e x.1
  let part : Option ((Fin k × Bool) × Fin n) → Fin (2 * k - 1 + 1) :=
    fun v ↦ Option.elim v (Fin.last (2 * k - 1)) basePart
  have he_last : ∀ i b, e (i, b) = Fin.last (2 * k - 1) ↔ ¬ (b = false ∨ i.1 < k - 1) := by
    intro i b
    rw [Fin.ext_iff, Fin.val_last]
    exact pairToFinTwoMul_val_eq_last_iff hk i b
  refine isoCompleteMultipartiteGraphFin (almostBalancedSizes (2 * k - 1) n (n + 1)) _ part ?_ ?_
  · rintro (_ | ⟨⟨i₁, b₁⟩, j₁⟩) (_ | ⟨⟨i₂, b₂⟩, j₂⟩)
    · simp [part]
    · simp only [addOneGraph_adj_none_some, part, Option.elim_none, Option.elim_some, basePart]
      rw [ne_comm, ne_eq, he_last, not_not]
    · simp only [addOneGraph_adj_some_none, part, Option.elim_none, Option.elim_some, basePart,
        ne_eq]
      rw [he_last, not_not]
    · simp only [addOneGraph_adj_some_some, blowup_adj, top_adj, part, Option.elim_some, basePart,
        ne_eq, e.injective.eq_iff]
  · intro q
    rw [card_fiber_option basePart, card_fiber_prod_equiv e]
    refine Fin.lastCases ?_ ?_ q
    · rw [almostBalancedSizes_last]; simp
    · intro q'
      rw [almostBalancedSizes_castSucc]
      simp [(Fin.castSucc_lt_last q').ne']

private noncomputable def isoAddTwoSameOdd {k n : ℕ} (hk : 0 < k) :
    addTwoSameGraph (blowup (⊤ : SimpleGraph (Fin k × Bool)) n) (k - 1) ≃g
      completeMultipartiteGraphFin (almostBalancedSizes (2 * k - 1) n (n + 2)) := by
  classical
  let e : Fin k × Bool ≃ Fin (2 * k - 1 + 1) :=
    (pairToFinTwoMul k).trans (finCongr (by omega))
  let basePart : (Fin k × Bool) × Fin n → Fin (2 * k - 1 + 1) := fun x ↦ e x.1
  let part : (((Fin k × Bool) × Fin n) ⊕ Bool) → Fin (2 * k - 1 + 1) :=
    Sum.elim basePart (fun _ ↦ Fin.last (2 * k - 1))
  have he_last : ∀ i b, e (i, b) = Fin.last (2 * k - 1) ↔ ¬ (b = false ∨ i.1 < k - 1) := by
    intro i b
    rw [Fin.ext_iff, Fin.val_last]
    exact pairToFinTwoMul_val_eq_last_iff hk i b
  refine isoCompleteMultipartiteGraphFin (almostBalancedSizes (2 * k - 1) n (n + 2)) _ part ?_ ?_
  · rintro (⟨⟨i₁, b₁⟩, j₁⟩ | w₁) (⟨⟨i₂, b₂⟩, j₂⟩ | w₂)
    · simp only [addTwoSameGraph_adj_inl_inl, blowup_adj, top_adj, part, Sum.elim_inl, basePart,
        ne_eq, e.injective.eq_iff]
    · simp only [addTwoSameGraph_adj_inl_inr, part, Sum.elim_inl, Sum.elim_inr, basePart, ne_eq]
      rw [he_last, not_not]
    · simp only [addTwoSameGraph_adj_inr_inl, part, Sum.elim_inl, Sum.elim_inr, basePart]
      rw [ne_comm, ne_eq, he_last, not_not]
    · simp [part]
  · intro q
    rw [card_fiber_sum basePart, card_fiber_prod_equiv e]
    refine Fin.lastCases ?_ ?_ q
    · rw [almostBalancedSizes_last]; simp
    · intro q'
      rw [almostBalancedSizes_castSucc]
      simp [(Fin.castSucc_lt_last q').ne']

private noncomputable def isoAddTwoDiffOdd {k n : ℕ} (hk : 0 < k) :
    addTwoDiffGraph (blowup (⊤ : SimpleGraph (Fin k × Bool)) n) ≃g
      completeMultipartiteGraphFin (twoExtraSizes (2 * k - 1) n) := by
  classical
  let e : Fin k × Bool ≃ Fin (2 * k - 1 + 1) :=
    (pairToFinTwoMul k).trans (finCongr (by omega))
  let lastPair (w : Bool) : Fin k × Bool := (⟨k - 1, by omega⟩, w)
  let basePart : (Fin k × Bool) × Fin n → Fin (2 * k - 1 + 1) := fun x ↦ e x.1
  let extPart : Bool → Fin (2 * k - 1 + 1) := fun w ↦ e (lastPair w)
  let part : (((Fin k × Bool) × Fin n) ⊕ Bool) → Fin (2 * k - 1 + 1) := Sum.elim basePart extPart
  refine isoCompleteMultipartiteGraphFin (twoExtraSizes (2 * k - 1) n) _ part ?_ ?_
  · rintro (⟨⟨i₁, b₁⟩, j₁⟩ | w₁) (⟨⟨i₂, b₂⟩, j₂⟩ | w₂)
    · simp only [addTwoDiffGraph_adj_inl_inl, blowup_adj, top_adj, part, Sum.elim_inl, basePart,
        ne_eq, e.injective.eq_iff]
    · simp only [addTwoDiffGraph_adj_inl_inr, part, Sum.elim_inl, Sum.elim_inr, basePart, extPart,
        ne_eq, e.injective.eq_iff, lastPair, Prod.mk.injEq, Fin.ext_iff]
      have hi₁ := i₁.isLt
      by_cases hbw : b₁ = w₂
      · subst hbw; simp; omega
      · simp [hbw]
    · simp only [addTwoDiffGraph_adj_inr_inl, part, Sum.elim_inl, Sum.elim_inr, basePart, extPart,
        ne_eq, e.injective.eq_iff, lastPair, Prod.mk.injEq, Fin.ext_iff]
      have hi₂ := i₂.isLt
      by_cases hbw : b₂ = w₁
      · subst hbw; simp; omega
      · simp [hbw, Ne.symm hbw]
    · simp only [addTwoDiffGraph_adj_inr_inr, part, Sum.elim_inr, extPart, ne_eq,
        e.injective.eq_iff, lastPair, Prod.mk.injEq, true_and]
  · intro q
    rw [twoExtraSizes_apply, card_fiber_sum basePart extPart, card_fiber_prod_equiv e]
    have hcard_ext : Fintype.card {w : Bool // extPart w = q} =
        if q.1 < 2 * k - 1 - 1 then 0 else 1 := by
      have hiff : ∀ w : Bool, extPart w = q ↔ 2 * (k - 1) + w.toNat = q.1 := fun w ↦ by
        simp [extPart, e, pairToFinTwoMul, lastPair, Fin.ext_iff]
      have hq := q.isLt
      split_ifs with hlt
      · rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
        rw [hiff] at hw
        cases w <;> simp at hw <;> omega
      · rw [Fintype.card_eq_one_iff]
        refine ⟨⟨decide (q.1 = 2 * k - 1), ?_⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩
        · rw [hiff]
          by_cases h : q.1 = 2 * k - 1 <;> simp [h] <;> omega
        · rw [hiff] at hw
          cases w <;> simp at hw ⊢ <;> omega
    rw [hcard_ext]
    split_ifs <;> omega

private noncomputable def isoAddOneEven {r m : ℕ} (hr : 0 < r) :
    addOneGraph (blowup (evenBaseGraph r) m) (r - 1) ≃g
      completeMultipartiteGraphFin (almostBalancedSizes r (2 * m) (2 * m + 1)) := by
  classical
  let basePart : (Fin (r + 1) × Bool) × Fin m → Fin (r + 1) :=
    fun x ↦ evenBasePart hr x.1
  let part : Option ((Fin (r + 1) × Bool) × Fin m) → Fin (r + 1) :=
    fun v ↦ Option.elim v (Fin.last r) basePart
  refine isoCompleteMultipartiteGraphFin (almostBalancedSizes r (2 * m) (2 * m + 1)) _ part ?_ ?_
  · rintro (_ | ⟨⟨i₁, b₁⟩, j₁⟩) (_ | ⟨⟨i₂, b₂⟩, j₂⟩)
    · simp [part]
    · simp only [addOneGraph_adj_none_some, part, Option.elim_none, Option.elim_some, basePart]
      rw [ne_comm, ne_eq, evenBasePart_eq_last_iff hr, not_not]
    · simp only [addOneGraph_adj_some_none, part, Option.elim_none, Option.elim_some, basePart,
        ne_eq]
      rw [evenBasePart_eq_last_iff hr, not_not]
    · simp only [addOneGraph_adj_some_some, blowup_adj, part, Option.elim_some, basePart]
      exact evenBaseGraph_adj_iff hr _ _
  · intro q
    rw [card_fiber_option basePart, card_fiber_evenBasePart hr]
    refine Fin.lastCases ?_ ?_ q
    · rw [almostBalancedSizes_last]; simp
    · intro q'
      rw [almostBalancedSizes_castSucc]
      simp [(Fin.castSucc_lt_last q').ne']

private noncomputable def isoAddTwoSameEven {r m : ℕ} (hr : 0 < r) :
    addTwoSameGraph (blowup (evenBaseGraph r) m) (r - 1) ≃g
      completeMultipartiteGraphFin (almostBalancedSizes r (2 * m) (2 * m + 2)) := by
  classical
  let basePart : (Fin (r + 1) × Bool) × Fin m → Fin (r + 1) :=
    fun x ↦ evenBasePart hr x.1
  let part : (((Fin (r + 1) × Bool) × Fin m) ⊕ Bool) → Fin (r + 1) :=
    Sum.elim basePart (fun _ ↦ Fin.last r)
  refine isoCompleteMultipartiteGraphFin (almostBalancedSizes r (2 * m) (2 * m + 2)) _ part ?_ ?_
  · rintro (⟨⟨i₁, b₁⟩, j₁⟩ | w₁) (⟨⟨i₂, b₂⟩, j₂⟩ | w₂)
    · simp only [addTwoSameGraph_adj_inl_inl, blowup_adj, part, Sum.elim_inl, basePart]
      exact evenBaseGraph_adj_iff hr _ _
    · simp only [addTwoSameGraph_adj_inl_inr, part, Sum.elim_inl, Sum.elim_inr, basePart, ne_eq]
      rw [evenBasePart_eq_last_iff hr, not_not]
    · simp only [addTwoSameGraph_adj_inr_inl, part, Sum.elim_inl, Sum.elim_inr, basePart]
      rw [ne_comm, ne_eq, evenBasePart_eq_last_iff hr, not_not]
    · simp [part]
  · intro q
    rw [card_fiber_sum basePart, card_fiber_evenBasePart hr]
    refine Fin.lastCases ?_ ?_ q
    · rw [almostBalancedSizes_last]; simp
    · intro q'
      rw [almostBalancedSizes_castSucc]
      simp [(Fin.castSucc_lt_last q').ne']

end GraphIsos

/-! ### Main theorems -/

section MainTheorems

private theorem theorem_3_5_lower (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (heven : Even (n * (r + 1))) :
    n * (r - 1) / 2 ≤
      (completeMultipartiteGraphFin (almostBalancedSizes r n (n + 1))).deficiency := by
  let G := completeMultipartiteGraphFin (almostBalancedSizes r n (n + 1))
  have hsum : ∑ i : Fin (r + 1), almostBalancedSizes r n (n + 1) i = n * (r + 1) + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [almostBalancedSizes_castSucc, almostBalancedSizes_last, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hcard : Fintype.card (Σ i : Fin (r + 1), Fin (almostBalancedSizes r n (n + 1) i)) =
      n * (r + 1) + 1 := by
    rw [card_completeMultipartiteGraphFin, hsum]
  have hodd : Odd (Fintype.card (Σ i : Fin (r + 1), Fin (almostBalancedSizes r n (n + 1) i))) := by
    rw [hcard]
    obtain ⟨t, ht⟩ := heven
    exact ⟨t, by omega⟩
  have hpos : ∀ i : Fin (r + 1), 0 < almostBalancedSizes r n (n + 1) i := by
    refine Fin.lastCases ?_ ?_
    · rw [almostBalancedSizes_last]; omega
    · intro i; rw [almostBalancedSizes_castSucc]; exact hn
  have hmin : ∀ i : Fin (r + 1),
      almostBalancedSizes r n (n + 1) (⟨0, hr⟩ : Fin r).castSucc ≤
        almostBalancedSizes r n (n + 1) i := by
    rw [almostBalancedSizes_castSucc]
    refine Fin.lastCases ?_ ?_
    · rw [almostBalancedSizes_last]; omega
    · intro i; rw [almostBalancedSizes_castSucc]
  have hmax : G.maxDegree = n * r + 1 := by
    rw [maxDegree_completeMultipartiteGraphFin _ hpos (⟨0, hr⟩ : Fin r).castSucc hmin,
      hsum, almostBalancedSizes_castSucc]
    have : n * (r + 1) = n * r + n := by ring
    omega
  have hedges : 2 * G.edgeFinset.card = r * (n * (n * r + 1)) + (n + 1) * (n * r) := by
    rw [twice_card_edgeFinset_completeMultipartiteGraphFin, Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin r, almostBalancedSizes r n (n + 1) i.castSucc *
        ((∑ j : Fin (r + 1), almostBalancedSizes r n (n + 1) j) -
          almostBalancedSizes r n (n + 1) i.castSucc) = r * (n * (n * r + 1)) := by
      have hterm : ∀ i : Fin r, almostBalancedSizes r n (n + 1) i.castSucc *
          ((∑ j : Fin (r + 1), almostBalancedSizes r n (n + 1) j) -
            almostBalancedSizes r n (n + 1) i.castSucc) = n * (n * r + 1) := by
        intro i
        rw [hsum, almostBalancedSizes_castSucc]
        have : n * (r + 1) = n * r + n := by ring
        rw [show n * (r + 1) + 1 - n = n * r + 1 by omega]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have h2 : almostBalancedSizes r n (n + 1) (Fin.last r) *
        ((∑ j : Fin (r + 1), almostBalancedSizes r n (n + 1) j) -
          almostBalancedSizes r n (n + 1) (Fin.last r)) = (n + 1) * (n * r) := by
      rw [hsum, almostBalancedSizes_last]
      have : n * (r + 1) = n * r + n := by ring
      rw [show n * (r + 1) + 1 - (n + 1) = n * r by omega]
    rw [h1, h2]
  have hlb := odd_card_deficiency_lower_bound G hodd
  rw [hcard, hmax, hedges] at hlb
  have hdiff :
      r * (n * (n * r + 1)) + (n + 1) * (n * r) =
        n * (r + 1) * (n * r + 1) + n * (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
    rw [show r' + 1 - 1 = r' by omega]; ring
  rw [show n * (r + 1) + 1 - 1 = n * (r + 1) by omega, hdiff] at hlb
  change n * (r - 1) / 2 ≤ G.deficiency
  omega

/-- For any positive integers `n` and `r` with `Even (n * (r + 1))`, the deficiency of the
complete `(r + 1)`-partite graph `K_{n, ..., n, n + 1}` satisfies
`n * (r - 1) / 2 ≤ def(K_{n, ..., n, n + 1}) ≤ n * (r - 1) / 2 + 1`. -/
theorem theorem_3_5 (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (heven : Even (n * (r + 1))) :
    n * (r - 1) / 2 ≤
      (completeMultipartiteGraphFin (almostBalancedSizes r n (n + 1))).deficiency ∧
    (completeMultipartiteGraphFin (almostBalancedSizes r n (n + 1))).deficiency ≤
      n * (r - 1) / 2 + 1 := by
  refine ⟨theorem_3_5_lower n r hn hr heven, ?_⟩
  rcases Nat.even_mul.mp heven with ⟨m, hm⟩ | ⟨k, hk⟩
  · have hm_pos : 0 < m := by omega
    have hn_eq : n = 2 * m := by omega
    subst hn_eq
    obtain ⟨γ, hγ, hspec⟩ := exists_evenSize_balanced_coloring hr hm_pos
    have hle := deficiency_addOneGraph_le (r - 1) hm_pos (Nat.succ_pos r) (by omega) (by omega)
      _ γ hγ hspec
    rw [← deficiency_congr (isoAddOneEven hr)]
    have hcalc : (2 * r - (r + 1)) * m = 2 * m * (r - 1) / 2 := by
      have h1 : 2 * r - (r + 1) = r - 1 := by omega
      have h2 : 2 * m * (r - 1) = 2 * ((r - 1) * m) := by ring
      rw [h1, h2, Nat.mul_div_cancel_left _ Nat.two_pos]
    rw [hcalc] at hle
    exact hle
  · have hk_pos : 0 < k := by omega
    have hr_eq : r = 2 * k - 1 := by omega
    subst hr_eq
    obtain ⟨α, hα, hspec⟩ := exists_oddPart_balanced_coloring hk_pos hn
    have hle := deficiency_addOneGraph_le (k - 1) hn hk_pos (by omega) (by omega) _ α hα hspec
    rw [← deficiency_congr (isoAddOneOdd hk_pos)]
    have hcalc : (2 * k - 1 - k) * n = n * (2 * k - 1 - 1) / 2 := by
      have h1 : 2 * k - 1 - k = k - 1 := by omega
      have h2 : n * (2 * k - 1 - 1) = 2 * ((k - 1) * n) := by
        rw [show 2 * k - 1 - 1 = 2 * (k - 1) by omega]; ring
      rw [h1, h2, Nat.mul_div_cancel_left _ Nat.two_pos]
    rw [hcalc] at hle
    exact hle

/-- For any positive integers `n` and `r` with `Even (n * (r + 1))`, the deficiency of the
complete `(r + 1)`-partite graph `K_{n, ..., n, n + 2}` is at most `n * r + 2`. -/
theorem theorem_3_6 (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (heven : Even (n * (r + 1))) :
    (completeMultipartiteGraphFin (almostBalancedSizes r n (n + 2))).deficiency ≤ n * r + 2 := by
  rcases Nat.even_mul.mp heven with ⟨m, hm⟩ | ⟨k, hk⟩
  · have hm_pos : 0 < m := by omega
    have hn_eq : n = 2 * m := by omega
    subst hn_eq
    obtain ⟨γ, hγ, hspec⟩ := exists_evenSize_balanced_coloring hr hm_pos
    have hle := deficiency_addTwoSameGraph_le (r - 1) hm_pos (Nat.succ_pos r) (by omega)
      (by omega) _ γ hγ hspec
    rw [← deficiency_congr (isoAddTwoSameEven hr)]
    have hcalc : (2 * (2 * r) - (r + 1) - (r - 1)) * m = 2 * m * r := by
      rw [show 2 * (2 * r) - (r + 1) - (r - 1) = 2 * r by omega]; ring
    rw [hcalc] at hle
    exact hle
  · have hk_pos : 0 < k := by omega
    have hr_eq : r = 2 * k - 1 := by omega
    subst hr_eq
    obtain ⟨α, hα, hspec⟩ := exists_oddPart_balanced_coloring hk_pos hn
    have hle := deficiency_addTwoSameGraph_le (k - 1) hn hk_pos (by omega) (by omega)
      _ α hα hspec
    rw [← deficiency_congr (isoAddTwoSameOdd hk_pos)]
    have hcalc : (2 * (2 * k - 1) - k - (k - 1)) * n = n * (2 * k - 1) := by
      rw [show 2 * (2 * k - 1) - k - (k - 1) = 2 * k - 1 by omega, Nat.mul_comm]
    rw [hcalc] at hle
    exact hle

/-- For any positive integers `n` and `r` with `Odd r`, the deficiency of the complete
`(r + 1)`-partite graph `K_{n, ..., n, n + 1, n + 1}` is at most `n * (r - 1)`. -/
theorem theorem_3_7 (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (hodd : Odd r) :
    (completeMultipartiteGraphFin (twoExtraSizes r n)).deficiency ≤ n * (r - 1) := by
  obtain ⟨t, ht⟩ := hodd
  let k := t + 1
  have hk_pos : 0 < k := Nat.succ_pos t
  have hr_eq : r = 2 * k - 1 := by omega
  subst hr_eq
  obtain ⟨α, hα, hspec⟩ := exists_oddPart_balanced_coloring hk_pos hn
  have hle := deficiency_addTwoDiffGraph_le hk_pos hn _ α hα hspec
  rw [← deficiency_congr (isoAddTwoDiffOdd hk_pos)]
  rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega]
  exact hle

end MainTheorems

end Papers.arxiv_1912_01546
