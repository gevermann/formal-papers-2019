module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Hompe, "Proof of the
   Caccetta–Häggkvist conjecture for digraphs with small independence number", arXiv:1908.02902,
   https://arxiv.org/abs/1908.02902, DOI: https://doi.org/10.1016/j.disc.2020.112125. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02902.Basic

/-!
# Statement Discrepancy Counterexample for `\label{lemma2}`

Formalizes a compiling Lean 4 counterexample for the bound-variable shadowing discrepancy in
`main.tex` (`arXiv:1908.02902`), Section 2, `\label{lemma2}`
(line 96):

```latex
For odd 1 \le i \le p, let S_i be the subgraph of G induced by the vertex set
V(G) \setminus (N_1^+(v) \cup \{v\} \cup (\bigcup_{i=1}^p N_i^-(v))).
```

Because `i` is used both as the outer parameter and as the bound index `i = 1, ..., p` of the
union, the literal vertex set equals `layerCompl D v p` independently of `i`. On the directed
`7`-cycle `Fin 7` (`u → u + 1`) with `v = 0`, `d = 1`, `α = 3`, `egirth = 7 ≥ 6`, `p = 3`, and
`i = 1`, we have `S_lit = {2, 3}`, neither element of which satisfies `N_1^+(u) ⊆ N_1^-(0) = {6}`.
Replacing `\bigcup_{i=1}^p N_i^-(v)` by `\bigcup_{j=1}^i N_j^-(v)` yields `layerCompl D v i`,
which is proved in `Papers.«arxiv-1908.02902».LayerLemma`.

## Main declarations

- `Papers.«arxiv-1908.02902».erratum_lemma2_literal_counterexample`

## Source correspondence

- `main.tex` (`arXiv:1908.02902`, `\label{lemma2}`, line 96):
  `erratum_lemma2_literal_counterexample`.

## Formalization notes

Documents and refutes the literal bound-variable shadowing formula in `\label{lemma2}` on `Fin 7`.
-/

public section

namespace Papers.arxiv_1908_02902

open Digraph Finset

private lemma c7_walk_mod {u w : Fin 7}
    (p : TauCeti.ArrowWalk (⟨fun a b : Fin 7 ↦ b = a + 1⟩ : Digraph (Fin 7)).AdjHom u w) :
    w.val = (u.val + p.length) % 7 := by
  induction p with
  | nil => exact (Nat.mod_eq_of_lt u.isLt).symm
  | @cons x y q e ih =>
    have hy : y = x + 1 := e.down
    have h1 : (1 : Fin 7).val = 1 := rfl
    have hy_val : y.val = (x.val + 1) % 7 := by rw [hy, Fin.val_add, h1]
    change y.val = (u.val + (TauCeti.ArrowWalk.length q + 1)) % 7
    rw [hy_val, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- **Compiling erratum counterexample for literal `\label{lemma2}`**: on the directed `7`-cycle
`D : Digraph (Fin 7)` (`u → u + 1`), all remaining hypotheses of `\label{lemma2}` hold with
`d = 1`, `v = 0`, `D.indepNum = 3`, `D.egirth = 7 ≥ 2 * D.indepNum`, `p = 2 * D.indepNum - 3 = 3`,
and odd `i = 1`, yet no vertex `u` of the literal vertex set
`(insert v (D.distLayer v 1 ∪ ⋃ j ∈ Finset.Icc 1 p, D.reverse.distLayer v j))ᶜ` satisfies
`D.outNeighborSet u ⊆ D.reverse.distLayer v 1` (or `D.distLayer u 1 ⊆ D.reverse.distLayer v 1`).
-/
theorem erratum_lemma2_literal_counterexample :
    ∃ (D : Digraph (Fin 7)) (v : Fin 7),
      D.IsLoopless ∧
      D.minOutDegree = 1 ∧
      D.outDegree v = 1 ∧
      D.indepNum = 3 ∧
      2 * D.indepNum ≤ D.egirth ∧
      let p : ℕ := 2 * D.indepNum - 3
      let i : ℕ := 1
      let S_lit : Set (Fin 7) :=
        (insert v (D.distLayer v 1 ∪ ⋃ j ∈ Finset.Icc 1 p, D.reverse.distLayer v j))ᶜ
      Odd i ∧ 1 ≤ i ∧ i ≤ p ∧
        (¬ ∃ u ∈ S_lit, D.outNeighborSet u ⊆ D.reverse.distLayer v i) ∧
        (¬ ∃ u ∈ S_lit, D.distLayer u 1 ⊆ D.reverse.distLayer v i) := by
  let D : Digraph (Fin 7) := ⟨fun u v ↦ v = u + 1⟩
  have hloop : D.IsLoopless := fun u ↦ by fin_cases u <;> decide
  have hall_deg : ∀ u : Fin 7, D.outDegree u = 1 := fun u ↦ by
    rw [outDegree_eq_card_filter]
    fin_cases u <;> decide
  have hd_min : D.minOutDegree = 1 :=
    le_antisymm ((D.minOutDegree_le 0).trans_eq (hall_deg 0))
      (le_minOutDegree_iff.mpr fun u ↦ (hall_deg u).ge)
  have hα : D.indepNum = 3 := by
    refine le_antisymm (indepNum_le_iff.mpr fun s hs ↦ ?_) ?_
    · rw [isSimpleIndepSet_iff] at hs
      have hstep : ∀ a : Fin 7,
          (if a ∈ s then 1 else 0) + (if a + 1 ∈ s then 1 else 0) ≤ 1 := by
        intro a
        by_cases ha : a ∈ s <;> by_cases ha1 : a + 1 ∈ s
        · have hne : a ≠ a + 1 := by fin_cases a <;> decide
          exact (hs ha ha1 hne rfl).elim
        · simp [ha, ha1]
        · simp [ha, ha1]
        · simp [ha, ha1]
      have hsum : ∑ a : Fin 7, ((if a ∈ s then 1 else 0) + (if a + 1 ∈ s then 1 else 0)) ≤ 7 :=
        (Finset.sum_le_sum fun a _ ↦ hstep a).trans_eq (by decide)
      have htwice :
          ∑ a : Fin 7, ((if a ∈ s then 1 else 0) + (if a + 1 ∈ s then 1 else 0)) = 2 * #s := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ a : Fin 7, if a ∈ s then 1 else 0) = #s := by simp
        have h2 : (∑ a : Fin 7, if a + 1 ∈ s then 1 else 0) = #s :=
          (Fintype.sum_equiv (Equiv.addRight (1 : Fin 7))
            (fun a ↦ if a + 1 ∈ s then 1 else 0)
            (fun a ↦ if a ∈ s then 1 else 0) fun _ ↦ rfl).trans h1
        rw [h1, h2, two_mul]
      omega
    · have h024 : D.IsSimpleIndepSet (({0, 2, 4} : Finset (Fin 7)) : Set (Fin 7)) := by
        rw [isSimpleIndepSet_iff]
        intro a ha b hb hne hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          exact absurd hab (by decide)
      simpa using h024.card_le_indepNum
  have heg : 2 * D.indepNum ≤ D.egirth := by
    rw [hα]
    refine le_egirth_iff.mpr fun u c hc ↦ ?_
    have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
    have hu_lt := u.isLt
    have hmod := c7_walk_mod c
    exact_mod_cast show 6 ≤ c.length by omega
  refine ⟨D, 0, hloop, hd_min, hall_deg 0, hα, heg, ?_⟩
  dsimp only
  have h1_layer : (1 : Fin 7) ∈ D.distLayer 0 1 := by
    rw [mem_distLayer_iff, Nat.cast_one, hloop.edist_eq_one_iff_adj]
    rfl
  have h6_layer : (6 : Fin 7) ∈ D.reverse.distLayer 0 1 := by
    rw [mem_distLayer_iff, edist_reverse, Nat.cast_one, hloop.edist_eq_one_iff_adj]
    rfl
  have h5_layer : (5 : Fin 7) ∈ D.reverse.distLayer 0 2 := by
    rw [mem_distLayer_iff, edist_reverse]
    refine le_antisymm ?_ ?_
    · exact (D.edist_le_length
        (((TauCeti.ArrowWalk.nil (5 : Fin 7)).cons ⟨(rfl : D.Adj 5 6)⟩).cons
          ⟨(rfl : D.Adj 6 0)⟩)).trans_eq rfl
    · by_contra hlt
      have hle : D.edist 5 0 ≤ 1 := Order.le_of_lt_add_one (lt_of_not_ge hlt)
      obtain ⟨q, hq⟩ := edist_le_iff_exists_arrowWalk.mp hle
      have hmod := c7_walk_mod q
      have h0 : (0 : Fin 7).val = 0 := rfl
      have h5 : (5 : Fin 7).val = 5 := rfl
      rw [h0, h5] at hmod
      omega
  have h4_layer : (4 : Fin 7) ∈ D.reverse.distLayer 0 3 := by
    rw [mem_distLayer_iff, edist_reverse]
    refine le_antisymm ?_ ?_
    · exact (D.edist_le_length
        ((((TauCeti.ArrowWalk.nil (4 : Fin 7)).cons ⟨(rfl : D.Adj 4 5)⟩).cons
          ⟨(rfl : D.Adj 5 6)⟩).cons ⟨(rfl : D.Adj 6 0)⟩)).trans_eq rfl
    · by_contra hlt
      have hle : D.edist 4 0 ≤ (2 : ℕ) := Order.le_of_lt_add_one (lt_of_not_ge hlt)
      obtain ⟨q, hq⟩ := edist_le_iff_exists_arrowWalk.mp hle
      have hmod := c7_walk_mod q
      have h0 : (0 : Fin 7).val = 0 := rfl
      have h4 : (4 : Fin 7).val = 4 := rfl
      have hq2 : q.length ≤ 2 := hq
      have hlt7 : 4 + q.length < 7 := by omega
      rw [h0, h4, Nat.mod_eq_of_lt hlt7] at hmod
      omega
  have hp_eq : 2 * D.indepNum - 3 = 3 := by rw [hα]
  have hS_sub :
      ∀ u ∈ (insert (0 : Fin 7) (D.distLayer 0 1 ∪
          ⋃ j ∈ Finset.Icc 1 (2 * D.indepNum - 3), D.reverse.distLayer 0 j))ᶜ,
        u = 2 ∨ u = 3 := by
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_union,
      Set.mem_iUnion, Finset.mem_Icc] at hu
    push Not at hu
    rcases hu with ⟨hu0, hu1, hu_rev⟩
    fin_cases u
    · exact (hu0 rfl).elim
    · exact (hu1 h1_layer).elim
    · exact .inl rfl
    · exact .inr rfl
    · exact (hu_rev 3 ⟨by omega, by omega⟩ h4_layer).elim
    · exact (hu_rev 2 ⟨by omega, by omega⟩ h5_layer).elim
    · exact (hu_rev 1 ⟨by omega, by omega⟩ h6_layer).elim
  have hno_out : ∀ u ∈ (insert (0 : Fin 7) (D.distLayer 0 1 ∪
      ⋃ j ∈ Finset.Icc 1 (2 * D.indepNum - 3), D.reverse.distLayer 0 j))ᶜ,
      ¬ (D.outNeighborSet u ⊆ D.reverse.distLayer 0 1) := by
    intro u hu hsub
    rcases hS_sub u hu with rfl | rfl
    · have h3 := hsub (by rfl : (3 : Fin 7) ∈ D.outNeighborSet 2)
      rw [mem_distLayer_iff, edist_reverse, Nat.cast_one, hloop.edist_eq_one_iff_adj] at h3
      exact absurd h3 (by decide)
    · have h4 := hsub (by rfl : (4 : Fin 7) ∈ D.outNeighborSet 3)
      rw [mem_distLayer_iff, edist_reverse, Nat.cast_one, hloop.edist_eq_one_iff_adj] at h4
      exact absurd h4 (by decide)
  refine ⟨by decide, le_rfl, by rw [hp_eq]; omega, fun ⟨u, hu, hsub⟩ ↦ hno_out u hu hsub, ?_⟩
  rintro ⟨u, hu, hsub⟩
  refine hno_out u hu fun w hw ↦ hsub ?_
  rw [mem_distLayer_iff, Nat.cast_one, hloop.edist_eq_one_iff_adj]
  exact hw

end Papers.arxiv_1908_02902
