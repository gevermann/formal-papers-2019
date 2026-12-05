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
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-Extension Deficiency Bounds for `arXiv:1912.01546v1`

This module defines the unified one-vertex and two-vertex graph extension constructions and proves
their deficiency upper bounds from paired-spectrum proper edge colorings, supporting Theorems 3.5,
3.6, and 3.7 of Davtyan--Minasyan--Petrosyan (*On the deficiency of complete multipartite graphs*,
`arXiv:1912.01546v1`), using only standard Lean axioms:

- `addOneGraph` and `deficiency_addOneGraph_le`: one-vertex extension for Theorem 3.5.
- `addTwoSameGraph` and `deficiency_addTwoSameGraph_le`: two-vertex same-part extension for
  Theorem 3.6.
- `addTwoDiffGraph` and `deficiency_addTwoDiffGraph_le`: two-vertex distinct-part extension for
  Theorem 3.7.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1912_01546

/-! ### Private arithmetic helpers -/

section ExtHelpers

private theorem get_symm_eq {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K)
    {u v : V} (huv : G.Adj u v) (hvu : G.Adj v u) : C.get v u hvu = C.get u v huv := by
  rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
  congr 1
  exact Subtype.ext Sym2.eq_swap

private theorem mul_add_inj {m a₁ a₂ b₁ b₂ : ℕ} (h₁ : b₁ < m) (h₂ : b₂ < m)
    (heq : a₁ * m + b₁ = a₂ * m + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ + 1) * m ≤ a₂ * m := Nat.mul_le_mul_right m hlt; nlinarith
    · have : (a₂ + 1) * m ≤ a₁ * m := Nat.mul_le_mul_right m hgt; nlinarith
  exact ⟨ha, by rw [ha] at heq; omega⟩

private theorem extPair_inj {K S m : ℕ} (hKS : K ≤ S)
    {i₁ i₂ : Fin K} {c₁ c₂ : Bool} {j₁ j₂ : Fin m}
    (heq : (if c₁ then i₁.1 * m + j₁.1 + 1 else (S + i₁.1) * m + j₁.1 + 2) =
           (if c₂ then i₂.1 * m + j₂.1 + 1 else (S + i₂.1) * m + j₂.1 + 2)) :
    i₁ = i₂ ∧ c₁ = c₂ ∧ j₁ = j₂ := by
  have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
  have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
  cases c₁ <;> cases c₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
  · obtain ⟨ha, hb⟩ := mul_add_inj (a₁ := S + i₁.1) (a₂ := S + i₂.1) hj₁ hj₂ (by omega)
    exact ⟨Fin.ext (by omega), rfl, Fin.ext hb⟩
  · have h1 : (i₂.1 + 1) * m ≤ S * m := Nat.mul_le_mul_right m (by omega)
    have h2 : S * m ≤ (S + i₁.1) * m := Nat.mul_le_mul_right m (Nat.le_add_right S i₁.1)
    nlinarith
  · have h1 : (i₁.1 + 1) * m ≤ S * m := Nat.mul_le_mul_right m (by omega)
    have h2 : S * m ≤ (S + i₂.1) * m := Nat.mul_le_mul_right m (Nat.le_add_right S i₂.1)
    nlinarith
  · obtain ⟨ha, hb⟩ := mul_add_inj (a₁ := i₁.1) (a₂ := i₂.1) hj₁ hj₂ (by omega)
    exact ⟨Fin.ext ha, rfl, Fin.ext hb⟩

private theorem mem_block_Icc_iff {base L m shift c : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hshift : 1 ≤ shift) :
    c ∈ Set.Icc (base * m + shift) ((base + L) * m + shift - 1) ↔
      ∃ (i : ℕ) (_ : i < L) (j : Fin m), (base + i) * m + j.1 + shift = c := by
  rw [Set.mem_Icc]
  constructor
  · rintro ⟨hlo, hhi⟩
    set t := c - (base * m + shift)
    have hdist : (base + L) * m = base * m + L * m := Nat.add_mul base L m
    have ht_lt : t < L * m := by
      have : 1 ≤ L * m := Nat.mul_pos hL hm
      omega
    have hq : t / m < L := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hrem : t % m < m := Nat.mod_lt t hm
    refine ⟨t / m, hq, ⟨t % m, hrem⟩, ?_⟩
    have hdiv := Nat.div_add_mod t m
    have hmul : (base + t / m) * m = base * m + m * (t / m) := by
      rw [Nat.add_mul, Nat.mul_comm (t / m) m]
    dsimp only
    omega
  · rintro ⟨i, hi, j, rfl⟩
    have hj := j.isLt
    have h1 : base * m ≤ (base + i) * m := Nat.mul_le_mul_right m (Nat.le_add_right base i)
    have h2 : (base + i + 1) * m ≤ (base + L) * m := Nat.mul_le_mul_right m (by omega)
    have hdist : (base + i + 1) * m = (base + i) * m + m := by ring
    omega

end ExtHelpers

/-! ### One-vertex extension (`addOneGraph`) -/

section AddOne

/-- Adding one vertex `none` to a graph `H` on `(Fin K × Bool) × Fin m`, adjacent to all
`some ((i, b), j)` with `b = false ∨ i.1 < L`. -/
def addOneGraph {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m)) (L : ℕ) :
    SimpleGraph (Option ((Fin K × Bool) × Fin m)) where
  Adj
    | none, none => False
    | none, some ((i, b), _) => b = false ∨ i.1 < L
    | some ((i, b), _), none => b = false ∨ i.1 < L
    | some u, some v => H.Adj u v
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact H.loopless.irrefl u h⟩

@[simp]
theorem addOneGraph_adj_none_some {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (L : ℕ) (i : Fin K) (b : Bool) (j : Fin m) :
    (addOneGraph H L).Adj none (some ((i, b), j)) ↔ b = false ∨ i.1 < L := Iff.rfl

@[simp]
theorem addOneGraph_adj_some_none {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (L : ℕ) (i : Fin K) (b : Bool) (j : Fin m) :
    (addOneGraph H L).Adj (some ((i, b), j)) none ↔ b = false ∨ i.1 < L := Iff.rfl

@[simp]
theorem addOneGraph_adj_some_some {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (L : ℕ) (u v : (Fin K × Bool) × Fin m) :
    (addOneGraph H L).Adj (some u) (some v) ↔ H.Adj u v := Iff.rfl

/-- Unified one-vertex extension deficiency bound covering both cases of Theorem 3.5. -/
theorem deficiency_addOneGraph_le {K S m : ℕ} (L : ℕ)
    (hm : 0 < m) (hK : 0 < K) (hLK : L ≤ K) (hKS : K ≤ S)
    (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (α : H.EdgeLabeling ℕ) (hα : H.IsProperEdgeColoring α)
    (hspec : ∀ (i : Fin K) (b : Bool) (j : Fin m),
      α.incidentColorSet ((i, b), j) = Set.Icc (j.1 + 1 + i.1 * m) (j.1 + (S + i.1) * m)) :
    (addOneGraph H L).deficiency ≤ (S - K) * m + 1 := by
  let extColor : (Fin K × Bool) × Fin m → ℕ :=
    fun ((i, b), j) ↦ if !b then i.1 * m + j.1 + 1 else (S + i.1) * m + j.1 + 2
  let β : (addOneGraph H L).EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v h ↦ match u, v, h with
      | none, none, h => False.elim h
      | none, some x, _ => extColor x
      | some x, none, _ => extColor x
      | some x, some y, h => α.get x y h + 1)
    (by
      rintro (_ | x) (_ | y) h
      · exact False.elim h
      · rfl
      · rfl
      · change α.get y x h.symm + 1 = α.get x y h + 1
        rw [get_symm_eq α h h.symm])
  have hβ_prop : (addOneGraph H L).IsProperEdgeColoring β := by
    rw [isProperEdgeColoring_iff_forall_adj]
    rintro (_ | ⟨⟨i, b⟩, j⟩) (_ | ⟨⟨i₁, b₁⟩, j₁⟩) (_ | ⟨⟨i₂, b₂⟩, j₂⟩) h₁ h₂ heq
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · obtain ⟨hi, hb, hj⟩ := extPair_inj hKS heq
      have hb' : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hb ⊢
      exact congrArg some (Prod.ext (Prod.ext hi hb') hj)
    · rfl
    · change extColor ((i, b), j) = α.get ((i, b), j) ((i₂, b₂), j₂) h₂ + 1 at heq
      have hmem := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj h₂)
      dsimp only [extColor] at heq
      cases b <;> simp at heq <;> omega
    · change α.get ((i, b), j) ((i₁, b₁), j₁) h₁ + 1 = extColor ((i, b), j) at heq
      have hmem := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj h₁)
      dsimp only [extColor] at heq
      cases b <;> simp at heq <;> omega
    · have heq' : α.get ((i, b), j) ((i₁, b₁), j₁) h₁ = α.get ((i, b), j) ((i₂, b₂), j₂) h₂ := by
        change α.get _ _ h₁ + 1 = α.get _ _ h₂ + 1 at heq; omega
      exact congrArg some ((isProperEdgeColoring_iff_forall_adj.mp hα) _ _ _ h₁ h₂ heq')
  have hdef_some : ∀ x : (Fin K × Bool) × Fin m, β.vertexDeficiency (some x) = 0 := by
    rintro ⟨⟨i, b⟩, j⟩
    rw [EdgeLabeling.vertexDeficiency_def]
    have hlo_hi : j.1 + 1 + i.1 * m ≤ j.1 + (S + i.1) * m := by
      have : 1 ≤ S * m := Nat.mul_pos (by omega) hm
      have : (S + i.1) * m = S * m + i.1 * m := Nat.add_mul S i.1 m
      omega
    by_cases hadj : b = false ∨ i.1 < L
    · cases b
      · have hinc : β.incidentColorSet (some ((i, false), j)) =
            Set.Icc (j.1 + 1 + i.1 * m) (j.1 + (S + i.1) * m + 1) := by
          ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
          constructor
          · rintro ⟨_ | y, hy, rfl⟩
            · change j.1 + 1 + i.1 * m ≤ i.1 * m + j.1 + 1 ∧
                i.1 * m + j.1 + 1 ≤ j.1 + (S + i.1) * m + 1; omega
            · change j.1 + 1 + i.1 * m ≤ α.get _ y hy + 1 ∧
                α.get _ y hy + 1 ≤ j.1 + (S + i.1) * m + 1
              have hm' := (Set.mem_Icc).mp (hspec i false j ▸ α.mem_incidentColorSet_of_adj hy)
              omega
          · rintro ⟨hc1, hc2⟩
            by_cases heq : c = j.1 + 1 + i.1 * m
            · exact ⟨none, Or.inl rfl, by change i.1 * m + j.1 + 1 = c; omega⟩
            · have hm' : c - 1 ∈ α.incidentColorSet ((i, false), j) := by
                rw [hspec, Set.mem_Icc]; omega
              obtain ⟨y, hy, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hm'
              exact ⟨some y, hy, by change α.get _ y hy + 1 = c; omega⟩
        rw [hinc, setDeficiency_Icc]
      · have hiL : i.1 < L := by simpa using hadj
        have hinc : β.incidentColorSet (some ((i, true), j)) =
            Set.Icc (j.1 + 2 + i.1 * m) (j.1 + (S + i.1) * m + 2) := by
          ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
          constructor
          · rintro ⟨_ | y, hy, rfl⟩
            · change j.1 + 2 + i.1 * m ≤ (S + i.1) * m + j.1 + 2 ∧
                (S + i.1) * m + j.1 + 2 ≤ j.1 + (S + i.1) * m + 2; omega
            · change j.1 + 2 + i.1 * m ≤ α.get _ y hy + 1 ∧
                α.get _ y hy + 1 ≤ j.1 + (S + i.1) * m + 2
              have hm' := (Set.mem_Icc).mp (hspec i true j ▸ α.mem_incidentColorSet_of_adj hy)
              omega
          · rintro ⟨hc1, hc2⟩
            by_cases heq : c = j.1 + (S + i.1) * m + 2
            · exact ⟨none, Or.inr hiL, by change (S + i.1) * m + j.1 + 2 = c; omega⟩
            · have hm' : c - 1 ∈ α.incidentColorSet ((i, true), j) := by
                rw [hspec, Set.mem_Icc]; omega
              obtain ⟨y, hy, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hm'
              exact ⟨some y, hy, by change α.get _ y hy + 1 = c; omega⟩
        rw [hinc, setDeficiency_Icc]
    · have hinc : β.incidentColorSet (some ((i, b), j)) =
          Set.Icc (j.1 + 2 + i.1 * m) (j.1 + (S + i.1) * m + 1) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨_ | y, hy, rfl⟩
          · exact False.elim (hadj hy)
          · change j.1 + 2 + i.1 * m ≤ α.get _ y hy + 1 ∧
              α.get _ y hy + 1 ≤ j.1 + (S + i.1) * m + 1
            have hm' := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj hy)
            omega
        · rintro ⟨hc1, hc2⟩
          have hm' : c - 1 ∈ α.incidentColorSet ((i, b), j) := by rw [hspec, Set.mem_Icc]; omega
          obtain ⟨y, hy, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hm'
          exact ⟨some y, hy, by change α.get _ y hy + 1 = c; omega⟩
      rw [hinc, setDeficiency_Icc]
  have hdef_none : β.vertexDeficiency none ≤ (S - K) * m + 1 := by
    rw [EdgeLabeling.vertexDeficiency_def]
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · have hinc : β.incidentColorSet none = Set.Icc (0 * m + 1) ((0 + K) * m + 1 - 1) := by
        ext c
        rw [EdgeLabeling.mem_incidentColorSet_iff, mem_block_Icc_iff hm hK le_rfl]
        constructor
        · rintro ⟨_ | ⟨⟨i, b⟩, j⟩, hy, rfl⟩
          · exact False.elim hy
          · have hb : b = false := by
              rcases hy with rfl | hlt
              · rfl
              · exact False.elim (Nat.not_lt_zero _ hlt)
            subst hb
            exact ⟨i.1, i.isLt, j, by change (0 + i.1) * m + j.1 + 1 = i.1 * m + j.1 + 1; simp⟩
        · rintro ⟨i, hi, j, rfl⟩
          exact ⟨some ((⟨i, hi⟩, false), j), Or.inl rfl,
            by change i * m + j.1 + 1 = (0 + i) * m + j.1 + 1; simp⟩
      rw [hinc, setDeficiency_Icc]
      exact Nat.zero_le _
    · have hinc : β.incidentColorSet none =
          Set.Icc (0 * m + 1) ((0 + K) * m + 1 - 1) ∪
            Set.Icc (S * m + 2) ((S + L) * m + 2 - 1) := by
        ext c
        rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_union,
          mem_block_Icc_iff hm hK le_rfl, mem_block_Icc_iff hm hLpos (by omega)]
        constructor
        · rintro ⟨_ | ⟨⟨i, b⟩, j⟩, hy, rfl⟩
          · exact False.elim hy
          · cases b
            · exact Or.inl ⟨i.1, i.isLt, j,
                by change (0 + i.1) * m + j.1 + 1 = i.1 * m + j.1 + 1; simp⟩
            · have hiL : i.1 < L := by
                rcases hy with h | h
                · exact Bool.noConfusion h
                · exact h
              exact Or.inr ⟨i.1, hiL, j, rfl⟩
        · rintro (⟨i, hi, j, rfl⟩ | ⟨i, hi, j, rfl⟩)
          · exact ⟨some ((⟨i, hi⟩, false), j), Or.inl rfl,
              by change i * m + j.1 + 1 = (0 + i) * m + j.1 + 1; simp⟩
          · exact ⟨some ((⟨i, by omega⟩, true), j), Or.inr hi, rfl⟩
      rw [hinc]
      have h1 : 0 * m + 1 ≤ (0 + K) * m + 1 - 1 := by
        have := Nat.mul_pos hK hm; simp only [zero_mul, zero_add]; omega
      have h2 : S * m + 2 ≤ (S + L) * m + 2 - 1 := by
        have := Nat.mul_pos hLpos hm
        have : (S + L) * m = S * m + L * m := Nat.add_mul S L m
        omega
      have h3 : (0 + K) * m + 1 - 1 < S * m + 2 := by
        have : K * m ≤ S * m := Nat.mul_le_mul_right m hKS
        simp only [zero_add]; omega
      rw [setDeficiency_Icc_union_Icc h1 h2 h3]
      have hsub : (S - K) * m = S * m - K * m := Nat.sub_mul S K m
      have : K * m ≤ S * m := Nat.mul_le_mul_right m hKS
      simp only [zero_add]; omega
  calc
    (addOneGraph H L).deficiency ≤ β.coloringDeficiency := deficiency_le_coloringDeficiency hβ_prop
    _ = ∑ v : Option ((Fin K × Bool) × Fin m), β.vertexDeficiency v :=
        EdgeLabeling.coloringDeficiency_def β
    _ = β.vertexDeficiency none + ∑ x : (Fin K × Bool) × Fin m, β.vertexDeficiency (some x) :=
        Fintype.sum_option _
    _ = β.vertexDeficiency none := by
        rw [Finset.sum_eq_zero fun x _ ↦ hdef_some x, add_zero]
    _ ≤ (S - K) * m + 1 := hdef_none

end AddOne

/-! ### Two-vertex same-part extension (`addTwoSameGraph`) -/

section AddTwoSame

/-- Adding two non-adjacent vertices `Sum.inr false`, `Sum.inr true` to the same part of `H`,
adjacent to all `Sum.inl ((i, b), j)` with `b = false ∨ i.1 < L`. -/
def addTwoSameGraph {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m)) (L : ℕ) :
    SimpleGraph (((Fin K × Bool) × Fin m) ⊕ Bool) where
  Adj
    | Sum.inl u, Sum.inl v => H.Adj u v
    | Sum.inl ((i, b), _), Sum.inr _ => b = false ∨ i.1 < L
    | Sum.inr _, Sum.inl ((i, b), _) => b = false ∨ i.1 < L
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | _) (v | _) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | _) h
    · exact H.loopless.irrefl u h
    · exact h⟩

@[simp]
theorem addTwoSameGraph_adj_inl_inl {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (L : ℕ) (u v : (Fin K × Bool) × Fin m) :
    (addTwoSameGraph H L).Adj (Sum.inl u) (Sum.inl v) ↔ H.Adj u v := Iff.rfl

@[simp]
theorem addTwoSameGraph_adj_inl_inr {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (L : ℕ) (i : Fin K) (b : Bool) (j : Fin m) (w : Bool) :
    (addTwoSameGraph H L).Adj (Sum.inl ((i, b), j)) (Sum.inr w) ↔
      b = false ∨ i.1 < L := Iff.rfl

@[simp]
theorem addTwoSameGraph_adj_inr_inl {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (L : ℕ) (w : Bool) (i : Fin K) (b : Bool) (j : Fin m) :
    (addTwoSameGraph H L).Adj (Sum.inr w) (Sum.inl ((i, b), j)) ↔
      b = false ∨ i.1 < L := Iff.rfl

@[simp]
theorem addTwoSameGraph_adj_inr_inr {K m : ℕ} (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (L : ℕ) (w₁ w₂ : Bool) :
    (addTwoSameGraph H L).Adj (Sum.inr w₁) (Sum.inr w₂) ↔ False := Iff.rfl

/-- Unified two-vertex same-part extension deficiency bound covering both cases of Theorem 3.6. -/
theorem deficiency_addTwoSameGraph_le {K S m : ℕ} (L : ℕ)
    (hm : 0 < m) (hK : 0 < K) (hLK : L ≤ K) (hKS : K ≤ S)
    (H : SimpleGraph ((Fin K × Bool) × Fin m))
    (α : H.EdgeLabeling ℕ) (hα : H.IsProperEdgeColoring α)
    (hspec : ∀ (i : Fin K) (b : Bool) (j : Fin m),
      α.incidentColorSet ((i, b), j) = Set.Icc (j.1 + 1 + i.1 * m) (j.1 + (S + i.1) * m)) :
    (addTwoSameGraph H L).deficiency ≤ (2 * S - K - L) * m + 2 := by
  let extColor : Bool → (Fin K × Bool) × Fin m → ℕ :=
    fun w ((i, b), j) ↦ if w == b then i.1 * m + j.1 + 1 else (S + i.1) * m + j.1 + 2
  let β : (addTwoSameGraph H L).EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v h ↦ match u, v, h with
      | Sum.inl x, Sum.inl y, h => α.get x y h + 1
      | Sum.inl x, Sum.inr w, _ => extColor w x
      | Sum.inr w, Sum.inl x, _ => extColor w x
      | Sum.inr _, Sum.inr _, h => False.elim h)
    (by
      rintro (x | w₁) (y | w₂) h
      · change α.get y x h.symm + 1 = α.get x y h + 1
        rw [get_symm_eq α h h.symm]
      · rfl
      · rfl
      · exact False.elim h)
  have hβ_prop : (addTwoSameGraph H L).IsProperEdgeColoring β := by
    rw [isProperEdgeColoring_iff_forall_adj]
    rintro (⟨⟨i, b⟩, j⟩ | w) (⟨⟨i₁, b₁⟩, j₁⟩ | w₁) (⟨⟨i₂, b₂⟩, j₂⟩ | w₂) h₁ h₂ heq
    · have heq' : α.get ((i, b), j) ((i₁, b₁), j₁) h₁ = α.get ((i, b), j) ((i₂, b₂), j₂) h₂ := by
        change α.get _ _ h₁ + 1 = α.get _ _ h₂ + 1 at heq; omega
      exact congrArg Sum.inl ((isProperEdgeColoring_iff_forall_adj.mp hα) _ _ _ h₁ h₂ heq')
    · change α.get _ _ h₁ + 1 = extColor w₂ ((i, b), j) at heq
      have hmem := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj h₁)
      dsimp only [extColor] at heq; split_ifs at heq <;> omega
    · change extColor w₁ ((i, b), j) = α.get _ _ h₂ + 1 at heq
      have hmem := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj h₂)
      dsimp only [extColor] at heq; split_ifs at heq <;> omega
    · change extColor w₁ ((i, b), j) = extColor w₂ ((i, b), j) at heq
      dsimp only [extColor] at heq
      have hSm : 1 ≤ S * m := Nat.mul_pos (by omega) hm
      have hdist : (S + i.1) * m = S * m + i.1 * m := Nat.add_mul S i.1 m
      cases w₁ <;> cases w₂ <;> cases b <;> simp at heq <;> try rfl
      all_goals omega
    · obtain ⟨hi, hb, hj⟩ := extPair_inj hKS heq
      have hb' : b₁ = b₂ := by cases w <;> cases b₁ <;> cases b₂ <;> simp at hb ⊢
      exact congrArg Sum.inl (Prod.ext (Prod.ext hi hb') hj)
    · exact False.elim h₂
    · exact False.elim h₁
    · exact False.elim h₁
  have hdef_inl : ∀ x : (Fin K × Bool) × Fin m, β.vertexDeficiency (Sum.inl x) = 0 := by
    rintro ⟨⟨i, b⟩, j⟩
    rw [EdgeLabeling.vertexDeficiency_def]
    have hlo_hi : j.1 + 1 + i.1 * m ≤ j.1 + (S + i.1) * m := by
      have : 1 ≤ S * m := Nat.mul_pos (by omega) hm
      have : (S + i.1) * m = S * m + i.1 * m := Nat.add_mul S i.1 m
      omega
    by_cases hadj : b = false ∨ i.1 < L
    · have hinc : β.incidentColorSet (Sum.inl ((i, b), j)) =
          Set.Icc (j.1 + 1 + i.1 * m) (j.1 + (S + i.1) * m + 2) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨y | w, hy, rfl⟩
          · change j.1 + 1 + i.1 * m ≤ α.get _ y hy + 1 ∧
              α.get _ y hy + 1 ≤ j.1 + (S + i.1) * m + 2
            have hm' := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj hy)
            omega
          · change j.1 + 1 + i.1 * m ≤ extColor w ((i, b), j) ∧
              extColor w ((i, b), j) ≤ j.1 + (S + i.1) * m + 2
            dsimp only [extColor]; split_ifs <;> omega
        · rintro ⟨hc1, hc2⟩
          by_cases h1 : c = j.1 + 1 + i.1 * m
          · exact ⟨Sum.inr b, hadj, by change extColor b ((i, b), j) = c; simp [extColor]; omega⟩
          · by_cases h2 : c = j.1 + (S + i.1) * m + 2
            · refine ⟨Sum.inr (!b), hadj, ?_⟩
              change extColor (!b) ((i, b), j) = c
              dsimp only [extColor]; cases b <;> simp <;> omega
            · have hm' : c - 1 ∈ α.incidentColorSet ((i, b), j) := by
                rw [hspec, Set.mem_Icc]; omega
              obtain ⟨y, hy, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hm'
              exact ⟨Sum.inl y, hy, by change α.get _ y hy + 1 = c; omega⟩
      rw [hinc, setDeficiency_Icc]
    · have hinc : β.incidentColorSet (Sum.inl ((i, b), j)) =
          Set.Icc (j.1 + 2 + i.1 * m) (j.1 + (S + i.1) * m + 1) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨y | w, hy, rfl⟩
          · change j.1 + 2 + i.1 * m ≤ α.get _ y hy + 1 ∧
              α.get _ y hy + 1 ≤ j.1 + (S + i.1) * m + 1
            have hm' := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj hy)
            omega
          · exact False.elim (hadj hy)
        · rintro ⟨hc1, hc2⟩
          have hm' : c - 1 ∈ α.incidentColorSet ((i, b), j) := by rw [hspec, Set.mem_Icc]; omega
          obtain ⟨y, hy, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hm'
          exact ⟨Sum.inl y, hy, by change α.get _ y hy + 1 = c; omega⟩
      rw [hinc, setDeficiency_Icc]
  have hdef_inr : β.vertexDeficiency (Sum.inr false) + β.vertexDeficiency (Sum.inr true) ≤
      (2 * S - K - L) * m + 2 := by
    rw [EdgeLabeling.vertexDeficiency_def, EdgeLabeling.vertexDeficiency_def]
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · have h0 : β.incidentColorSet (Sum.inr false) =
          Set.Icc (0 * m + 1) ((0 + K) * m + 1 - 1) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, mem_block_Icc_iff hm hK le_rfl]
        constructor
        · rintro ⟨⟨⟨i, b⟩, j⟩ | _, hy, rfl⟩
          · have hb : b = false := by
              rcases hy with rfl | hlt
              · rfl
              · exact False.elim (Nat.not_lt_zero _ hlt)
            subst hb
            exact ⟨i.1, i.isLt, j, by change (0 + i.1) * m + j.1 + 1 = i.1 * m + j.1 + 1; simp⟩
          · exact False.elim hy
        · rintro ⟨i, hi, j, rfl⟩
          exact ⟨Sum.inl ((⟨i, hi⟩, false), j), Or.inl rfl,
            by change i * m + j.1 + 1 = (0 + i) * m + j.1 + 1; simp⟩
      have h1 : β.incidentColorSet (Sum.inr true) =
          Set.Icc (S * m + 2) ((S + K) * m + 2 - 1) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, mem_block_Icc_iff hm hK (by omega)]
        constructor
        · rintro ⟨⟨⟨i, b⟩, j⟩ | _, hy, rfl⟩
          · have hb : b = false := by
              rcases hy with rfl | hlt
              · rfl
              · exact False.elim (Nat.not_lt_zero _ hlt)
            subst hb; exact ⟨i.1, i.isLt, j, rfl⟩
          · exact False.elim hy
        · rintro ⟨i, hi, j, rfl⟩
          exact ⟨Sum.inl ((⟨i, hi⟩, false), j), Or.inl rfl, rfl⟩
      rw [h0, h1, setDeficiency_Icc, setDeficiency_Icc]
      exact Nat.zero_le _
    · have h0 : β.incidentColorSet (Sum.inr false) =
          Set.Icc (0 * m + 1) ((0 + K) * m + 1 - 1) ∪
            Set.Icc (S * m + 2) ((S + L) * m + 2 - 1) := by
        ext c
        rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_union,
          mem_block_Icc_iff hm hK le_rfl, mem_block_Icc_iff hm hLpos (by omega)]
        constructor
        · rintro ⟨⟨⟨i, b⟩, j⟩ | _, hy, rfl⟩
          · cases b
            · exact Or.inl ⟨i.1, i.isLt, j,
                by change (0 + i.1) * m + j.1 + 1 = i.1 * m + j.1 + 1; simp⟩
            · have hiL : i.1 < L := by
                rcases hy with h | h
                · exact Bool.noConfusion h
                · exact h
              exact Or.inr ⟨i.1, hiL, j, rfl⟩
          · exact False.elim hy
        · rintro (⟨i, hi, j, rfl⟩ | ⟨i, hi, j, rfl⟩)
          · exact ⟨Sum.inl ((⟨i, hi⟩, false), j), Or.inl rfl,
              by change i * m + j.1 + 1 = (0 + i) * m + j.1 + 1; simp⟩
          · exact ⟨Sum.inl ((⟨i, by omega⟩, true), j), Or.inr hi, rfl⟩
      have h1 : β.incidentColorSet (Sum.inr true) =
          Set.Icc (0 * m + 1) ((0 + L) * m + 1 - 1) ∪
            Set.Icc (S * m + 2) ((S + K) * m + 2 - 1) := by
        ext c
        rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_union,
          mem_block_Icc_iff hm hLpos le_rfl, mem_block_Icc_iff hm hK (by omega)]
        constructor
        · rintro ⟨⟨⟨i, b⟩, j⟩ | _, hy, rfl⟩
          · cases b
            · exact Or.inr ⟨i.1, i.isLt, j, rfl⟩
            · have hiL : i.1 < L := by
                rcases hy with h | h
                · exact Bool.noConfusion h
                · exact h
              exact Or.inl ⟨i.1, hiL, j,
                by change (0 + i.1) * m + j.1 + 1 = i.1 * m + j.1 + 1; simp⟩
          · exact False.elim hy
        · rintro (⟨i, hi, j, rfl⟩ | ⟨i, hi, j, rfl⟩)
          · exact ⟨Sum.inl ((⟨i, by omega⟩, true), j), Or.inr hi,
              by change i * m + j.1 + 1 = (0 + i) * m + j.1 + 1; simp⟩
          · exact ⟨Sum.inl ((⟨i, hi⟩, false), j), Or.inl rfl, rfl⟩
      have hKm : K * m ≤ S * m := Nat.mul_le_mul_right m hKS
      have hLm : L * m ≤ S * m := Nat.mul_le_mul_right m (le_trans hLK hKS)
      have ha1 : 0 * m + 1 ≤ (0 + K) * m + 1 - 1 := by
        have := Nat.mul_pos hK hm; simp only [zero_mul, zero_add]; omega
      have ha2 : S * m + 2 ≤ (S + L) * m + 2 - 1 := by
        have := Nat.mul_pos hLpos hm; have : (S + L) * m = S * m + L * m := Nat.add_mul S L m; omega
      have ha3 : (0 + K) * m + 1 - 1 < S * m + 2 := by simp only [zero_add]; omega
      have hb1 : 0 * m + 1 ≤ (0 + L) * m + 1 - 1 := by
        have := Nat.mul_pos hLpos hm; simp only [zero_mul, zero_add]; omega
      have hb2 : S * m + 2 ≤ (S + K) * m + 2 - 1 := by
        have := Nat.mul_pos hK hm; have : (S + K) * m = S * m + K * m := Nat.add_mul S K m; omega
      have hb3 : (0 + L) * m + 1 - 1 < S * m + 2 := by simp only [zero_add]; omega
      rw [h0, h1, setDeficiency_Icc_union_Icc ha1 ha2 ha3, setDeficiency_Icc_union_Icc hb1 hb2 hb3]
      have hsub : (2 * S - K - L) * m = 2 * (S * m) - K * m - L * m := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_assoc]
      simp only [zero_add]; omega
  calc
    (addTwoSameGraph H L).deficiency ≤ β.coloringDeficiency :=
      deficiency_le_coloringDeficiency hβ_prop
    _ = ∑ v : ((Fin K × Bool) × Fin m) ⊕ Bool, β.vertexDeficiency v :=
        EdgeLabeling.coloringDeficiency_def β
    _ = (∑ x : (Fin K × Bool) × Fin m, β.vertexDeficiency (Sum.inl x)) +
          ∑ w : Bool, β.vertexDeficiency (Sum.inr w) := Fintype.sum_sum_type _
    _ = β.vertexDeficiency (Sum.inr false) + β.vertexDeficiency (Sum.inr true) := by
        rw [Finset.sum_eq_zero fun x _ ↦ hdef_inl x, zero_add, Fintype.sum_bool, add_comm]
    _ ≤ (2 * S - K - L) * m + 2 := hdef_inr

end AddTwoSame

/-! ### Two-vertex distinct-part extension (`addTwoDiffGraph`) -/

section AddTwoDiff

/-- Adding two adjacent vertices `Sum.inr false` (in part `(k - 1, false)`) and `Sum.inr true`
(in part `(k - 1, true)`) to a graph `H` on `(Fin k × Bool) × Fin n`. -/
def addTwoDiffGraph {k n : ℕ} (H : SimpleGraph ((Fin k × Bool) × Fin n)) :
    SimpleGraph (((Fin k × Bool) × Fin n) ⊕ Bool) where
  Adj
    | Sum.inl u, Sum.inl v => H.Adj u v
    | Sum.inl ((i, b), _), Sum.inr w => b ≠ w ∨ i.1 < k - 1
    | Sum.inr w, Sum.inl ((i, b), _) => b ≠ w ∨ i.1 < k - 1
    | Sum.inr w₁, Sum.inr w₂ => w₁ ≠ w₂
  symm := ⟨by
    rintro (u | w₁) (v | w₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | w) h
    · exact H.loopless.irrefl u h
    · exact h rfl⟩

@[simp]
theorem addTwoDiffGraph_adj_inl_inl {k n : ℕ} (H : SimpleGraph ((Fin k × Bool) × Fin n))
    (u v : (Fin k × Bool) × Fin n) :
    (addTwoDiffGraph H).Adj (Sum.inl u) (Sum.inl v) ↔ H.Adj u v := Iff.rfl

@[simp]
theorem addTwoDiffGraph_adj_inl_inr {k n : ℕ} (H : SimpleGraph ((Fin k × Bool) × Fin n))
    (i : Fin k) (b : Bool) (j : Fin n) (w : Bool) :
    (addTwoDiffGraph H).Adj (Sum.inl ((i, b), j)) (Sum.inr w) ↔
      b ≠ w ∨ i.1 < k - 1 := Iff.rfl

@[simp]
theorem addTwoDiffGraph_adj_inr_inl {k n : ℕ} (H : SimpleGraph ((Fin k × Bool) × Fin n))
    (w : Bool) (i : Fin k) (b : Bool) (j : Fin n) :
    (addTwoDiffGraph H).Adj (Sum.inr w) (Sum.inl ((i, b), j)) ↔
      b ≠ w ∨ i.1 < k - 1 := Iff.rfl

@[simp]
theorem addTwoDiffGraph_adj_inr_inr {k n : ℕ} (H : SimpleGraph ((Fin k × Bool) × Fin n))
    (w₁ w₂ : Bool) :
    (addTwoDiffGraph H).Adj (Sum.inr w₁) (Sum.inr w₂) ↔ w₁ ≠ w₂ := Iff.rfl

/-- Extension deficiency bound for Theorem 3.7 (`Odd r`, two parts of size `n + 1`). -/
theorem deficiency_addTwoDiffGraph_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (H : SimpleGraph ((Fin k × Bool) × Fin n))
    (α : H.EdgeLabeling ℕ) (hα : H.IsProperEdgeColoring α)
    (hspec : ∀ (i : Fin k) (b : Bool) (j : Fin n),
      α.incidentColorSet ((i, b), j) =
        Set.Icc (j.1 + 1 + i.1 * n) (j.1 + (2 * k - 1 + i.1) * n)) :
    (addTwoDiffGraph H).deficiency ≤ n * (2 * k - 2) := by
  set r := 2 * k - 1
  have hr_ge : k ≤ r := by omega
  let extColor : Bool → (Fin k × Bool) × Fin n → ℕ :=
    fun w ((i, b), j) ↦ if w != b then i.1 * n + j.1 + 1 else (r + i.1) * n + j.1 + 2
  let β : (addTwoDiffGraph H).EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v h ↦ match u, v, h with
      | Sum.inl x, Sum.inl y, h => α.get x y h + 1
      | Sum.inl x, Sum.inr w, _ => extColor w x
      | Sum.inr w, Sum.inl x, _ => extColor w x
      | Sum.inr _, Sum.inr _, _ => r * n + 1)
    (by
      rintro (x | w₁) (y | w₂) h
      · change α.get y x h.symm + 1 = α.get x y h + 1
        rw [get_symm_eq α h h.symm]
      · rfl
      · rfl
      · rfl)
  have hβ_prop : (addTwoDiffGraph H).IsProperEdgeColoring β := by
    rw [isProperEdgeColoring_iff_forall_adj]
    rintro (⟨⟨i, b⟩, j⟩ | w) (⟨⟨i₁, b₁⟩, j₁⟩ | w₁) (⟨⟨i₂, b₂⟩, j₂⟩ | w₂) h₁ h₂ heq
    · have heq' : α.get ((i, b), j) ((i₁, b₁), j₁) h₁ = α.get ((i, b), j) ((i₂, b₂), j₂) h₂ := by
        change α.get _ _ h₁ + 1 = α.get _ _ h₂ + 1 at heq; omega
      exact congrArg Sum.inl ((isProperEdgeColoring_iff_forall_adj.mp hα) _ _ _ h₁ h₂ heq')
    · change α.get _ _ h₁ + 1 = extColor w₂ ((i, b), j) at heq
      have hmem := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj h₁)
      dsimp only [extColor] at heq; split_ifs at heq <;> omega
    · change extColor w₁ ((i, b), j) = α.get _ _ h₂ + 1 at heq
      have hmem := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj h₂)
      dsimp only [extColor] at heq; split_ifs at heq <;> omega
    · change extColor w₁ ((i, b), j) = extColor w₂ ((i, b), j) at heq
      dsimp only [extColor] at heq
      have hrn : 1 ≤ r * n := Nat.mul_pos (by omega) hn
      have hdist : (r + i.1) * n = r * n + i.1 * n := Nat.add_mul r i.1 n
      cases w₁ <;> cases w₂ <;> cases b <;> simp at heq <;> try rfl
      all_goals omega
    · obtain ⟨hi, hb, hj⟩ := extPair_inj hr_ge heq
      have hb' : b₁ = b₂ := by cases w <;> cases b₁ <;> cases b₂ <;> simp at hb ⊢
      exact congrArg Sum.inl (Prod.ext (Prod.ext hi hb') hj)
    · change extColor w ((i₁, b₁), j₁) = r * n + 1 at heq
      dsimp only [extColor] at heq
      have hi₁ := i₁.isLt; have hj₁ := j₁.isLt
      split_ifs at heq
      · have : (i₁.1 + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega); nlinarith
      · have : r * n ≤ (r + i₁.1) * n := Nat.mul_le_mul_right n (Nat.le_add_right r i₁.1); omega
    · change r * n + 1 = extColor w ((i₂, b₂), j₂) at heq
      dsimp only [extColor] at heq
      have hi₂ := i₂.isLt; have hj₂ := j₂.isLt
      split_ifs at heq
      · have : (i₂.1 + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega); nlinarith
      · have : r * n ≤ (r + i₂.1) * n := Nat.mul_le_mul_right n (Nat.le_add_right r i₂.1); omega
    · change w ≠ w₁ at h₁; change w ≠ w₂ at h₂
      cases w <;> cases w₁ <;> cases w₂ <;> simp at h₁ h₂ ⊢
  have hdef_inl : ∀ x : (Fin k × Bool) × Fin n, β.vertexDeficiency (Sum.inl x) = 0 := by
    rintro ⟨⟨i, b⟩, j⟩
    rw [EdgeLabeling.vertexDeficiency_def]
    have hlo_hi : j.1 + 1 + i.1 * n ≤ j.1 + (r + i.1) * n := by
      have : 1 ≤ r * n := Nat.mul_pos (by omega) hn
      have : (r + i.1) * n = r * n + i.1 * n := Nat.add_mul r i.1 n
      omega
    by_cases hilt : i.1 < k - 1
    · have hinc : β.incidentColorSet (Sum.inl ((i, b), j)) =
          Set.Icc (j.1 + 1 + i.1 * n) (j.1 + (r + i.1) * n + 2) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨y | w, hy, rfl⟩
          · change j.1 + 1 + i.1 * n ≤ α.get _ y hy + 1 ∧
              α.get _ y hy + 1 ≤ j.1 + (r + i.1) * n + 2
            have hm' := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj hy)
            omega
          · change j.1 + 1 + i.1 * n ≤ extColor w ((i, b), j) ∧
              extColor w ((i, b), j) ≤ j.1 + (r + i.1) * n + 2
            dsimp only [extColor]; split_ifs <;> omega
        · rintro ⟨hc1, hc2⟩
          by_cases h1 : c = j.1 + 1 + i.1 * n
          · refine ⟨Sum.inr (!b), Or.inr hilt, ?_⟩
            change extColor (!b) ((i, b), j) = c
            dsimp only [extColor]; cases b <;> simp <;> omega
          · by_cases h2 : c = j.1 + (r + i.1) * n + 2
            · refine ⟨Sum.inr b, Or.inr hilt, ?_⟩
              change extColor b ((i, b), j) = c
              dsimp only [extColor]; simp; omega
            · have hm' : c - 1 ∈ α.incidentColorSet ((i, b), j) := by
                rw [hspec, Set.mem_Icc]; omega
              obtain ⟨y, hy, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hm'
              exact ⟨Sum.inl y, hy, by change α.get _ y hy + 1 = c; omega⟩
      rw [hinc, setDeficiency_Icc]
    · have hinc : β.incidentColorSet (Sum.inl ((i, b), j)) =
          Set.Icc (j.1 + 1 + i.1 * n) (j.1 + (r + i.1) * n + 1) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨y | w, hy, rfl⟩
          · change j.1 + 1 + i.1 * n ≤ α.get _ y hy + 1 ∧
              α.get _ y hy + 1 ≤ j.1 + (r + i.1) * n + 1
            have hm' := (Set.mem_Icc).mp (hspec i b j ▸ α.mem_incidentColorSet_of_adj hy)
            omega
          · have hbw : b ≠ w := by
              rcases hy with hne | hlt
              · exact hne
              · exact False.elim (hilt hlt)
            change j.1 + 1 + i.1 * n ≤ extColor w ((i, b), j) ∧
              extColor w ((i, b), j) ≤ j.1 + (r + i.1) * n + 1
            dsimp only [extColor]
            cases b <;> cases w <;> simp at hbw ⊢ <;> omega
        · rintro ⟨hc1, hc2⟩
          by_cases h1 : c = j.1 + 1 + i.1 * n
          · refine ⟨Sum.inr (!b), Or.inl (by cases b <;> decide), ?_⟩
            change extColor (!b) ((i, b), j) = c
            dsimp only [extColor]; cases b <;> simp <;> omega
          · have hm' : c - 1 ∈ α.incidentColorSet ((i, b), j) := by
              rw [hspec, Set.mem_Icc]; omega
            obtain ⟨y, hy, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hm'
            exact ⟨Sum.inl y, hy, by change α.get _ y hy + 1 = c; omega⟩
      rw [hinc, setDeficiency_Icc]
  have hdef_inr : ∀ w : Bool, β.vertexDeficiency (Sum.inr w) = (k - 1) * n := by
    intro w
    rw [EdgeLabeling.vertexDeficiency_def]
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · have hr1 : r = 1 := rfl
      have hinc : β.incidentColorSet (Sum.inr w) = Set.Icc 1 (n + 1) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨⟨⟨i, b⟩, j⟩ | w', hy, rfl⟩
          · have hbw : b ≠ w := by
              rcases hy with hne | hlt
              · exact hne
              · exact False.elim (Nat.not_lt_zero _ hlt)
            change 1 ≤ extColor w ((i, b), j) ∧ extColor w ((i, b), j) ≤ n + 1
            dsimp only [extColor]
            cases b <;> cases w
            · exact absurd rfl hbw
            · simp
            · simp
            · exact absurd rfl hbw
          · change 1 ≤ r * n + 1 ∧ r * n + 1 ≤ n + 1; rw [hr1]; omega
        · rintro ⟨hc1, hc2⟩
          by_cases heq : c = n + 1
          · exact ⟨Sum.inr (!w), by cases w <;> simp, by change r * n + 1 = c; rw [hr1]; omega⟩
          · refine ⟨Sum.inl ((⟨0, Nat.one_pos⟩, !w), ⟨c - 1, by omega⟩),
              Or.inl (by cases w <;> simp), ?_⟩
            change extColor w ((⟨0, Nat.one_pos⟩, !w), ⟨c - 1, by omega⟩) = c
            dsimp only [extColor]; cases w <;> simp <;> omega
      rw [hinc, setDeficiency_Icc]; simp
    · have hkm1 : 0 < k - 1 := by omega
      have hinc : β.incidentColorSet (Sum.inr w) =
          Set.Icc (0 * n + 1) ((0 + k) * n + 1 - 1) ∪
            Set.Icc (r * n + 1) ((r + (k - 1)) * n + 2 - 1) := by
        ext c
        rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_union,
          mem_block_Icc_iff hn hk le_rfl]
        constructor
        · rintro ⟨⟨⟨i, b⟩, j⟩ | w', hy, rfl⟩
          · by_cases hwb : w = b
            · right
              have hilt : i.1 < k - 1 := by
                rcases hy with hne | hlt
                · exact False.elim (hne hwb.symm)
                · exact hlt
              have hmem : (r + i.1) * n + j.1 + 2 ∈
                  Set.Icc (r * n + 2) ((r + (k - 1)) * n + 2 - 1) :=
                (mem_block_Icc_iff hn hkm1 (by omega)).mpr ⟨i.1, hilt, j, rfl⟩
              change extColor w ((i, b), j) ∈ Set.Icc (r * n + 1) ((r + (k - 1)) * n + 2 - 1)
              have hex : extColor w ((i, b), j) = (r + i.1) * n + j.1 + 2 := by
                subst hwb; simp [extColor]
              rw [hex, Set.mem_Icc]; rw [Set.mem_Icc] at hmem; omega
            · left
              refine ⟨i.1, i.isLt, j, ?_⟩
              change (0 + i.1) * n + j.1 + 1 = extColor w ((i, b), j)
              dsimp only [extColor]
              cases w <;> cases b <;> simp at hwb ⊢
          · right
            change r * n + 1 ∈ Set.Icc (r * n + 1) ((r + (k - 1)) * n + 2 - 1)
            rw [Set.mem_Icc]
            have : r * n ≤ (r + (k - 1)) * n := Nat.mul_le_mul_right n (Nat.le_add_right r _)
            omega
        · rintro (⟨i, hi, j, rfl⟩ | hc)
          · refine ⟨Sum.inl ((⟨i, hi⟩, !w), j), Or.inl (by cases w <;> simp), ?_⟩
            change extColor w ((⟨i, hi⟩, !w), j) = (0 + i) * n + j.1 + 1
            dsimp only [extColor]; cases w <;> simp
          · rw [Set.mem_Icc] at hc
            by_cases heq : c = r * n + 1
            · exact ⟨Sum.inr (!w), by cases w <;> simp, by change r * n + 1 = c; omega⟩
            · have hc' : c ∈ Set.Icc (r * n + 2) ((r + (k - 1)) * n + 2 - 1) := by
                rw [Set.mem_Icc]; omega
              obtain ⟨i, hi, j, rfl⟩ := (mem_block_Icc_iff hn hkm1 (by omega)).mp hc'
              refine ⟨Sum.inl ((⟨i, by omega⟩, w), j), Or.inr hi, ?_⟩
              change extColor w ((⟨i, by omega⟩, w), j) = (r + i) * n + j.1 + 2
              simp [extColor]
      have h1 : 0 * n + 1 ≤ (0 + k) * n + 1 - 1 := by
        have := Nat.mul_pos hk hn; simp only [zero_mul, zero_add]; omega
      have h2 : r * n + 1 ≤ (r + (k - 1)) * n + 2 - 1 := by
        have := Nat.mul_le_mul_right n (Nat.le_add_right r (k - 1)); omega
      have h3 : (0 + k) * n + 1 - 1 < r * n + 1 := by
        have : k * n ≤ r * n := Nat.mul_le_mul_right n hr_ge
        simp only [zero_add]; omega
      rw [hinc, setDeficiency_Icc_union_Icc h1 h2 h3]
      have hsub : (r - k) * n = r * n - k * n := Nat.sub_mul r k n
      have hkn : k * n ≤ r * n := Nat.mul_le_mul_right n hr_ge
      have hkn_pos : 1 ≤ k * n := Nat.mul_pos hk hn
      have hrk : r - k = k - 1 := by omega
      rw [hrk] at hsub
      simp only [zero_add]; omega
  calc
    (addTwoDiffGraph H).deficiency ≤ β.coloringDeficiency :=
      deficiency_le_coloringDeficiency hβ_prop
    _ = ∑ v : ((Fin k × Bool) × Fin n) ⊕ Bool, β.vertexDeficiency v :=
        EdgeLabeling.coloringDeficiency_def β
    _ = (∑ x : (Fin k × Bool) × Fin n, β.vertexDeficiency (Sum.inl x)) +
          ∑ w : Bool, β.vertexDeficiency (Sum.inr w) := Fintype.sum_sum_type _
    _ = (k - 1) * n + (k - 1) * n := by
        rw [Finset.sum_eq_zero fun x _ ↦ hdef_inl x, zero_add, Fintype.sum_bool, hdef_inr,
          hdef_inr]
    _ = n * (2 * k - 2) := by
        have : 2 * k - 2 = (k - 1) + (k - 1) := by omega
        rw [this, Nat.mul_add, Nat.mul_comm]

end AddTwoDiff

end Papers.arxiv_1912_01546
