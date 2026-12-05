module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Christophe Picouleau, "On
   graceful difference labelings of disjoint unions of circuits", arXiv:1908.11300,
   https://arxiv.org/abs/1908.11300v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_11300.Defs

/-!
# Base-Case Graceful Difference Labelings for $n\overrightarrow{C_3}$ and
  $\overrightarrow{C_4} + n\overrightarrow{C_3}$

This module establishes the small-`n` base cases used in Lemmas 7 and 8 of Hertz and Picouleau
(2019):
1. For `2 ≤ n ≤ 9`, the disjoint union `n\overrightarrow{C_3}` admits a graceful difference
   labeling whose arc magnitudes are at most `3n - 2`, with at most one arc achieving magnitude
   `3n - 2` (Figures 1–8 of `Gracefull2019.tex`).
2. For `2 ≤ n ≤ 8`, the disjoint union `\overrightarrow{C_4} + n\overrightarrow{C_3}` admits a
   graceful difference labeling (Figures 9–15 of `Gracefull2019.tex`).

## Main declarations

- `Papers.arxiv_1908_11300.hasBoundedGracefulDifferenceLabeling_disjointCopies_three_base`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_four_sum_disjointCopies_three_base`

## Source correspondence

- `Gracefull2019.tex`:
  - Lemma 7 (, base cases `2 ≤ n ≤ 9`, Figures `\ref{2C3}`–`\ref{9C3}`):
    `hasBoundedGracefulDifferenceLabeling_disjointCopies_three_base`.
  - Lemma 8 (, base cases `2 ≤ n ≤ 8`, Figures `\ref{2C3C4}`–`\ref{8C3C4}`):
    `hasGracefulDifferenceLabeling_four_sum_disjointCopies_three_base`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

open Function

section DecidableVerifiers

/-- Flattened list of `3 * tris.length` vertex labels from a list of triangle triples. -/
def triangleVertList (tris : List (ℤ × ℤ × ℤ)) : List ℤ :=
  tris.flatMap fun t ↦ [t.1, t.2.1, t.2.2]

/-- Flattened list of `3 * tris.length` arc difference labels from a list of triangle triples. -/
def triangleDiffList (tris : List (ℤ × ℤ × ℤ)) : List ℤ :=
  tris.flatMap fun t ↦ [t.2.1 - t.1, t.2.2 - t.2.1, t.1 - t.2.2]

private theorem triangleVertList_length (tris : List (ℤ × ℤ × ℤ)) :
    (triangleVertList tris).length = 3 * tris.length := by
  induction tris with
  | nil => rfl
  | cons t ts ih =>
    simp only [triangleVertList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem triangleDiffList_length (tris : List (ℤ × ℤ × ℤ)) :
    (triangleDiffList tris).length = 3 * tris.length := by
  induction tris with
  | nil => rfl
  | cons t ts ih =>
    simp only [triangleDiffList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Vertex labeling on `Fin tris.length × Fin 3` induced by a list of vertex-label triples. -/
def triangleListLabel (tris : List (ℤ × ℤ × ℤ)) (p : Fin tris.length × Fin 3) : ℤ :=
  match p.2 with
  | 0 => tris[p.1].1
  | 1 => tris[p.1].2.1
  | 2 => tris[p.1].2.2

/-- Outgoing arc difference label on `Fin tris.length × Fin 3` induced by a list of triples. -/
def triangleArcDiff (tris : List (ℤ × ℤ × ℤ)) (p : Fin tris.length × Fin 3) : ℤ :=
  match p.2 with
  | 0 => tris[p.1].2.1 - tris[p.1].1
  | 1 => tris[p.1].2.2 - tris[p.1].2.1
  | 2 => tris[p.1].1 - tris[p.1].2.2

private def triFlatIdx {n : ℕ} (p : Fin n × Fin 3) : Fin (3 * n) :=
  ⟨3 * p.1.1 + p.2.1, by omega⟩

private theorem triFlatIdx_injective {n : ℕ} : Injective (triFlatIdx (n := n)) := by
  intro p q h
  have hval : 3 * p.1.1 + p.2.1 = 3 * q.1.1 + q.2.1 := congrArg Fin.val h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem triangleVertList_getElem_triFlatIdx (tris : List (ℤ × ℤ × ℤ))
    (p : Fin tris.length × Fin 3) :
    (triangleVertList tris)[(triFlatIdx p).1]'(by
      rw [triangleVertList_length]; exact (triFlatIdx p).2) =
      triangleListLabel tris p := by
  rcases p with ⟨⟨i, hi⟩, a⟩
  induction tris generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons t ts ih =>
    cases i with
    | zero =>
      fin_cases a <;> rfl
    | succ i' =>
      have hidx : (triFlatIdx (⟨i' + 1, hi⟩, a)).1 =
          3 + (triFlatIdx (⟨i', Nat.lt_of_succ_lt_succ hi⟩, a)).1 := by
        dsimp [triFlatIdx]; omega
      simp only [triangleVertList, List.flatMap_cons]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : (triFlatIdx (⟨i' + 1, hi⟩, a)).1 - [t.1, t.2.1, t.2.2].length =
          (triFlatIdx (⟨i', Nat.lt_of_succ_lt_succ hi⟩, a)).1 := by
        simp only [List.length_cons, List.length_nil]; omega
      simp only [hsub]
      exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem triangleDiffList_getElem_triFlatIdx (tris : List (ℤ × ℤ × ℤ))
    (p : Fin tris.length × Fin 3) :
    (triangleDiffList tris)[(triFlatIdx p).1]'(by
      rw [triangleDiffList_length]; exact (triFlatIdx p).2) =
      triangleArcDiff tris p := by
  rcases p with ⟨⟨i, hi⟩, a⟩
  induction tris generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons t ts ih =>
    cases i with
    | zero =>
      fin_cases a <;> rfl
    | succ i' =>
      simp only [triangleDiffList, List.flatMap_cons]
      rw [List.getElem_append_right (by simp [triFlatIdx]; omega)]
      have hsub : (triFlatIdx (⟨i' + 1, hi⟩, a)).1 -
          [t.2.1 - t.1, t.2.2 - t.2.1, t.1 - t.2.2].length =
          (triFlatIdx (⟨i', Nat.lt_of_succ_lt_succ hi⟩, a)).1 := by
        simp only [triFlatIdx, List.length_cons, List.length_nil]; omega
      simp only [hsub]
      exact ih i' (Nat.lt_of_succ_lt_succ hi)

/-- Decidable check that `tris` defines a graceful difference labeling of `tris.length` directed
triangles with arc magnitudes bounded by `M` and at most one arc achieving magnitude `M`. -/
def validBoundedTriangleList (M : ℤ) (tris : List (ℤ × ℤ × ℤ)) : Bool :=
  let vs := triangleVertList tris
  let ds := triangleDiffList tris
  decide vs.Nodup &&
    vs.all (fun z ↦ decide (1 ≤ z ∧ z ≤ 3 * (tris.length : ℤ))) &&
    decide ds.Nodup &&
    ds.all (fun d ↦ decide (|d| ≤ M)) &&
    decide (ds.countP (fun d ↦ decide (|d| = M)) ≤ 1)

private theorem directedCycle3_adj_cases {a b : Fin 3} (h : (Digraph.directedCycle 3).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  rw [Digraph.directedCycle_adj] at h
  fin_cases a <;> fin_cases b <;> simp at h ⊢

private theorem directedCycle4_adj_cases {a b : Fin 4} (h : (Digraph.directedCycle 4).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
  rw [Digraph.directedCycle_adj] at h
  fin_cases a <;> fin_cases b <;> simp at h ⊢

private theorem diffLabel_triangleListLabel_eq {tris : List (ℤ × ℤ × ℤ)}
    {p q : Fin tris.length × Fin 3}
    (hadj : (Digraph.disjointCopies (Fin tris.length) (Digraph.directedCycle 3)).Adj p q) :
    diffLabel (triangleListLabel tris) p q = triangleArcDiff tris p := by
  rw [Digraph.disjointCopies_adj] at hadj
  rcases hadj with ⟨hi, hcyc⟩
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  dsimp only at hi
  subst hi
  rcases directedCycle3_adj_cases hcyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem two_le_countP_of_lt {α : Type*} (p : α → Bool) (l : List α) {k m : ℕ}
    (hkm : k < m) (hm : m < l.length) (hk : p l[k] = true) (hm' : p l[m] = true) :
    2 ≤ l.countP p := by
  induction l generalizing k m with
  | nil => simp at hm
  | cons a as ih =>
    cases k with
    | zero =>
      cases m with
      | zero => omega
      | succ m' =>
        simp only [List.countP_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hk hm' ⊢
        have hm'' : m' < as.length := Nat.lt_of_succ_lt_succ hm
        have hpos : 1 ≤ as.countP p :=
          List.countP_pos_iff.mpr ⟨as[m']'hm'', List.getElem_mem hm'', hm'⟩
        simp only [hk, ↓reduceIte]; omega
    | succ k' =>
      cases m with
      | zero => omega
      | succ m' =>
        simp only [List.countP_cons, List.getElem_cons_succ] at hk hm' ⊢
        have h2 := ih (Nat.lt_of_succ_lt_succ hkm) (Nat.lt_of_succ_lt_succ hm) hk hm'
        split_ifs <;> omega

/-- Soundness of `validBoundedTriangleList`: any valid witness list yields
`HasBoundedGracefulDifferenceLabeling` on `tris.length` disjoint copies of
`\overrightarrow{C_3}`. -/
theorem hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList {M : ℤ}
    {tris : List (ℤ × ℤ × ℤ)} (hvalid : validBoundedTriangleList M tris = true) :
    HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin tris.length) (Digraph.directedCycle 3)) M := by
  unfold validBoundedTriangleList at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨hvnodup, hvrange⟩, hdnodup⟩, hdle⟩, hdcount⟩
  have hvinj : Injective (triangleListLabel tris) := by
    intro p q hpq
    rw [← triangleVertList_getElem_triFlatIdx, ← triangleVertList_getElem_triFlatIdx] at hpq
    have hidx := (List.Nodup.getElem_inj_iff hvnodup).mp hpq
    exact triFlatIdx_injective (Fin.ext hidx)
  have hdinj : Injective (triangleArcDiff tris) := by
    intro p q hpq
    rw [← triangleDiffList_getElem_triFlatIdx, ← triangleDiffList_getElem_triFlatIdx] at hpq
    have hidx := (List.Nodup.getElem_inj_iff hdnodup).mp hpq
    exact triFlatIdx_injective (Fin.ext hidx)
  have hcard : (Fintype.card (Fin tris.length × Fin 3) : ℤ) = 3 * (tris.length : ℤ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]; ring
  refine ⟨triangleListLabel tris, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine bijOn_Icc_one_card_of_injOn (fun p ↦ ?_) hvinj
    rw [hcard, ← triangleVertList_getElem_triFlatIdx]
    exact hvrange _ (List.getElem_mem _)
  · intro p₁ q₁ p₂ q₂ h₁ h₂ hdiff
    rw [diffLabel_triangleListLabel_eq h₁, diffLabel_triangleListLabel_eq h₂] at hdiff
    have hp : p₁ = p₂ := hdinj hdiff
    subst hp
    rw [Digraph.disjointCopies_adj, Digraph.directedCycle_adj] at h₁ h₂
    refine ⟨rfl, Prod.ext (h₁.1.symm.trans h₂.1) (Fin.ext ?_)⟩
    exact h₁.2.symm.trans h₂.2
  · intro p q hadj
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_triangleListLabel_eq hadj,
      ← triangleDiffList_getElem_triFlatIdx]
    exact hdle _ (List.getElem_mem _)
  · intro p₁ q₁ p₂ q₂ h₁ h₂ hm₁ hm₂
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_triangleListLabel_eq h₁] at hm₁
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_triangleListLabel_eq h₂] at hm₂
    have hp : p₁ = p₂ := by
      by_contra hne
      have hi1 : (triFlatIdx p₁).1 < (triangleDiffList tris).length := by
        rw [triangleDiffList_length]; exact (triFlatIdx p₁).2
      have hi2 : (triFlatIdx p₂).1 < (triangleDiffList tris).length := by
        rw [triangleDiffList_length]; exact (triFlatIdx p₂).2
      have hine : (triFlatIdx p₁).1 ≠ (triFlatIdx p₂).1 := fun h ↦
        hne (triFlatIdx_injective (Fin.ext h))
      have hp1 : decide (|(triangleDiffList tris)[(triFlatIdx p₁).1]| = M) = true := by
        rw [triangleDiffList_getElem_triFlatIdx, hm₁]; exact decide_eq_true rfl
      have hp2 : decide (|(triangleDiffList tris)[(triFlatIdx p₂).1]| = M) = true := by
        rw [triangleDiffList_getElem_triFlatIdx, hm₂]; exact decide_eq_true rfl
      have hcount2 : 2 ≤ (triangleDiffList tris).countP (fun d ↦ decide (|d| = M)) := by
        rcases Nat.lt_trichotomy (triFlatIdx p₁).1 (triFlatIdx p₂).1 with hlt | heq | hgt
        · exact two_le_countP_of_lt _ _ hlt hi2 hp1 hp2
        · exact absurd heq hine
        · exact two_le_countP_of_lt _ _ hgt hi1 hp2 hp1
      omega
    subst hp
    rw [Digraph.disjointCopies_adj, Digraph.directedCycle_adj] at h₁ h₂
    refine ⟨rfl, Prod.ext (h₁.1.symm.trans h₂.1) (Fin.ext ?_)⟩
    exact h₁.2.symm.trans h₂.2

/-- Flattened list of `4 + 3 * tris.length` vertex labels for
`\overrightarrow{C_4} + n\overrightarrow{C_3}`. -/
def c4TriangleVertList (c4 : ℤ × ℤ × ℤ × ℤ) (tris : List (ℤ × ℤ × ℤ)) : List ℤ :=
  [c4.1, c4.2.1, c4.2.2.1, c4.2.2.2] ++ triangleVertList tris

/-- Flattened list of `4 + 3 * tris.length` arc difference labels for
`\overrightarrow{C_4} + n\overrightarrow{C_3}`. -/
def c4TriangleDiffList (c4 : ℤ × ℤ × ℤ × ℤ) (tris : List (ℤ × ℤ × ℤ)) : List ℤ :=
  [c4.2.1 - c4.1, c4.2.2.1 - c4.2.1, c4.2.2.2 - c4.2.2.1, c4.1 - c4.2.2.2] ++
    triangleDiffList tris

/-- Vertex labeling on `Fin 4 ⊕ (Fin tris.length × Fin 3)` induced by a `4`-tuple and a list of
triples. -/
def c4TriangleLabel (c4 : ℤ × ℤ × ℤ × ℤ) (tris : List (ℤ × ℤ × ℤ))
    (x : Fin 4 ⊕ (Fin tris.length × Fin 3)) : ℤ :=
  match x with
  | .inl 0 => c4.1
  | .inl 1 => c4.2.1
  | .inl 2 => c4.2.2.1
  | .inl 3 => c4.2.2.2
  | .inr p => triangleListLabel tris p

/-- Outgoing arc difference label on `Fin 4 ⊕ (Fin tris.length × Fin 3)`. -/
def c4TriangleArcDiff (c4 : ℤ × ℤ × ℤ × ℤ) (tris : List (ℤ × ℤ × ℤ))
    (x : Fin 4 ⊕ (Fin tris.length × Fin 3)) : ℤ :=
  match x with
  | .inl 0 => c4.2.1 - c4.1
  | .inl 1 => c4.2.2.1 - c4.2.1
  | .inl 2 => c4.2.2.2 - c4.2.2.1
  | .inl 3 => c4.1 - c4.2.2.2
  | .inr p => triangleArcDiff tris p

private def c4FlatIdx {n : ℕ} (x : Fin 4 ⊕ (Fin n × Fin 3)) : Fin (4 + 3 * n) :=
  match x with
  | .inl a => ⟨a.1, by omega⟩
  | .inr p => ⟨4 + (triFlatIdx p).1, by omega⟩

private theorem c4FlatIdx_injective {n : ℕ} : Injective (c4FlatIdx (n := n)) := by
  intro x y h
  have hval : (c4FlatIdx x).1 = (c4FlatIdx y).1 := congrArg Fin.val h
  rcases x with a | p <;> rcases y with b | q
  · dsimp [c4FlatIdx] at hval; exact congrArg Sum.inl (Fin.ext hval)
  · dsimp [c4FlatIdx] at hval; omega
  · dsimp [c4FlatIdx] at hval; omega
  · dsimp [c4FlatIdx] at hval
    exact congrArg Sum.inr (triFlatIdx_injective (Fin.ext (by omega)))

private theorem c4TriangleVertList_getElem_c4FlatIdx (c4 : ℤ × ℤ × ℤ × ℤ)
    (tris : List (ℤ × ℤ × ℤ)) (x : Fin 4 ⊕ (Fin tris.length × Fin 3)) :
    (c4TriangleVertList c4 tris)[(c4FlatIdx x).1]'(by
      simp only [c4TriangleVertList, List.length_append, List.length_cons, List.length_nil,
        triangleVertList_length]
      exact (c4FlatIdx x).2) =
      c4TriangleLabel c4 tris x := by
  rcases x with a | p
  · fin_cases a <;> rfl
  · simp only [c4TriangleVertList, c4FlatIdx]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
    exact triangleVertList_getElem_triFlatIdx tris p

private theorem c4TriangleDiffList_getElem_c4FlatIdx (c4 : ℤ × ℤ × ℤ × ℤ)
    (tris : List (ℤ × ℤ × ℤ)) (x : Fin 4 ⊕ (Fin tris.length × Fin 3)) :
    (c4TriangleDiffList c4 tris)[(c4FlatIdx x).1]'(by
      simp only [c4TriangleDiffList, List.length_append, List.length_cons, List.length_nil,
        triangleDiffList_length]
      exact (c4FlatIdx x).2) =
      c4TriangleArcDiff c4 tris x := by
  rcases x with a | p
  · fin_cases a <;> rfl
  · simp only [c4TriangleDiffList, c4FlatIdx]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
    exact triangleDiffList_getElem_triFlatIdx tris p

/-- Decidable check that `(c4, tris)` defines a graceful difference labeling of
`\overrightarrow{C_4} + tris.length \overrightarrow{C_3}`. -/
def validC4TriangleList (c4 : ℤ × ℤ × ℤ × ℤ) (tris : List (ℤ × ℤ × ℤ)) : Bool :=
  let vs := c4TriangleVertList c4 tris
  let ds := c4TriangleDiffList c4 tris
  decide vs.Nodup &&
    vs.all (fun z ↦ decide (1 ≤ z ∧ z ≤ 4 + 3 * (tris.length : ℤ))) &&
    decide ds.Nodup

private theorem diffLabel_c4TriangleLabel_eq {c4 : ℤ × ℤ × ℤ × ℤ} {tris : List (ℤ × ℤ × ℤ)}
    {x y : Fin 4 ⊕ (Fin tris.length × Fin 3)}
    (hadj : ((Digraph.directedCycle 4).sum
      (Digraph.disjointCopies (Fin tris.length) (Digraph.directedCycle 3))).Adj x y) :
    diffLabel (c4TriangleLabel c4 tris) x y = c4TriangleArcDiff c4 tris x := by
  rcases x with a | p <;> rcases y with b | q
  · rcases directedCycle4_adj_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rfl
  · exact hadj.elim
  · exact hadj.elim
  · exact diffLabel_triangleListLabel_eq hadj

/-- Soundness of `validC4TriangleList`: any valid witness yields `HasGracefulDifferenceLabeling` on
`\overrightarrow{C_4} + tris.length \overrightarrow{C_3}`. -/
theorem hasGracefulDifferenceLabeling_of_validC4TriangleList {c4 : ℤ × ℤ × ℤ × ℤ}
    {tris : List (ℤ × ℤ × ℤ)} (hvalid : validC4TriangleList c4 tris = true) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin tris.length) (Digraph.directedCycle 3))) := by
  unfold validC4TriangleList at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨⟨hvnodup, hvrange⟩, hdnodup⟩
  have hvinj : Injective (c4TriangleLabel c4 tris) := by
    intro x y hxy
    rw [← c4TriangleVertList_getElem_c4FlatIdx, ← c4TriangleVertList_getElem_c4FlatIdx] at hxy
    have hidx := (List.Nodup.getElem_inj_iff hvnodup).mp hxy
    exact c4FlatIdx_injective (Fin.ext hidx)
  have hdinj : Injective (c4TriangleArcDiff c4 tris) := by
    intro x y hxy
    rw [← c4TriangleDiffList_getElem_c4FlatIdx, ← c4TriangleDiffList_getElem_c4FlatIdx] at hxy
    have hidx := (List.Nodup.getElem_inj_iff hdnodup).mp hxy
    exact c4FlatIdx_injective (Fin.ext hidx)
  have hcard : (Fintype.card (Fin 4 ⊕ (Fin tris.length × Fin 3)) : ℤ) =
      4 + 3 * (tris.length : ℤ) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]; ring
  refine ⟨c4TriangleLabel c4 tris, ?_, ?_⟩
  · refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) hvinj
    rw [hcard, ← c4TriangleVertList_getElem_c4FlatIdx]
    exact hvrange _ (List.getElem_mem _)
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hdiff
    rw [diffLabel_c4TriangleLabel_eq h₁, diffLabel_c4TriangleLabel_eq h₂] at hdiff
    have hx : x₁ = x₂ := hdinj hdiff
    subst hx
    rcases x₁ with a | p <;> rcases y₁ with b₁ | q₁ <;> rcases y₂ with b₂ | q₂
    all_goals
      try exact h₁.elim
      try exact h₂.elim
    · rw [Digraph.sum_adj_inl_inl, Digraph.directedCycle_adj] at h₁ h₂
      exact ⟨rfl, congrArg Sum.inl (Fin.ext (h₁.symm.trans h₂))⟩
    · rw [Digraph.sum_adj_inr_inr, Digraph.disjointCopies_adj, Digraph.directedCycle_adj] at h₁ h₂
      refine ⟨rfl, congrArg Sum.inr (Prod.ext (h₁.1.symm.trans h₂.1) (Fin.ext ?_))⟩
      exact h₁.2.symm.trans h₂.2

end DecidableVerifiers

section ConcreteBaseCases

/-- Lemma 7 base cases (`2 ≤ n ≤ 9`, Figures 1–8): `n\overrightarrow{C_3}` admits a graceful
difference labeling with arc magnitudes at most `3n - 2` and at most one arc of magnitude
`3n - 2`. -/
theorem hasBoundedGracefulDifferenceLabeling_disjointCopies_three_base {n : ℕ}
    (hn2 : 2 ≤ n) (hn9 : n ≤ 9) :
    HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin n) (Digraph.directedCycle 3)) (3 * (n : ℤ) - 2) := by
  interval_cases n
  · exact hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList
      (tris := [(3, 6, 5), (1, 2, 4)]) (by decide)
  · exact hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList
      (tris := [(5, 7, 1), (4, 3, 6), (8, 9, 2)]) (by decide)
  · exact hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList
      (tris := [(9, 4, 3), (6, 10, 1), (12, 5, 2), (7, 8, 11)]) (by decide)
  · exact hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList
      (tris := [(5, 15, 14), (13, 2, 9), (11, 3, 6), (7, 8, 1), (10, 4, 12)]) (by decide)
  · exact hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList
      (tris := [(1, 12, 14), (13, 7, 8), (17, 15, 5), (18, 4, 10), (16, 9, 6), (11, 3, 2)])
      (by decide)
  · exact hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList
      (tris := [(12, 6, 17), (5, 2, 18), (7, 19, 15), (21, 11, 14), (20, 3, 1), (9, 10, 16),
        (13, 4, 8)]) (by decide)
  · exact hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList
      (tris := [(10, 14, 22), (1, 6, 20), (8, 5, 21), (13, 7, 2), (23, 3, 24), (9, 18, 11),
        (19, 4, 17), (12, 15, 16)]) (by decide)
  · exact hasBoundedGracefulDifferenceLabeling_of_validBoundedTriangleList
      (tris := [(19, 4, 22), (26, 3, 11), (20, 2, 7), (21, 14, 12), (24, 16, 10), (5, 15, 1),
        (13, 9, 25), (8, 27, 6), (17, 23, 18)]) (by decide)

/-- Lemma 8 base cases (`2 ≤ n ≤ 8`, Figures 9–15): `\overrightarrow{C_4} + n\overrightarrow{C_3}`
admits a graceful difference labeling. -/
theorem hasGracefulDifferenceLabeling_four_sum_disjointCopies_three_base {n : ℕ}
    (hn2 : 2 ≤ n) (hn8 : n ≤ 8) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin n) (Digraph.directedCycle 3))) := by
  interval_cases n
  · exact hasGracefulDifferenceLabeling_of_validC4TriangleList
      (c4 := (4, 2, 8, 7)) (tris := [(9, 5, 6), (1, 3, 10)]) (by decide)
  · exact hasGracefulDifferenceLabeling_of_validC4TriangleList
      (c4 := (1, 12, 5, 11)) (tris := [(7, 6, 9), (2, 3, 10), (4, 8, 13)]) (by decide)
  · exact hasGracefulDifferenceLabeling_of_validC4TriangleList
      (c4 := (5, 1, 7, 10)) (tris := [(8, 2, 9), (4, 14, 6), (13, 15, 12), (11, 16, 3)])
      (by decide)
  · exact hasGracefulDifferenceLabeling_of_validC4TriangleList
      (c4 := (14, 3, 8, 6))
      (tris := [(16, 11, 2), (7, 18, 10), (17, 19, 4), (15, 1, 5), (12, 13, 9)]) (by decide)
  · exact hasGracefulDifferenceLabeling_of_validC4TriangleList
      (c4 := (12, 10, 20, 3))
      (tris := [(21, 16, 6), (11, 14, 7), (22, 2, 4), (15, 9, 8), (13, 5, 17), (18, 19, 1)])
      (by decide)
  · exact hasGracefulDifferenceLabeling_of_validC4TriangleList
      (c4 := (25, 12, 18, 7))
      (tris := [(2, 13, 21), (8, 3, 15), (23, 11, 14), (5, 22, 20), (10, 4, 24), (1, 6, 19),
        (17, 9, 16)]) (by decide)
  · exact hasGracefulDifferenceLabeling_of_validC4TriangleList
      (c4 := (1, 27, 16, 10))
      (tris := [(13, 3, 26), (21, 7, 19), (2, 8, 28), (14, 9, 18), (4, 17, 20), (24, 25, 6),
        (22, 5, 12), (15, 23, 11)]) (by decide)

end ConcreteBaseCases

end Papers.arxiv_1908_11300
