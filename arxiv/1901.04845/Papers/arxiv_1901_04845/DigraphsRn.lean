module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez and
   Raúl González-Silva, "Semi-Grundy Function, an hereditary approach to Grundy function",
   arXiv:1901.04845 (v1), https://arxiv.org/abs/1901.04845. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Grundy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Recursive Digraphs $R_n$ with Arbitrarily Separated Grundy Maxima

This module formalizes Section 5 of Hortensia Galeana-Sánchez and Raúl González-Silva,
*Semi-Grundy Function, an hereditary approach to Grundy function* (`arXiv:1901.04845v1`),
constructing the recursive family of finite oriented bipartite digraphs $R_n$ (`n ≥ 2`) on vertex
type `ZMod 4 × Fin (n + 1)` together with two distinct Grundy functions $g_1^{(n)}$ and
$g_2^{(n)}$ whose maximum values are `1` and `n`, respectively, and deducing that every natural
number `n` occurs as the difference between the maximum values of two Grundy functions on a finite
nonempty oriented digraph:

1. **Base digraph $R_2$, recursive step, and closed-form family $R_n$**:
   `Papers.arxiv_1901_04845.galeanaBaseDigraph` on `ZMod 4 × Fin 3`, the recursive extension step
   `Papers.arxiv_1901_04845.galeanaStep` adjoining the four top-level vertices
   `{0, 1, 2, 3} × {m + 1}` with parity-alternating downward arcs, the uniform family
   `Papers.arxiv_1901_04845.galeanaDigraph` on `ZMod 4 × Fin (n + 1)`, exact agreement
   `Papers.arxiv_1901_04845.galeanaDigraph_two` and `Papers.arxiv_1901_04845.galeanaDigraph_succ`
   (`2 ≤ n`), independence of the top level `Papers.arxiv_1901_04845.isIndepSet_galeanaTopLevel`,
   absence of incoming arcs into the top level
   `Papers.arxiv_1901_04845.not_adj_galeanaTopLevel_right` (`2 ≤ n`), and the induced-subdigraph
   isomorphisms `Papers.arxiv_1901_04845.galeanaStepInduceIso` and
   `Papers.arxiv_1901_04845.galeanaDigraphInduceIso`.
2. **Grundy functions $g_1^{(n)}$ and $g_2^{(n)}$, orientation, and bipartiteness**:
   the binary parity valuation `Papers.arxiv_1901_04845.galeanaGrundyOne` (`(x.val + p.val) % 2`)
   and the level projection `Papers.arxiv_1901_04845.galeanaGrundyTwo` (`p.val`), restriction
   compatibility under `Fin.castSucc`, asymmetry
   `Papers.arxiv_1901_04845.isOriented_galeanaDigraph`, underlying bipartiteness
   `Papers.arxiv_1901_04845.isBipartiteWith_toSimpleGraphInclusive_galeanaDigraph` and
   `Papers.arxiv_1901_04845.isBipartite_toSimpleGraphInclusive_galeanaDigraph`, absence of odd
   directed closed walks `Papers.arxiv_1901_04845.hasNoOddCycle_galeanaDigraph` and
   kernel-perfection `Papers.arxiv_1901_04845.isKernelPerfect_galeanaDigraph`, recursive and
   closed-form Grundy proofs `Papers.arxiv_1901_04845.isGrundy_galeanaGrundyOne` (sharp at `2 ≤ n`,
   characterized by `Papers.arxiv_1901_04845.isGrundy_galeanaGrundyOne_iff`) and
   `Papers.arxiv_1901_04845.isGrundy_galeanaGrundyTwo`, distinctness
   `Papers.arxiv_1901_04845.galeanaGrundyOne_ne_galeanaGrundyTwo`, and exact maxima `1` and `n`.
3. **Unbounded separation of Grundy maxima**:
   `Papers.arxiv_1901_04845.exists_digraph_two_isGrundy_sSup_sub_eq`,
   `Papers.arxiv_1901_04845.exists_digraph_two_isGrundy_int_sSup_sub_eq`, and
   `Papers.arxiv_1901_04845.exists_digraph_two_isGrundy_sup'_sub_eq`, witnessing `n = 0` via
   `Digraph.directedCycleZModFour` and `n ≥ 1` via
   `Papers.arxiv_1901_04845.galeanaDigraph (n + 1)`.

## Main declarations

- `Papers.arxiv_1901_04845.galeanaBaseDigraph`, `Papers.arxiv_1901_04845.galeanaStep`,
  `Papers.arxiv_1901_04845.galeanaDigraph`, `Papers.arxiv_1901_04845.galeanaDigraph_two`,
  `Papers.arxiv_1901_04845.galeanaDigraph_succ`
- `Papers.arxiv_1901_04845.isIndepSet_galeanaTopLevel`,
  `Papers.arxiv_1901_04845.not_adj_galeanaTopLevel_right`,
  `Papers.arxiv_1901_04845.galeanaStepInduceIso`,
  `Papers.arxiv_1901_04845.galeanaDigraphInduceIso`
- `Papers.arxiv_1901_04845.galeanaGrundyOne`, `Papers.arxiv_1901_04845.galeanaGrundyTwo`,
  `Papers.arxiv_1901_04845.galeanaGrundyOne_castSucc`,
  `Papers.arxiv_1901_04845.galeanaGrundyTwo_castSucc`
- `Papers.arxiv_1901_04845.isOriented_galeanaDigraph`,
  `Papers.arxiv_1901_04845.isLoopless_galeanaDigraph`,
  `Papers.arxiv_1901_04845.isBipartiteWith_toSimpleGraphInclusive_galeanaDigraph`,
  `Papers.arxiv_1901_04845.isBipartite_toSimpleGraphInclusive_galeanaDigraph`,
  `Papers.arxiv_1901_04845.hasNoOddCycle_galeanaDigraph`,
  `Papers.arxiv_1901_04845.isKernelPerfect_galeanaDigraph`
- `Papers.arxiv_1901_04845.isGrundy_galeanaGrundyOne`,
  `Papers.arxiv_1901_04845.isGrundy_galeanaGrundyOne_iff`,
  `Papers.arxiv_1901_04845.isGrundy_galeanaGrundyTwo`,
  `Papers.arxiv_1901_04845.galeanaGrundyOne_ne_galeanaGrundyTwo`,
  `Papers.arxiv_1901_04845.sSup_range_galeanaGrundyOne`,
  `Papers.arxiv_1901_04845.sSup_range_galeanaGrundyTwo`,
  `Papers.arxiv_1901_04845.sSup_range_galeanaGrundyTwo_sub_one`,
  `Papers.arxiv_1901_04845.galeanaDigraph_two_isGrundy_and_sSup`
- `Papers.arxiv_1901_04845.exists_digraph_two_isGrundy_sSup_sub_eq`,
  `Papers.arxiv_1901_04845.exists_digraph_two_isGrundy_int_sSup_sub_eq`,
  `Papers.arxiv_1901_04845.exists_digraph_two_isGrundy_sup'_sub_eq`

## Source correspondence

- `semigrundy-arxiv.tex` (`arXiv:1901.04845v1`, Section 5):
  - Lines 770–785 & Figure 1 (`\label{f1}`): base digraph $R_2$ (`galeanaBaseDigraph`) and
    functions $g_1^{(2)}, g_2^{(2)}$ (`isGrundy_galeanaBaseDigraph_one`,
    `isGrundy_galeanaBaseDigraph_two`).
  - Lines 786–820 & Figure 8 (`\label{R_3}`): recursive step $R_n \mapsto R_{n+1}$
    (`galeanaStep`), uniform family $R_n$ (`galeanaDigraph`), and recursive identities
    (`galeanaDigraph_two`, `galeanaDigraph_succ`, `galeanaStepInduceIso`,
    `galeanaDigraphInduceIso`).
  - Lines 822–830 & 837–840: Grundy functions $g_1^{(n)}, g_2^{(n)}$
    (`galeanaGrundyOne`, `galeanaGrundyTwo`, `galeanaGrundyOne_eq_ite`,
    `galeanaGrundyOne_castSucc`, `galeanaGrundyTwo_castSucc`).
  - Remark 5.1 (lines 831–834) & line 849: bipartiteness of $R_n$ via the two-valued Grundy
    function $g_1^{(n)}$ (`isBipartiteWith_toSimpleGraphInclusive_galeanaDigraph`,
    `isBipartite_toSimpleGraphInclusive_galeanaDigraph`,
    `hasNoOddCycle_galeanaDigraph`, `isKernelPerfect_galeanaDigraph`).
  - Lines 841–859: top-level independence (`isIndepSet_galeanaStep_topLevel`,
    `isIndepSet_galeanaTopLevel`), absence of arcs ending in the top level
    (`not_galeanaStep_adj_last_right`, `not_adj_galeanaTopLevel_right`), and inductive Grundy
    proofs and maxima (`isGrundy_galeanaStep_one`, `isGrundy_galeanaStep_two`,
    `isGrundy_galeanaGrundyOne`, `isGrundy_galeanaGrundyTwo`, `sSup_range_galeanaGrundyOne`,
    `sSup_range_galeanaGrundyTwo`, `galeanaDigraph_two_isGrundy_and_sSup`).
  - Theorem 5.1 (`\label{R_n}`, lines 862–865):
    `exists_digraph_two_isGrundy_sSup_sub_eq`,
    `exists_digraph_two_isGrundy_int_sSup_sub_eq`,
    `exists_digraph_two_isGrundy_sup'_sub_eq`.
-/

public section

open _root_.Digraph

namespace Papers.arxiv_1901_04845

/-! ### 1. Recursive Construction of the Digraph Family $R_n$ -/

section Construction

/-- The base `12`-vertex oriented digraph on `ZMod 4 × Fin 3` with arcs `(x, 0) → (x + 1, 2)`
forming a directed `4`-cycle across levels `0` and `2`, vertical arcs `(x, 1) → (x, 0)` and
`(x, 2) → (x, 1)`, and diagonal arcs `(x, 2) → (x + 1, 0)`. -/
@[expose] def galeanaBaseDigraph : Digraph (ZMod 4 × Fin 3) where
  Adj p q :=
    (p.2.val = 0 ∧ q.2.val = 2 ∧ q.1 = p.1 + 1) ∨
    (p.2.val = 1 ∧ q.2.val = 0 ∧ q.1 = p.1) ∨
    (p.2.val = 2 ∧ q.2.val = 1 ∧ q.1 = p.1) ∨
    (p.2.val = 2 ∧ q.2.val = 0 ∧ q.1 = p.1 + 1)

/-- Definitional unfolding of `Papers.arxiv_1901_04845.galeanaBaseDigraph`. -/
lemma galeanaBaseDigraph_def :
    galeanaBaseDigraph =
      ⟨fun p q : ZMod 4 × Fin 3 ↦
        (p.2.val = 0 ∧ q.2.val = 2 ∧ q.1 = p.1 + 1) ∨
        (p.2.val = 1 ∧ q.2.val = 0 ∧ q.1 = p.1) ∨
        (p.2.val = 2 ∧ q.2.val = 1 ∧ q.1 = p.1) ∨
        (p.2.val = 2 ∧ q.2.val = 0 ∧ q.1 = p.1 + 1)⟩ := rfl

/-- Adjacency characterization in `galeanaBaseDigraph`. -/
@[simp, grind =] theorem galeanaBaseDigraph_adj (p q : ZMod 4 × Fin 3) :
    galeanaBaseDigraph.Adj p q ↔
      (p.2.val = 0 ∧ q.2.val = 2 ∧ q.1 = p.1 + 1) ∨
      (p.2.val = 1 ∧ q.2.val = 0 ∧ q.1 = p.1) ∨
      (p.2.val = 2 ∧ q.2.val = 1 ∧ q.1 = p.1) ∨
      (p.2.val = 2 ∧ q.2.val = 0 ∧ q.1 = p.1 + 1) := .rfl

/-- One recursive extension step from `ZMod 4 × Fin (m + 1)` to `ZMod 4 × Fin (m + 2)`: existing
arcs on levels `≤ m` are inherited from `D`, no arcs enter level `m + 1`, the top level
`ZMod 4 × {Fin.last (m + 1)}` is independent, and `(x, Fin.last (m + 1))` sends arcs to `(x, k)`
for `k = m - 2i` (`0 ≤ k ≤ m`) and to `(x + 1, k)` for `k = m - (2i + 1)` (`0 ≤ k ≤ m - 1`). -/
@[expose] def galeanaStep (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1))) :
    Digraph (ZMod 4 × Fin (m + 2)) where
  Adj p q :=
    (∃ (hp : p.2.val < m + 1) (hq : q.2.val < m + 1),
      D.Adj (p.1, ⟨p.2.val, hp⟩) (q.1, ⟨q.2.val, hq⟩)) ∨
    (p.2 = Fin.last (m + 1) ∧ q.2.val ≤ m ∧
      ((q.1 = p.1 ∧ ∃ i : ℕ, q.2.val + 2 * i = m) ∨
       (q.1 = p.1 + 1 ∧ q.2.val + 1 ≤ m ∧ ∃ i : ℕ, q.2.val + (2 * i + 1) = m)))

/-- Definitional unfolding of `Papers.arxiv_1901_04845.galeanaStep`. -/
lemma galeanaStep_def (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1))) :
    galeanaStep m D =
      ⟨fun p q : ZMod 4 × Fin (m + 2) ↦
        (∃ (hp : p.2.val < m + 1) (hq : q.2.val < m + 1),
          D.Adj (p.1, ⟨p.2.val, hp⟩) (q.1, ⟨q.2.val, hq⟩)) ∨
        (p.2 = Fin.last (m + 1) ∧ q.2.val ≤ m ∧
          ((q.1 = p.1 ∧ ∃ i : ℕ, q.2.val + 2 * i = m) ∨
           (q.1 = p.1 + 1 ∧ q.2.val + 1 ≤ m ∧ ∃ i : ℕ, q.2.val + (2 * i + 1) = m)))⟩ := rfl

/-- Characterization of adjacency in `galeanaStep m D`. -/
@[grind =] theorem galeanaStep_adj (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1)))
    (p q : ZMod 4 × Fin (m + 2)) :
    (galeanaStep m D).Adj p q ↔
      (∃ (hp : p.2.val < m + 1) (hq : q.2.val < m + 1),
        D.Adj (p.1, ⟨p.2.val, hp⟩) (q.1, ⟨q.2.val, hq⟩)) ∨
      (p.2 = Fin.last (m + 1) ∧ q.2.val ≤ m ∧
        ((q.1 = p.1 ∧ ∃ i : ℕ, q.2.val + 2 * i = m) ∨
         (q.1 = p.1 + 1 ∧ q.2.val + 1 ≤ m ∧ ∃ i : ℕ, q.2.val + (2 * i + 1) = m))) := .rfl

@[simp] theorem galeanaStep_adj_castSucc (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1)))
    (x y : ZMod 4) (a b : Fin (m + 1)) :
    (galeanaStep m D).Adj (x, a.castSucc) (y, b.castSucc) ↔ D.Adj (x, a) (y, b) := by
  rw [galeanaStep_adj]
  refine ⟨?_, fun h ↦ .inl ⟨a.isLt, b.isLt, h⟩⟩
  rintro (⟨_, _, h⟩ | ⟨hlast, -⟩)
  · exact h
  · exact absurd (congrArg Fin.val hlast) (Nat.ne_of_lt a.isLt)

/-- In `galeanaStep m D`, no arc ends at a top-level vertex `(y, Fin.last (m + 1))`. -/
@[simp] theorem not_galeanaStep_adj_last_right (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1)))
    (p : ZMod 4 × Fin (m + 2)) (y : ZMod 4) :
    ¬ (galeanaStep m D).Adj p (y, Fin.last (m + 1)) := by
  rw [galeanaStep_adj]
  rintro (⟨_, hq, -⟩ | ⟨_, hq, -⟩) <;> simp [Fin.val_last] at hq

@[simp] theorem galeanaStep_adj_last_left (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1)))
    (x : ZMod 4) (q : ZMod 4 × Fin (m + 2)) :
    (galeanaStep m D).Adj (x, Fin.last (m + 1)) q ↔
      q.2.val ≤ m ∧
        ((q.1 = x ∧ ∃ i : ℕ, q.2.val + 2 * i = m) ∨
         (q.1 = x + 1 ∧ q.2.val + 1 ≤ m ∧ ∃ i : ℕ, q.2.val + (2 * i + 1) = m)) := by
  rw [galeanaStep_adj]
  refine ⟨?_, fun h ↦ .inr ⟨rfl, h⟩⟩
  rintro (⟨hp, -⟩ | ⟨-, h⟩)
  · simp [Fin.val_last] at hp
  · exact h

/-- In `galeanaStep m D`, the newly adjoined top level `{(x, Fin.last (m + 1)) | x : ZMod 4}` is an
independent vertex set. -/
theorem isIndepSet_galeanaStep_topLevel (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1))) :
    IsIndepSet (galeanaStep m D) {(x, Fin.last (m + 1)) | x : ZMod 4} := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hadj
  exact not_galeanaStep_adj_last_right m D (x, Fin.last (m + 1)) y hadj

/-- Canonical digraph isomorphism from the subdigraph of `galeanaStep m D` induced by the vertices
below `Fin.last (m + 1)` onto `D`. -/
@[expose] def galeanaStepInduceIso (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1))) :
    ((galeanaStep m D).induce {p : ZMod 4 × Fin (m + 2) | p.2 ≠ Fin.last (m + 1)}).Iso D where
  toFun p := (p.1.1, ⟨p.1.2.val, Nat.lt_of_le_of_ne (Fin.is_le p.1.2) fun h ↦ p.2 (Fin.ext h)⟩)
  invFun q := ⟨(q.1, q.2.castSucc), Fin.castSucc_ne_last q.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Fin.ext rfl))
  right_inv q := Prod.ext rfl (Fin.ext rfl)
  map_rel_iff' := by
    intro p q
    have hp : p.1.2.val < m + 1 := Nat.lt_of_le_of_ne (Fin.is_le p.1.2) fun h ↦ p.2 (Fin.ext h)
    have hq : q.1.2.val < m + 1 := Nat.lt_of_le_of_ne (Fin.is_le q.1.2) fun h ↦ q.2 (Fin.ext h)
    have hp_eq : p.1 = (p.1.1, (⟨p.1.2.val, hp⟩ : Fin (m + 1)).castSucc) :=
      Prod.ext rfl (Fin.ext rfl)
    have hq_eq : q.1 = (q.1.1, (⟨q.1.2.val, hq⟩ : Fin (m + 1)).castSucc) :=
      Prod.ext rfl (Fin.ext rfl)
    rw [induce_adj, hp_eq, hq_eq, galeanaStep_adj_castSucc]
    rfl

@[simp] theorem galeanaStepInduceIso_apply (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1)))
    (p : {p : ZMod 4 × Fin (m + 2) | p.2 ≠ Fin.last (m + 1)}) :
    galeanaStepInduceIso m D p =
      (p.1.1, ⟨p.1.2.val, Nat.lt_of_le_of_ne (Fin.is_le p.1.2) fun h ↦ p.2 (Fin.ext h)⟩) := rfl

@[simp] theorem galeanaStepInduceIso_symm_apply (m : ℕ) (D : Digraph (ZMod 4 × Fin (m + 1)))
    (q : ZMod 4 × Fin (m + 1)) :
    (galeanaStepInduceIso m D).symm q = ⟨(q.1, q.2.castSucc), Fin.castSucc_ne_last q.2⟩ := rfl

/-- The Galeana-Sánchez–González-Silva digraph on `ZMod 4 × Fin (n + 1)`: level `0` sends arcs
`(x, 0) → (x + 1, 2)` when `2 ≤ n`, and every level `p` sends downward arcs `(x, p) → (x, q)` at
odd level steps `p - q = 2i + 1` and `(x, p) → (x + 1, q)` at positive even level steps
`p - q = 2(i + 1)`. -/
@[expose] def galeanaDigraph (n : ℕ) : Digraph (ZMod 4 × Fin (n + 1)) where
  Adj p q :=
    (p.2.val = 0 ∧ q.2.val = 2 ∧ q.1 = p.1 + 1) ∨
    (q.2.val < p.2.val ∧
      ((q.1 = p.1 ∧ ∃ i : ℕ, q.2.val + (2 * i + 1) = p.2.val) ∨
       (q.1 = p.1 + 1 ∧ ∃ i : ℕ, q.2.val + 2 * (i + 1) = p.2.val)))

/-- Definitional unfolding of `Papers.arxiv_1901_04845.galeanaDigraph`. -/
lemma galeanaDigraph_def (n : ℕ) :
    galeanaDigraph n =
      ⟨fun p q : ZMod 4 × Fin (n + 1) ↦
        (p.2.val = 0 ∧ q.2.val = 2 ∧ q.1 = p.1 + 1) ∨
        (q.2.val < p.2.val ∧
          ((q.1 = p.1 ∧ ∃ i : ℕ, q.2.val + (2 * i + 1) = p.2.val) ∨
           (q.1 = p.1 + 1 ∧ ∃ i : ℕ, q.2.val + 2 * (i + 1) = p.2.val)))⟩ := rfl

/-- Characterization of adjacency in `galeanaDigraph n`. -/
@[grind =] theorem galeanaDigraph_adj (n : ℕ) (p q : ZMod 4 × Fin (n + 1)) :
    (galeanaDigraph n).Adj p q ↔
      (p.2.val = 0 ∧ q.2.val = 2 ∧ q.1 = p.1 + 1) ∨
      (q.2.val < p.2.val ∧
        ((q.1 = p.1 ∧ ∃ i : ℕ, q.2.val + (2 * i + 1) = p.2.val) ∨
         (q.1 = p.1 + 1 ∧ ∃ i : ℕ, q.2.val + 2 * (i + 1) = p.2.val))) := .rfl

/-- At `n = 2`, `galeanaDigraph 2` coincides identically with `galeanaBaseDigraph`. -/
@[simp] theorem galeanaDigraph_two : galeanaDigraph 2 = galeanaBaseDigraph := by
  ext p q
  rw [galeanaDigraph_adj, galeanaBaseDigraph_adj]
  have hp := p.2.isLt
  have hq := q.2.isLt
  constructor
  · rintro (h02 | ⟨hlt, ⟨heq, i, hi⟩ | ⟨heq, i, hi⟩⟩)
    · exact .inl h02
    · rcases (by omega : (p.2.val = 1 ∧ q.2.val = 0) ∨ (p.2.val = 2 ∧ q.2.val = 1)) with h1 | h2
      · exact .inr (.inl ⟨h1.1, h1.2, heq⟩)
      · exact .inr (.inr (.inl ⟨h2.1, h2.2, heq⟩))
    · have h20 : p.2.val = 2 ∧ q.2.val = 0 := by omega
      exact .inr (.inr (.inr ⟨h20.1, h20.2, heq⟩))
  · rintro (h02 | ⟨hp1, hq0, heq⟩ | ⟨hp2, hq1, heq⟩ | ⟨hp2, hq0, heq⟩)
    · exact .inl h02
    · exact .inr ⟨by omega, .inl ⟨heq, 0, by omega⟩⟩
    · exact .inr ⟨by omega, .inl ⟨heq, 0, by omega⟩⟩
    · exact .inr ⟨by omega, .inr ⟨heq, 0, by omega⟩⟩

/-- For every `n ≥ 2`, `galeanaDigraph (n + 1)` coincides identically with the recursive step
`galeanaStep n (galeanaDigraph n)`. -/
theorem galeanaDigraph_succ {n : ℕ} (hn : 2 ≤ n) :
    galeanaDigraph (n + 1) = galeanaStep n (galeanaDigraph n) := by
  ext p q
  rw [galeanaDigraph_adj, galeanaStep_adj]
  by_cases hp : p.2.val < n + 1
  · have hp_ne : p.2 ≠ Fin.last (n + 1) := fun h ↦ by
      rw [h, Fin.val_last] at hp; exact Nat.lt_irrefl _ hp
    by_cases hq : q.2.val < n + 1
    · refine ⟨fun h ↦ .inl ⟨hp, hq, ?_⟩, ?_⟩
      · rwa [galeanaDigraph_adj]
      · rintro (⟨_, _, hadj⟩ | ⟨hlast, -⟩)
        · rwa [galeanaDigraph_adj] at hadj
        · exact absurd hlast hp_ne
    · have hq_eq : q.2.val = n + 1 := by have := q.2.isLt; omega
      refine ⟨?_, ?_⟩
      · rintro (⟨_, hq2, -⟩ | ⟨hlt, -⟩) <;> omega
      · rintro (⟨_, hq', -⟩ | ⟨_, hqle, -⟩) <;> omega
  · have hp_val : p.2.val = n + 1 := by have := p.2.isLt; omega
    have hp_last : p.2 = Fin.last (n + 1) := Fin.ext (hp_val.trans (Fin.val_last (n + 1)).symm)
    refine ⟨?_, ?_⟩
    · rintro (⟨h0, -⟩ | ⟨hlt, ⟨heq, i, hi⟩ | ⟨heq, i, hi⟩⟩)
      · omega
      · exact .inr ⟨hp_last, by omega, .inl ⟨heq, i, by omega⟩⟩
      · exact .inr ⟨hp_last, by omega, .inr ⟨heq, by omega, i, by omega⟩⟩
    · rintro (⟨hp', -⟩ | ⟨-, hle, ⟨heq, i, hi⟩ | ⟨heq, _, i, hi⟩⟩)
      · exact absurd hp' hp
      · exact .inr ⟨by omega, .inl ⟨heq, i, by omega⟩⟩
      · exact .inr ⟨by omega, .inr ⟨heq, i, by omega⟩⟩

/-- In every `galeanaDigraph n`, the top level `{(x, Fin.last n) | x : ZMod 4}` is an independent
vertex set. -/
theorem isIndepSet_galeanaTopLevel (n : ℕ) :
    IsIndepSet (galeanaDigraph n) {(x, Fin.last n) | x : ZMod 4} := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hadj
  rw [galeanaDigraph_adj] at hadj
  rcases hadj with ⟨h0, h2, -⟩ | ⟨hlt, -⟩
  · simp only [Fin.val_last] at h0 h2; omega
  · simp only [Fin.val_last] at hlt; omega

/-- For every `n ≥ 2`, no arc in `galeanaDigraph (n + 1)` ends at a top-level vertex
`(x, Fin.last (n + 1))`. -/
theorem not_adj_galeanaTopLevel_right {n : ℕ} (hn : 2 ≤ n)
    (p : ZMod 4 × Fin (n + 2)) (x : ZMod 4) :
    ¬ (galeanaDigraph (n + 1)).Adj p (x, Fin.last (n + 1)) := by
  rw [galeanaDigraph_succ hn]
  exact not_galeanaStep_adj_last_right n (galeanaDigraph n) p x

/-- Canonical digraph isomorphism from the subdigraph of `galeanaDigraph (n + 1)` induced by all
vertices below `Fin.last (n + 1)` onto `galeanaDigraph n`. -/
@[expose] def galeanaDigraphInduceIso (n : ℕ) :
    ((galeanaDigraph (n + 1)).induce {p : ZMod 4 × Fin (n + 2) | p.2 ≠ Fin.last (n + 1)}).Iso
      (galeanaDigraph n) where
  toFun p := (p.1.1, ⟨p.1.2.val, Nat.lt_of_le_of_ne (Fin.is_le p.1.2) fun h ↦ p.2 (Fin.ext h)⟩)
  invFun q := ⟨(q.1, q.2.castSucc), Fin.castSucc_ne_last q.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Fin.ext rfl))
  right_inv q := Prod.ext rfl (Fin.ext rfl)
  map_rel_iff' := by simp [induce_adj, galeanaDigraph_adj]

@[simp] theorem galeanaDigraphInduceIso_apply (n : ℕ)
    (p : {p : ZMod 4 × Fin (n + 2) | p.2 ≠ Fin.last (n + 1)}) :
    galeanaDigraphInduceIso n p =
      (p.1.1, ⟨p.1.2.val, Nat.lt_of_le_of_ne (Fin.is_le p.1.2) fun h ↦ p.2 (Fin.ext h)⟩) := rfl

@[simp] theorem galeanaDigraphInduceIso_symm_apply (n : ℕ) (q : ZMod 4 × Fin (n + 1)) :
    (galeanaDigraphInduceIso n).symm q = ⟨(q.1, q.2.castSucc), Fin.castSucc_ne_last q.2⟩ := rfl

end Construction

/-! ### 2. Orientation, Bipartiteness, and the Two Grundy Functions $g_1^{(n)}$ and $g_2^{(n)}$ -/

section GrundyFunctions

private lemma val_add_one_mod_two (x : ZMod 4) : (x + 1).val % 2 = (x.val + 1) % 2 := by
  fin_cases x <;> decide

private lemma val_add_one_add_mod_two (x : ZMod 4) (b : ℕ) :
    ((x + 1).val + b) % 2 = (x.val + 1 + b) % 2 := by
  rw [Nat.add_mod, val_add_one_mod_two, ← Nat.add_mod]

private lemma ne_add_two_zmod_four : ∀ x : ZMod 4, x + 1 + 1 ≠ x := by
  decide

private lemma zmod_four_val_one : (1 : ZMod 4).val = 1 := rfl

/-- The binary parity map `p ↦ (p.1.val + p.2.val) % 2` on `ZMod 4 × Fin (n + 1)`. -/
@[expose] def galeanaGrundyOne (n : ℕ) (p : ZMod 4 × Fin (n + 1)) : ℕ :=
  (p.1.val + p.2.val) % 2

/-- Definitional unfolding of `Papers.arxiv_1901_04845.galeanaGrundyOne`. -/
lemma galeanaGrundyOne_def (n : ℕ) (p : ZMod 4 × Fin (n + 1)) :
    galeanaGrundyOne n p = (p.1.val + p.2.val) % 2 := rfl

@[simp, grind =] theorem galeanaGrundyOne_apply (n : ℕ) (x : ZMod 4) (k : Fin (n + 1)) :
    galeanaGrundyOne n (x, k) = (x.val + k.val) % 2 := rfl

/-- Piecewise `0`/`1` characterization of `galeanaGrundyOne n p` according to `(p.1.val + p.2.val)`
modulo `2`. -/
theorem galeanaGrundyOne_eq_ite (n : ℕ) (p : ZMod 4 × Fin (n + 1)) :
    galeanaGrundyOne n p = if (p.1.val + p.2.val) % 2 = 0 then 0 else 1 := by
  rw [galeanaGrundyOne_def]
  split_ifs with h <;> omega

/-- Every value of `galeanaGrundyOne n` is strictly less than `2`. -/
theorem galeanaGrundyOne_lt_two (n : ℕ) (p : ZMod 4 × Fin (n + 1)) :
    galeanaGrundyOne n p < 2 :=
  Nat.mod_lt _ (by decide)

/-- Compatibility of `galeanaGrundyOne` with level inclusion `Fin.castSucc` from `Fin (n + 1)` into
`Fin (n + 2)`. -/
@[simp] theorem galeanaGrundyOne_castSucc (n : ℕ) (x : ZMod 4) (k : Fin (n + 1)) :
    galeanaGrundyOne (n + 1) (x, k.castSucc) = galeanaGrundyOne n (x, k) := rfl

/-- The level projection `p ↦ p.2.val` on `ZMod 4 × Fin (n + 1)`. -/
@[expose] def galeanaGrundyTwo (n : ℕ) (p : ZMod 4 × Fin (n + 1)) : ℕ :=
  p.2.val

/-- Definitional unfolding of `Papers.arxiv_1901_04845.galeanaGrundyTwo`. -/
lemma galeanaGrundyTwo_def (n : ℕ) (p : ZMod 4 × Fin (n + 1)) :
    galeanaGrundyTwo n p = p.2.val := rfl

@[simp, grind =] theorem galeanaGrundyTwo_apply (n : ℕ) (x : ZMod 4) (k : Fin (n + 1)) :
    galeanaGrundyTwo n (x, k) = k.val := rfl

/-- Compatibility of `galeanaGrundyTwo` with level inclusion `Fin.castSucc` from `Fin (n + 1)` into
`Fin (n + 2)`. -/
@[simp] theorem galeanaGrundyTwo_castSucc (n : ℕ) (x : ZMod 4) (k : Fin (n + 1)) :
    galeanaGrundyTwo (n + 1) (x, k.castSucc) = galeanaGrundyTwo n (x, k) := rfl

/-- The base digraph `galeanaBaseDigraph` is oriented (asymmetric). -/
theorem isOriented_galeanaBaseDigraph : galeanaBaseDigraph.IsOriented := by
  intro p q hpq hqp
  rw [galeanaBaseDigraph_adj] at hpq hqp
  rcases hpq with ⟨hp0, hq2, hqp1⟩ | ⟨hp1, hq0, -⟩ | ⟨hp2, hq1, -⟩ | ⟨hp2, hq0, hqp1⟩
  · rcases hqp with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, _, hpq1⟩
    · omega
    · omega
    · omega
    · exact ne_add_two_zmod_four p.1 (hqp1 ▸ hpq1).symm
  · rcases hqp with ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  · rcases hqp with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  · rcases hqp with ⟨-, _, hpq1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ne_add_two_zmod_four q.1 (hpq1 ▸ hqp1).symm
    · omega
    · omega
    · omega

/-- Extending any oriented digraph on `ZMod 4 × Fin (m + 1)` by `galeanaStep m` preserves
orientation (asymmetry). -/
theorem IsOriented.galeanaStep {m : ℕ} {D : Digraph (ZMod 4 × Fin (m + 1))} (hD : D.IsOriented) :
    (galeanaStep m D).IsOriented := by
  intro p q hpq hqp
  rw [galeanaStep_adj] at hpq hqp
  rcases hpq with ⟨hp, hq, hadj1⟩ | ⟨hplast, hqle, -⟩
  · rcases hqp with ⟨hq', hp', hadj2⟩ | ⟨hqlast, -⟩
    · exact hD hadj1 hadj2
    · simp [hqlast, Fin.val_last] at hq
  · rcases hqp with ⟨_, hp', -⟩ | ⟨_, hple, -⟩
    · simp [hplast, Fin.val_last] at hp'
    · simp [hplast, Fin.val_last] at hple

/-- Every digraph `galeanaDigraph n` is oriented (asymmetric). -/
theorem isOriented_galeanaDigraph (n : ℕ) : (galeanaDigraph n).IsOriented := by
  intro p q hpq hqp
  rw [galeanaDigraph_adj] at hpq hqp
  rcases hpq with ⟨hp0, hq2, hqp1⟩ | ⟨hlt1, hrest1⟩
  · rcases hqp with ⟨hq0, -⟩ | ⟨_, ⟨_, i, hi⟩ | ⟨hpq1, -⟩⟩
    · omega
    · omega
    · exact ne_add_two_zmod_four p.1 (hqp1 ▸ hpq1).symm
  · rcases hqp with ⟨hq0, hp2, hpq1⟩ | ⟨hlt2, -⟩
    · rcases hrest1 with ⟨_, i, hi⟩ | ⟨hqp1, -⟩
      · omega
      · exact ne_add_two_zmod_four q.1 (hpq1 ▸ hqp1).symm
    · omega

/-- Every digraph `galeanaDigraph n` is loopless. -/
theorem isLoopless_galeanaDigraph (n : ℕ) : (galeanaDigraph n).IsLoopless :=
  (isOriented_galeanaDigraph n).isLoopless

/-- Adjacent vertices in `galeanaDigraph n` always have distinct `galeanaGrundyOne n` parities. -/
theorem galeanaGrundyOne_ne_of_adj {n : ℕ} {p q : ZMod 4 × Fin (n + 1)}
    (h : (galeanaDigraph n).Adj p q) : galeanaGrundyOne n q ≠ galeanaGrundyOne n p := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  rw [galeanaDigraph_adj] at h
  dsimp only at h
  simp only [galeanaGrundyOne_apply]
  rcases h with ⟨ha, hb, rfl⟩ | ⟨_, ⟨rfl, i, hi⟩ | ⟨rfl, i, hi⟩⟩
  · rw [val_add_one_add_mod_two]; omega
  · omega
  · rw [val_add_one_add_mod_two]; omega

/-- For every `n : ℕ`, the underlying undirected simple graph of `galeanaDigraph n` is bipartite
with respect to the `0`-fiber and `1`-fiber of `galeanaGrundyOne n`. -/
theorem isBipartiteWith_toSimpleGraphInclusive_galeanaDigraph (n : ℕ) :
    (galeanaDigraph n).toSimpleGraphInclusive.IsBipartiteWith
      {p | galeanaGrundyOne n p = 0} {p | galeanaGrundyOne n p = 1} where
  disjoint := Set.disjoint_left.mpr fun p hp0 hp1 ↦ by simp_all
  mem_of_adj := by
    intro p q hadj
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    have hneq : galeanaGrundyOne n p ≠ galeanaGrundyOne n q := by
      rcases hadj.2 with hpq | hqp
      · exact (galeanaGrundyOne_ne_of_adj hpq).symm
      · exact galeanaGrundyOne_ne_of_adj hqp
    have hp2 := galeanaGrundyOne_lt_two n p
    have hq2 := galeanaGrundyOne_lt_two n q
    simp only [Set.mem_ofPred_eq]
    omega

/-- For every `n : ℕ`, the underlying undirected simple graph of `galeanaDigraph n` is bipartite. -/
theorem isBipartite_toSimpleGraphInclusive_galeanaDigraph (n : ℕ) :
    (galeanaDigraph n).toSimpleGraphInclusive.IsBipartite :=
  (isBipartiteWith_toSimpleGraphInclusive_galeanaDigraph n).isBipartite

private lemma galeanaGrundyOne_walk_parity {n : ℕ} {u v : ZMod 4 × Fin (n + 1)}
    (w : TauCeti.ArrowWalk (galeanaDigraph n).AdjHom u v) :
    (galeanaGrundyOne n v + TauCeti.ArrowWalk.length w) % 2 = galeanaGrundyOne n u := by
  induction w with
  | nil =>
    have hu := galeanaGrundyOne_lt_two n u
    change (galeanaGrundyOne n u + 0) % 2 = galeanaGrundyOne n u
    omega
  | @cons x y q e ih =>
    have hneq : galeanaGrundyOne n y ≠ galeanaGrundyOne n x := galeanaGrundyOne_ne_of_adj e.down
    have hx := galeanaGrundyOne_lt_two n x
    have hy := galeanaGrundyOne_lt_two n y
    change (galeanaGrundyOne n y + (TauCeti.ArrowWalk.length q + 1)) % 2 = galeanaGrundyOne n u
    omega

/-- Every digraph `galeanaDigraph n` has no closed directed walk of odd length. -/
theorem hasNoOddCycle_galeanaDigraph (n : ℕ) : HasNoOddCycle (galeanaDigraph n) := by
  intro u w
  have hpar := galeanaGrundyOne_walk_parity w
  have hu := galeanaGrundyOne_lt_two n u
  exact ⟨TauCeti.ArrowWalk.length w / 2, by omega⟩

/-- Every digraph `galeanaDigraph n` is kernel-perfect. -/
theorem isKernelPerfect_galeanaDigraph (n : ℕ) : IsKernelPerfect (galeanaDigraph n) :=
  isKernelPerfect_of_hasNoOddCycle (hasNoOddCycle_galeanaDigraph n)

/-- On the base digraph `galeanaBaseDigraph`, `galeanaGrundyOne 2` is a Grundy function. -/
theorem isGrundy_galeanaBaseDigraph_one : IsGrundy galeanaBaseDigraph (galeanaGrundyOne 2) := by
  rw [← galeanaDigraph_two, isGrundy_iff]
  refine ⟨fun p q hpq ↦ galeanaGrundyOne_ne_of_adj hpq, fun ⟨x, a⟩ k hk ↦ ?_⟩
  have hlt2 := galeanaGrundyOne_lt_two 2 (x, a)
  have hk0 : k = 0 := by omega
  have hg1 : galeanaGrundyOne 2 (x, a) = 1 := by omega
  subst hk0
  fin_cases a
  · change galeanaGrundyOne 2 (x, 0) = 1 at hg1
    have hadj : (galeanaDigraph 2).Adj (x, 0) (x + 1, 2) := .inl ⟨rfl, rfl, rfl⟩
    have hne := galeanaGrundyOne_ne_of_adj hadj
    have hq2 := galeanaGrundyOne_lt_two 2 (x + 1, 2)
    exact ⟨(x + 1, 2), hadj, by omega⟩
  · change galeanaGrundyOne 2 (x, 1) = 1 at hg1
    have hadj : (galeanaDigraph 2).Adj (x, 1) (x, 0) :=
      .inr ⟨by simp, .inl ⟨rfl, 0, rfl⟩⟩
    have hne := galeanaGrundyOne_ne_of_adj hadj
    have hq2 := galeanaGrundyOne_lt_two 2 (x, 0)
    exact ⟨(x, 0), hadj, by omega⟩
  · change galeanaGrundyOne 2 (x, 2) = 1 at hg1
    have hadj : (galeanaDigraph 2).Adj (x, 2) (x, 1) :=
      .inr ⟨by simp, .inl ⟨rfl, 0, rfl⟩⟩
    have hne := galeanaGrundyOne_ne_of_adj hadj
    have hq2 := galeanaGrundyOne_lt_two 2 (x, 1)
    exact ⟨(x, 1), hadj, by omega⟩

/-- If `galeanaGrundyOne m` is a Grundy function on `D`, then `galeanaGrundyOne (m + 1)` is a Grundy
function on `galeanaStep m D`. -/
theorem isGrundy_galeanaStep_one {m : ℕ} {D : Digraph (ZMod 4 × Fin (m + 1))}
    (hD : IsGrundy D (galeanaGrundyOne m)) :
    IsGrundy (galeanaStep m D) (galeanaGrundyOne (m + 1)) := by
  rw [isGrundy_iff]
  refine ⟨fun p q hpq ↦ ?_, fun ⟨x, a⟩ k hk ↦ ?_⟩
  · rcases p with ⟨x, a⟩
    rcases q with ⟨y, b⟩
    rw [galeanaStep_adj] at hpq
    dsimp only at hpq
    rcases hpq with ⟨hp, hq, hadj⟩ | ⟨hplast, _, ⟨rfl, i, hi⟩ | ⟨rfl, _, i, hi⟩⟩
    · exact hD.ne_of_adj hadj
    · have ha : a.val = m + 1 := by rw [hplast, Fin.val_last]
      simp only [galeanaGrundyOne_apply]
      omega
    · have ha : a.val = m + 1 := by rw [hplast, Fin.val_last]
      simp only [galeanaGrundyOne_apply]
      rw [val_add_one_add_mod_two]
      omega
  · by_cases ha : a.val < m + 1
    · let a₀ : Fin (m + 1) := ⟨a.val, ha⟩
      have ha_eq : a = a₀.castSucc := Fin.ext rfl
      rw [ha_eq, galeanaGrundyOne_castSucc] at hk
      obtain ⟨⟨y, b₀⟩, hadj, hval⟩ := hD.exists_adj_of_lt hk
      exact ⟨(y, b₀.castSucc), ha_eq ▸ (galeanaStep_adj_castSucc m D x y a₀ b₀).mpr hadj, hval⟩
    · have ha_val : a.val = m + 1 := by have := a.isLt; omega
      have ha_last : a = Fin.last (m + 1) := Fin.ext (ha_val.trans (Fin.val_last (m + 1)).symm)
      subst ha_last
      have hp2 := galeanaGrundyOne_lt_two (m + 1) (x, Fin.last (m + 1))
      have hk0 : k = 0 := by omega
      have hg1 : galeanaGrundyOne (m + 1) (x, Fin.last (m + 1)) = 1 := by omega
      subst hk0
      have hadj : (galeanaStep m D).Adj (x, Fin.last (m + 1)) (x, ⟨m, by omega⟩) := by
        rw [galeanaStep_adj_last_left]
        dsimp only
        exact ⟨le_rfl, .inl ⟨rfl, 0, by omega⟩⟩
      simp only [galeanaGrundyOne_apply, Fin.val_last] at hg1
      exact ⟨(x, ⟨m, by omega⟩), hadj, by simp only [galeanaGrundyOne_apply]; omega⟩

/-- For every `n ≥ 2`, `galeanaGrundyOne n` is a Grundy function on `galeanaDigraph n`. -/
theorem isGrundy_galeanaGrundyOne {n : ℕ} (hn : 2 ≤ n) :
    IsGrundy (galeanaDigraph n) (galeanaGrundyOne n) := by
  induction n, hn using Nat.le_induction with
  | base => rw [galeanaDigraph_two]; exact isGrundy_galeanaBaseDigraph_one
  | succ m hm ih => rw [galeanaDigraph_succ hm]; exact isGrundy_galeanaStep_one ih

/-- Sharpness characterization of `isGrundy_galeanaGrundyOne`: `galeanaGrundyOne n` is a Grundy
function on `galeanaDigraph n` if and only if `2 ≤ n`. -/
theorem isGrundy_galeanaGrundyOne_iff {n : ℕ} :
    IsGrundy (galeanaDigraph n) (galeanaGrundyOne n) ↔ 2 ≤ n := by
  refine ⟨fun hg ↦ ?_, isGrundy_galeanaGrundyOne⟩
  by_contra hlt
  have h1 : (0 : ℕ) < galeanaGrundyOne n (1, 0) := by simp [zmod_four_val_one]
  obtain ⟨q, hadj, -⟩ := hg.exists_adj_of_lt h1
  rw [galeanaDigraph_adj] at hadj
  have hq := q.2.isLt
  rcases hadj with ⟨_, hq2, -⟩ | ⟨hqlt, -⟩
  · omega
  · simp at hqlt

/-- On the base digraph `galeanaBaseDigraph`, `galeanaGrundyTwo 2` is a Grundy function. -/
theorem isGrundy_galeanaBaseDigraph_two : IsGrundy galeanaBaseDigraph (galeanaGrundyTwo 2) := by
  rw [isGrundy_iff]
  refine ⟨fun p q hpq ↦ ?_, fun ⟨x, a⟩ k hk ↦ ?_⟩
  · rw [galeanaBaseDigraph_adj] at hpq
    simp only [galeanaGrundyTwo_def]
    rcases hpq with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega
  · simp only [galeanaGrundyTwo_apply] at hk
    fin_cases a
    · simp at hk
    · have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      exact ⟨(x, 0), .inr (.inl ⟨rfl, rfl, rfl⟩), rfl⟩
    · change k < 2 at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨(x + 1, 0), .inr (.inr (.inr ⟨rfl, rfl, rfl⟩)), rfl⟩
      · exact ⟨(x, 1), .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), rfl⟩

/-- If `galeanaGrundyTwo m` is a Grundy function on `D`, then `galeanaGrundyTwo (m + 1)` is a Grundy
function on `galeanaStep m D`. -/
theorem isGrundy_galeanaStep_two {m : ℕ} {D : Digraph (ZMod 4 × Fin (m + 1))}
    (hD : IsGrundy D (galeanaGrundyTwo m)) :
    IsGrundy (galeanaStep m D) (galeanaGrundyTwo (m + 1)) := by
  rw [isGrundy_iff]
  refine ⟨fun p q hpq ↦ ?_, fun ⟨x, a⟩ k hk ↦ ?_⟩
  · rw [galeanaStep_adj] at hpq
    rcases hpq with ⟨hp, hq, hadj⟩ | ⟨hplast, hqle, -⟩
    · exact hD.ne_of_adj hadj
    · simp only [galeanaGrundyTwo_def, hplast, Fin.val_last]
      omega
  · by_cases ha : a.val < m + 1
    · let a₀ : Fin (m + 1) := ⟨a.val, ha⟩
      have ha_eq : a = a₀.castSucc := Fin.ext rfl
      rw [ha_eq, galeanaGrundyTwo_castSucc] at hk
      obtain ⟨⟨y, b₀⟩, hadj, hval⟩ := hD.exists_adj_of_lt hk
      exact ⟨(y, b₀.castSucc), ha_eq ▸ (galeanaStep_adj_castSucc m D x y a₀ b₀).mpr hadj, hval⟩
    · have ha_val : a.val = m + 1 := by have := a.isLt; omega
      have ha_last : a = Fin.last (m + 1) := Fin.ext (ha_val.trans (Fin.val_last (m + 1)).symm)
      subst ha_last
      simp only [galeanaGrundyTwo_apply, Fin.val_last] at hk
      by_cases hev : (m - k) % 2 = 0
      · refine ⟨(x, ⟨k, by omega⟩), ?_, rfl⟩
        rw [galeanaStep_adj_last_left]
        exact ⟨by dsimp only; omega, .inl ⟨rfl, (m - k) / 2, by dsimp only; omega⟩⟩
      · refine ⟨(x + 1, ⟨k, by omega⟩), ?_, rfl⟩
        rw [galeanaStep_adj_last_left]
        exact ⟨by dsimp only; omega,
          .inr ⟨rfl, by dsimp only; omega, (m - k) / 2, by dsimp only; omega⟩⟩

/-- For every `n : ℕ`, `galeanaGrundyTwo n` is a Grundy function on `galeanaDigraph n`. -/
theorem isGrundy_galeanaGrundyTwo (n : ℕ) :
    IsGrundy (galeanaDigraph n) (galeanaGrundyTwo n) := by
  rw [isGrundy_iff]
  refine ⟨fun p q hpq ↦ ?_, fun ⟨x, a⟩ k hk ↦ ?_⟩
  · rw [galeanaDigraph_adj] at hpq
    simp only [galeanaGrundyTwo_def]
    rcases hpq with ⟨h1, h2, -⟩ | ⟨hlt, -⟩ <;> omega
  · simp only [galeanaGrundyTwo_apply] at hk
    have ha := a.isLt
    by_cases hodd : (a.val - k) % 2 = 1
    · refine ⟨(x, ⟨k, by omega⟩), ?_, rfl⟩
      rw [galeanaDigraph_adj]
      exact .inr ⟨by dsimp only; exact hk, .inl ⟨rfl, (a.val - k) / 2, by dsimp only; omega⟩⟩
    · refine ⟨(x + 1, ⟨k, by omega⟩), ?_, rfl⟩
      rw [galeanaDigraph_adj]
      exact .inr ⟨by dsimp only; exact hk, .inr ⟨rfl, (a.val - k) / 2 - 1, by dsimp only; omega⟩⟩

/-- For every `n : ℕ`, `galeanaGrundyOne n` and `galeanaGrundyTwo n` are distinct functions on
`ZMod 4 × Fin (n + 1)`. -/
theorem galeanaGrundyOne_ne_galeanaGrundyTwo (n : ℕ) :
    galeanaGrundyOne n ≠ galeanaGrundyTwo n := by
  intro h
  have h10 := congrFun h (1, 0)
  simp [zmod_four_val_one] at h10

/-- For every `n : ℕ`, `1` is the greatest element of `Set.range (galeanaGrundyOne n)`. -/
theorem isGreatest_range_galeanaGrundyOne (n : ℕ) :
    IsGreatest (Set.range (galeanaGrundyOne n)) 1 := by
  refine ⟨⟨(1, 0), by simp [zmod_four_val_one]⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hp := galeanaGrundyOne_lt_two n p
  omega

/-- For every `n : ℕ`, the supremum of `Set.range (galeanaGrundyOne n)` equals `1`. -/
@[simp] theorem sSup_range_galeanaGrundyOne (n : ℕ) :
    sSup (Set.range (galeanaGrundyOne n)) = 1 :=
  (isGreatest_range_galeanaGrundyOne n).csSup_eq

/-- For every `n : ℕ`, `n` is the greatest element of `Set.range (galeanaGrundyTwo n)`. -/
theorem isGreatest_range_galeanaGrundyTwo (n : ℕ) :
    IsGreatest (Set.range (galeanaGrundyTwo n)) n := by
  refine ⟨⟨(0, Fin.last n), by simp [galeanaGrundyTwo]⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact Fin.is_le p.2

/-- For every `n : ℕ`, the supremum of `Set.range (galeanaGrundyTwo n)` equals `n`. -/
@[simp] theorem sSup_range_galeanaGrundyTwo (n : ℕ) :
    sSup (Set.range (galeanaGrundyTwo n)) = n :=
  (isGreatest_range_galeanaGrundyTwo n).csSup_eq

/-- For every `n ≥ 1`, the maximum value of `galeanaGrundyOne n` does not exceed the maximum value
of `galeanaGrundyTwo n`, and their difference equals `n - 1`. -/
theorem sSup_range_galeanaGrundyTwo_sub_one {n : ℕ} (hn : 1 ≤ n) :
    sSup (Set.range (galeanaGrundyOne n)) ≤ sSup (Set.range (galeanaGrundyTwo n)) ∧
      sSup (Set.range (galeanaGrundyTwo n)) - sSup (Set.range (galeanaGrundyOne n)) = n - 1 := by
  simp [hn]

/-- On `galeanaDigraph (n + 1)`, the difference between the maximum values of
`galeanaGrundyTwo (n + 1)` and `galeanaGrundyOne (n + 1)` is `n`. -/
theorem sSup_range_galeanaGrundyTwo_succ_sub_one (n : ℕ) :
    sSup (Set.range (galeanaGrundyTwo (n + 1))) -
      sSup (Set.range (galeanaGrundyOne (n + 1))) = n := by
  simp

/-- Summary of the properties of `galeanaDigraph n` for `n ≥ 2`: it is an oriented bipartite
digraph admitting two distinct Grundy functions `galeanaGrundyOne n` and `galeanaGrundyTwo n` of
maximum values `1` and `n`, respectively. -/
theorem galeanaDigraph_two_isGrundy_and_sSup {n : ℕ} (hn : 2 ≤ n) :
    (galeanaDigraph n).IsOriented ∧
      (galeanaDigraph n).toSimpleGraphInclusive.IsBipartite ∧
      galeanaGrundyOne n ≠ galeanaGrundyTwo n ∧
      IsGrundy (galeanaDigraph n) (galeanaGrundyOne n) ∧
      IsGrundy (galeanaDigraph n) (galeanaGrundyTwo n) ∧
      sSup (Set.range (galeanaGrundyOne n)) = 1 ∧
      sSup (Set.range (galeanaGrundyTwo n)) = n :=
  ⟨isOriented_galeanaDigraph n,
   isBipartite_toSimpleGraphInclusive_galeanaDigraph n,
   galeanaGrundyOne_ne_galeanaGrundyTwo n,
   isGrundy_galeanaGrundyOne hn,
   isGrundy_galeanaGrundyTwo n,
   sSup_range_galeanaGrundyOne n,
   sSup_range_galeanaGrundyTwo n⟩

end GrundyFunctions

/-! ### 3. Arbitrary Prescribed Separation of Grundy Maxima -/

section SeparationTheorem

private lemma isOriented_directedCycleZModFour : directedCycleZModFour.IsOriented := by
  intro x y hxy hyx
  rw [directedCycleZModFour_adj] at hxy hyx
  exact ne_add_two_zmod_four x (hxy ▸ hyx).symm

private lemma sSup_range_zmod_four_mod_two :
    sSup (Set.range fun x : ZMod 4 ↦ x.val % 2) = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨1, by decide⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

private lemma sSup_range_zmod_four_succ_mod_two :
    sSup (Set.range fun x : ZMod 4 ↦ (x.val + 1) % 2) = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨0, by decide⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

private lemma sup'_univ_eq_sSup_range {V : Type*} [Fintype V] [Nonempty V] (f : V → ℕ) :
    Finset.univ.sup' Finset.univ_nonempty f = sSup (Set.range f) := by
  symm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨x, hx.symm⟩
  · rintro _ ⟨x, rfl⟩
    exact Finset.le_sup' f (Finset.mem_univ x)

/-- For every natural number `n : ℕ`, there exists a finite nonempty oriented digraph `D` admitting
two distinct Grundy functions `f` and `g` such that `sSup (Set.range g) ≤ sSup (Set.range f)` and
`sSup (Set.range f) - sSup (Set.range g) = n`. -/
theorem exists_digraph_two_isGrundy_sSup_sub_eq (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V) (f g : V → ℕ),
      D.IsOriented ∧ f ≠ g ∧ IsGrundy D f ∧ IsGrundy D g ∧
        sSup (Set.range g) ≤ sSup (Set.range f) ∧
        sSup (Set.range f) - sSup (Set.range g) = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨hf, hg, hne⟩ := exists_two_distinct_isGrundy_directedCycleZModFour
    refine ⟨ZMod 4, inferInstance, inferInstance, directedCycleZModFour,
      fun x ↦ x.val % 2, fun x ↦ (x.val + 1) % 2,
      isOriented_directedCycleZModFour, hne, hf, hg, ?_, ?_⟩
    · rw [sSup_range_zmod_four_mod_two, sSup_range_zmod_four_succ_mod_two]
    · rw [sSup_range_zmod_four_mod_two, sSup_range_zmod_four_succ_mod_two]
  · refine ⟨ZMod 4 × Fin (n + 2), inferInstance, inferInstance, galeanaDigraph (n + 1),
      galeanaGrundyTwo (n + 1), galeanaGrundyOne (n + 1),
      isOriented_galeanaDigraph (n + 1),
      (galeanaGrundyOne_ne_galeanaGrundyTwo (n + 1)).symm,
      isGrundy_galeanaGrundyTwo (n + 1),
      isGrundy_galeanaGrundyOne (by omega), ?_, ?_⟩
    · simp
    · simp

/-- Integer-difference formulation of `exists_digraph_two_isGrundy_sSup_sub_eq`: for every `n : ℕ`,
there exists a finite nonempty oriented digraph `D` with two distinct Grundy functions `f` and `g`
satisfying `((sSup (Set.range f) : ℕ) : ℤ) - ((sSup (Set.range g) : ℕ) : ℤ) = (n : ℤ)`. -/
theorem exists_digraph_two_isGrundy_int_sSup_sub_eq (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V) (f g : V → ℕ),
      D.IsOriented ∧ f ≠ g ∧ IsGrundy D f ∧ IsGrundy D g ∧
        ((sSup (Set.range f) : ℕ) : ℤ) - ((sSup (Set.range g) : ℕ) : ℤ) = (n : ℤ) := by
  obtain ⟨V, hfin, hne, D, f, g, hor, hfg, hf, hg, hle, hsub⟩ :=
    exists_digraph_two_isGrundy_sSup_sub_eq n
  exact ⟨V, hfin, hne, D, f, g, hor, hfg, hf, hg, by omega⟩

/-- Finite-supremum (`Finset.sup'`) formulation of `exists_digraph_two_isGrundy_sSup_sub_eq` over
`Finset.univ`, giving both `ℕ` (ordered) and `ℤ` (untruncated) maximum-value differences equal to
`n`. -/
theorem exists_digraph_two_isGrundy_sup'_sub_eq (n : ℕ) :
    ∃ (V : Type) (hfin : Fintype V) (hne : Nonempty V) (D : Digraph V) (f g : V → ℕ),
      D.IsOriented ∧ f ≠ g ∧ IsGrundy D f ∧ IsGrundy D g ∧
        (@Finset.univ V hfin).sup' (@Finset.univ_nonempty V hfin hne) g ≤
          (@Finset.univ V hfin).sup' (@Finset.univ_nonempty V hfin hne) f ∧
        (((@Finset.univ V hfin).sup' (@Finset.univ_nonempty V hfin hne) f : ℕ) : ℤ) -
          (((@Finset.univ V hfin).sup' (@Finset.univ_nonempty V hfin hne) g : ℕ) : ℤ) = (n : ℤ) ∧
        (@Finset.univ V hfin).sup' (@Finset.univ_nonempty V hfin hne) f -
          (@Finset.univ V hfin).sup' (@Finset.univ_nonempty V hfin hne) g = n := by
  obtain ⟨V, hfin, hne, D, f, g, hor, hfg, hf, hg, hle, hsub⟩ :=
    exists_digraph_two_isGrundy_sSup_sub_eq n
  refine ⟨V, hfin, hne, D, f, g, hor, hfg, hf, hg, ?_, ?_, ?_⟩
  · rwa [@sup'_univ_eq_sSup_range V hfin hne g, @sup'_univ_eq_sSup_range V hfin hne f]
  · rw [@sup'_univ_eq_sSup_range V hfin hne f, @sup'_univ_eq_sSup_range V hfin hne g]
    omega
  · rwa [@sup'_univ_eq_sSup_range V hfin hne f, @sup'_univ_eq_sSup_range V hfin hne g]

end SeparationTheorem

end Papers.arxiv_1901_04845
