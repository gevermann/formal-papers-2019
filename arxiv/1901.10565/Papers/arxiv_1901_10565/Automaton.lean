module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Warburton,
"Ulam-Warburton Automaton - Counting Cells with Quadratics", arXiv:1901.10565 (v2),
https://arxiv.org/abs/1901.10565. Original paper copyright (c) 2019 Mike Warburton,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Data.Nat.Popcount

/-!
# Planar Ulam–Warburton Cellular Automaton and Hamming-Weight Cell Counts

This module formalizes the two-dimensional Ulam–Warburton cellular automaton (UWCA) on the square
lattice $\mathbb{Z} \times \mathbb{Z}$ with unit-step von Neumann neighborhoods
(`Combinatorics.Grid.gridNeighbors`), together with complete proofs under standard Lean axioms of
its stage-by-stage and cumulative cell-counting formulas in terms of the binary Hamming weight
`Nat.popcount`.

Starting from a single active seed cell at $(0, 0)$ in generation $1$ (with generation $0$ empty),
each subsequent generation activates every inactive cell sharing a unit grid edge with **precisely
one** currently active cell. Using lattice automorphism equivariance, diagonal parity exclusion,
four-cone rotational decomposition, and dyadic diamond-wall three-way cone splitting, we prove the
exact formulas of Section 2 of Warburton (`arXiv:1901.10565v2`):
$$u(n) = \frac{4}{3} \, 3^{\mathrm{wt}(n - 1)} \quad (n \ge 2), \qquad
  U(n) = \frac{4}{3} \sum_{i=0}^{n-1} 3^{\mathrm{wt}(i)} - \frac{1}{3} \quad (n \ge 1).$$

## Main declarations

- `Papers.arxiv_1901_10565.ulamWarburtonNew`, `Papers.arxiv_1901_10565.ulamWarburtonStep`,
  `Papers.arxiv_1901_10565.ulamWarburtonCells`, `Papers.arxiv_1901_10565.ulamWarburtonLayer`:
  the planar Ulam–Warburton cellular automaton transition rule, cumulative active configurations,
  and newly activated stage layers on $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.arxiv_1901_10565.ulamStageCount`, `Papers.arxiv_1901_10565.ulamTotalCount`,
  `Papers.arxiv_1901_10565.ulamTotalCount_eq_sum_ulamStageCount`:
  the stage count $u(n)$ and cumulative active cell count $U(n) = \sum_{i=0}^n u(i)$.
- `Papers.arxiv_1901_10565.ulamWarburtonNew_map_iso`,
  `Papers.arxiv_1901_10565.ulamWarburtonStep_map_iso`,
  `Papers.arxiv_1901_10565.ulamWarburtonCells_map_iso`,
  `Papers.arxiv_1901_10565.ulamWarburtonLayer_map_iso`,
  `Papers.arxiv_1901_10565.eq_zero_of_mem_ulamWarburtonCells_of_natAbs_eq`:
  lattice automorphism equivariance and exclusion of nonzero diagonal cells $|x| = |y| > 0$.
- `Papers.arxiv_1901_10565.ulamStageCount_eq_four_mul_pow`,
  `Papers.arxiv_1901_10565.three_mul_ulamStageCount`,
  `Papers.arxiv_1901_10565.cast_ulamStageCount_rat`,
  `Papers.arxiv_1901_10565.cast_ulamStageCount_real`:
  exact stage-count formula
  $u(n) = 4 \cdot 3^{\mathrm{wt}(n-1)-1} = \frac{4}{3} 3^{\mathrm{wt}(n-1)}$ for $n \ge 2$.
- `Papers.arxiv_1901_10565.three_mul_ulamTotalCount_add_one`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_rat`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_real`:
  exact cumulative active-cell formula
  $U(n) = \frac{4}{3} \sum_{i=0}^{n-1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$ for $n \ge 1$.

## Source correspondence

- `UWCA_3.tex` / `uwca_4.tex` (`arXiv:1901.10565v2`):
  - Section 1 (lines 37–38): 2D square-grid Ulam–Warburton growth rule under the von Neumann
    neighborhood — `ulamWarburtonNew`, `ulamWarburtonStep`, `ulamWarburtonCells`,
    `ulamWarburtonLayer`.
  - Section 2 (lines 53–59): $u(0) = 0$, $u(1) = 1$, and $u(n) = \frac{4}{3} 3^{\mathrm{wt}(n-1)}$
    for $n \ge 2$ — `ulamStageCount`, `ulamStageCount_zero`, `ulamStageCount_one`,
    `ulamStageCount_eq_four_mul_pow`, `three_mul_ulamStageCount`, `cast_ulamStageCount_rat`,
    `cast_ulamStageCount_real`.
  - Section 2 (lines 63–71): $U(n) = \sum_{i=0}^n u(i)$ and
    $U(n) = \frac{4}{3} \sum_{i=0}^{n-1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$ for $n \ge 1$ —
    `ulamTotalCount`, `ulamTotalCount_eq_sum_ulamStageCount`, `three_mul_ulamTotalCount_add_one`,
    `cast_ulamTotalCount_rat`, `cast_ulamTotalCount_real`.
-/

public section

namespace Papers.arxiv_1901_10565

open Combinatorics.Grid

/-! ### 1. Automaton transition rule, cumulative cells, and stage counts -/

/-- The finite set of inactive cells in $\mathbb{Z} \times \mathbb{Z}$ that share a unit side in
`Combinatorics.Grid.gridNeighbors` with **precisely one** cell of $S$. -/
def ulamWarburtonNew (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S.biUnion gridNeighbors \ S).filter fun p ↦ (gridNeighbors p ∩ S).card = 1

/-- Definitional unfolding of `Papers.arxiv_1901_10565.ulamWarburtonNew`. -/
theorem ulamWarburtonNew_def (S : Finset (ℤ × ℤ)) :
    ulamWarburtonNew S =
      (S.biUnion gridNeighbors \ S).filter fun p ↦ (gridNeighbors p ∩ S).card = 1 := by rfl

/-- A cell $p \in \mathbb{Z} \times \mathbb{Z}$ is newly activated from $S$ under
`Papers.arxiv_1901_10565.ulamWarburtonNew` if and only if $p \notin S$ and $p$ has exactly one
grid neighbor in $S$. -/
@[simp, grind =]
theorem mem_ulamWarburtonNew {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ ulamWarburtonNew S ↔ p ∉ S ∧ (gridNeighbors p ∩ S).card = 1 := by
  rw [ulamWarburtonNew_def, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
  refine ⟨fun ⟨⟨_, hpS⟩, hc⟩ ↦ ⟨hpS, hc⟩, fun ⟨hpS, hc⟩ ↦ ⟨⟨?_, hpS⟩, hc⟩⟩
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (hc ▸ Nat.zero_lt_one)
  rw [Finset.mem_inter, mem_gridNeighbors] at hq
  exact ⟨q, hq.2, mem_gridNeighbors.mpr hq.1.symm⟩

/-- Newly activated cells in `Papers.arxiv_1901_10565.ulamWarburtonNew` $S$ are disjoint from
$S$. -/
theorem disjoint_ulamWarburtonNew (S : Finset (ℤ × ℤ)) :
    Disjoint S (ulamWarburtonNew S) :=
  Finset.disjoint_left.mpr fun _ hpS hpNew ↦ (mem_ulamWarburtonNew.mp hpNew).1 hpS

/-- No cells are newly activated from the empty configuration. -/
@[simp, grind =] theorem ulamWarburtonNew_empty : ulamWarburtonNew ∅ = ∅ := by ext; simp

/-- One synchronous step of the planar Ulam–Warburton cellular automaton on $\mathbb{Z} \times
\mathbb{Z}$, adjoining `Papers.arxiv_1901_10565.ulamWarburtonNew` $S$ to $S$. -/
def ulamWarburtonStep (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S ∪ ulamWarburtonNew S

/-- Definitional unfolding of `Papers.arxiv_1901_10565.ulamWarburtonStep`. -/
theorem ulamWarburtonStep_def (S : Finset (ℤ × ℤ)) :
    ulamWarburtonStep S = S ∪ ulamWarburtonNew S := by rfl

/-- Membership characterization for `Papers.arxiv_1901_10565.ulamWarburtonStep`. -/
@[simp, grind =] theorem mem_ulamWarburtonStep {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ ulamWarburtonStep S ↔ p ∈ S ∨ p ∈ ulamWarburtonNew S := by
  rw [ulamWarburtonStep_def, Finset.mem_union]

/-- Every active cell in $S$ remains active after
`Papers.arxiv_1901_10565.ulamWarburtonStep` $S$. -/
theorem subset_ulamWarburtonStep (S : Finset (ℤ × ℤ)) : S ⊆ ulamWarburtonStep S := by
  rw [ulamWarburtonStep_def]
  exact Finset.subset_union_left

/-- Cumulative active cells of the planar Ulam–Warburton cellular automaton after $n$ stages:
stage $0$ is empty, stage $1$ activates the origin $(0, 0)$, and stage $n + 2$ applies
`Papers.arxiv_1901_10565.ulamWarburtonStep` to stage $n + 1$. -/
def ulamWarburtonCells : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | n + 2 => ulamWarburtonStep (ulamWarburtonCells (n + 1))

/-- Definitional unfolding of `Papers.arxiv_1901_10565.ulamWarburtonCells`. -/
theorem ulamWarburtonCells_def (n : ℕ) :
    ulamWarburtonCells n =
      match n with
      | 0 => ∅
      | 1 => {(0, 0)}
      | m + 2 => ulamWarburtonStep (ulamWarburtonCells (m + 1)) := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Generation $0$ of `Papers.arxiv_1901_10565.ulamWarburtonCells` is empty. -/
@[simp, grind =] theorem ulamWarburtonCells_zero : ulamWarburtonCells 0 = ∅ := by rfl

/-- Generation $1$ of `Papers.arxiv_1901_10565.ulamWarburtonCells` consists solely of $(0, 0)$. -/
@[simp, grind =] theorem ulamWarburtonCells_one : ulamWarburtonCells 1 = {(0, 0)} := by rfl

/-- Generation $n + 2$ of `Papers.arxiv_1901_10565.ulamWarburtonCells` applies one step to
generation $n + 1$. -/
@[simp, grind =] theorem ulamWarburtonCells_add_two (n : ℕ) :
    ulamWarburtonCells (n + 2) = ulamWarburtonStep (ulamWarburtonCells (n + 1)) := by rfl

/-- The set of cells newly activated at stage $n$ of the planar Ulam–Warburton cellular automaton:
empty at stage $0$, $\{(0, 0)\}$ at stage $1$, and `ulamWarburtonNew (ulamWarburtonCells (n + 1))`
at stage $n + 2$. -/
def ulamWarburtonLayer : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | n + 2 => ulamWarburtonNew (ulamWarburtonCells (n + 1))

/-- Definitional unfolding of `Papers.arxiv_1901_10565.ulamWarburtonLayer`. -/
theorem ulamWarburtonLayer_def (n : ℕ) :
    ulamWarburtonLayer n =
      match n with
      | 0 => ∅
      | 1 => {(0, 0)}
      | m + 2 => ulamWarburtonNew (ulamWarburtonCells (m + 1)) := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Stage $0$ of `Papers.arxiv_1901_10565.ulamWarburtonLayer` is empty. -/
@[simp, grind =] theorem ulamWarburtonLayer_zero : ulamWarburtonLayer 0 = ∅ := by rfl

/-- Stage $1$ of `Papers.arxiv_1901_10565.ulamWarburtonLayer` activates $(0, 0)$. -/
@[simp, grind =] theorem ulamWarburtonLayer_one : ulamWarburtonLayer 1 = {(0, 0)} := by rfl

/-- Stage $n + 2$ of `Papers.arxiv_1901_10565.ulamWarburtonLayer` equals the cells newly activated
from generation $n + 1$. -/
@[simp, grind =] theorem ulamWarburtonLayer_add_two (n : ℕ) :
    ulamWarburtonLayer (n + 2) = ulamWarburtonNew (ulamWarburtonCells (n + 1)) := by rfl

/-- At every stage $n + 1$, the cumulative active configuration decomposes into stage $n$ together
with `Papers.arxiv_1901_10565.ulamWarburtonLayer` $(n + 1)$. -/
theorem ulamWarburtonCells_succ (n : ℕ) :
    ulamWarburtonCells (n + 1) = ulamWarburtonCells n ∪ ulamWarburtonLayer (n + 1) := by
  cases n with
  | zero => simp
  | succ m => rfl

/-- Newly activated cells at stage $n + 1$ are disjoint from the active cells at stage $n$. -/
theorem disjoint_ulamWarburtonCells_layer (n : ℕ) :
    Disjoint (ulamWarburtonCells n) (ulamWarburtonLayer (n + 1)) := by
  cases n with
  | zero => simp
  | succ m => exact disjoint_ulamWarburtonNew (ulamWarburtonCells (m + 1))

/-- Cumulative active cell sets of the Ulam–Warburton cellular automaton grow monotonically with
the generation index. -/
theorem monotone_ulamWarburtonCells : Monotone ulamWarburtonCells :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [ulamWarburtonCells_succ]
    exact Finset.subset_union_left

/-- The number $u(n)$ of newly activated cells at stage $n$ of the Ulam–Warburton automaton. -/
def ulamStageCount (n : ℕ) : ℕ := (ulamWarburtonLayer n).card

/-- Definitional unfolding of `Papers.arxiv_1901_10565.ulamStageCount`. -/
theorem ulamStageCount_def (n : ℕ) : ulamStageCount n = (ulamWarburtonLayer n).card := by rfl

/-- At stage $0$, the number of newly activated cells is $u(0) = 0$. -/
@[simp, grind =] theorem ulamStageCount_zero : ulamStageCount 0 = 0 := by
  rw [ulamStageCount_def, ulamWarburtonLayer_zero, Finset.card_empty]

/-- At stage $1$, the number of newly activated cells is $u(1) = 1$. -/
@[simp, grind =] theorem ulamStageCount_one : ulamStageCount 1 = 1 := by
  rw [ulamStageCount_def, ulamWarburtonLayer_one, Finset.card_singleton]

/-- The total number $U(n)$ of active cells after $n$ stages of the Ulam–Warburton automaton. -/
def ulamTotalCount (n : ℕ) : ℕ := (ulamWarburtonCells n).card

/-- Definitional unfolding of `Papers.arxiv_1901_10565.ulamTotalCount`. -/
theorem ulamTotalCount_def (n : ℕ) : ulamTotalCount n = (ulamWarburtonCells n).card := by rfl

/-- After $0$ stages, the total number of active cells is $U(0) = 0$. -/
@[simp, grind =] theorem ulamTotalCount_zero : ulamTotalCount 0 = 0 := by
  rw [ulamTotalCount_def, ulamWarburtonCells_zero, Finset.card_empty]

/-- After $1$ stage, the total number of active cells is $U(1) = 1$. -/
@[simp, grind =] theorem ulamTotalCount_one : ulamTotalCount 1 = 1 := by
  rw [ulamTotalCount_def, ulamWarburtonCells_one, Finset.card_singleton]

/-- Stage-by-stage additive recurrence $U(n + 1) = U(n) + u(n + 1)$ for total active cells. -/
theorem ulamTotalCount_succ (n : ℕ) :
    ulamTotalCount (n + 1) = ulamTotalCount n + ulamStageCount (n + 1) := by
  rw [ulamTotalCount_def, ulamWarburtonCells_succ,
    Finset.card_union_of_disjoint (disjoint_ulamWarburtonCells_layer n),
    ← ulamTotalCount_def, ← ulamStageCount_def]

/-- Total active cells after $n$ stages equal the cumulative sum $U(n) = \sum_{i=0}^n u(i)$ of
stage counts. -/
theorem ulamTotalCount_eq_sum_ulamStageCount (n : ℕ) :
    ulamTotalCount n = ∑ i ∈ Finset.range (n + 1), ulamStageCount i := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih, ulamTotalCount_succ]

/-! ### 2. Lattice automorphism equivariance and nonzero diagonal exclusion -/

private lemma mem_map_iso_iff {f : gridGraphZ2 ≃g gridGraphZ2} {S : Finset (ℤ × ℤ)}
    {q : ℤ × ℤ} : q ∈ S.map f.toEquiv.toEmbedding ↔ f.symm q ∈ S := by
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨p, hp, hfp⟩ ↦ hfp ▸ (f.symm_apply_apply p).symm ▸ hp,
    fun h ↦ ⟨f.symm q, h, f.apply_symm_apply q⟩⟩

private lemma gridNeighbors_apply_iso (f : gridGraphZ2 ≃g gridGraphZ2) (p : ℤ × ℤ) :
    gridNeighbors (f p) = (gridNeighbors p).map f.toEquiv.toEmbedding := by
  ext q
  rw [mem_map_iso_iff, mem_gridNeighbors, mem_gridNeighbors]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : gridGraphZ2.Adj (f p) (f (f.symm q)) := by simpa [f.apply_symm_apply] using h
    exact f.map_rel_iff.mp h'
  · simpa [f.apply_symm_apply] using f.map_rel_iff.mpr h

private lemma card_gridNeighbors_inter_map_iso (f : gridGraphZ2 ≃g gridGraphZ2)
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    (gridNeighbors (f p) ∩ S.map f.toEquiv.toEmbedding).card = (gridNeighbors p ∩ S).card := by
  rw [gridNeighbors_apply_iso, ← Finset.map_inter, Finset.card_map]

private lemma card_neighbors_iso_of_iff (f : gridGraphZ2 ≃g gridGraphZ2)
    {S T : Finset (ℤ × ℤ)} {u : ℤ × ℤ} (hiff : ∀ w ∈ gridNeighbors u, f w ∈ T ↔ w ∈ S) :
    (gridNeighbors (f u) ∩ T).card = (gridNeighbors u ∩ S).card := by
  have heq : gridNeighbors (f u) ∩ T = (gridNeighbors u ∩ S).map f.toEquiv.toEmbedding := by
    ext q
    rw [Finset.mem_inter, mem_map_iso_iff, Finset.mem_inter, gridNeighbors_apply_iso,
      mem_map_iso_iff]
    exact and_congr_right fun hw ↦ by simpa [f.apply_symm_apply] using hiff (f.symm q) hw
  rw [heq, Finset.card_map]

/-- The single-neighbor activation operator `Papers.arxiv_1901_10565.ulamWarburtonNew` commutes
with every graph automorphism of `Combinatorics.Grid.gridGraphZ2`. -/
theorem ulamWarburtonNew_map_iso (f : gridGraphZ2 ≃g gridGraphZ2) (S : Finset (ℤ × ℤ)) :
    ulamWarburtonNew (S.map f.toEquiv.toEmbedding) =
      (ulamWarburtonNew S).map f.toEquiv.toEmbedding := by
  ext q
  obtain ⟨p, rfl⟩ := f.surjective q
  rw [mem_map_iso_iff, mem_ulamWarburtonNew, mem_map_iso_iff, f.symm_apply_apply,
    card_gridNeighbors_inter_map_iso, mem_ulamWarburtonNew]

/-- The step operator `Papers.arxiv_1901_10565.ulamWarburtonStep` commutes with every graph
automorphism of `Combinatorics.Grid.gridGraphZ2`. -/
theorem ulamWarburtonStep_map_iso (f : gridGraphZ2 ≃g gridGraphZ2) (S : Finset (ℤ × ℤ)) :
    ulamWarburtonStep (S.map f.toEquiv.toEmbedding) =
      (ulamWarburtonStep S).map f.toEquiv.toEmbedding := by
  rw [ulamWarburtonStep_def, ulamWarburtonStep_def, Finset.map_union, ulamWarburtonNew_map_iso]

/-- Every automorphism of `Combinatorics.Grid.gridGraphZ2` fixing $(0, 0)$ leaves
`Papers.arxiv_1901_10565.ulamWarburtonCells` $n$ invariant at every generation $n$. -/
theorem ulamWarburtonCells_map_iso {f : gridGraphZ2 ≃g gridGraphZ2} (hf : f (0, 0) = (0, 0)) :
    ∀ n : ℕ, (ulamWarburtonCells n).map f.toEquiv.toEmbedding = ulamWarburtonCells n
  | 0 => by simp
  | 1 => by simp [hf]
  | n + 2 => by
    rw [ulamWarburtonCells_add_two, ← ulamWarburtonStep_map_iso, ulamWarburtonCells_map_iso hf]

/-- Every automorphism of `Combinatorics.Grid.gridGraphZ2` fixing $(0, 0)$ leaves
`Papers.arxiv_1901_10565.ulamWarburtonLayer` $n$ invariant at every generation $n$. -/
theorem ulamWarburtonLayer_map_iso {f : gridGraphZ2 ≃g gridGraphZ2} (hf : f (0, 0) = (0, 0)) :
    ∀ n : ℕ, (ulamWarburtonLayer n).map f.toEquiv.toEmbedding = ulamWarburtonLayer n
  | 0 => by simp
  | 1 => by simp [hf]
  | n + 2 => by
    rw [ulamWarburtonLayer_add_two, ← ulamWarburtonNew_map_iso, ulamWarburtonCells_map_iso hf]

private lemma mem_of_map_iso_eq {f : gridGraphZ2 ≃g gridGraphZ2} {S : Finset (ℤ × ℤ)}
    (hS : S.map f.toEquiv.toEmbedding = S) {p : ℤ × ℤ} :
    f p ∈ S ↔ p ∈ S := by
  conv_lhs => rw [← hS]
  rw [mem_map_iso_iff, f.symm_apply_apply]

private lemma card_ne_one_of_fixed_point_free {α : Type*} {T : Finset α} (σ : α → α)
    (hmem : ∀ x ∈ T, σ x ∈ T) (hne : ∀ x ∈ T, σ x ≠ x) : T.card ≠ 1 := by
  intro hcard
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hxT : x ∈ T := hx ▸ Finset.mem_singleton_self x
  have hσx : σ x = x := Finset.mem_singleton.mp (hx ▸ hmem x hxT)
  exact hne x hxT hσx

private lemma eq_zero_of_mem_ulamWarburtonCells_diag :
    ∀ {n : ℕ} {d : ℤ}, (d, d) ∈ ulamWarburtonCells n → d = 0
  | 0, _, hp => by simp at hp
  | 1, _, hp => by
    simp only [ulamWarburtonCells_one, Finset.mem_singleton, Prod.mk.injEq] at hp
    exact hp.1
  | n + 2, d, hp => by
    rw [ulamWarburtonCells_add_two, mem_ulamWarburtonStep] at hp
    rcases hp with hp | hp
    · exact eq_zero_of_mem_ulamWarburtonCells_diag hp
    · exfalso
      have hcard := (mem_ulamWarburtonNew.mp hp).2
      have hswap := ulamWarburtonCells_map_iso (f := gridSwapIso) rfl (n + 1)
      refine card_ne_one_of_fixed_point_free Prod.swap ?_ ?_ hcard
      · intro q hq
        rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj] at hq ⊢
        refine ⟨by dsimp only [Prod.fst_swap, Prod.snd_swap]; omega,
          (mem_of_map_iso_eq hswap).mpr hq.2⟩
      · intro q hq heq
        rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj] at hq
        have hq12 : q.2 = q.1 := congrArg Prod.fst heq
        omega

/-- **Nonzero diagonal exclusion**: the origin $(0, 0)$ is the only cell $(x, y)$ with
$|x| = |y|$ that ever becomes active in `Papers.arxiv_1901_10565.ulamWarburtonCells`. -/
theorem eq_zero_of_mem_ulamWarburtonCells_of_natAbs_eq {n : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ ulamWarburtonCells n) (hdiag : p.1.natAbs = p.2.natAbs) : p = (0, 0) := by
  rcases Int.natAbs_eq_natAbs_iff.mp hdiag with h | h
  · have hp' : (p.1, p.1) ∈ ulamWarburtonCells n := by
      rwa [show (p.1, p.1) = p by ext <;> omega]
    have h0 := eq_zero_of_mem_ulamWarburtonCells_diag hp'
    ext <;> omega
  · have hrefl := ulamWarburtonCells_map_iso (f := gridReflectYIso) rfl n
    have hp' : (p.1, p.1) ∈ ulamWarburtonCells n := by
      have hm : gridReflectYIso p ∈ ulamWarburtonCells n := (mem_of_map_iso_eq hrefl).mpr hp
      rwa [show gridReflectYIso p = (p.1, p.1) from
        Prod.ext rfl (by dsimp only [gridReflectYIso_apply]; omega)] at hm
    have h0 := eq_zero_of_mem_ulamWarburtonCells_diag hp'
    ext <;> omega

/-! ### 3. Four-cone rotational decomposition -/

private def rot1Iso : gridGraphZ2 ≃g gridGraphZ2 := gridRotate90Iso
private def rot2Iso : gridGraphZ2 ≃g gridGraphZ2 := gridRotate90Iso.trans gridRotate90Iso
private def rot3Iso : gridGraphZ2 ≃g gridGraphZ2 := gridRotate90Iso.symm

private def fourCones (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S ∪ S.map rot1Iso.toEquiv.toEmbedding ∪ S.map rot2Iso.toEquiv.toEmbedding ∪
    S.map rot3Iso.toEquiv.toEmbedding

private lemma mem_fourCones_iff {S : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ fourCones S ↔ q ∈ S ∨ (q.2, -q.1) ∈ S ∨ (-q.1, -q.2) ∈ S ∨ (-q.2, q.1) ∈ S := by
  simp only [fourCones, Finset.mem_union, mem_map_iso_iff, rot1Iso, rot2Iso, rot3Iso,
    RelIso.symm_trans_apply, RelIso.symm_symm, gridRotate90Iso_symm_apply, gridRotate90Iso_apply]
  tauto

private lemma rot_mem_fourCones (S : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    (rot1Iso q ∈ fourCones S ↔ q ∈ fourCones S) ∧
      (rot2Iso q ∈ fourCones S ↔ q ∈ fourCones S) ∧
      (rot3Iso q ∈ fourCones S ↔ q ∈ fourCones S) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rot1Iso, gridRotate90Iso_apply, mem_fourCones_iff, neg_neg]; tauto
  · simp only [rot2Iso, RelIso.trans_apply, gridRotate90Iso_apply, mem_fourCones_iff, neg_neg]
    tauto
  · simp only [rot3Iso, gridRotate90Iso_symm_apply, mem_fourCones_iff, neg_neg]; tauto

private lemma fourCones_empty : fourCones ∅ = ∅ := by
  ext q
  simp [mem_fourCones_iff]

private lemma fourCones_union (S T : Finset (ℤ × ℤ)) :
    fourCones (S ∪ T) = fourCones S ∪ fourCones T := by
  ext q
  simp only [mem_fourCones_iff, Finset.mem_union]
  tauto

private lemma mem_fourCones_of_right_wedge {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, (p.2.natAbs : ℤ) < p.1) {q : ℤ × ℤ}
    (hq1 : 1 ≤ q.1) (hq2 : (q.2.natAbs : ℤ) ≤ q.1) :
    q ∈ fourCones S ↔ q ∈ S := by
  rw [mem_fourCones_iff]
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with h | h | h | h
  · exact h
  · have c := hS _ h; dsimp only at c; omega
  · have c := hS _ h; dsimp only at c; omega
  · have c := hS _ h; dsimp only at c; omega

private lemma card_fourCones {S : Finset (ℤ × ℤ)} (hS : ∀ p ∈ S, (p.2.natAbs : ℤ) < p.1) :
    (fourCones S).card = 4 * S.card := by
  unfold fourCones
  have hd1 : Disjoint S (S.map rot1Iso.toEquiv.toEmbedding) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
    rw [mem_map_iso_iff] at h2
    have c1 := hS _ h1; have c2 := hS _ h2
    dsimp only [rot1Iso, gridRotate90Iso_symm_apply] at c2; omega
  have hd2 : Disjoint (S ∪ S.map rot1Iso.toEquiv.toEmbedding)
      (S.map rot2Iso.toEquiv.toEmbedding) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
    rw [mem_map_iso_iff] at h2
    have c2 := hS _ h2
    dsimp only [rot2Iso, RelIso.symm_trans_apply, gridRotate90Iso_symm_apply] at c2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have c1 := hS _ h1; omega
    · rw [mem_map_iso_iff] at h1; have c1 := hS _ h1
      dsimp only [rot1Iso, gridRotate90Iso_symm_apply] at c1; omega
  have hd3 : Disjoint
      (S ∪ S.map rot1Iso.toEquiv.toEmbedding ∪ S.map rot2Iso.toEquiv.toEmbedding)
      (S.map rot3Iso.toEquiv.toEmbedding) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
    rw [mem_map_iso_iff] at h2
    have c2 := hS _ h2
    dsimp only [rot3Iso, RelIso.symm_symm, gridRotate90Iso_apply] at c2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_union.mp h1 with h1 | h1
      · have c1 := hS _ h1; omega
      · rw [mem_map_iso_iff] at h1; have c1 := hS _ h1
        dsimp only [rot1Iso, gridRotate90Iso_symm_apply] at c1; omega
    · rw [mem_map_iso_iff] at h1; have c1 := hS _ h1
      dsimp only [rot2Iso, RelIso.symm_trans_apply, gridRotate90Iso_symm_apply] at c1; omega
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, Finset.card_map, Finset.card_map, Finset.card_map]
  omega

private def eastConeNew (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (ulamWarburtonNew S).filter fun p ↦ (p.2.natAbs : ℤ) < p.1

private lemma mem_eastConeNew {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ eastConeNew S ↔ p ∉ S ∧ (gridNeighbors p ∩ S).card = 1 ∧ (p.2.natAbs : ℤ) < p.1 := by
  rw [eastConeNew, Finset.mem_filter, mem_ulamWarburtonNew, and_assoc]

private def eastConeCells : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(1, 0)}
  | m + 2 => eastConeCells (m + 1) ∪ eastConeNew (eastConeCells (m + 1))

private def eastConeLayer : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(1, 0)}
  | m + 2 => eastConeNew (eastConeCells (m + 1))

private lemma eastConeCells_succ (m : ℕ) :
    eastConeCells (m + 1) = eastConeCells m ∪ eastConeLayer (m + 1) := by
  cases m with
  | zero => simp [eastConeCells, eastConeLayer]
  | succ k => rfl

private lemma disjoint_eastConeCells_layer (m : ℕ) :
    Disjoint (eastConeCells m) (eastConeLayer (m + 1)) := by
  cases m with
  | zero => simp [eastConeCells, eastConeLayer]
  | succ k => exact Finset.disjoint_left.mpr fun _ hp hnew ↦ (mem_eastConeNew.mp hnew).1 hp

private lemma card_eastConeCells_succ (m : ℕ) :
    (eastConeCells (m + 1)).card = (eastConeCells m).card + (eastConeLayer (m + 1)).card := by
  rw [eastConeCells_succ, Finset.card_union_of_disjoint (disjoint_eastConeCells_layer m)]

private lemma monotone_eastConeCells : Monotone eastConeCells :=
  monotone_nat_of_le_succ fun m ↦ by
    rw [eastConeCells_succ]
    exact Finset.subset_union_left

private lemma mem_eastConeCells_one {m : ℕ} (hm : 1 ≤ m) : (1, 0) ∈ eastConeCells m :=
  monotone_eastConeCells hm (Finset.mem_singleton_self (1, 0))

private lemma mem_eastConeCells_bounds :
    ∀ {m : ℕ} {p : ℤ × ℤ}, p ∈ eastConeCells m →
      (p.2.natAbs : ℤ) < p.1 ∧ p.1 + p.2.natAbs ≤ m
  | 0, _, hp => by simp [eastConeCells] at hp
  | 1, _, hp => by
    simp only [eastConeCells, Finset.mem_singleton] at hp
    subst hp
    omega
  | m + 2, p, hp => by
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨h1, h2⟩ := mem_eastConeCells_bounds hp
      exact ⟨h1, by omega⟩
    · obtain ⟨_, hcard, hcone⟩ := mem_eastConeNew.mp hp
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
      rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj] at hq
      obtain ⟨_, hqb⟩ := mem_eastConeCells_bounds hq.2
      exact ⟨hcone, by omega⟩

private lemma mem_eastConeLayer_cone {m : ℕ} {p : ℤ × ℤ} (hp : p ∈ eastConeLayer m) :
    (p.2.natAbs : ℤ) < p.1 := by
  cases m with
  | zero => simp [eastConeLayer] at hp
  | succ k =>
    have hsub : p ∈ eastConeCells (k + 1) := by
      rw [eastConeCells_succ]
      exact Finset.mem_union_right _ hp
    exact (mem_eastConeCells_bounds hsub).1

private lemma eastConeNew_reflectY {S : Finset (ℤ × ℤ)}
    (hS : S.map gridReflectYIso.toEquiv.toEmbedding = S) :
    (eastConeNew S).map gridReflectYIso.toEquiv.toEmbedding = eastConeNew S := by
  ext q
  rw [mem_map_iso_iff, mem_eastConeNew, mem_eastConeNew]
  have hmem : gridReflectYIso.symm q ∈ S ↔ q ∈ S := mem_of_map_iso_eq hS
  have hcard : (gridNeighbors (gridReflectYIso.symm q) ∩ S).card =
      (gridNeighbors q ∩ S).card := by
    conv_lhs => rw [← hS]
    exact card_gridNeighbors_inter_map_iso gridReflectYIso S q
  rw [hmem, hcard]
  dsimp only [gridReflectYIso_symm_apply]
  simp only [Int.natAbs_neg]

private lemma eastConeCells_reflectY :
    ∀ m : ℕ, (eastConeCells m).map gridReflectYIso.toEquiv.toEmbedding = eastConeCells m
  | 0 => by simp [eastConeCells]
  | 1 => by simp [eastConeCells]
  | m + 2 => by
    simp only [eastConeCells, Finset.map_union, eastConeCells_reflectY (m + 1),
      eastConeNew_reflectY (eastConeCells_reflectY (m + 1))]

private lemma mem_eastConeCells_reflectY {m : ℕ} {p : ℤ × ℤ} :
    (p.1, -p.2) ∈ eastConeCells m ↔ p ∈ eastConeCells m :=
  mem_of_map_iso_eq (eastConeCells_reflectY m)

private lemma right_wedge_of_neighbor_east {p w : ℤ × ℤ}
    (hp : (p.2.natAbs : ℤ) < p.1) (hp1 : p ≠ (1, 0)) (hw : w ∈ gridNeighbors p) :
    1 ≤ w.1 ∧ (w.2.natAbs : ℤ) ≤ w.1 := by
  rw [mem_gridNeighbors, gridGraphZ2_adj] at hw
  have hne : ¬(p.1 = 1 ∧ p.2 = 0) := fun ⟨h1, h2⟩ ↦ hp1 (Prod.ext h1 h2)
  omega

private lemma ulamWarburtonNew_inter_east_eq {k : ℕ} (hk : 1 ≤ k)
    (ih : ulamWarburtonCells (k + 1) = {(0, 0)} ∪ fourCones (eastConeCells k))
    {p : ℤ × ℤ} (hp : (p.2.natAbs : ℤ) < p.1) :
    p ∈ ulamWarburtonNew (ulamWarburtonCells (k + 1)) ↔ p ∈ eastConeNew (eastConeCells k) := by
  have hconeS : ∀ q ∈ eastConeCells k, (q.2.natAbs : ℤ) < q.1 :=
    fun _ hq ↦ (mem_eastConeCells_bounds hq).1
  by_cases hp1 : p = (1, 0)
  · subst hp1
    have hmemE : (1, 0) ∈ eastConeCells k := mem_eastConeCells_one hk
    have hmemU : (1, 0) ∈ ulamWarburtonCells (k + 1) := by
      rw [ih]
      exact Finset.mem_union_right _ (mem_fourCones_iff.mpr (Or.inl hmemE))
    simp [mem_eastConeNew, hmemE, hmemU]
  · have hpU : p ∈ ulamWarburtonCells (k + 1) ↔ p ∈ eastConeCells k := by
      rw [ih, Finset.mem_union, Finset.mem_singleton]
      have hp0 : p ≠ (0, 0) := by intro h0; subst h0; omega
      rw [or_iff_right hp0]
      exact mem_fourCones_of_right_wedge hconeS (by omega) (by omega)
    have hneigh : gridNeighbors p ∩ ulamWarburtonCells (k + 1) =
        gridNeighbors p ∩ eastConeCells k := by
      ext w
      simp only [Finset.mem_inter]
      refine and_congr_right fun hw ↦ ?_
      obtain ⟨hw1, hw2⟩ := right_wedge_of_neighbor_east hp hp1 hw
      rw [ih, Finset.mem_union, Finset.mem_singleton]
      have hw0 : w ≠ (0, 0) := by intro h0; subst h0; omega
      rw [or_iff_right hw0]
      exact mem_fourCones_of_right_wedge hconeS hw1 hw2
    rw [mem_ulamWarburtonNew, mem_eastConeNew, hpU, hneigh, and_iff_left hp]

private lemma ulamWarburtonLayer_eq_fourCones_of_step {k : ℕ} (hk : 1 ≤ k)
    (ih : ulamWarburtonCells (k + 1) = {(0, 0)} ∪ fourCones (eastConeCells k)) :
    ulamWarburtonNew (ulamWarburtonCells (k + 1)) =
      fourCones (eastConeNew (eastConeCells k)) := by
  have hconeN : ∀ p ∈ eastConeNew (eastConeCells k), (p.2.natAbs : ℤ) < p.1 :=
    fun _ hp ↦ (mem_eastConeNew.mp hp).2.2
  have hinv1 := ulamWarburtonLayer_map_iso (f := rot1Iso) (by simp [rot1Iso]) (k + 2)
  have hinv2 := ulamWarburtonLayer_map_iso (f := rot2Iso) (by simp [rot2Iso]) (k + 2)
  have hinv3 := ulamWarburtonLayer_map_iso (f := rot3Iso) (by simp [rot3Iso]) (k + 2)
  have hcone_iff : ∀ u : ℤ × ℤ, (u.2.natAbs : ℤ) < u.1 →
      (u ∈ fourCones (eastConeNew (eastConeCells k)) ↔
        u ∈ ulamWarburtonNew (ulamWarburtonCells (k + 1))) := fun u hu ↦ by
    rw [mem_fourCones_of_right_wedge hconeN (by omega) (by omega),
      ulamWarburtonNew_inter_east_eq hk ih hu]
  ext q
  have htrich : q.1.natAbs = q.2.natAbs ∨ (q.2.natAbs : ℤ) < q.1 ∨ (q.1.natAbs : ℤ) < q.2 ∨
      (q.2.natAbs : ℤ) < -q.1 ∨ (q.1.natAbs : ℤ) < -q.2 := by omega
  rcases htrich with hdiag | heast | hnorth | hwest | hsouth
  · refine iff_of_false (fun hq ↦ ?_) (fun hq ↦ ?_)
    · have hqC : q ∈ ulamWarburtonCells (k + 2) := by
        rw [show k + 2 = k + 1 + 1 from rfl, ulamWarburtonCells_succ]
        exact Finset.mem_union_right _ hq
      have hq0 := eq_zero_of_mem_ulamWarburtonCells_of_natAbs_eq hqC hdiag
      subst hq0
      have h0in : (0, 0) ∈ ulamWarburtonCells (k + 1) := by
        rw [ih]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      exact (mem_ulamWarburtonNew.mp hq).1 h0in
    · rw [mem_fourCones_iff] at hq
      rcases hq with h | h | h | h
      · have c := hconeN _ h; omega
      · have c := hconeN _ h; dsimp only at c; omega
      · have c := hconeN _ h; dsimp only at c; omega
      · have c := hconeN _ h; dsimp only at c; omega
  · exact (hcone_iff q heast).symm
  · have hq' : ((q.2, -q.1).2.natAbs : ℤ) < (q.2, -q.1).1 := by dsimp only; omega
    have hm1 : rot3Iso q ∈ ulamWarburtonNew (ulamWarburtonCells (k + 1)) ↔
        q ∈ ulamWarburtonNew (ulamWarburtonCells (k + 1)) := mem_of_map_iso_eq hinv3
    exact hm1.symm.trans ((hcone_iff (rot3Iso q) hq').symm.trans (rot_mem_fourCones _ q).2.2)
  · have hq' : ((-q.1, -q.2).2.natAbs : ℤ) < (-q.1, -q.2).1 := by dsimp only; omega
    have hm1 : rot2Iso q ∈ ulamWarburtonNew (ulamWarburtonCells (k + 1)) ↔
        q ∈ ulamWarburtonNew (ulamWarburtonCells (k + 1)) := mem_of_map_iso_eq hinv2
    exact hm1.symm.trans ((hcone_iff (rot2Iso q) hq').symm.trans (rot_mem_fourCones _ q).2.1)
  · have hq' : ((-q.2, q.1).2.natAbs : ℤ) < (-q.2, q.1).1 := by dsimp only; omega
    have hm1 : rot1Iso q ∈ ulamWarburtonNew (ulamWarburtonCells (k + 1)) ↔
        q ∈ ulamWarburtonNew (ulamWarburtonCells (k + 1)) := mem_of_map_iso_eq hinv1
    exact hm1.symm.trans ((hcone_iff (rot1Iso q) hq').symm.trans (rot_mem_fourCones _ q).1)

private lemma ulamWarburtonCells_succ_eq_cones :
    ∀ m : ℕ, ulamWarburtonCells (m + 1) = {(0, 0)} ∪ fourCones (eastConeCells m)
  | 0 => by simp [eastConeCells, fourCones_empty]
  | 1 => by
    ext p
    rw [ulamWarburtonCells_add_two, mem_ulamWarburtonStep, ulamWarburtonCells_one,
      Finset.mem_union, Finset.mem_singleton, mem_ulamWarburtonNew, mem_fourCones_iff]
    have hcard : (gridNeighbors p ∩ {(0, 0)}).card = 1 ↔ gridGraphZ2.Adj p (0, 0) := by
      rw [← mem_gridNeighbors]
      refine ⟨fun hc ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨q, hq⟩ := Finset.card_pos.mp (hc ▸ Nat.zero_lt_one)
        rw [Finset.mem_inter, Finset.mem_singleton] at hq
        exact hq.2 ▸ hq.1
      · have heq : gridNeighbors p ∩ {(0, 0)} = {(0, 0)} := by
          ext q; simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hm, h⟩⟩
        rw [heq, Finset.card_singleton]
    rw [hcard, gridGraphZ2_adj]
    simp only [eastConeCells, Finset.mem_singleton, Prod.ext_iff]
    omega
  | k + 2 => by
    have ih := ulamWarburtonCells_succ_eq_cones (k + 1)
    have hlayer := ulamWarburtonLayer_eq_fourCones_of_step (Nat.succ_pos k) ih
    rw [ulamWarburtonCells_add_two, ulamWarburtonStep_def, hlayer, ih, Finset.union_assoc,
      ← fourCones_union]
    rfl

private lemma ulamStageCount_succ_eq_four_mul {m : ℕ} (hm : 1 ≤ m) :
    ulamStageCount (m + 1) = 4 * (eastConeLayer m).card := by
  rw [ulamStageCount_def, ← card_fourCones (fun _ hp ↦ mem_eastConeLayer_cone hp)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  cases k with
  | zero =>
    have h2 := ulamWarburtonCells_succ_eq_cones 1
    rw [ulamWarburtonCells_succ] at h2
    have hd1 : Disjoint ({(0, 0)} : Finset (ℤ × ℤ)) (ulamWarburtonLayer 2) :=
      disjoint_ulamWarburtonCells_layer 1
    have hd2 : Disjoint ({(0, 0)} : Finset (ℤ × ℤ)) (fourCones (eastConeLayer 1)) := by
      refine Finset.disjoint_singleton_left.mpr fun h0 ↦ ?_
      rw [mem_fourCones_iff] at h0
      simp [eastConeLayer] at h0
    have heq : ulamWarburtonLayer 2 = fourCones (eastConeLayer 1) := by
      ext p
      have hp := Finset.ext_iff.mp h2 p
      simp only [ulamWarburtonCells_one, eastConeCells, eastConeLayer, Finset.mem_union] at hp ⊢
      by_cases hp0 : p ∈ ({(0, 0)} : Finset (ℤ × ℤ))
      · exact iff_of_false (Finset.disjoint_left.mp hd1 hp0) (Finset.disjoint_left.mp hd2 hp0)
      · simpa [hp0] using hp
    rw [heq]
  | succ j =>
    change (ulamWarburtonNew (ulamWarburtonCells (j + 2))).card =
      (fourCones (eastConeNew (eastConeCells (j + 1)))).card
    rw [ulamWarburtonLayer_eq_fourCones_of_step (Nat.succ_pos j)
      (ulamWarburtonCells_succ_eq_cones (j + 1))]

/-! ### 4. Dyadic diamond-wall saturation and three-way cone splitting -/

private def eastShiftIso (M : ℤ) : gridGraphZ2 ≃g gridGraphZ2 where
  toFun p := (M + p.1, p.2)
  invFun p := (p.1 - M, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, gridGraphZ2_adj]; omega

private def northShiftIso (M : ℤ) : gridGraphZ2 ≃g gridGraphZ2 where
  toFun p := (M + p.2, p.1)
  invFun p := (p.2, p.1 - M)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, gridGraphZ2_adj]; omega

private def southShiftIso (M : ℤ) : gridGraphZ2 ≃g gridGraphZ2 where
  toFun p := (M + p.2, -p.1)
  invFun p := (-p.2, p.1 - M)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, gridGraphZ2_adj]; omega

private def threeShifts (M : ℤ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.map (eastShiftIso M).toEquiv.toEmbedding ∪
    S.map (northShiftIso M).toEquiv.toEmbedding ∪
    S.map (southShiftIso M).toEquiv.toEmbedding

private lemma mem_threeShifts_iff {M : ℤ} {S : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ threeShifts M S ↔
      (q.1 - M, q.2) ∈ S ∨ (q.2, q.1 - M) ∈ S ∨ (-q.2, q.1 - M) ∈ S := by
  simp only [threeShifts, Finset.mem_union, mem_map_iso_iff, or_assoc]
  rfl

private lemma threeShifts_empty (M : ℤ) : threeShifts M ∅ = ∅ := by
  ext q
  simp [mem_threeShifts_iff]

private lemma threeShifts_union (M : ℤ) (S T : Finset (ℤ × ℤ)) :
    threeShifts M (S ∪ T) = threeShifts M S ∪ threeShifts M T := by
  ext q
  simp only [mem_threeShifts_iff, Finset.mem_union]
  tauto

private lemma threeShifts_sum_ge {M : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, (p.2.natAbs : ℤ) < p.1) {q : ℤ × ℤ} (hq : q ∈ threeShifts M S) :
    M + 1 ≤ q.1 + q.2.natAbs := by
  rw [mem_threeShifts_iff] at hq
  rcases hq with h | h | h <;> { have c := hS _ h; dsimp only at c; omega }

private lemma mem_threeShifts_shift {M : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, (p.2.natAbs : ℤ) < p.1) {u : ℤ × ℤ} (hu : (u.2.natAbs : ℤ) < u.1) :
    (eastShiftIso M u ∈ threeShifts M S ↔ u ∈ S) ∧
      (northShiftIso M u ∈ threeShifts M S ↔ u ∈ S) ∧
      (southShiftIso M u ∈ threeShifts M S ↔ u ∈ S) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_threeShifts_iff]
    dsimp only [eastShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [show M + u.1 - M = u.1 by omega]
    refine ⟨fun h ↦ ?_, Or.inl⟩
    rcases h with h | h | h
    · exact h
    · have c := hS _ h; dsimp only at c; omega
    · have c := hS _ h; dsimp only at c; omega
  · rw [mem_threeShifts_iff]
    dsimp only [northShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [show M + u.2 - M = u.2 by omega]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl h)⟩
    rcases h with h | h | h
    · have c := hS _ h; dsimp only at c; omega
    · exact h
    · have c := hS _ h; dsimp only at c; omega
  · rw [mem_threeShifts_iff]
    dsimp only [southShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [show M + u.2 - M = u.2 by omega, show - -u.1 = u.1 by omega]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr h)⟩
    rcases h with h | h | h
    · have c := hS _ h; dsimp only at c; omega
    · have c := hS _ h; dsimp only at c; omega
    · exact h

private lemma card_threeShifts (M : ℤ) {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, (p.2.natAbs : ℤ) < p.1) :
    (threeShifts M S).card = 3 * S.card := by
  unfold threeShifts
  have hd1 : Disjoint (S.map (eastShiftIso M).toEquiv.toEmbedding)
      (S.map (northShiftIso M).toEquiv.toEmbedding) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
    rw [mem_map_iso_iff] at h1 h2
    have c1 := hS _ h1; have c2 := hS _ h2
    dsimp only [eastShiftIso, northShiftIso, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk] at c1 c2
    omega
  have hd2 : Disjoint
      (S.map (eastShiftIso M).toEquiv.toEmbedding ∪ S.map (northShiftIso M).toEquiv.toEmbedding)
      (S.map (southShiftIso M).toEquiv.toEmbedding) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
    rw [mem_map_iso_iff] at h2
    have c2 := hS _ h2
    dsimp only [southShiftIso, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk] at c2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rw [mem_map_iso_iff] at h1; have c1 := hS _ h1
      dsimp only [eastShiftIso, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk] at c1; omega
    · rw [mem_map_iso_iff] at h1; have c1 := hS _ h1
      dsimp only [northShiftIso, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk] at c1; omega
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_map, Finset.card_map, Finset.card_map]
  omega

private def eastSplitUnion (M r : ℕ) : Finset (ℤ × ℤ) :=
  eastConeCells (M - 1) ∪ {((M : ℤ), 0)} ∪ threeShifts (M : ℤ) (eastConeCells r)

private lemma card_eastSplitUnion {M r : ℕ} (hM : 1 ≤ M) :
    (eastSplitUnion M r).card = (eastConeCells (M - 1)).card + 1 + 3 * (eastConeCells r).card := by
  unfold eastSplitUnion
  have hconeR : ∀ p ∈ eastConeCells r, (p.2.natAbs : ℤ) < p.1 :=
    fun _ hp ↦ (mem_eastConeCells_bounds hp).1
  have hd1 : Disjoint (eastConeCells (M - 1)) ({((M : ℤ), 0)} : Finset (ℤ × ℤ)) := by
    refine Finset.disjoint_singleton_right.mpr fun hm ↦ ?_
    have hb := (mem_eastConeCells_bounds hm).2
    dsimp only at hb
    omega
  have hd2 : Disjoint (eastConeCells (M - 1) ∪ {((M : ℤ), 0)})
      (threeShifts (M : ℤ) (eastConeCells r)) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
    have hge := threeShifts_sum_ge hconeR h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have hle := (mem_eastConeCells_bounds h1).2
      omega
    · rw [Finset.mem_singleton] at h1
      subst h1
      dsimp only at hge
      omega
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_singleton, card_threeShifts (M : ℤ) hconeR]

private lemma mem_eastSplitUnion_of_le_sub_one {M r : ℕ} {q : ℤ × ℤ}
    (hq : q.1 + q.2.natAbs ≤ (M : ℤ) - 1) :
    q ∈ eastSplitUnion M r ↔ q ∈ eastConeCells (M - 1) := by
  simp only [eastSplitUnion, Finset.mem_union, Finset.mem_singleton]
  have hne : q ≠ ((M : ℤ), 0) := by intro h; subst h; dsimp only at hq; omega
  have hnot3 : q ∉ threeShifts (M : ℤ) (eastConeCells r) := by
    intro h3
    have hge := threeShifts_sum_ge (fun _ hp ↦ (mem_eastConeCells_bounds hp).1) h3
    omega
  tauto

private lemma not_mem_eastSplitUnion_of_diag {M r : ℕ} {q : ℤ × ℤ}
    (hne : q ≠ ((M : ℤ), 0)) (hdiag : (q.1 - (M : ℤ)).natAbs = q.2.natAbs) :
    q ∉ eastSplitUnion M r := by
  simp only [eastSplitUnion, Finset.mem_union, Finset.mem_singleton, mem_threeShifts_iff]
  rintro ((hS | h0) | h1 | h2 | h3)
  · have hb := (mem_eastConeCells_bounds hS).2
    have hc := (mem_eastConeCells_bounds hS).1
    have hne' : ¬(q.1 = (M : ℤ) ∧ q.2 = 0) := fun ⟨a, b⟩ ↦ hne (Prod.ext a b)
    omega
  · exact hne h0
  · have c := (mem_eastConeCells_bounds h1).1; dsimp only at c; omega
  · have c := (mem_eastConeCells_bounds h2).1; dsimp only at c; omega
  · have c := (mem_eastConeCells_bounds h3).1; dsimp only at c; omega

private lemma mem_eastSplitUnion_shift (M r : ℕ) {u : ℤ × ℤ} (hu : (u.2.natAbs : ℤ) < u.1) :
    (eastShiftIso (M : ℤ) u ∈ eastSplitUnion M r ↔ u ∈ eastConeCells r) ∧
      (northShiftIso (M : ℤ) u ∈ eastSplitUnion M r ↔ u ∈ eastConeCells r) ∧
      (southShiftIso (M : ℤ) u ∈ eastSplitUnion M r ↔ u ∈ eastConeCells r) := by
  have hconeR : ∀ p ∈ eastConeCells r, (p.2.natAbs : ℤ) < p.1 :=
    fun _ hp ↦ (mem_eastConeCells_bounds hp).1
  obtain ⟨he, hn, hs⟩ := mem_threeShifts_shift (M := (M : ℤ)) hconeR hu
  have hnot_left : ∀ q : ℤ × ℤ, (M : ℤ) + 1 ≤ q.1 + q.2.natAbs →
      q ∉ eastConeCells (M - 1) ∪ {((M : ℤ), 0)} := by
    intro q hge hm
    rcases Finset.mem_union.mp hm with hm | hm
    · have hb := (mem_eastConeCells_bounds hm).2; omega
    · rw [Finset.mem_singleton] at hm; subst hm; dsimp only at hge; omega
  have hgeE : (M : ℤ) + 1 ≤ (eastShiftIso (M : ℤ) u).1 + (eastShiftIso (M : ℤ) u).2.natAbs := by
    dsimp only [eastShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega
  have hgeN : (M : ℤ) + 1 ≤ (northShiftIso (M : ℤ) u).1 + (northShiftIso (M : ℤ) u).2.natAbs := by
    dsimp only [northShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega
  have hgeS : (M : ℤ) + 1 ≤ (southShiftIso (M : ℤ) u).1 + (southShiftIso (M : ℤ) u).2.natAbs := by
    dsimp only [southShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega
  have hiff : ∀ q : ℤ × ℤ, (M : ℤ) + 1 ≤ q.1 + q.2.natAbs →
      (q ∈ eastSplitUnion M r ↔ q ∈ threeShifts (M : ℤ) (eastConeCells r)) := by
    intro q hge
    unfold eastSplitUnion
    rw [Finset.mem_union, or_iff_right (hnot_left q hge)]
  exact ⟨(hiff _ hgeE).trans he, (hiff _ hgeN).trans hn, (hiff _ hgeS).trans hs⟩

private lemma eastSplitUnion_reflectY (M r : ℕ) :
    (eastSplitUnion M r).map gridReflectYIso.toEquiv.toEmbedding = eastSplitUnion M r := by
  ext q
  rw [mem_map_iso_iff]
  simp only [eastSplitUnion, Finset.mem_union, Finset.mem_singleton, mem_threeShifts_iff,
    gridReflectYIso_symm_apply, neg_neg]
  have hS1 : (q.1, -q.2) ∈ eastConeCells (M - 1) ↔ q ∈ eastConeCells (M - 1) :=
    mem_eastConeCells_reflectY (p := q)
  have hS2 : (q.1 - (M : ℤ), -q.2) ∈ eastConeCells r ↔ (q.1 - (M : ℤ), q.2) ∈ eastConeCells r :=
    mem_eastConeCells_reflectY (p := (q.1 - (M : ℤ), q.2))
  have h0 : (q.1, -q.2) = ((M : ℤ), (0 : ℤ)) ↔ q = ((M : ℤ), (0 : ℤ)) := by
    simp [Prod.ext_iff]
  rw [hS1, h0, hS2]
  tauto

private def WallProp (M : ℕ) : Prop :=
  (∀ p : ℤ × ℤ, (p.2.natAbs : ℤ) < p.1 → p.1 + p.2.natAbs = (M : ℤ) - 1 →
    p ∈ eastConeCells (M - 1)) ∧
  (∀ p : ℤ × ℤ, (p.2.natAbs : ℤ) < p.1 → p.1 + p.2.natAbs ≤ (M : ℤ) - 1 →
    p ∉ eastConeCells (M - 1) → (gridNeighbors p ∩ eastConeCells (M - 1)).card ≠ 1)

private lemma wallProp_one : WallProp 1 :=
  ⟨fun _ hp hsum ↦ by omega, fun _ hp hle _ ↦ by omega⟩

private lemma wallProp_two : WallProp 2 := by
  refine ⟨fun p hp hsum ↦ ?_, fun p hp hle hnot ↦ ?_⟩
  · have hp1 : p = (1, 0) := by ext <;> omega
    subst hp1
    exact Finset.mem_singleton_self (1, 0)
  · exfalso
    have hp1 : p = (1, 0) := by ext <;> omega
    subst hp1
    exact hnot (Finset.mem_singleton_self (1, 0))

private lemma card_neighbors_ge_two_of_wall {M : ℕ} (hM2 : 2 ≤ M) (heven : M % 2 = 0)
    (hwall : WallProp M) {T : Finset (ℤ × ℤ)} (hST : eastConeCells (M - 1) ⊆ T) {p : ℤ × ℤ}
    (hp : (p.2.natAbs : ℤ) < p.1) (hsum : p.1 + p.2.natAbs = (M : ℤ)) (hy : p.2 ≠ 0) :
    2 ≤ (gridNeighbors p ∩ T).card := by
  let q1 : ℤ × ℤ := (p.1 - 1, p.2)
  let q2 : ℤ × ℤ := (p.1, if 0 < p.2 then p.2 - 1 else p.2 + 1)
  have hq1_mem : q1 ∈ gridNeighbors p ∩ T := by
    rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj]
    refine ⟨by dsimp only [q1]; omega, hST (hwall.1 q1 ?_ ?_)⟩
    · dsimp only [q1]; omega
    · dsimp only [q1]; omega
  have hq2_mem : q2 ∈ gridNeighbors p ∩ T := by
    rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj]
    refine ⟨by dsimp only [q2]; split_ifs <;> omega, hST (hwall.1 q2 ?_ ?_)⟩
    · dsimp only [q2]; split_ifs <;> omega
    · dsimp only [q2]; split_ifs <;> omega
  have hne : q1 ≠ q2 := fun heq ↦ by
    have h1 := congrArg Prod.fst heq; dsimp only [q1, q2] at h1; omega
  have hsub : ({q1, q2} : Finset (ℤ × ℤ)) ⊆ gridNeighbors p ∩ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hq1_mem
    · exact hq2_mem
  exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub

private lemma card_neighbors_eastSplitUnion_west {M r : ℕ} (hM2 : 2 ≤ M) (hwall : WallProp M)
    {p : ℤ × ℤ} (hp : (p.2.natAbs : ℤ) < p.1) (hle : p.1 + p.2.natAbs ≤ (M : ℤ) - 1)
    (hnot : p ∉ eastConeCells (M - 1)) :
    (gridNeighbors p ∩ eastSplitUnion M r).card ≠ 1 := by
  have hpM1 : p ≠ ((M : ℤ) - 1, 0) := by
    intro heq; subst heq
    exact hnot (hwall.1 _ (by dsimp only; omega) (by dsimp only; omega))
  have hinter : gridNeighbors p ∩ eastSplitUnion M r =
      gridNeighbors p ∩ eastConeCells (M - 1) := by
    ext w
    simp only [Finset.mem_inter]
    refine and_congr_right fun hw ↦ ?_
    rw [mem_gridNeighbors, gridGraphZ2_adj] at hw
    have hwM0 : w ≠ ((M : ℤ), 0) := by
      intro hw0; subst hw0; apply hpM1; ext <;> dsimp only at hw ⊢ <;> omega
    by_cases hw_lt : w.1 + w.2.natAbs ≤ (M : ℤ) - 1
    · exact mem_eastSplitUnion_of_le_sub_one hw_lt
    · have hdiag : (w.1 - (M : ℤ)).natAbs = w.2.natAbs := by omega
      refine iff_of_false (not_mem_eastSplitUnion_of_diag hwM0 hdiag) fun hwS ↦ ?_
      have hb := (mem_eastConeCells_bounds hwS).2
      omega
  rw [hinter]
  exact hwall.2 p hp hle hnot

private lemma card_neighbors_eastSplitUnion_diag (M r : ℕ) {d : ℤ} (hd : 1 ≤ d) :
    (gridNeighbors ((M : ℤ) + d, d) ∩ eastSplitUnion M r).card ≠ 1 ∧
      (gridNeighbors ((M : ℤ) + d, -d) ∩ eastSplitUnion M r).card ≠ 1 := by
  have hpos : (gridNeighbors ((M : ℤ) + d, d) ∩ eastSplitUnion M r).card ≠ 1 := by
    let σ : ℤ × ℤ → ℤ × ℤ := fun w ↦ ((M : ℤ) + w.2, w.1 - (M : ℤ))
    refine card_ne_one_of_fixed_point_free σ ?_ ?_
    · intro w hw
      rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj] at hw ⊢
      have hwadj := hw.1
      have hne : w.1 - (M : ℤ) ≠ w.2 := by dsimp only at hwadj; omega
      refine ⟨by dsimp only [σ] at hwadj ⊢; omega, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hu : ((w.2, w.1 - (M : ℤ)).2.natAbs : ℤ) < (w.2, w.1 - (M : ℤ)).1 := by
          dsimp only at hwadj ⊢; omega
        have hw_eq : w = northShiftIso (M : ℤ) (w.2, w.1 - (M : ℤ)) := by
          ext <;> simp [northShiftIso]
        have hσ_eq : σ w = eastShiftIso (M : ℤ) (w.2, w.1 - (M : ℤ)) := by
          ext <;> simp [σ, eastShiftIso]
        rw [hw_eq, (mem_eastSplitUnion_shift M r hu).2.1] at hw
        rw [hσ_eq, (mem_eastSplitUnion_shift M r hu).1]
        exact hw.2
      · have hu : ((w.1 - (M : ℤ), w.2).2.natAbs : ℤ) < (w.1 - (M : ℤ), w.2).1 := by
          dsimp only at hwadj ⊢; omega
        have hw_eq : w = eastShiftIso (M : ℤ) (w.1 - (M : ℤ), w.2) := by
          ext <;> simp [eastShiftIso]
        have hσ_eq : σ w = northShiftIso (M : ℤ) (w.1 - (M : ℤ), w.2) := by
          ext <;> simp [σ, northShiftIso]
        rw [hw_eq, (mem_eastSplitUnion_shift M r hu).1] at hw
        rw [hσ_eq, (mem_eastSplitUnion_shift M r hu).2.1]
        exact hw.2
    · intro w hw heq
      rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj] at hw
      have h1 := congrArg Prod.fst heq
      dsimp only [σ] at hw h1
      omega
  refine ⟨hpos, ?_⟩
  have hrefl := eastSplitUnion_reflectY M r
  have hcard : (gridNeighbors (gridReflectYIso ((M : ℤ) + d, d)) ∩ eastSplitUnion M r).card =
      (gridNeighbors ((M : ℤ) + d, d) ∩ eastSplitUnion M r).card := by
    conv_lhs => rw [← hrefl]
    exact card_gridNeighbors_inter_map_iso gridReflectYIso (eastSplitUnion M r) ((M : ℤ) + d, d)
  simpa using hcard.trans_ne hpos

private lemma mem_neighbor_shift_east_iff {M r : ℕ} {u w : ℤ × ℤ}
    (hu : (u.2.natAbs : ℤ) < u.1) (hu1 : u ≠ (1, 0)) (hw : w ∈ gridNeighbors u) :
    (eastShiftIso (M : ℤ) w ∈ eastSplitUnion M r ↔ w ∈ eastConeCells r) ∧
      (northShiftIso (M : ℤ) w ∈ eastSplitUnion M r ↔ w ∈ eastConeCells r) ∧
      (southShiftIso (M : ℤ) w ∈ eastSplitUnion M r ↔ w ∈ eastConeCells r) := by
  obtain ⟨hw1, hw2⟩ := right_wedge_of_neighbor_east hu hu1 hw
  rcases lt_or_eq_of_le hw2 with hlt | heq
  · exact mem_eastSplitUnion_shift M r hlt
  · have hnotR : w ∉ eastConeCells r := fun h ↦ by
      have c := (mem_eastConeCells_bounds h).1; omega
    have hnotE : eastShiftIso (M : ℤ) w ∉ eastSplitUnion M r :=
      not_mem_eastSplitUnion_of_diag
        (by intro h0; have h1 := congrArg Prod.fst h0; dsimp [eastShiftIso] at h1; omega)
        (by dsimp only [eastShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega)
    have hnotN : northShiftIso (M : ℤ) w ∉ eastSplitUnion M r :=
      not_mem_eastSplitUnion_of_diag
        (by intro h0; have h2 := congrArg Prod.snd h0; dsimp [northShiftIso] at h2; omega)
        (by dsimp only [northShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega)
    have hnotS : southShiftIso (M : ℤ) w ∉ eastSplitUnion M r :=
      not_mem_eastSplitUnion_of_diag
        (by intro h0; have h2 := congrArg Prod.snd h0; dsimp [southShiftIso] at h2; omega)
        (by dsimp only [southShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega)
    exact ⟨iff_of_false hnotE hnotR, iff_of_false hnotN hnotR, iff_of_false hnotS hnotR⟩

private lemma card_neighbors_shift_of_ne_one (M r : ℕ) {u : ℤ × ℤ}
    (hu : (u.2.natAbs : ℤ) < u.1) (hu1 : u ≠ (1, 0)) :
    (gridNeighbors (eastShiftIso (M : ℤ) u) ∩ eastSplitUnion M r).card =
        (gridNeighbors u ∩ eastConeCells r).card ∧
      (gridNeighbors (northShiftIso (M : ℤ) u) ∩ eastSplitUnion M r).card =
        (gridNeighbors u ∩ eastConeCells r).card ∧
      (gridNeighbors (southShiftIso (M : ℤ) u) ∩ eastSplitUnion M r).card =
        (gridNeighbors u ∩ eastConeCells r).card :=
  ⟨card_neighbors_iso_of_iff (eastShiftIso (M : ℤ))
      (fun _ hw ↦ (mem_neighbor_shift_east_iff hu hu1 hw).1),
    card_neighbors_iso_of_iff (northShiftIso (M : ℤ))
      (fun _ hw ↦ (mem_neighbor_shift_east_iff hu hu1 hw).2.1),
    card_neighbors_iso_of_iff (southShiftIso (M : ℤ))
      (fun _ hw ↦ (mem_neighbor_shift_east_iff hu hu1 hw).2.2)⟩

private lemma eastConeNew_sub_one_of_wall {M : ℕ} (hM2 : 2 ≤ M) (heven : M % 2 = 0)
    (hwall : WallProp M) :
    eastConeNew (eastConeCells (M - 1)) = {((M : ℤ), 0)} := by
  ext p
  rw [mem_eastConeNew, Finset.mem_singleton]
  refine ⟨fun ⟨hnot, hcard, hp⟩ ↦ ?_, fun hp0 ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
    rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj] at hq
    have hqb := (mem_eastConeCells_bounds hq.2).2
    by_cases hlt : p.1 + p.2.natAbs ≤ (M : ℤ) - 1
    · exact absurd hcard (hwall.2 p hp hlt hnot)
    · have hsum_eq : p.1 + p.2.natAbs = (M : ℤ) := by omega
      by_cases hy : p.2 = 0
      · ext <;> omega
      · have hge2 := card_neighbors_ge_two_of_wall hM2 heven hwall Finset.Subset.rfl hp hsum_eq hy
        omega
  · subst hp0
    refine ⟨fun hm ↦ ?_, ?_, by dsimp only; omega⟩
    · have hb := (mem_eastConeCells_bounds hm).2; dsimp only at hb; omega
    · have heq : gridNeighbors ((M : ℤ), 0) ∩ eastConeCells (M - 1) = {((M : ℤ) - 1, 0)} := by
        ext w
        rw [Finset.mem_inter, Finset.mem_singleton, mem_gridNeighbors, gridGraphZ2_adj]
        refine ⟨fun ⟨hw, hwS⟩ ↦ ?_, fun hw0 ↦ ?_⟩
        · have hb := (mem_eastConeCells_bounds hwS).2
          ext <;> dsimp only at hw ⊢ <;> omega
        · subst hw0
          exact ⟨by dsimp only; omega, hwall.1 _ (by dsimp only; omega) (by dsimp only; omega)⟩
      rw [heq, Finset.card_singleton]

private lemma mem_eastConeNew_eastSplitUnion_shift {M r : ℕ} (hM2 : 2 ≤ M) (hr : r + 1 < M)
    {u : ℤ × ℤ} (hu : (u.2.natAbs : ℤ) < u.1) :
    (eastShiftIso (M : ℤ) u ∈ eastConeNew (eastSplitUnion M r) ↔
        u ∈ eastConeLayer (r + 1)) ∧
      (northShiftIso (M : ℤ) u ∈ eastConeNew (eastSplitUnion M r) ↔
        u ∈ eastConeLayer (r + 1)) ∧
      (southShiftIso (M : ℤ) u ∈ eastConeNew (eastSplitUnion M r) ↔
        u ∈ eastConeLayer (r + 1)) := by
  by_cases hu1 : u = (1, 0)
  · subst hu1
    cases r with
    | zero =>
      have hlayer : (1, 0) ∈ eastConeLayer 1 := Finset.mem_singleton_self (1, 0)
      have h0eq : eastSplitUnion M 0 = eastConeCells (M - 1) ∪ {((M : ℤ), 0)} := by
        simp [eastSplitUnion, eastConeCells, threeShifts_empty]
      have helper : ∀ p : ℤ × ℤ,
          (p = ((M : ℤ) + 1, 0) ∨ p = ((M : ℤ), 1) ∨ p = ((M : ℤ), -1)) →
          p ∈ eastConeNew (eastSplitUnion M 0) := by
        intro p hp_or
        rw [mem_eastConeNew, h0eq]
        refine ⟨fun hm ↦ ?_, ?_, by rcases hp_or with rfl | rfl | rfl <;> dsimp only <;> omega⟩
        · rcases Finset.mem_union.mp hm with hm | hm
          · have hb := (mem_eastConeCells_bounds hm).2
            rcases hp_or with rfl | rfl | rfl <;> dsimp only at hb <;> omega
          · rw [Finset.mem_singleton] at hm
            rcases hp_or with rfl | rfl | rfl <;> simp [Prod.ext_iff] at hm
        · have heq : gridNeighbors p ∩ (eastConeCells (M - 1) ∪ {((M : ℤ), 0)}) =
              {((M : ℤ), 0)} := by
            ext w
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton,
              mem_gridNeighbors, gridGraphZ2_adj]
            refine ⟨fun ⟨hw, hwS⟩ ↦ ?_, fun hw0 ↦ ?_⟩
            · rcases hwS with hwS | hw0
              · exfalso
                have hb := (mem_eastConeCells_bounds hwS).2
                rcases hp_or with rfl | rfl | rfl <;> dsimp only at hw <;> omega
              · exact hw0
            · subst hw0
              refine ⟨?_, Or.inr rfl⟩
              rcases hp_or with rfl | rfl | rfl <;> dsimp only <;> omega
          rw [heq, Finset.card_singleton]
      exact ⟨iff_of_true (helper _ (Or.inl (by ext <;> simp [eastShiftIso]))) hlayer,
        iff_of_true (helper _ (Or.inr (Or.inl (by ext <;> simp [northShiftIso])))) hlayer,
        iff_of_true (helper _ (Or.inr (Or.inr (by ext <;> simp [southShiftIso])))) hlayer⟩
    | succ j =>
      have hinR : (1, 0) ∈ eastConeCells (j + 1) := mem_eastConeCells_one (Nat.succ_pos j)
      have hnotL : (1, 0) ∉ eastConeLayer (j + 2) :=
        Finset.disjoint_left.mp (disjoint_eastConeCells_layer (j + 1)) hinR
      obtain ⟨he, hn, hs⟩ := mem_eastSplitUnion_shift M (j + 1) (u := (1, 0)) (by dsimp only; omega)
      exact ⟨iff_of_false (fun h ↦ (mem_eastConeNew.mp h).1 (he.mpr hinR)) hnotL,
        iff_of_false (fun h ↦ (mem_eastConeNew.mp h).1 (hn.mpr hinR)) hnotL,
        iff_of_false (fun h ↦ (mem_eastConeNew.mp h).1 (hs.mpr hinR)) hnotL⟩
  · obtain ⟨hce, hcn, hcs⟩ := card_neighbors_shift_of_ne_one M r hu hu1
    cases r with
    | zero =>
      have hcard0 : (gridNeighbors u ∩ eastConeCells 0).card = 0 := by simp [eastConeCells]
      have hnotL : u ∉ eastConeLayer 1 := fun h ↦ hu1 (Finset.mem_singleton.mp h)
      exact ⟨iff_of_false (fun h ↦ by have := (mem_eastConeNew.mp h).2.1; omega) hnotL,
        iff_of_false (fun h ↦ by have := (mem_eastConeNew.mp h).2.1; omega) hnotL,
        iff_of_false (fun h ↦ by have := (mem_eastConeNew.mp h).2.1; omega) hnotL⟩
    | succ j =>
      have hcone_of_card : (gridNeighbors u ∩ eastConeCells (j + 1)).card = 1 →
          u.1 + u.2.natAbs ≤ (M : ℤ) - 1 := by
        intro hc
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (hc ▸ Nat.zero_lt_one)
        rw [Finset.mem_inter, mem_gridNeighbors, gridGraphZ2_adj] at hw
        have hwb := (mem_eastConeCells_bounds hw.2).2
        omega
      obtain ⟨hme, hmn, hms⟩ := mem_eastSplitUnion_shift M (j + 1) hu
      change (eastShiftIso (M : ℤ) u ∈ eastConeNew _ ↔ u ∈ eastConeNew (eastConeCells (j + 1))) ∧
        (northShiftIso (M : ℤ) u ∈ eastConeNew _ ↔ u ∈ eastConeNew (eastConeCells (j + 1))) ∧
        (southShiftIso (M : ℤ) u ∈ eastConeNew _ ↔ u ∈ eastConeNew (eastConeCells (j + 1)))
      rw [mem_eastConeNew, mem_eastConeNew, mem_eastConeNew, mem_eastConeNew,
        hme, hmn, hms, hce, hcn, hcs]
      refine ⟨⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, hu⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, ?_⟩⟩,
        ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, hu⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, ?_⟩⟩,
        ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, hu⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, ?_⟩⟩⟩
      · dsimp only [eastShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega
      · have hub := hcone_of_card h2
        dsimp only [northShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega
      · have hub := hcone_of_card h2
        dsimp only [southShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega

private lemma eastConeNew_eastSplitUnion {M r : ℕ} (hM2 : 2 ≤ M) (heven : M % 2 = 0)
    (hwall : WallProp M) (hr : r + 1 < M) :
    eastConeNew (eastSplitUnion M r) = threeShifts (M : ℤ) (eastConeLayer (r + 1)) := by
  have hconeL : ∀ u ∈ eastConeLayer (r + 1), (u.2.natAbs : ℤ) < u.1 :=
    fun _ hu ↦ mem_eastConeLayer_cone hu
  ext p
  have htrich : p.1 + p.2.natAbs ≤ (M : ℤ) - 1 ∨
      (p.1 = (M : ℤ) ∧ p.2 = 0) ∨
      (p.1 + p.2.natAbs = (M : ℤ) ∧ p.2 ≠ 0) ∨
      ((M : ℤ) + 1 ≤ p.1 ∧ (p.1 - (M : ℤ)).natAbs = p.2.natAbs) ∨
      (p.2.natAbs : ℤ) < p.1 - (M : ℤ) ∨
      ((p.1 - (M : ℤ)).natAbs : ℤ) < p.2 ∨
      ((p.1 - (M : ℤ)).natAbs : ℤ) < -p.2 := by omega
  rcases htrich with hwest | ⟨hp1, hp2⟩ | hwallp | hdiag | heast | hnorth | hsouth
  · refine iff_of_false (fun hp ↦ ?_) (fun hp ↦ ?_)
    · obtain ⟨hnot, hcard, hcone⟩ := mem_eastConeNew.mp hp
      rw [mem_eastSplitUnion_of_le_sub_one hwest] at hnot
      exact card_neighbors_eastSplitUnion_west hM2 hwall hcone hwest hnot hcard
    · have hge := threeShifts_sum_ge hconeL hp; omega
  · have horig : p = ((M : ℤ), 0) := Prod.ext hp1 hp2
    subst horig
    refine iff_of_false (fun hp ↦ (mem_eastConeNew.mp hp).1 (by simp [eastSplitUnion])) fun hp ↦ ?_
    have hge := threeShifts_sum_ge hconeL hp; dsimp only at hge; omega
  · refine iff_of_false (fun hp ↦ ?_) (fun hp ↦ ?_)
    · obtain ⟨_, hcard, hcone⟩ := mem_eastConeNew.mp hp
      have hsub : eastConeCells (M - 1) ⊆ eastSplitUnion M r :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hge2 := card_neighbors_ge_two_of_wall hM2 heven hwall hsub hcone hwallp.1 hwallp.2
      omega
    · have hge := threeShifts_sum_ge hconeL hp; omega
  · refine iff_of_false (fun hp ↦ ?_) (fun hp ↦ ?_)
    · obtain ⟨_, hcard, _⟩ := mem_eastConeNew.mp hp
      let d : ℤ := p.1 - (M : ℤ)
      have hd : 1 ≤ d := by dsimp only [d]; omega
      have hboth := card_neighbors_eastSplitUnion_diag M r hd
      rcases Int.natAbs_eq_natAbs_iff.mp hdiag.2 with hdy | hdy
      · rw [show p = ((M : ℤ) + d, d) by ext <;> dsimp only [d] at hdy ⊢ <;> omega] at hcard
        exact hboth.1 hcard
      · rw [show p = ((M : ℤ) + d, -d) by ext <;> dsimp only [d] at hdy ⊢ <;> omega] at hcard
        exact hboth.2 hcard
    · rw [mem_threeShifts_iff] at hp
      rcases hp with h | h | h <;> { have c := hconeL _ h; dsimp only at c; omega }
  · let u : ℤ × ℤ := (p.1 - (M : ℤ), p.2)
    have hu : (u.2.natAbs : ℤ) < u.1 := heast
    have hp_eq : p = eastShiftIso (M : ℤ) u := by ext <;> simp [u, eastShiftIso]
    rw [hp_eq, (mem_eastConeNew_eastSplitUnion_shift hM2 hr hu).1,
      (mem_threeShifts_shift hconeL hu).1]
  · let u : ℤ × ℤ := (p.2, p.1 - (M : ℤ))
    have hu : (u.2.natAbs : ℤ) < u.1 := hnorth
    have hp_eq : p = northShiftIso (M : ℤ) u := by ext <;> simp [u, northShiftIso]
    rw [hp_eq, (mem_eastConeNew_eastSplitUnion_shift hM2 hr hu).2.1,
      (mem_threeShifts_shift hconeL hu).2.1]
  · let u : ℤ × ℤ := (-p.2, p.1 - (M : ℤ))
    have hu : (u.2.natAbs : ℤ) < u.1 := hsouth
    have hp_eq : p = southShiftIso (M : ℤ) u := by ext <;> simp [u, southShiftIso]
    rw [hp_eq, (mem_eastConeNew_eastSplitUnion_shift hM2 hr hu).2.2,
      (mem_threeShifts_shift hconeL hu).2.2]

private lemma eastConeCells_add_of_wall {M : ℕ} (hM2 : 2 ≤ M) (heven : M % 2 = 0)
    (hwall : WallProp M) :
    ∀ {r : ℕ}, r < M → eastConeCells (M + r) = eastSplitUnion M r
  | 0, _ => by
    have hstep : eastConeCells M =
        eastConeCells (M - 1) ∪ eastConeNew (eastConeCells (M - 1)) := by
      obtain ⟨m, hm⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
      rw [hm]; rfl
    rw [Nat.add_zero, hstep, eastConeNew_sub_one_of_wall hM2 heven hwall]
    simp [eastSplitUnion, eastConeCells, threeShifts_empty]
  | r + 1, hr => by
    have ih := eastConeCells_add_of_wall hM2 heven hwall (Nat.lt_of_succ_lt hr)
    have hstep : eastConeCells (M + (r + 1)) =
        eastConeCells (M + r) ∪ eastConeNew (eastConeCells (M + r)) := by
      obtain ⟨m, hm⟩ : ∃ m, M + (r + 1) = m + 2 := ⟨M + r - 1, by omega⟩
      have hm1 : M + r = m + 1 := by omega
      rw [hm, hm1]; rfl
    rw [hstep, ih, eastConeNew_eastSplitUnion hM2 heven hwall hr]
    unfold eastSplitUnion
    rw [Finset.union_assoc, ← threeShifts_union, ← eastConeCells_succ]

private lemma wallProp_two_mul {M : ℕ} (hM2 : 2 ≤ M) (heven : M % 2 = 0) (hwall : WallProp M) :
    WallProp (2 * M) := by
  have hidx : 2 * M - 1 = M + (M - 1) := by omega
  have hsplit : eastConeCells (2 * M - 1) = eastSplitUnion M (M - 1) := by
    rw [hidx]
    exact eastConeCells_add_of_wall hM2 heven hwall (by omega)
  rw [WallProp, hsplit]
  refine ⟨fun p hp hsum ↦ ?_, fun p hp hle hnot ↦ ?_⟩
  · let dx : ℤ := p.1 - (M : ℤ)
    have hdx_ge : 0 ≤ dx := by dsimp only [dx]; omega
    have hdx_sum : dx + p.2.natAbs = (M : ℤ) - 1 := by dsimp only [dx]; omega
    have hdx_ne : dx ≠ p.2.natAbs := by dsimp only [dx] at hdx_sum ⊢; omega
    rw [eastSplitUnion, Finset.mem_union, mem_threeShifts_iff]
    refine Or.inr ?_
    rcases lt_or_gt_of_ne hdx_ne with hlt | hgt
    · by_cases hy : 0 < p.2
      · refine Or.inr (Or.inl (hwall.1 (p.2, dx) ?_ ?_))
        · dsimp only [dx] at hlt hdx_ge ⊢; omega
        · dsimp only [dx] at hdx_sum hdx_ge ⊢; omega
      · refine Or.inr (Or.inr (hwall.1 (-p.2, dx) ?_ ?_))
        · dsimp only [dx] at hlt hdx_ge ⊢; omega
        · dsimp only [dx] at hdx_sum hdx_ge ⊢; omega
    · exact Or.inl (hwall.1 (dx, p.2) (by dsimp only; exact hgt) hdx_sum)
  · have htrich : p.1 + p.2.natAbs ≤ (M : ℤ) - 1 ∨
        (p.1 = (M : ℤ) ∧ p.2 = 0) ∨
        (p.1 + p.2.natAbs = (M : ℤ) ∧ p.2 ≠ 0) ∨
        ((M : ℤ) + 1 ≤ p.1 ∧ (p.1 - (M : ℤ)).natAbs = p.2.natAbs) ∨
        (p.2.natAbs : ℤ) < p.1 - (M : ℤ) ∨
        ((p.1 - (M : ℤ)).natAbs : ℤ) < p.2 ∨
        ((p.1 - (M : ℤ)).natAbs : ℤ) < -p.2 := by omega
    rcases htrich with hwest | ⟨hp1, hp2⟩ | hwallp | hdiag | heast | hnorth | hsouth
    · rw [mem_eastSplitUnion_of_le_sub_one hwest] at hnot
      exact card_neighbors_eastSplitUnion_west hM2 hwall hp hwest hnot
    · have horig : p = ((M : ℤ), 0) := Prod.ext hp1 hp2
      subst horig
      exact False.elim (hnot (by simp [eastSplitUnion]))
    · have hsub : eastConeCells (M - 1) ⊆ eastSplitUnion M (M - 1) :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hge2 := card_neighbors_ge_two_of_wall hM2 heven hwall hsub hp hwallp.1 hwallp.2
      omega
    · let d : ℤ := p.1 - (M : ℤ)
      have hd : 1 ≤ d := by dsimp only [d]; omega
      have hboth := card_neighbors_eastSplitUnion_diag M (M - 1) hd
      rcases Int.natAbs_eq_natAbs_iff.mp hdiag.2 with hdy | hdy
      · rw [show p = ((M : ℤ) + d, d) by ext <;> dsimp only [d] at hdy ⊢ <;> omega]
        exact hboth.1
      · rw [show p = ((M : ℤ) + d, -d) by ext <;> dsimp only [d] at hdy ⊢ <;> omega]
        exact hboth.2
    · let u : ℤ × ℤ := (p.1 - (M : ℤ), p.2)
      have hu : (u.2.natAbs : ℤ) < u.1 := heast
      have hp_eq : p = eastShiftIso (M : ℤ) u := by ext <;> simp [u, eastShiftIso]
      rw [hp_eq, (mem_eastSplitUnion_shift M (M - 1) hu).1] at hnot
      have hu1 : u ≠ (1, 0) := fun h1 ↦ hnot (h1 ▸ mem_eastConeCells_one (by omega))
      rw [hp_eq, (card_neighbors_shift_of_ne_one M (M - 1) hu hu1).1]
      exact hwall.2 u hu (by dsimp only [u]; omega) hnot
    · let u : ℤ × ℤ := (p.2, p.1 - (M : ℤ))
      have hu : (u.2.natAbs : ℤ) < u.1 := hnorth
      have hp_eq : p = northShiftIso (M : ℤ) u := by ext <;> simp [u, northShiftIso]
      rw [hp_eq, (mem_eastSplitUnion_shift M (M - 1) hu).2.1] at hnot
      have hu1 : u ≠ (1, 0) := fun h1 ↦ hnot (h1 ▸ mem_eastConeCells_one (by omega))
      rw [hp_eq, (card_neighbors_shift_of_ne_one M (M - 1) hu hu1).2.1]
      exact hwall.2 u hu (by dsimp only [u]; omega) hnot
    · let u : ℤ × ℤ := (-p.2, p.1 - (M : ℤ))
      have hu : (u.2.natAbs : ℤ) < u.1 := hsouth
      have hp_eq : p = southShiftIso (M : ℤ) u := by ext <;> simp [u, southShiftIso]
      rw [hp_eq, (mem_eastSplitUnion_shift M (M - 1) hu).2.2] at hnot
      have hu1 : u ≠ (1, 0) := fun h1 ↦ hnot (h1 ▸ mem_eastConeCells_one (by omega))
      rw [hp_eq, (card_neighbors_shift_of_ne_one M (M - 1) hu hu1).2.2]
      exact hwall.2 u hu (by dsimp only [u]; omega) hnot

private lemma wallProp_two_pow : ∀ k : ℕ, WallProp (2 ^ k)
  | 0 => wallProp_one
  | 1 => wallProp_two
  | k + 2 => by
    have hM2 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
    have heven : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
    simpa [pow_succ'] using wallProp_two_mul hM2 heven (wallProp_two_pow (k + 1))

private lemma eastConeCells_two_pow_add (k : ℕ) {r : ℕ} (hr : r < 2 ^ k) :
    eastConeCells (2 ^ k + r) = eastSplitUnion (2 ^ k) r := by
  cases k with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp [eastSplitUnion, eastConeCells, threeShifts_empty]
  | succ j =>
    have hM2 : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2
    have heven : 2 ^ (j + 1) % 2 = 0 := by rw [pow_succ']; omega
    exact eastConeCells_add_of_wall hM2 heven (wallProp_two_pow (j + 1)) hr

/-! ### 5. Exact Hamming-weight formulas for $u(n)$ and $U(n)$ -/

private lemma card_eastConeCells_two_pow_add (k : ℕ) {r : ℕ} (hr : r < 2 ^ k) :
    (eastConeCells (2 ^ k + r)).card =
      (eastConeCells (2 ^ k - 1)).card + 1 + 3 * (eastConeCells r).card := by
  rw [eastConeCells_two_pow_add k hr, card_eastSplitUnion Nat.one_le_two_pow]

private lemma card_eastConeLayer_two_pow (k : ℕ) :
    (eastConeLayer (2 ^ k)).card = 1 := by
  have h0 := card_eastConeCells_two_pow_add k (r := 0) (Nat.two_pow_pos k)
  have hsucc := card_eastConeCells_succ (2 ^ k - 1)
  have hsub : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [hsub] at hsucc
  simp only [Nat.add_zero, eastConeCells, Finset.card_empty, mul_zero] at h0
  omega

private lemma card_eastConeLayer_two_pow_add {k r : ℕ} (hr1 : 1 ≤ r) (hr : r < 2 ^ k) :
    (eastConeLayer (2 ^ k + r)).card = 3 * (eastConeLayer r).card := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr1
  have hs_lt : s < 2 ^ k := Nat.lt_of_succ_lt hr
  have h1 := card_eastConeCells_two_pow_add k hr
  have h2 := card_eastConeCells_two_pow_add k hs_lt
  have hsucc1 := card_eastConeCells_succ (2 ^ k + s)
  have hsucc2 := card_eastConeCells_succ s
  have hadd : 2 ^ k + (s + 1) = 2 ^ k + s + 1 := by omega
  rw [hadd] at h1 ⊢
  omega

private lemma popcount_two_pow_add {k r : ℕ} (hr : r < 2 ^ k) :
    (2 ^ k + r).popcount = r.popcount + 1 := by
  have hand : 2 ^ k &&& r = 0 := by
    rw [Nat.eq_iff_testBit_eq]
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : k = i
    · subst hik
      simp [Nat.testBit_lt_two_pow hr]
    · simp [hik]
  rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr hand, Nat.popcount_two_pow, add_comm]

private lemma card_eastConeLayer {m : ℕ} (hm : 1 ≤ m) :
    (eastConeLayer m).card = 3 ^ (m.popcount - 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    let k : ℕ := Nat.log 2 m
    have hpow_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) m
    let r : ℕ := m - 2 ^ k
    have hm_eq : m = 2 ^ k + r := (Nat.add_sub_of_le hpow_le).symm
    have hr_lt : r < 2 ^ k := by rw [pow_succ'] at hlt_pow; omega
    by_cases hr0 : r = 0
    · rw [hm_eq, hr0, Nat.add_zero, card_eastConeLayer_two_pow, Nat.popcount_two_pow]
      rfl
    · have hr1 : 1 ≤ r := by omega
      have hrm : r < m := by omega
      have hr_pos : 0 < r.popcount := Nat.popcount_pos_iff.mpr (by omega)
      rw [hm_eq, card_eastConeLayer_two_pow_add hr1 hr_lt, ih r hrm hr1,
        popcount_two_pow_add hr_lt, Nat.add_sub_cancel]
      conv_rhs => rw [show r.popcount = r.popcount - 1 + 1 by omega, pow_succ']

/-- For every generation $n \ge 2$, the number of newly activated cells in the Ulam–Warburton
cellular automaton equals $u(n) = 4 \cdot 3^{\mathrm{wt}(n - 1) - 1}$. -/
theorem ulamStageCount_eq_four_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    ulamStageCount n = 4 * 3 ^ ((n - 1).popcount - 1) := by
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn_eq]
  rw [ulamStageCount_succ_eq_four_mul (by omega), card_eastConeLayer (by omega)]

/-- Integer form of the stage-count formula: $3 u(n) = 4 \cdot 3^{\mathrm{wt}(n - 1)}$ for
$n \ge 2$. -/
theorem three_mul_ulamStageCount {n : ℕ} (hn : 2 ≤ n) :
    3 * ulamStageCount n = 4 * 3 ^ (n - 1).popcount := by
  have hpos : 0 < (n - 1).popcount := Nat.popcount_pos_iff.mpr (by omega)
  rw [ulamStageCount_eq_four_mul_pow hn,
    show 3 * (4 * 3 ^ ((n - 1).popcount - 1)) = 4 * (3 * 3 ^ ((n - 1).popcount - 1)) by ring,
    ← pow_succ', show (n - 1).popcount - 1 + 1 = (n - 1).popcount by omega]

/-- Rational form of the stage-count formula:
$u(n) = \frac{4}{3} \, 3^{\mathrm{wt}(n - 1)}$ in $\mathbb{Q}$ for $n \ge 2$. -/
theorem cast_ulamStageCount_rat {n : ℕ} (hn : 2 ≤ n) :
    (ulamStageCount n : ℚ) = 4 / 3 * (3 : ℚ) ^ (n - 1).popcount := by
  have h : (3 : ℚ) * (ulamStageCount n : ℚ) = 4 * (3 : ℚ) ^ (n - 1).popcount := by
    exact_mod_cast three_mul_ulamStageCount hn
  linarith

/-- Real form of the stage-count formula:
$u(n) = \frac{4}{3} \, 3^{\mathrm{wt}(n - 1)}$ in $\mathbb{R}$ for $n \ge 2$. -/
theorem cast_ulamStageCount_real {n : ℕ} (hn : 2 ≤ n) :
    (ulamStageCount n : ℝ) = 4 / 3 * (3 : ℝ) ^ (n - 1).popcount := by
  have h : (3 : ℝ) * (ulamStageCount n : ℝ) = 4 * (3 : ℝ) ^ (n - 1).popcount := by
    exact_mod_cast three_mul_ulamStageCount hn
  linarith

/-- Integer form of the cumulative cell-count formula:
$3 U(n) + 1 = 4 \sum_{i = 0}^{n - 1} 3^{\mathrm{wt}(i)}$ for $n \ge 1$. -/
theorem three_mul_ulamTotalCount_add_one {n : ℕ} (hn : 1 ≤ n) :
    3 * ulamTotalCount n + 1 = 4 * ∑ i ∈ Finset.range n, 3 ^ i.popcount := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [ulamTotalCount_succ, Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := three_mul_ulamStageCount (n := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      omega

/-- Rational form of the cumulative cell-count formula:
$U(n) = \frac{4}{3} \sum_{i = 0}^{n - 1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$ in $\mathbb{Q}$ for
$n \ge 1$. -/
theorem cast_ulamTotalCount_rat {n : ℕ} (hn : 1 ≤ n) :
    (ulamTotalCount n : ℚ) = 4 / 3 * (∑ i ∈ Finset.range n, (3 : ℚ) ^ i.popcount) - 1 / 3 := by
  have h : (3 : ℚ) * (ulamTotalCount n : ℚ) + 1 =
      4 * ∑ i ∈ Finset.range n, (3 : ℚ) ^ i.popcount := by
    exact_mod_cast three_mul_ulamTotalCount_add_one hn
  linarith

/-- Real form of the cumulative cell-count formula:
$U(n) = \frac{4}{3} \sum_{i = 0}^{n - 1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$ in $\mathbb{R}$ for
$n \ge 1$. -/
theorem cast_ulamTotalCount_real {n : ℕ} (hn : 1 ≤ n) :
    (ulamTotalCount n : ℝ) = 4 / 3 * (∑ i ∈ Finset.range n, (3 : ℝ) ^ i.popcount) - 1 / 3 := by
  have h : (3 : ℝ) * (ulamTotalCount n : ℝ) + 1 =
      4 * ∑ i ∈ Finset.range n, (3 : ℝ) ^ i.popcount := by
    exact_mod_cast three_mul_ulamTotalCount_add_one hn
  linarith

end Papers.arxiv_1901_10565
