module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_1910_09208.DegreeMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Line Range Spaces, Grid Line Families, and Supersaturation for `ε`-Nets

This module formalizes the range-space setup from Section 1.2 (Section 1.2)
and the integer-grid line family and supersaturation lemma from Section 7.2
(Section 7.2, Lemma 7.3) of Balogh and Samotij,
*An efficient container lemma* (`arXiv:1910.09208v2`):

1. **`ε`-nets, planar lines, and VC-dimension**: `IsEpsNet`, `IsPlaneLine`, `lineRangeSpace`,
   `lineRangeFinset`, `isEpsNet_self`, and `vcDim_lineRangeFinset_le_two`
   (`(lineRangeFinset X).vcDim ≤ 2` on `EuclideanSpace ℝ (Fin 2)`).
2. **Grid `P = ⟦n⟧²`, Bertrand prime `M`, and line family `ℒ`**: `gridFinset`, injective Euclidean
   embedding `gridPt`, prime existence `exists_epsNet_prime`, parameter bounds
   Section 7.2 (`epsNet_n_ge_pow`, `epsNet_m_ge_sqrt_log`), parametric lines
   `gridLineSet`, `gridLinesAt`, `gridLineFamily`, affine geometric realization `gridAffineLine`
   (`isPlaneLine_gridAffineLine`, `filter_gridAffineLine_eq_gridLineSet`,
   `image_inter_gridLine_mem_lineRangeSpace`), pairwise `≤ 1`-point intersection, size bounds
   Section 7.2 (`gridLineFamily_card_bounds`), and the `s`-uniform `ℒ`-collinear
   hypergraph `epsNetHypergraph` with codegree bound `maxDeg_epsNetHypergraph_le`.
3. **Supersaturation** (`lemma_eps_nets_supersaturation`, Lemma 7.3):
   for `2 ≤ s`, every subset `Q` of `gridFinset n` with `(n : ℝ) ^ 2 / 3 ≤ Q.card` induces at least
   `(gridLineFamily n (10 * s) M).card` edges in `epsNetHypergraph s M`.

## Main declarations

- `Papers.arxiv_1910_09208.IsEpsNet`, `Papers.arxiv_1910_09208.IsPlaneLine`,
  `Papers.arxiv_1910_09208.lineRangeSpace`, `Papers.arxiv_1910_09208.lineRangeFinset`,
  `Papers.arxiv_1910_09208.vcDim_lineRangeFinset_le_two`.
- `Papers.arxiv_1910_09208.gridFinset`, `Papers.arxiv_1910_09208.gridPt`,
  `Papers.arxiv_1910_09208.exists_epsNet_prime`, `Papers.arxiv_1910_09208.epsNet_n_ge_pow`,
  `Papers.arxiv_1910_09208.epsNet_m_ge_sqrt_log`.
- `Papers.arxiv_1910_09208.gridLineSet`, `Papers.arxiv_1910_09208.gridLineFamily`,
  `Papers.arxiv_1910_09208.gridAffineLine`,
  `Papers.arxiv_1910_09208.gridLineFamily_card_bounds`,
  `Papers.arxiv_1910_09208.gridCollinearSubsets`, `Papers.arxiv_1910_09208.epsNetHypergraph`,
  `Papers.arxiv_1910_09208.maxDeg_epsNetHypergraph_le`.
- `Papers.arxiv_1910_09208.lemma_eps_nets_supersaturation`,
  `Papers.arxiv_1910_09208.lemma_eps_nets_supersaturation_finset`.

## Source correspondence

`balogh2020.tex` (`arXiv:1910.09208v2`):
- Section 1.2: `IsEpsNet`, `IsPlaneLine`, `lineRangeSpace`,
  `lineRangeFinset`, `vcDim_lineRangeFinset_le_two`.
- Section 7.2: `exists_epsNet_prime`, `epsNet_n_ge_pow`, `epsNet_m_ge_sqrt_log`, `gridLineSet`,
  `gridLineFamily`, `gridAffineLine`, `gridLineFamily_card_bounds`, `card_gridCollinearSubsets`,
  `epsNetHypergraph`, `maxDeg_epsNetHypergraph_le`.
- Lemma 7.3: `lemma_eps_nets_supersaturation`, `lemma_eps_nets_supersaturation_finset`.

## Implementation notes

The identity `e(H[Q]) = ∑_{ℓ ∈ ℒ} |ℓ ∩ Q|.choose s` in Lemma 7.3
relies on each `s`-element `ℒ`-collinear subset determining a unique line `ℓ ∈ ℒ` (matching
`a ∈ {2, …, m}` and `n^{-1/(s-1)}` in Section 7.2), so `2 ≤ s` is made
explicit on `numEdges_induce_epsNetHypergraph` and `lemma_eps_nets_supersaturation`.
-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset AffineSubspace

/-! ### 1. `ε`-Nets, Planar Straight Lines, and VC-Dimension -/

section RangeSpaces

/-- An `ε`-net for a set family `ℛ` on a finite ground set `X` is a subset `N ⊆ X` meeting every
`A ∈ ℛ` of cardinality at least `ε * X.card`. -/
def IsEpsNet {α : Type*} (X : Finset α) (ℛ : Set (Finset α)) (ε : ℝ) (N : Finset α) : Prop :=
  N ⊆ X ∧ ∀ A ∈ ℛ, ε * (X.card : ℝ) ≤ (A.card : ℝ) → ∃ x ∈ N, x ∈ A

/-- Definitional unfolding of `IsEpsNet`. -/
lemma isEpsNet_def {α : Type*} (X : Finset α) (ℛ : Set (Finset α)) (ε : ℝ) (N : Finset α) :
    IsEpsNet X ℛ ε N ↔ N ⊆ X ∧ ∀ A ∈ ℛ, ε * (X.card : ℝ) ≤ (A.card : ℝ) → ∃ x ∈ N, x ∈ A :=
  Iff.rfl

/-- Characterization of `IsEpsNet`. -/
@[simp, grind =]
lemma isEpsNet_iff {α : Type*} {X : Finset α} {ℛ : Set (Finset α)} {ε : ℝ} {N : Finset α} :
    IsEpsNet X ℛ ε N ↔ N ⊆ X ∧ ∀ A ∈ ℛ, ε * (X.card : ℝ) ≤ (A.card : ℝ) → ∃ x ∈ N, x ∈ A :=
  Iff.rfl

/-- Characterization of `IsEpsNet` via `(N ∩ A).Nonempty` under `[DecidableEq α]`. -/
lemma isEpsNet_iff_inter_nonempty {α : Type*} [DecidableEq α] {X : Finset α} {ℛ : Set (Finset α)}
    {ε : ℝ} {N : Finset α} :
    IsEpsNet X ℛ ε N ↔ N ⊆ X ∧ ∀ A ∈ ℛ, ε * (X.card : ℝ) ≤ (A.card : ℝ) → (N ∩ A).Nonempty := by
  simp only [isEpsNet_iff, Finset.nonempty_iff_ne_empty, ne_eq, Finset.eq_empty_iff_forall_notMem,
    Finset.mem_inter, not_forall, Decidable.not_not]

/-- Any nonempty finite set `X` is an `ε`-net for itself whenever `0 < ε` and every `A ∈ ℛ` is a
subset of `X`. -/
lemma isEpsNet_self {α : Type*} {X : Finset α} {ℛ : Set (Finset α)} {ε : ℝ}
    (hX : X.Nonempty) (hℛ : ∀ A ∈ ℛ, A ⊆ X) (hε : 0 < ε) :
    IsEpsNet X ℛ ε X := by
  refine ⟨Subset.rfl, fun A hA hcard ↦ ?_⟩
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hApos : 0 < A.card := by
    have : (0 : ℝ) < (A.card : ℝ) := (mul_pos hε hXpos).trans_le hcard
    exact_mod_cast this
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hApos
  exact ⟨x, hℛ A hA hx, hx⟩

/-- A straight line in the Euclidean plane `ℝ²`, modeled as a `1`-dimensional affine subspace of
`EuclideanSpace ℝ (Fin 2)`. -/
def IsPlaneLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Module.finrank ℝ L.direction = 1

/-- Definitional unfolding of `IsPlaneLine`. -/
lemma isPlaneLine_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsPlaneLine L ↔ Module.finrank ℝ L.direction = 1 :=
  Iff.rfl

/-- Characterization of `IsPlaneLine`. -/
@[simp, grind =]
lemma isPlaneLine_iff {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsPlaneLine L ↔ Module.finrank ℝ L.direction = 1 :=
  Iff.rfl

/-- Every planar straight line is nonempty as a subset of `EuclideanSpace ℝ (Fin 2)`. -/
lemma IsPlaneLine.nonempty {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsPlaneLine L) : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  rw [AffineSubspace.coe_eq_bot_iff] at hemp
  subst hemp
  have h0 : Module.finrank ℝ (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction = 0 := by
    rw [AffineSubspace.direction_bot]
    exact finrank_bot ℝ (EuclideanSpace ℝ (Fin 2))
  exact absurd (h0.symm.trans hL) zero_ne_one

/-- The range space of straight lines on a finite planar point set `X`: all subsets of `X` cut out
by `1`-dimensional affine subspaces `L` of `EuclideanSpace ℝ (Fin 2)`. -/
def lineRangeSpace (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (Finset (EuclideanSpace ℝ (Fin 2))) :=
  {A | ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsPlaneLine L ∧
    ∀ p, p ∈ A ↔ p ∈ X ∧ p ∈ L}

/-- Definitional unfolding of `lineRangeSpace`. -/
lemma lineRangeSpace_def (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    lineRangeSpace X =
      {A | ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsPlaneLine L ∧
        ∀ p, p ∈ A ↔ p ∈ X ∧ p ∈ L} :=
  rfl

/-- Membership characterization for `lineRangeSpace`. -/
@[simp, grind =]
lemma mem_lineRangeSpace_iff {X A : Finset (EuclideanSpace ℝ (Fin 2))} :
    A ∈ lineRangeSpace X ↔
      ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsPlaneLine L ∧
        ∀ p, p ∈ A ↔ p ∈ X ∧ p ∈ L :=
  Iff.rfl

/-- Filter characterization of `lineRangeSpace`. -/
lemma mem_lineRangeSpace_iff_filter {X A : Finset (EuclideanSpace ℝ (Fin 2))} :
    A ∈ lineRangeSpace X ↔
      ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsPlaneLine L ∧
        A = @Finset.filter _ (fun p ↦ p ∈ (L : Set (EuclideanSpace ℝ (Fin 2))))
          (Classical.decPred _) X := by
  simp only [mem_lineRangeSpace_iff, Finset.ext_iff, @Finset.mem_filter _ _ (Classical.decPred _),
    SetLike.mem_coe]

/-- Every member of `lineRangeSpace X` is a subset of `X`. -/
lemma subset_of_mem_lineRangeSpace {X A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : A ∈ lineRangeSpace X) : A ⊆ X := by
  obtain ⟨_, _, hiff⟩ := hA
  exact fun p hp ↦ ((hiff p).mp hp).1

/-- The finite set family of intersections of `X` with straight lines in `ℝ²`. -/
noncomputable def lineRangeFinset (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
  @Finset.filter _ (fun A ↦ A ∈ lineRangeSpace X) (Classical.decPred _) X.powerset

/-- Definitional unfolding of `lineRangeFinset`. -/
lemma lineRangeFinset_def (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    lineRangeFinset X =
      @Finset.filter _ (fun A ↦ A ∈ lineRangeSpace X) (Classical.decPred _) X.powerset :=
  rfl

/-- Membership characterization for `lineRangeFinset`. -/
@[simp, grind =]
lemma mem_lineRangeFinset_iff {X A : Finset (EuclideanSpace ℝ (Fin 2))} :
    A ∈ lineRangeFinset X ↔ A ∈ lineRangeSpace X := by
  rw [lineRangeFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨subset_of_mem_lineRangeSpace h, h⟩⟩

/-- The range space of straight lines on any finite point set `X` in `ℝ²` has Vapnik–Chervonenkis
dimension at most `2`. -/
theorem vcDim_lineRangeFinset_le_two (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    @Finset.vcDim _ (Classical.decEq _) (lineRangeFinset X) ≤ 2 := by
  classical
  convert (show (lineRangeFinset X).vcDim ≤ 2 from ?_)
  rw [Finset.vcDim, Finset.sup_le_iff]
  intro S hS
  rw [Finset.mem_shatterer] at hS
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hgt
  have hTshat : (lineRangeFinset X).Shatters T := hS.mono_right hTS
  obtain ⟨p₁, p₂, p₃, hp₁₂, hp₁₃, hp₂₃, rfl⟩ := Finset.card_eq_three.mp hTcard
  obtain ⟨A₀, hA₀, hsub₀⟩ := hTshat.exists_superset
  rw [mem_lineRangeFinset_iff, mem_lineRangeSpace_iff] at hA₀
  obtain ⟨L₀, hL₀, hA₀_iff⟩ := hA₀
  have hp₁_mem₀ : p₁ ∈ L₀ := ((hA₀_iff p₁).mp (hsub₀ (by simp))).2
  have hp₂_mem₀ : p₂ ∈ L₀ := ((hA₀_iff p₂).mp (hsub₀ (by simp))).2
  have hp₃_mem₀ : p₃ ∈ L₀ := ((hA₀_iff p₃).mp (hsub₀ (by simp))).2
  have hp₃_X : p₃ ∈ X := ((hA₀_iff p₃).mp (hsub₀ (by simp))).1
  have hcol : Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hdir : vectorSpan ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) ≤ L₀.direction := by
      rw [AffineSubspace.direction_eq_vectorSpan]
      refine vectorSpan_mono ℝ ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have : FiniteDimensional ℝ L₀.direction := .of_finrank_eq_succ hL₀
    rw [collinear_iff_finrank_le_one]
    exact (Submodule.finrank_mono hdir).trans hL₀.le
  have hp₃_line : p₃ ∈ line[ℝ, p₁, p₂] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hp₁₂
  have hsub₁₂ : ({p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ {p₁, p₂, p₃} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  obtain ⟨A, hA, hinter⟩ := hTshat hsub₁₂
  rw [mem_lineRangeFinset_iff, mem_lineRangeSpace_iff] at hA
  obtain ⟨L, _, hA_iff⟩ := hA
  have hp₁_A : p₁ ∈ A := by
    have : p₁ ∈ ({p₁, p₂, p₃} : Finset _) ∩ A := by rw [hinter]; simp
    exact (Finset.mem_inter.mp this).2
  have hp₂_A : p₂ ∈ A := by
    have : p₂ ∈ ({p₁, p₂, p₃} : Finset _) ∩ A := by rw [hinter]; simp
    exact (Finset.mem_inter.mp this).2
  have hp₃_notA : p₃ ∉ A := fun hp₃A ↦ by
    have : p₃ ∈ ({p₁, p₂} : Finset _) := by
      rw [← hinter]
      exact Finset.mem_inter.mpr ⟨by simp, hp₃A⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hp₁₃ rfl
    · exact hp₂₃ rfl
  have hline_le : line[ℝ, p₁, p₂] ≤ L := by
    rw [affineSpan_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz <;> subst z
    · exact ((hA_iff p₁).mp hp₁_A).2
    · exact ((hA_iff p₂).mp hp₂_A).2
  exact hp₃_notA ((hA_iff p₃).mpr ⟨hp₃_X, hline_le hp₃_line⟩)

end RangeSpaces

/-! ### 2. Integer Grid `P = ⟦n⟧²`, Bertrand Prime `M`, and Parameter Relations -/

section GridAndPrime

/-- The integer grid `⟦n⟧² = {1, …, n} × {1, …, n}` of cardinality `n²`. -/
def gridFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 n ×ˢ Finset.Icc 1 n

/-- Definitional unfolding of `gridFinset`. -/
lemma gridFinset_def (n : ℕ) : gridFinset n = Finset.Icc 1 n ×ˢ Finset.Icc 1 n :=
  rfl

/-- Membership characterization for `gridFinset`. -/
@[simp, grind =]
lemma mem_gridFinset_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ gridFinset n ↔ (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) := by
  simp [gridFinset]

/-- Cardinality of `gridFinset n`. -/
@[simp, grind =]
lemma card_gridFinset (n : ℕ) : (gridFinset n).card = n ^ 2 := by
  simp [gridFinset, sq]

/-- Cardinality of the vertex subtype `↥(gridFinset n)`. -/
lemma card_coe_gridFinset (n : ℕ) : Fintype.card ↥(gridFinset n) = n ^ 2 := by
  rw [Fintype.card_coe, card_gridFinset]

/-- Canonical embedding of `(x, y) ∈ ℕ × ℕ` into the Euclidean plane `ℝ²`. -/
noncomputable def gridPt (p : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- Definitional unfolding of `gridPt`. -/
lemma gridPt_def (p : ℕ × ℕ) : gridPt p = !₂[(p.1 : ℝ), (p.2 : ℝ)] :=
  rfl

/-- First coordinate of `gridPt p`. -/
@[simp]
lemma gridPt_zero (p : ℕ × ℕ) : gridPt p 0 = (p.1 : ℝ) :=
  rfl

/-- Second coordinate of `gridPt p`. -/
@[simp]
lemma gridPt_one (p : ℕ × ℕ) : gridPt p 1 = (p.2 : ℝ) :=
  rfl

/-- The planar grid embedding `gridPt` is injective. -/
lemma gridPt_injective : Function.Injective gridPt := fun p q hpq ↦ by
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
  exact Prod.ext (Nat.cast_inj.mp h0) (Nat.cast_inj.mp h1)

/-- Existence of a prime `M` in `[m^(m^2 - 1), 2 * m^(m^2 - 1)]` for `m = 10 * s`, `s ≥ 1`, via
Bertrand's postulate. -/
theorem exists_epsNet_prime {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℕ, M.Prime ∧
      (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M ∧ M ≤ 2 * (10 * s) ^ ((10 * s) ^ 2 - 1) := by
  have hm_pos : (10 * s) ^ ((10 * s) ^ 2 - 1) ≠ 0 := by positivity
  obtain ⟨M, hMp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hm_pos
  exact ⟨M, hMp, hlt.le, hle⟩

/-- First inequality of Section 7.2: for `1 ≤ m` and `m ^ (m ^ 2 - 1) ≤ M`,
`m ^ (m ^ 2) ≤ m * M`. -/
theorem epsNet_n_ge_pow {m M : ℕ} (hm : 1 ≤ m) (hM : m ^ (m ^ 2 - 1) ≤ M) :
    m ^ (m ^ 2) ≤ m * M := by
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  calc m ^ (m ^ 2) = m ^ (1 + (m ^ 2 - 1)) := by congr 1; omega
    _ = m * m ^ (m ^ 2 - 1) := by rw [pow_add, pow_one]
    _ ≤ m * M := Nat.mul_le_mul_left m hM

/-- Second inequality of Section 7.2: for `10 ≤ m` (in particular `m = 10 * s` with
`1 ≤ s`) and `M ∈ [m ^ (m ^ 2 - 1), 2 * m ^ (m ^ 2 - 1)]`, setting `n = m * M` yields
`√(log n / log (log n)) ≤ m`. -/
theorem epsNet_m_ge_sqrt_log {m M : ℕ} (hm : 10 ≤ m) (hM_lo : m ^ (m ^ 2 - 1) ≤ M)
    (hM_hi : M ≤ 2 * m ^ (m ^ 2 - 1)) :
    Real.sqrt (Real.log ((m * M : ℕ) : ℝ) / Real.log (Real.log ((m * M : ℕ) : ℝ))) ≤ (m : ℝ) := by
  let n : ℕ := m * M
  have hn_lo : m ^ (m ^ 2) ≤ n := epsNet_n_ge_pow (by omega) hM_lo
  have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
  have hn_hi : n ≤ m ^ (m ^ 2 + 1) := by
    calc n = m * M := rfl
      _ ≤ m * (2 * m ^ (m ^ 2 - 1)) := Nat.mul_le_mul_left m hM_hi
      _ = 2 * (m * m ^ (m ^ 2 - 1)) := by ring
      _ = 2 * m ^ (m ^ 2) := by
          rw [← pow_succ', show m ^ 2 - 1 + 1 = m ^ 2 by omega]
      _ ≤ m * m ^ (m ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = m ^ (m ^ 2 + 1) := by rw [← pow_succ']
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hexp2 : Real.exp 2 < (m : ℝ) := by
    have he1 : Real.exp 1 < 3 := (Real.exp_one_lt_d9).trans (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h9 : Real.exp 2 < 9 := by rw [he2]; nlinarith [Real.exp_pos 1]
    have h10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlogm_gt2 : 2 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hn_rlo : ((m : ℝ) ^ (m ^ 2)) ≤ (n : ℝ) := by exact_mod_cast hn_lo
  have hn_rhi : (n : ℝ) ≤ (m : ℝ) ^ (m ^ 2 + 1) := by exact_mod_cast hn_hi
  have hn_rpos : (0 : ℝ) < (n : ℝ) := (pow_pos hm_rpos _).trans_le hn_rlo
  have hlogn_lo : ((m : ℝ) ^ 2) * Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (pow_pos hm_rpos _) hn_rlo
    rwa [Real.log_pow, Nat.cast_pow] at h
  have hlogn_hi : Real.log (n : ℝ) ≤ ((m : ℝ) ^ 2 + 1) * Real.log (m : ℝ) := by
    have h := Real.log_le_log hn_rpos hn_rhi
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
  have hm2_le_logn : (m : ℝ) ^ 2 ≤ Real.log (n : ℝ) := by
    nlinarith [sq_nonneg (m : ℝ)]
  have hloglogn_lo : 2 * Real.log (m : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have h := Real.log_le_log (pow_pos hm_rpos 2) hm2_le_logn
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hdiv : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (m : ℝ) ^ 2 := by
    have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    calc Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
        ≤ (((m : ℝ) ^ 2 + 1) * Real.log (m : ℝ)) / (2 * Real.log (m : ℝ)) := by
          exact div_le_div₀ (by positivity) hlogn_hi (by linarith) hloglogn_lo
      _ = ((m : ℝ) ^ 2 + 1) / 2 := by
          field_simp [(by linarith : Real.log (m : ℝ) ≠ 0)]
      _ ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          nlinarith
  calc Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
      ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = (m : ℝ) := Real.sqrt_sq hm_rpos.le

end GridAndPrime

/-! ### 3. Parametric Grid Lines `ℒ`, Geometric Realization, and Hypergraph `H` -/

section GridLines

/-- Maximum horizontal step parameter `h_max = ⌊n / (10 * m)⌋`. -/
def gridHMax (n m : ℕ) : ℕ :=
  n / (10 * m)

/-- Definitional unfolding of `gridHMax`. -/
lemma gridHMax_def (n m : ℕ) : gridHMax n m = n / (10 * m) :=
  rfl

/-- Parametric `m`-point grid segment `{(x₀ + t * h, y₀ + t * M) : t ∈ {0, …, m - 1}}`. -/
def gridLineSet (m M x₀ y₀ h : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).image fun t ↦ (x₀ + t * h, y₀ + t * M)

/-- Definitional unfolding of `gridLineSet`. -/
lemma gridLineSet_def (m M x₀ y₀ h : ℕ) :
    gridLineSet m M x₀ y₀ h = (Finset.range m).image fun t ↦ (x₀ + t * h, y₀ + t * M) :=
  rfl

/-- Membership characterization for `gridLineSet`. -/
@[simp, grind =]
lemma mem_gridLineSet_iff {m M x₀ y₀ h : ℕ} {p : ℕ × ℕ} :
    p ∈ gridLineSet m M x₀ y₀ h ↔ ∃ t < m, (x₀ + t * h, y₀ + t * M) = p := by
  simp [gridLineSet]

/-- Every `gridLineSet` has cardinality `m` when `0 < M`. -/
lemma card_gridLineSet {m M x₀ y₀ h : ℕ} (hM : 0 < M) :
    (gridLineSet m M x₀ y₀ h).card = m := by
  rw [gridLineSet_def, Finset.card_image_of_injective, Finset.card_range]
  intro t₁ t₂ heq
  have hy : y₀ + t₁ * M = y₀ + t₂ * M := congrArg Prod.snd heq
  exact Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel hy)

/-- Every valid `gridLineSet` is contained in `gridFinset n` when `n = m * M`. -/
lemma gridLineSet_subset_gridFinset {n m M x₀ y₀ h : ℕ} (hn : n = m * M)
    (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ + (m - 1) * h ≤ n)
    (hy₀_lo : 1 ≤ y₀) (hy₀_hi : y₀ ≤ M) :
    gridLineSet m M x₀ y₀ h ⊆ gridFinset n := by
  intro p hp
  rw [mem_gridLineSet_iff] at hp
  obtain ⟨t, htm, rfl⟩ := hp
  have htle : t ≤ m - 1 := by omega
  have hth : t * h ≤ (m - 1) * h := Nat.mul_le_mul_right h htle
  have htM : t * M ≤ (m - 1) * M := Nat.mul_le_mul_right M htle
  have hm1 : 1 ≤ m := by omega
  have hmM : M + (m - 1) * M = m * M := by
    calc M + (m - 1) * M = (1 + (m - 1)) * M := by ring
      _ = m * M := by congr 1; omega
  rw [mem_gridFinset_iff]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, ?_⟩⟩
  rw [hn, ← hmM]
  omega

/-- Valid basepoints `(x₀, y₀) ∈ ⟦n - (m - 1) * h⟧ × ⟦M⟧` for slope `M / h`. -/
def gridLineParamsAt (n m M h : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 (n - (m - 1) * h) ×ˢ Finset.Icc 1 M

/-- Definitional unfolding of `gridLineParamsAt`. -/
lemma gridLineParamsAt_def (n m M h : ℕ) :
    gridLineParamsAt n m M h = Finset.Icc 1 (n - (m - 1) * h) ×ˢ Finset.Icc 1 M :=
  rfl

/-- Subfamily `ℒ_h` of `m`-point grid lines of slope `M / h`. -/
def gridLinesAt (n m M h : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (gridLineParamsAt n m M h).image fun p ↦ gridLineSet m M p.1 p.2 h

/-- Definitional unfolding of `gridLinesAt`. -/
lemma gridLinesAt_def (n m M h : ℕ) :
    gridLinesAt n m M h = (gridLineParamsAt n m M h).image fun p ↦ gridLineSet m M p.1 p.2 h :=
  rfl

/-- Full grid line family `ℒ = ⋃_{h = 1}^{h_max} ℒ_h`. -/
def gridLineFamily (n m M : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.Icc 1 (gridHMax n m)).biUnion (gridLinesAt n m M)

/-- Definitional unfolding of `gridLineFamily`. -/
lemma gridLineFamily_def (n m M : ℕ) :
    gridLineFamily n m M = (Finset.Icc 1 (gridHMax n m)).biUnion (gridLinesAt n m M) :=
  rfl

/-- The Euclidean affine line passing through `(x₀, y₀)` and `(x₀ + h, y₀ + M)`. -/
noncomputable def gridAffineLine (x₀ y₀ h M : ℕ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, gridPt (x₀, y₀), gridPt (x₀ + h, y₀ + M)]

/-- Definitional unfolding of `gridAffineLine`. -/
lemma gridAffineLine_def (x₀ y₀ h M : ℕ) :
    gridAffineLine x₀ y₀ h M = line[ℝ, gridPt (x₀, y₀), gridPt (x₀ + h, y₀ + M)] :=
  rfl

/-- `gridAffineLine x₀ y₀ h M` is a `1`-dimensional affine line in `ℝ²` whenever `0 < M`. -/
theorem isPlaneLine_gridAffineLine {x₀ y₀ h M : ℕ} (hM : 0 < M) :
    IsPlaneLine (gridAffineLine x₀ y₀ h M) := by
  rw [isPlaneLine_iff, gridAffineLine_def, direction_affineSpan, vectorSpan_pair_rev]
  have hne : gridPt (x₀ + h, y₀ + M) -ᵥ gridPt (x₀, y₀) ≠ 0 := by
    rw [vsub_ne_zero]
    intro heq
    have := congrArg Prod.snd (gridPt_injective heq)
    omega
  exact finrank_span_singleton hne

/-- Geometric realization of `gridLineSet`: when `M` is prime, `1 ≤ h < M`, `n = m * M`, and
`(x₀, y₀)` is a valid basepoint, the points of `gridFinset n` lying on `gridAffineLine x₀ y₀ h M`
are precisely `gridLineSet m M x₀ y₀ h`. -/
theorem mem_gridLineSet_iff_mem_gridAffineLine {n m M x₀ y₀ h : ℕ}
    (hMp : M.Prime) (hn : n = m * M) (hh_lo : 1 ≤ h) (hh_hi : h < M)
    (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ + (m - 1) * h ≤ n)
    (hy₀_lo : 1 ≤ y₀) (hy₀_hi : y₀ ≤ M) (p : ℕ × ℕ) :
    p ∈ gridLineSet m M x₀ y₀ h ↔
      p ∈ gridFinset n ∧ gridPt p ∈ gridAffineLine x₀ y₀ h M := by
  constructor
  · intro hp
    refine ⟨gridLineSet_subset_gridFinset hn hx₀_lo hx₀_hi hy₀_lo hy₀_hi hp, ?_⟩
    rw [mem_gridLineSet_iff] at hp
    obtain ⟨t, _, rfl⟩ := hp
    rw [gridAffineLine_def]
    have hpt : gridPt (x₀ + t * h, y₀ + t * M) =
        (t : ℝ) • (gridPt (x₀ + h, y₀ + M) -ᵥ gridPt (x₀, y₀)) +ᵥ gridPt (x₀, y₀) := by
      ext i
      fin_cases i <;> simp [gridPt] <;> ring
    rw [hpt]
    exact smul_vsub_vadd_mem_affineSpan_pair (t : ℝ) _ _
  · rintro ⟨hp_grid, hp_line⟩
    rcases p with ⟨x, y⟩
    rw [mem_gridFinset_iff] at hp_grid
    rw [gridAffineLine_def, ← vsub_vadd (gridPt (x, y)) (gridPt (x₀, y₀)),
      vadd_left_mem_affineSpan_pair] at hp_line
    obtain ⟨r, hr⟩ := hp_line
    have hr0 : r * (h : ℝ) = (x : ℝ) - (x₀ : ℝ) := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hr
      simp only [PiLp.smul_apply, PiLp.sub_apply, vsub_eq_sub, smul_eq_mul, gridPt_zero,
        Nat.cast_add] at h0
      linarith
    have hr1 : r * (M : ℝ) = (y : ℝ) - (y₀ : ℝ) := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hr
      simp only [PiLp.smul_apply, PiLp.sub_apply, vsub_eq_sub, smul_eq_mul, gridPt_one,
        Nat.cast_add] at h1
      linarith
    have hcross_real : ((x : ℝ) - (x₀ : ℝ)) * (M : ℝ) = ((y : ℝ) - (y₀ : ℝ)) * (h : ℝ) := by
      calc ((x : ℝ) - (x₀ : ℝ)) * (M : ℝ) = (r * (h : ℝ)) * (M : ℝ) := by rw [← hr0]
        _ = (r * (M : ℝ)) * (h : ℝ) := by ring
        _ = ((y : ℝ) - (y₀ : ℝ)) * (h : ℝ) := by rw [hr1]
    have hcross_int : ((x : ℤ) - (x₀ : ℤ)) * (M : ℤ) = ((y : ℤ) - (y₀ : ℤ)) * (h : ℤ) := by
      exact_mod_cast hcross_real
    have hcop : Nat.Coprime M h :=
      hMp.coprime_iff_not_dvd.mpr fun hdvd ↦
        not_le_of_gt hh_hi (Nat.le_of_dvd (by omega) hdvd)
    have hdvd_abs : M ∣ ((y : ℤ) - (y₀ : ℤ)).natAbs := by
      refine hcop.dvd_of_dvd_mul_right ⟨((x : ℤ) - (x₀ : ℤ)).natAbs, ?_⟩
      have habs := congrArg Int.natAbs hcross_int
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] using habs.symm
    have hdvd_int : (M : ℤ) ∣ ((y : ℤ) - (y₀ : ℤ)) := Int.ofNat_dvd_left.mpr hdvd_abs
    obtain ⟨k, hk⟩ := hdvd_int
    rw [mul_comm] at hk
    have hM_pos : 0 < M := hMp.pos
    have hk_nonneg : 0 ≤ k := by
      by_contra hk_neg
      push Not at hk_neg
      have hk_le : k * (M : ℤ) ≤ -(M : ℤ) := by
        have h1 : k ≤ -1 := by omega
        have h2 : (0 : ℤ) ≤ (M : ℤ) := by positivity
        nlinarith
      have : (y : ℤ) ≤ 0 := by omega
      omega
    lift k to ℕ using hk_nonneg
    have hy_eq : y = y₀ + k * M := by omega
    have hk_lt_m : k < m := by
      by_contra hge
      push Not at hge
      have hkm : m * M ≤ k * M := Nat.mul_le_mul_right M hge
      have hy_le : y ≤ m * M := hn ▸ hp_grid.2.2
      omega
    have hx_int : (x : ℤ) - (x₀ : ℤ) = (k : ℤ) * (h : ℤ) := by
      have hM_ne : (M : ℤ) ≠ 0 := by positivity
      refine mul_right_cancel₀ hM_ne ?_
      rw [hcross_int, hk]
      ring
    have hx_eq : x = x₀ + k * h := by omega
    exact mem_gridLineSet_iff.mpr ⟨k, hk_lt_m, Prod.ext hx_eq.symm hy_eq.symm⟩

/-- Filter form of geometric realization on `gridFinset n`. -/
theorem filter_gridAffineLine_eq_gridLineSet {n m M x₀ y₀ h : ℕ}
    (hMp : M.Prime) (hn : n = m * M) (hh_lo : 1 ≤ h) (hh_hi : h < M)
    (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ + (m - 1) * h ≤ n)
    (hy₀_lo : 1 ≤ y₀) (hy₀_hi : y₀ ≤ M) :
    @Finset.filter _ (fun p ↦ gridPt p ∈ (gridAffineLine x₀ y₀ h M : Set _))
      (Classical.decPred _) (gridFinset n) = gridLineSet m M x₀ y₀ h := by
  ext p
  rw [@Finset.mem_filter _ _ (Classical.decPred _), SetLike.mem_coe,
    mem_gridLineSet_iff_mem_gridAffineLine hMp hn hh_lo hh_hi hx₀_lo hx₀_hi hy₀_lo hy₀_hi]

private lemma epsNet_M_ge_thousand {s M : ℕ} (hs : 1 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M) : 1000 ≤ M := by
  have hm10 : 10 ≤ 10 * s := by omega
  have h100 : 100 ≤ (10 * s) ^ 2 := by nlinarith
  have hexp : 3 ≤ (10 * s) ^ 2 - 1 := by omega
  calc 1000 = 10 ^ 3 := by norm_num
    _ ≤ (10 * s) ^ 3 := Nat.pow_le_pow_left hm10 3
    _ ≤ (10 * s) ^ ((10 * s) ^ 2 - 1) := Nat.pow_le_pow_right (by omega) hexp
    _ ≤ M := hM_lo

private lemma gridHMax_lt_M {n m M : ℕ} (hm : 1 ≤ m) (hn : n = m * M) (hM : 1 ≤ M) :
    gridHMax n m < M := by
  rw [gridHMax_def, hn, show 10 * m = m * 10 by ring, Nat.mul_div_mul_left M 10 (by omega)]
  omega

/-- Every `ℓ ∈ gridLineFamily n m M` is contained in `gridFinset n` and has cardinality `m`. -/
lemma subset_and_card_of_mem_gridLineFamily {n m M : ℕ} (hM : 1 ≤ M) (hn : n = m * M)
    {ℓ : Finset (ℕ × ℕ)} (hℓ : ℓ ∈ gridLineFamily n m M) :
    ℓ ⊆ gridFinset n ∧ ℓ.card = m := by
  rw [gridLineFamily_def, Finset.mem_biUnion] at hℓ
  obtain ⟨h, hh, hℓh⟩ := hℓ
  rw [gridLinesAt_def, Finset.mem_image] at hℓh
  obtain ⟨⟨x₀, y₀⟩, hp, rfl⟩ := hℓh
  rw [gridLineParamsAt_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  have hx_hi : x₀ + (m - 1) * h ≤ n := by
    have hle : (m - 1) * h ≤ n := by
      rw [Finset.mem_Icc] at hh
      have hhmax : 10 * (m * gridHMax n m) ≤ n := by
        rw [← mul_assoc, gridHMax_def]; exact Nat.mul_div_le n (10 * m)
      have h1 : (m - 1) * h ≤ m * gridHMax n m :=
        Nat.mul_le_mul (Nat.sub_le m 1) hh.2
      omega
    omega
  exact ⟨gridLineSet_subset_gridFinset hn hp.1.1 hx_hi hp.2.1 hp.2.2,
    card_gridLineSet (by omega)⟩

/-- For any grid subset `X_grid : Finset ↥(gridFinset n)` and any line `ℓ ∈ gridLineFamily n m M`,
the Euclidean image of `(ℓ.subtype _) ∩ X_grid` belongs to `lineRangeSpace` of the Euclidean image
of `X_grid`. -/
theorem image_inter_gridLine_mem_lineRangeSpace {s M : ℕ} (hs : 1 ≤ s) (hMp : M.Prime)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M)
    (X_grid : Finset ↥(gridFinset (10 * s * M)))
    {ℓ : Finset (ℕ × ℕ)} (hℓ : ℓ ∈ gridLineFamily (10 * s * M) (10 * s) M) :
    (((ℓ.subtype (· ∈ gridFinset (10 * s * M))) ∩ X_grid).image (fun q ↦ gridPt q.1)) ∈
      lineRangeSpace (X_grid.image (fun q ↦ gridPt q.1)) := by
  let m := 10 * s
  let n := m * M
  have hM1000 := epsNet_M_ge_thousand hs hM_lo
  change ℓ ∈ gridLineFamily n m M at hℓ
  rw [gridLineFamily_def, Finset.mem_biUnion] at hℓ
  obtain ⟨h, hh, hℓh⟩ := hℓ
  rw [Finset.mem_Icc] at hh
  have hh_lt : h < M := hh.2.trans_lt (gridHMax_lt_M (by omega) rfl (by omega))
  rw [gridLinesAt_def, Finset.mem_image] at hℓh
  obtain ⟨⟨x₀, y₀⟩, hp, rfl⟩ := hℓh
  rw [gridLineParamsAt_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  have hx_hi : x₀ + (m - 1) * h ≤ n := by
    have hhmax : 10 * (m * gridHMax n m) ≤ n := by
      rw [← mul_assoc]; exact Nat.mul_div_le n (10 * m)
    have h1 : (m - 1) * h ≤ m * gridHMax n m := Nat.mul_le_mul (Nat.sub_le m 1) hh.2
    omega
  refine ⟨gridAffineLine x₀ y₀ h M, isPlaneLine_gridAffineLine hMp.pos, fun z ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_subtype]
  constructor
  · rintro ⟨q, ⟨hqℓ, hqX⟩, rfl⟩
    refine ⟨⟨q, hqX, rfl⟩, ?_⟩
    exact ((mem_gridLineSet_iff_mem_gridAffineLine hMp rfl hh.1 hh_lt hp.1.1 hx_hi hp.2.1 hp.2.2
      q.1).mp hqℓ).2
  · rintro ⟨⟨q, hqX, rfl⟩, hzL⟩
    refine ⟨q, ⟨?_, hqX⟩, rfl⟩
    exact (mem_gridLineSet_iff_mem_gridAffineLine hMp rfl hh.1 hh_lt hp.1.1 hx_hi hp.2.1 hp.2.2
      q.1).mpr ⟨q.2, hzL⟩

/-- Parallel lines in `gridLinesAt n m M h` with distinct basepoints in `gridLineParamsAt` are
disjoint. -/
private lemma disjoint_gridLineSet_of_ne {n m M h : ℕ}
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ gridLineParamsAt n m M h) (hp₂ : p₂ ∈ gridLineParamsAt n m M h)
    (hne : p₁ ≠ p₂) :
    Disjoint (gridLineSet m M p₁.1 p₁.2 h) (gridLineSet m M p₂.1 p₂.2 h) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_gridLineSet_iff] at hz₁ hz₂
  obtain ⟨t₁, _, rfl⟩ := hz₁
  obtain ⟨t₂, _, hz₂⟩ := hz₂
  rw [gridLineParamsAt_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp₁ hp₂
  have hy : p₂.2 + t₂ * M = p₁.2 + t₁ * M := congrArg Prod.snd hz₂
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have : M + t₁ * M ≤ t₂ * M := by
        calc M + t₁ * M = (1 + t₁) * M := by ring
          _ ≤ t₂ * M := Nat.mul_le_mul_right M (by omega)
      omega
    · rfl
    · have : M + t₂ * M ≤ t₁ * M := by
        calc M + t₂ * M = (1 + t₂) * M := by ring
          _ ≤ t₁ * M := Nat.mul_le_mul_right M (by omega)
      omega
  subst ht_eq
  have hx : p₂.1 + t₁ * h = p₁.1 + t₁ * h := congrArg Prod.fst hz₂
  exact hne (Prod.ext (by omega) (by omega))

private lemma card_subtype_of_subset {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : s ⊆ t) : (s.subtype (· ∈ t)).card = s.card := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦ h hx)]

/-- Cardinality of `gridLinesAt n m M h` when `1 ≤ m` and `1 ≤ M`. -/
lemma card_gridLinesAt {n m M h : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    (gridLinesAt n m M h).card = (n - (m - 1) * h) * M := by
  rw [gridLinesAt_def, Finset.card_image_of_injOn]
  · simp [gridLineParamsAt_def]
  · intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hdisj := disjoint_gridLineSet_of_ne hp₁ hp₂ hne
    dsimp only at heq
    rw [heq, Finset.disjoint_self_iff_empty] at hdisj
    have hc := card_gridLineSet (m := m) (M := M) (x₀ := p₂.1) (y₀ := p₂.2) (h := h) hM
    rw [hdisj, Finset.card_empty] at hc
    omega

/-- Lines of different slopes `h₁ ≠ h₂` intersect in at most `1` point. -/
private lemma card_inter_le_one_of_ne_slope {n m M h₁ h₂ : ℕ} (hM : 1 ≤ M) (hh : h₁ ≠ h₂)
    {ℓ₁ ℓ₂ : Finset (ℕ × ℕ)} (hℓ₁ : ℓ₁ ∈ gridLinesAt n m M h₁)
    (hℓ₂ : ℓ₂ ∈ gridLinesAt n m M h₂) :
    (ℓ₁ ∩ ℓ₂).card ≤ 1 := by
  rw [gridLinesAt_def, Finset.mem_image] at hℓ₁ hℓ₂
  obtain ⟨⟨x₁, y₁⟩, hp₁, rfl⟩ := hℓ₁
  obtain ⟨⟨x₂, y₂⟩, hp₂, rfl⟩ := hℓ₂
  rw [Finset.card_le_one]
  intro u hu v hv
  rw [Finset.mem_inter, mem_gridLineSet_iff, mem_gridLineSet_iff] at hu hv
  obtain ⟨⟨t₁, _, hu₁⟩, ⟨s₁, _, hu₂⟩⟩ := hu
  obtain ⟨⟨t₂, _, hv₁⟩, ⟨s₂, _, hv₂⟩⟩ := hv
  have huy : y₁ + t₁ * M = y₂ + s₁ * M := by
    calc y₁ + t₁ * M = u.2 := congrArg Prod.snd hu₁
      _ = y₂ + s₁ * M := (congrArg Prod.snd hu₂).symm
  have hvy : y₁ + t₂ * M = y₂ + s₂ * M := by
    calc y₁ + t₂ * M = v.2 := congrArg Prod.snd hv₁
      _ = y₂ + s₂ * M := (congrArg Prod.snd hv₂).symm
  have hux : x₁ + t₁ * h₁ = x₂ + s₁ * h₂ := by
    calc x₁ + t₁ * h₁ = u.1 := congrArg Prod.fst hu₁
      _ = x₂ + s₁ * h₂ := (congrArg Prod.fst hu₂).symm
  have hvx : x₁ + t₂ * h₁ = x₂ + s₂ * h₂ := by
    calc x₁ + t₂ * h₁ = v.1 := congrArg Prod.fst hv₁
      _ = x₂ + s₂ * h₂ := (congrArg Prod.fst hv₂).symm
  have hdiff_y : ((t₂ : ℤ) - (t₁ : ℤ)) * (M : ℤ) = ((s₂ : ℤ) - (s₁ : ℤ)) * (M : ℤ) := by
    have hy1 : (y₁ : ℤ) + (t₁ : ℤ) * (M : ℤ) = (y₂ : ℤ) + (s₁ : ℤ) * (M : ℤ) := by
      exact_mod_cast huy
    have hy2 : (y₁ : ℤ) + (t₂ : ℤ) * (M : ℤ) = (y₂ : ℤ) + (s₂ : ℤ) * (M : ℤ) := by
      exact_mod_cast hvy
    linarith
  have hts : (t₂ : ℤ) - (t₁ : ℤ) = (s₂ : ℤ) - (s₁ : ℤ) :=
    mul_right_cancel₀ (by positivity : (M : ℤ) ≠ 0) hdiff_y
  have hdiff_x : ((t₂ : ℤ) - (t₁ : ℤ)) * (h₁ : ℤ) = ((s₂ : ℤ) - (s₁ : ℤ)) * (h₂ : ℤ) := by
    have hx1 : (x₁ : ℤ) + (t₁ : ℤ) * (h₁ : ℤ) = (x₂ : ℤ) + (s₁ : ℤ) * (h₂ : ℤ) := by
      exact_mod_cast hux
    have hx2 : (x₁ : ℤ) + (t₂ : ℤ) * (h₁ : ℤ) = (x₂ : ℤ) + (s₂ : ℤ) * (h₂ : ℤ) := by
      exact_mod_cast hvx
    linarith
  rw [← hts] at hdiff_x
  have hsub_zero : ((t₂ : ℤ) - (t₁ : ℤ)) * ((h₁ : ℤ) - (h₂ : ℤ)) = 0 := by linarith
  rcases mul_eq_zero.mp hsub_zero with ht0 | hh0
  · have ht_eq : t₁ = t₂ := by omega
    rw [← hu₁, ← hv₁, ht_eq]
  · exfalso; exact hh (by omega)

/-- Any two distinct lines in `gridLineFamily n m M` share at most `1` point. -/
theorem card_inter_gridLineFamily_le_one {n m M : ℕ} (hM : 1 ≤ M)
    {ℓ₁ ℓ₂ : Finset (ℕ × ℕ)} (hℓ₁ : ℓ₁ ∈ gridLineFamily n m M)
    (hℓ₂ : ℓ₂ ∈ gridLineFamily n m M) (hne : ℓ₁ ≠ ℓ₂) :
    (ℓ₁ ∩ ℓ₂).card ≤ 1 := by
  rw [gridLineFamily_def, Finset.mem_biUnion] at hℓ₁ hℓ₂
  obtain ⟨h₁, _, hℓ₁⟩ := hℓ₁
  obtain ⟨h₂, _, hℓ₂⟩ := hℓ₂
  by_cases hh : h₁ = h₂
  · subst hh
    rw [gridLinesAt_def, Finset.mem_image] at hℓ₁ hℓ₂
    obtain ⟨p₁, hp₁, rfl⟩ := hℓ₁
    obtain ⟨p₂, hp₂, rfl⟩ := hℓ₂
    have hpne : p₁ ≠ p₂ := fun hp ↦ hne (hp ▸ rfl)
    have hdisj := disjoint_gridLineSet_of_ne hp₁ hp₂ hpne
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    exact Nat.zero_le 1
  · exact card_inter_le_one_of_ne_slope hM hh hℓ₁ hℓ₂

/-- Subfamilies `gridLinesAt n m M h` for distinct `h₁ ≠ h₂` are disjoint when `2 ≤ m` and
`1 ≤ M`. -/
private lemma pairwiseDisjoint_gridLinesAt {n m M : ℕ} (hm : 2 ≤ m) (hM : 1 ≤ M) :
    (Finset.Icc 1 (gridHMax n m) : Set ℕ).PairwiseDisjoint (gridLinesAt n m M) := by
  intro h₁ _ h₂ _ hh
  rw [Function.onFun, Finset.disjoint_left]
  intro ℓ hℓ₁ hℓ₂
  have hle1 := card_inter_le_one_of_ne_slope hM hh hℓ₁ hℓ₂
  rw [Finset.inter_self] at hle1
  rw [gridLinesAt_def, Finset.mem_image] at hℓ₁
  obtain ⟨p₁, _, rfl⟩ := hℓ₁
  rw [card_gridLineSet (by omega)] at hle1
  omega

/-- Size chain Section 7.2 for `gridLineFamily (10 * s * M) (10 * s) M`. -/
theorem gridLineFamily_card_bounds {s M : ℕ} (hs : 1 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M) :
    let m := 10 * s
    let n := m * M
    let hmax := gridHMax n m
    let cL := (gridLineFamily n m M).card
    (n : ℝ) ^ 3 / (12 * (m : ℝ) ^ 2) ≤ (9 * (n : ℝ) ^ 2 / (10 * (m : ℝ))) * (hmax : ℝ) ∧
      (9 * (n : ℝ) ^ 2 / (10 * (m : ℝ))) * (hmax : ℝ) ≤ (cL : ℝ) ∧
      (cL : ℝ) ≤ ((n : ℝ) ^ 2 / (m : ℝ)) * (hmax : ℝ) ∧
      ((n : ℝ) ^ 2 / (m : ℝ)) * (hmax : ℝ) ≤ (n : ℝ) ^ 3 / (10 * (m : ℝ) ^ 2) := by
  intro m n hmax cL
  have hM1000 : 1000 ≤ M := epsNet_M_ge_thousand hs hM_lo
  have hm2 : 2 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_eq_real : (n : ℝ) = (m : ℝ) * (M : ℝ) := by exact_mod_cast (rfl : n = m * M)
  have hcard_sum : cL = ∑ h ∈ Finset.Icc 1 hmax, (n - (m - 1) * h) * M := by
    dsimp only [cL]
    rw [gridLineFamily_def, Finset.card_biUnion (pairwiseDisjoint_gridLinesAt hm2 (by omega))]
    exact Finset.sum_congr rfl fun h _ ↦ card_gridLinesAt (by omega) (by omega)
  have hhmax_eq : hmax = M / 10 := by
    dsimp only [hmax, gridHMax, n]
    rw [show 10 * m = m * 10 by ring, Nat.mul_div_mul_left M 10 (by omega)]
  have hhmax_card : (Finset.Icc 1 hmax).card = hmax := Nat.card_Icc 1 hmax
  have hc1 : (n : ℝ) ^ 3 / (12 * (m : ℝ) ^ 2) ≤
      (9 * (n : ℝ) ^ 2 / (10 * (m : ℝ))) * (hmax : ℝ) := by
    have hdiv : M ≤ 10 * hmax + 9 := by rw [hhmax_eq]; omega
    have hM_real : (M : ℝ) ≤ 10 * (hmax : ℝ) + 9 := by exact_mod_cast hdiv
    have hM1000_r : (1000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1000
    have hM_bound : (M : ℝ) / 12 ≤ (9 / 10 : ℝ) * (hmax : ℝ) := by linarith
    calc (n : ℝ) ^ 3 / (12 * (m : ℝ) ^ 2)
        = ((n : ℝ) ^ 2 / (m : ℝ)) * ((M : ℝ) / 12) := by
          rw [hn_eq_real]; field_simp [hm_rpos.ne']
      _ ≤ ((n : ℝ) ^ 2 / (m : ℝ)) * ((9 / 10 : ℝ) * (hmax : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_bound (by positivity)
      _ = (9 * (n : ℝ) ^ 2 / (10 * (m : ℝ))) * (hmax : ℝ) := by ring
  have hc2 : (9 * (n : ℝ) ^ 2 / (10 * (m : ℝ))) * (hmax : ℝ) ≤ (cL : ℝ) := by
    rw [hcard_sum, Nat.cast_sum]
    have hterm : ∀ h ∈ Finset.Icc 1 hmax,
        9 * (n : ℝ) ^ 2 / (10 * (m : ℝ)) ≤ (((n - (m - 1) * h) * M : ℕ) : ℝ) := fun h hh ↦ by
      rw [Finset.mem_Icc] at hh
      have hhle : 10 * ((m - 1) * h) ≤ n := by
        have h1 : (m - 1) * h ≤ m * hmax := Nat.mul_le_mul (Nat.sub_le m 1) hh.2
        have h2 : 10 * (m * hmax) ≤ n := by
          rw [← mul_assoc]; exact Nat.mul_div_le n (10 * m)
        omega
      have hsub_le : (m - 1) * h ≤ n := by omega
      rw [Nat.cast_mul (n - (m - 1) * h) M, Nat.cast_sub hsub_le]
      have hr_le : (((m - 1) * h : ℕ) : ℝ) ≤ (n : ℝ) / 10 := by
        have : (10 : ℝ) * (((m - 1) * h : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhle
        linarith
      calc 9 * (n : ℝ) ^ 2 / (10 * (m : ℝ))
          = (9 * (n : ℝ) / 10) * (M : ℝ) := by rw [hn_eq_real]; field_simp [hm_rpos.ne']
        _ ≤ ((n : ℝ) - (((m - 1) * h : ℕ) : ℝ)) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (9 * (n : ℝ) ^ 2 / (10 * (m : ℝ))) * (hmax : ℝ)
        = ∑ _ ∈ Finset.Icc 1 hmax, 9 * (n : ℝ) ^ 2 / (10 * (m : ℝ)) := by
          rw [Finset.sum_const, hhmax_card, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ Finset.Icc 1 hmax, (((n - (m - 1) * h) * M : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
  have hc3 : (cL : ℝ) ≤ ((n : ℝ) ^ 2 / (m : ℝ)) * (hmax : ℝ) := by
    rw [hcard_sum, Nat.cast_sum]
    have hterm : ∀ h ∈ Finset.Icc 1 hmax,
        (((n - (m - 1) * h) * M : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / (m : ℝ) := fun h _ ↦ by
      have hle : (n - (m - 1) * h) * M ≤ n * M := Nat.mul_le_mul_right M (Nat.sub_le _ _)
      calc (((n - (m - 1) * h) * M : ℕ) : ℝ) ≤ ((n * M : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (n : ℝ) ^ 2 / (m : ℝ) := by
            rw [Nat.cast_mul n M, hn_eq_real]; field_simp [hm_rpos.ne']
    calc (∑ h ∈ Finset.Icc 1 hmax, (((n - (m - 1) * h) * M : ℕ) : ℝ))
        ≤ ∑ _ ∈ Finset.Icc 1 hmax, (n : ℝ) ^ 2 / (m : ℝ) := Finset.sum_le_sum hterm
      _ = ((n : ℝ) ^ 2 / (m : ℝ)) * (hmax : ℝ) := by
          rw [Finset.sum_const, hhmax_card, nsmul_eq_mul]; ring
  have hc4 : ((n : ℝ) ^ 2 / (m : ℝ)) * (hmax : ℝ) ≤ (n : ℝ) ^ 3 / (10 * (m : ℝ) ^ 2) := by
    have hhmax_r : (hmax : ℝ) ≤ (n : ℝ) / (10 * (m : ℝ)) := by
      have h := Nat.mul_div_le n (10 * m)
      have hr : (10 * (m : ℝ)) * (hmax : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc ((n : ℝ) ^ 2 / (m : ℝ)) * (hmax : ℝ)
        ≤ ((n : ℝ) ^ 2 / (m : ℝ)) * ((n : ℝ) / (10 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hhmax_r (by positivity)
      _ = (n : ℝ) ^ 3 / (10 * (m : ℝ) ^ 2) := by field_simp [hm_rpos.ne']
  exact ⟨hc1, hc2, hc3, hc4⟩

/-- The finite family of all `a`-element `ℒ`-collinear subsets of `gridFinset (10 * s * M)`. -/
def gridCollinearSubsets (a s M : ℕ) : Finset (Finset ↥(gridFinset (10 * s * M))) :=
  let m := 10 * s
  let n := m * M
  (gridLineFamily n m M).biUnion fun ℓ ↦ (ℓ.subtype (· ∈ gridFinset n)).powersetCard a

/-- Definitional unfolding of `gridCollinearSubsets`. -/
lemma gridCollinearSubsets_def (a s M : ℕ) :
    gridCollinearSubsets a s M =
      (gridLineFamily (10 * s * M) (10 * s) M).biUnion
        fun ℓ ↦ (ℓ.subtype (· ∈ gridFinset (10 * s * M))).powersetCard a :=
  rfl

/-- Membership characterization for `gridCollinearSubsets`. -/
@[simp, grind =]
lemma mem_gridCollinearSubsets_iff {a s M : ℕ} {A : Finset ↥(gridFinset (10 * s * M))} :
    A ∈ gridCollinearSubsets a s M ↔
      A.card = a ∧ ∃ ℓ ∈ gridLineFamily (10 * s * M) (10 * s) M, ∀ p ∈ A, p.1 ∈ ℓ := by
  simp only [gridCollinearSubsets_def, Finset.mem_biUnion, Finset.mem_powersetCard,
    Finset.subset_iff, Finset.mem_subtype]
  exact ⟨fun ⟨ℓ, hℓ, hsub, hcard⟩ ↦ ⟨hcard, ℓ, hℓ, hsub⟩,
    fun ⟨hcard, ℓ, hℓ, hsub⟩ ↦ ⟨ℓ, hℓ, hsub, hcard⟩⟩

/-- Uniqueness of the line in `gridLineFamily` containing a subset of cardinality at least `2`. -/
lemma eq_of_subset_gridLineFamily {n m M : ℕ} (hM : 1 ≤ M)
    {T : Finset ↥(gridFinset n)} (hT : 2 ≤ T.card)
    {ℓ₁ ℓ₂ : Finset (ℕ × ℕ)} (hℓ₁ : ℓ₁ ∈ gridLineFamily n m M)
    (hℓ₂ : ℓ₂ ∈ gridLineFamily n m M)
    (hsub₁ : ∀ p ∈ T, p.1 ∈ ℓ₁) (hsub₂ : ∀ p ∈ T, p.1 ∈ ℓ₂) : ℓ₁ = ℓ₂ := by
  by_contra hne
  have himg_sub : T.image Subtype.val ⊆ ℓ₁ ∩ ℓ₂ := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact Finset.mem_inter.mpr ⟨hsub₁ p hp, hsub₂ p hp⟩
  have hcard_img : (T.image Subtype.val).card = T.card :=
    Finset.card_image_of_injective T Subtype.val_injective
  have hle1 := card_inter_gridLineFamily_le_one hM hℓ₁ hℓ₂ hne
  have := (hcard_img ▸ Finset.card_le_card himg_sub).trans hle1
  omega

/-- Exact count of `a`-element `ℒ`-collinear subsets (line 1770): for `2 ≤ a`, there are precisely
`|ℒ| * (10 * s).choose a` such subsets. -/
theorem card_gridCollinearSubsets {a s M : ℕ} (hM : 1 ≤ M) (ha : 2 ≤ a) :
    (gridCollinearSubsets a s M).card =
      (gridLineFamily (10 * s * M) (10 * s) M).card * (10 * s).choose a := by
  let m := 10 * s
  let n := m * M
  rw [gridCollinearSubsets_def, Finset.card_biUnion]
  · have hcongr : ∀ ℓ ∈ gridLineFamily n m M,
        ((ℓ.subtype (· ∈ gridFinset n)).powersetCard a).card = m.choose a := fun ℓ hℓ ↦ by
      obtain ⟨hsub, hcard⟩ := subset_and_card_of_mem_gridLineFamily hM rfl hℓ
      rw [Finset.card_powersetCard, card_subtype_of_subset hsub, hcard]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [Finset.mem_powersetCard] at hA₁ hA₂
    exact hne (eq_of_subset_gridLineFamily hM (hA₁.2 ▸ ha) hℓ₁ hℓ₂
      (fun p hp ↦ Finset.mem_subtype.mp (hA₁.1 hp))
      (fun p hp ↦ Finset.mem_subtype.mp (hA₂.1 hp)))

/-- The `s`-uniform hypergraph `H` on `↥(gridFinset (10 * s * M))` whose edges are all `s`-element
`ℒ`-collinear subsets. -/
def epsNetHypergraph (s M : ℕ) : UniformMultiHypergraph s ↥(gridFinset (10 * s * M)) :=
  UniformMultiHypergraph.ofSimpleEdges (gridCollinearSubsets s s M)
    (fun _ he ↦ (mem_gridCollinearSubsets_iff.mp he).1)

/-- Definitional unfolding of `epsNetHypergraph`. -/
lemma epsNetHypergraph_def (s M : ℕ) :
    epsNetHypergraph s M =
      UniformMultiHypergraph.ofSimpleEdges (gridCollinearSubsets s s M)
        (fun _ he ↦ (mem_gridCollinearSubsets_iff.mp he).1) :=
  rfl

/-- Edge multiplicity characterization for `epsNetHypergraph`. -/
@[simp, grind =]
lemma epsNetHypergraph_mult {s M : ℕ} (e : Finset ↥(gridFinset (10 * s * M))) :
    (epsNetHypergraph s M).mult e = if e ∈ gridCollinearSubsets s s M then 1 else 0 :=
  rfl

/-- Independence in `epsNetHypergraph s M` means avoiding all `s`-element `ℒ`-collinear subsets. -/
lemma epsNetHypergraph_isIndep_iff {s M : ℕ} {I : Finset ↥(gridFinset (10 * s * M))} :
    (epsNetHypergraph s M).IsIndep I ↔ ∀ e ∈ gridCollinearSubsets s s M, ¬ e ⊆ I := by
  simp only [UniformMultiHypergraph.isIndep_iff, epsNetHypergraph_mult]
  constructor
  · exact fun h e he ↦ h e (by simp [he])
  · intro h e hepos
    split_ifs at hepos with he
    · exact h e he
    · exact absurd hepos (lt_irrefl 0)

/-- Number of edges of `epsNetHypergraph s M` when `2 ≤ s` and `1 ≤ M`. -/
lemma numEdges_epsNetHypergraph {s M : ℕ} (hs : 2 ≤ s) (hM : 1 ≤ M) :
    (epsNetHypergraph s M).numEdges =
      (gridLineFamily (10 * s * M) (10 * s) M).card * (10 * s).choose s := by
  rw [epsNetHypergraph_def, UniformMultiHypergraph.numEdges_ofSimpleEdges,
    card_gridCollinearSubsets hM hs]

/-- Exact induced edge count `e(H[Q]) = ∑_{ℓ ∈ ℒ} |ℓ ∩ Q|.choose s` for `2 ≤ s` and `1 ≤ M`. -/
theorem numEdges_induce_epsNetHypergraph {s M : ℕ} (hs : 2 ≤ s) (hM : 1 ≤ M)
    (Q : Finset ↥(gridFinset (10 * s * M))) :
    ((epsNetHypergraph s M).induce Q).numEdges =
      ∑ ℓ ∈ gridLineFamily (10 * s * M) (10 * s) M,
        ((ℓ.subtype (· ∈ gridFinset (10 * s * M))) ∩ Q).card.choose s := by
  let m := 10 * s
  let n := m * M
  let F : Finset (ℕ × ℕ) → Finset (Finset ↥(gridFinset n)) :=
    fun ℓ ↦ ((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).powersetCard s
  have heq : ((epsNetHypergraph s M).induce Q).numEdges =
      ((gridLineFamily n m M).biUnion F).card := by
    rw [UniformMultiHypergraph.numEdges_eq_sum_univ]
    have hfilter : ∑ e : Finset ↥(gridFinset n), ((epsNetHypergraph s M).induce Q).mult e =
        ∑ e : Finset ↥(gridFinset n),
          if e ∈ (gridLineFamily n m M).biUnion F then 1 else 0 := by
      refine Fintype.sum_congr _ _ fun e ↦ ?_
      simp only [UniformMultiHypergraph.induce_mult, epsNetHypergraph_mult]
      by_cases he : e ⊆ Q ∧ e ∈ gridCollinearSubsets s s M
      · obtain ⟨heQ, heC⟩ := he
        have hmem : e ∈ (gridLineFamily n m M).biUnion F := by
          rw [mem_gridCollinearSubsets_iff] at heC
          obtain ⟨hcard, ℓ, hℓ, hsub⟩ := heC
          refine Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩⟩
          exact Finset.subset_inter (fun p hp ↦ Finset.mem_subtype.mpr (hsub p hp)) heQ
        simp [heQ, heC, hmem]
      · have hnot : e ∉ (gridLineFamily n m M).biUnion F := by
          intro hmem
          rw [Finset.mem_biUnion] at hmem
          obtain ⟨ℓ, hℓ, heF⟩ := hmem
          simp only [F, Finset.mem_powersetCard, Finset.subset_inter_iff] at heF
          exact he ⟨heF.1.2, mem_gridCollinearSubsets_iff.mpr
            ⟨heF.2, ℓ, hℓ, fun p hp ↦ Finset.mem_subtype.mp (heF.1.1 hp)⟩⟩
        by_cases heQ : e ⊆ Q
        · have heC : e ∉ gridCollinearSubsets s s M := fun h ↦ he ⟨heQ, h⟩
          simp [heQ, heC, hnot]
        · simp [heQ, hnot]
    rw [hfilter, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp
  rw [heq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.card_powersetCard s _
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [F, Finset.mem_powersetCard, Finset.subset_inter_iff] at he₁ he₂
    exact hne (eq_of_subset_gridLineFamily hM (he₁.2 ▸ hs) hℓ₁ hℓ₂
      (fun p hp ↦ Finset.mem_subtype.mp (he₁.1.1 hp))
      (fun p hp ↦ Finset.mem_subtype.mp (he₂.1.1 hp)))

/-- Codegree bound `\Delta_t(H) ≤ (10 * s - t).choose (s - t)` for `2 ≤ t` (in particular for all
`2 ≤ t ≤ s`, line 1771). -/
theorem maxDeg_epsNetHypergraph_le {s M t : ℕ} (hM : 1 ≤ M) (ht : 2 ≤ t) :
    (epsNetHypergraph s M).maxDeg t ≤ (10 * s - t).choose (s - t) := by
  let m := 10 * s
  let n := m * M
  rw [UniformMultiHypergraph.maxDeg_le_iff]
  intro T hTcard
  by_cases hex : ∃ ℓ ∈ gridLineFamily n m M, T ⊆ ℓ.subtype (· ∈ gridFinset n)
  · obtain ⟨ℓ₀, hℓ₀, hTℓ₀⟩ := hex
    obtain ⟨hℓ₀_sub, hℓ₀_card⟩ :=
      subset_and_card_of_mem_gridLineFamily hM rfl hℓ₀
    have hcard_sub : (ℓ₀.subtype (· ∈ gridFinset n)).card = m := by
      rw [card_subtype_of_subset hℓ₀_sub, hℓ₀_card]
    let E_T := ((Finset.univ : Finset ↥(gridFinset n)).powersetCard s).filter
      fun e ↦ T ⊆ e ∧ e ∈ gridCollinearSubsets s s M
    have hdeg_eq : (epsNetHypergraph s M).deg T = E_T.card := by
      rw [UniformMultiHypergraph.deg_def]
      have hsum : (∑ e ∈ (Finset.univ : Finset ↥(gridFinset n)).powersetCard s with T ⊆ e,
            (epsNetHypergraph s M).mult e) =
          ∑ e ∈ (Finset.univ : Finset ↥(gridFinset n)).powersetCard s with T ⊆ e,
            if e ∈ gridCollinearSubsets s s M then 1 else 0 := rfl
      rw [hsum, ← Finset.card_filter, Finset.filter_filter]
    rw [hdeg_eq]
    have hinj : E_T.card ≤ (((ℓ₀.subtype (· ∈ gridFinset n)) \ T).powersetCard (s - t)).card := by
      refine Finset.card_le_card_of_injOn (fun e ↦ e \ T) (fun e he ↦ ?_)
        (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      · simp only [E_T, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
          mem_gridCollinearSubsets_iff] at he
        obtain ⟨⟨_, he_card⟩, hTe, _, ℓ, hℓ, heℓ⟩ := he
        have hℓ_eq : ℓ = ℓ₀ := eq_of_subset_gridLineFamily hM (hTcard ▸ ht) hℓ hℓ₀
          (fun p hp ↦ heℓ p (hTe hp)) (fun p hp ↦ Finset.mem_subtype.mp (hTℓ₀ hp))
        subst hℓ_eq
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff
          (fun p hp ↦ Finset.mem_subtype.mpr (heℓ p hp)) Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hTe, he_card, hTcard]
      · simp only [E_T, Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        dsimp only at heq
        rw [← Finset.union_sdiff_of_subset he₁.2.1, ← Finset.union_sdiff_of_subset he₂.2.1, heq]
    refine hinj.trans ?_
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTℓ₀, hcard_sub, hTcard]
  · have hzero : (epsNetHypergraph s M).deg T = 0 := by
      rw [UniformMultiHypergraph.deg_def]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [Finset.mem_filter] at he
      rw [epsNetHypergraph_mult, ite_eq_right_iff]
      intro he_mem
      rw [mem_gridCollinearSubsets_iff] at he_mem
      obtain ⟨_, ℓ, hℓ, heℓ⟩ := he_mem
      exact absurd ⟨ℓ, hℓ, fun p hp ↦ Finset.mem_subtype.mpr (heℓ p (he.2 hp))⟩ hex
    rw [hzero]
    exact Nat.zero_le _

end GridLines

/-! ### 4. Supersaturation (Lemma 7.3) -/

section Supersaturation

private lemma prod_range_sub_eq_descFactorial :
    ∀ s n : ℕ, (∏ i ∈ Finset.range s, (n - i)) = n.descFactorial s
  | 0, _ => by simp
  | s + 1, n => by
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, prod_range_sub_eq_descFactorial s n,
      mul_comm]

private noncomputable def realFallFact (s : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range s, (x - (i : ℝ))

private lemma realFallFact_Properties (s : ℕ) :
    (∀ x ∈ Set.Ici ((s - 1 : ℕ) : ℝ), 0 ≤ realFallFact s x) ∧
      MonotoneOn (realFallFact s) (Set.Ici ((s - 1 : ℕ) : ℝ)) ∧
      ConvexOn ℝ (Set.Ici ((s - 1 : ℕ) : ℝ)) (realFallFact s) := by
  have haux : ∀ k ≤ s,
      (∀ x ∈ Set.Ici ((s - 1 : ℕ) : ℝ), 0 ≤ ∏ i ∈ Finset.range k, (x - (i : ℝ))) ∧
        MonotoneOn (fun x ↦ ∏ i ∈ Finset.range k, (x - (i : ℝ)))
          (Set.Ici ((s - 1 : ℕ) : ℝ)) ∧
        ConvexOn ℝ (Set.Ici ((s - 1 : ℕ) : ℝ))
          (fun x ↦ ∏ i ∈ Finset.range k, (x - (i : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp, ⟨convex_Ici _, ?_⟩⟩
      intro _ _ _ _ a b _ _ hab
      simp [smul_eq_mul, hab]
    | succ k ih =>
      intro hks
      obtain ⟨hnn, hmono, hconv⟩ := ih (by omega)
      have hik : ((k : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ s - 1)
      have hlin_nn : ∀ x ∈ Set.Ici ((s - 1 : ℕ) : ℝ), 0 ≤ x - (k : ℝ) := fun x hx ↦ by
        rw [Set.mem_Ici] at hx; linarith
      refine ⟨fun x hx ↦ by
          rw [Finset.prod_range_succ]; exact mul_nonneg (hnn x hx) (hlin_nn x hx),
        fun x hx y hy hxy ↦ by
          simp only [Finset.prod_range_succ]
          exact mul_le_mul (hmono hx hy hxy) (by linarith) (hlin_nn x hx) (hnn y hy),
        ⟨convex_Ici _, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
      simp only [Finset.prod_range_succ, smul_eq_mul]
      have hcomb_mem : a * x + b * y ∈ Set.Ici ((s - 1 : ℕ) : ℝ) :=
        convex_Ici _ hx hy ha hb hab
      have hfx := hconv.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hfx
      have hgx : a * x + b * y - (k : ℝ) = a * (x - (k : ℝ)) + b * (y - (k : ℝ)) := by
        calc a * x + b * y - (k : ℝ) = a * x + b * y - (a + b) * (k : ℝ) := by rw [hab, one_mul]
          _ = a * (x - (k : ℝ)) + b * (y - (k : ℝ)) := by ring
      have hmul_le : (∏ i ∈ Finset.range k, (a * x + b * y - (i : ℝ))) *
            (a * x + b * y - (k : ℝ)) ≤
          (a * (∏ i ∈ Finset.range k, (x - (i : ℝ))) +
            b * (∏ i ∈ Finset.range k, (y - (i : ℝ)))) *
            (a * (x - (k : ℝ)) + b * (y - (k : ℝ))) := by
        rw [hgx]
        exact mul_le_mul hfx le_rfl (hgx ▸ hlin_nn _ hcomb_mem)
          (add_nonneg (mul_nonneg ha (hnn x hx)) (mul_nonneg hb (hnn y hy)))
      refine hmul_le.trans ?_
      let fx := ∏ i ∈ Finset.range k, (x - (i : ℝ))
      let fy := ∏ i ∈ Finset.range k, (y - (i : ℝ))
      let gx := x - (k : ℝ)
      let gy := y - (k : ℝ)
      have hsame_sign : 0 ≤ (fx - fy) * (gx - gy) := by
        rcases le_total x y with hxy | hyx
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hmono hx hy hxy)) (by dsimp only [gx, gy]; linarith)
        · exact mul_nonneg
            (sub_nonneg.mpr (hmono hy hx hyx)) (by dsimp only [gx, gy]; linarith)
      have hdiff : a * (fx * gx) + b * (fy * gy) - (a * fx + b * fy) * (a * gx + b * gy) =
          a * b * ((fx - fy) * (gx - gy)) := by
        calc a * (fx * gx) + b * (fy * gy) - (a * fx + b * fy) * (a * gx + b * gy)
            = a * (a + b) * (fx * gx) + b * (a + b) * (fy * gy) -
                (a * fx + b * fy) * (a * gx + b * gy) := by rw [hab, mul_one, mul_one]
          _ = a * b * ((fx - fy) * (gx - gy)) := by ring
      have hnn_diff : 0 ≤ a * b * ((fx - fy) * (gx - gy)) :=
        mul_nonneg (mul_nonneg ha hb) hsame_sign
      linarith
  exact haux s le_rfl

-- Convex extension `b_s : ℝ → ℝ` of `x ↦ x.choose s` (Lemma 7.3).
private noncomputable def realBinom (s : ℕ) (x : ℝ) : ℝ :=
  if ((s - 1 : ℕ) : ℝ) ≤ x then realFallFact s x / (s.factorial : ℝ) else 0

private lemma realBinom_at_border {s : ℕ} (hs : 1 ≤ s) :
    realFallFact s ((s - 1 : ℕ) : ℝ) = 0 := by
  dsimp only [realFallFact]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : s - 1 < s)) (sub_self _)

private lemma realBinom_nonneg (s : ℕ) (x : ℝ) : 0 ≤ realBinom s x := by
  dsimp only [realBinom]
  split_ifs with hx
  · exact div_nonneg ((realFallFact_Properties s).1 x hx) (by positivity)
  · exact le_rfl

private lemma realBinom_mono {s : ℕ} : Monotone (realBinom s) := by
  intro x y hxy
  dsimp only [realBinom]
  by_cases hx : ((s - 1 : ℕ) : ℝ) ≤ x <;> by_cases hy : ((s - 1 : ℕ) : ℝ) ≤ y <;>
    simp only [hx, hy, ↓reduceIte]
  · exact div_le_div_of_nonneg_right ((realFallFact_Properties s).2.1 hx hy hxy) (by positivity)
  · exfalso; linarith
  · exact div_nonneg ((realFallFact_Properties s).1 y hy) (by positivity)
  · exact le_rfl

private lemma realBinom_natCast {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    realBinom s (k : ℝ) = (k.choose s : ℝ) := by
  dsimp only [realBinom]
  split_ifs with hk
  · have hkle : s - 1 ≤ k := by exact_mod_cast hk
    rcases eq_or_lt_of_le hkle with hkeq | hklt
    · rw [← hkeq, realBinom_at_border hs, zero_div, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero]
    · have hprod : realFallFact s (k : ℝ) = ((∏ i ∈ Finset.range s, (k - i) : ℕ) : ℝ) := by
        dsimp only [realFallFact]
        rw [Nat.cast_prod]
        exact Finset.prod_congr rfl fun i hi ↦
          (Nat.cast_sub (by rw [Finset.mem_range] at hi; omega)).symm
      rw [hprod, prod_range_sub_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)]
  · push Not at hk
    have hklt : k < s := by
      have : k < s - 1 := by exact_mod_cast hk
      omega
    rw [Nat.choose_eq_zero_of_lt hklt, Nat.cast_zero]

private lemma realBinom_convexOn {s : ℕ} (hs : 1 ≤ s) :
    ConvexOn ℝ Set.univ (realBinom s) := by
  let c : ℝ := ((s - 1 : ℕ) : ℝ)
  obtain ⟨_, _, hconv_f⟩ := realFallFact_Properties s
  have hconv_Ici : ConvexOn ℝ (Set.Ici c) (realBinom s) := by
    refine ⟨convex_Ici c, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb : a * x + b * y ∈ Set.Ici c := convex_Ici c hx hy ha hb hab
    dsimp only [realBinom, smul_eq_mul]
    simp only [show ((s - 1 : ℕ) : ℝ) ≤ x from hx, show ((s - 1 : ℕ) : ℝ) ≤ y from hy,
      show ((s - 1 : ℕ) : ℝ) ≤ a * x + b * y from hcomb, ↓reduceIte]
    have hf := hconv_f.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hf
    calc realFallFact s (a * x + b * y) / (s.factorial : ℝ)
        ≤ (a * realFallFact s x + b * realFallFact s y) / (s.factorial : ℝ) :=
          div_le_div_of_nonneg_right hf (by positivity)
      _ = a * (realFallFact s x / (s.factorial : ℝ)) +
            b * (realFallFact s y / (s.factorial : ℝ)) := by ring
  have hval_c : realBinom s c = 0 := by
    simp [realBinom, c, realBinom_at_border hs]
  have hstep : ∀ x y a b : ℝ, x ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      realBinom s (a * x + b * y) ≤ a * realBinom s x + b * realBinom s y := by
    intro x y a b hxy ha hb hab
    by_cases hcx : c ≤ x
    · have h := hconv_Ici.2 hcx (hcx.trans hxy) ha hb hab
      simpa only [smul_eq_mul] using h
    · by_cases hcy : y ≤ c
      · have hcomb : a * x + b * y ≤ c := by
          calc a * x + b * y ≤ a * c + b * c :=
                add_le_add (mul_le_mul_of_nonneg_left (le_of_not_ge hcx) ha)
                  (mul_le_mul_of_nonneg_left hcy hb)
            _ = (a + b) * c := by ring
            _ = c := by rw [hab, one_mul]
        rcases eq_or_lt_of_le hcomb with heq | hlt
        · rw [show a * x + b * y = c from heq, hval_c]
          exact add_nonneg (mul_nonneg ha (realBinom_nonneg s x))
            (mul_nonneg hb (realBinom_nonneg s y))
        · simp only [realBinom, c, not_le.mpr hlt, ↓reduceIte]
          exact add_nonneg (mul_nonneg ha (realBinom_nonneg s x))
            (mul_nonneg hb (realBinom_nonneg s y))
      · push Not at hcx hcy
        by_cases hcomb : a * x + b * y ≤ c
        · rcases eq_or_lt_of_le hcomb with heq | hlt
          · rw [show a * x + b * y = c from heq, hval_c]
            exact add_nonneg (mul_nonneg ha (realBinom_nonneg s x))
              (mul_nonneg hb (realBinom_nonneg s y))
          · simp only [realBinom, c, not_le.mpr hlt, ↓reduceIte]
            exact add_nonneg (mul_nonneg ha (realBinom_nonneg s x))
              (mul_nonneg hb (realBinom_nonneg s y))
        · push Not at hcomb
          have hfx0 : realBinom s x = 0 := by simp [realBinom, c, not_le.mpr hcx]
          have hmono_step : realBinom s (a * x + b * y) ≤ realBinom s (a * c + b * y) :=
            realBinom_mono (add_le_add (mul_le_mul_of_nonneg_left hcx.le ha) le_rfl)
          have hconv_step := hconv_Ici.2 (le_refl c) hcy.le ha hb hab
          simp only [smul_eq_mul, hval_c, mul_zero, zero_add] at hconv_step
          rw [hfx0, mul_zero, zero_add]
          exact hmono_step.trans hconv_step
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hstep x y a b hxy ha hb hab
  · rw [show a * x + b * y = b * y + a * x by ring,
      show a * realBinom s x + b * realBinom s y = b * realBinom s y + a * realBinom s x by ring]
    exact hstep y x b a hyx hb ha (by linarith)

/-- **Supersaturation for `ε`-net grid lines** (Lemma 7.3): for
`2 ≤ s`, `(10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M`, `n = 10 * s * M`, and any vertex subset
`Q : Finset ↥(gridFinset n)` of size `(n : ℝ) ^ 2 / 3 ≤ Q.card`, the induced subhypergraph
`(epsNetHypergraph s M).induce Q` has at least `(gridLineFamily n (10 * s) M).card` edges. -/
theorem lemma_eps_nets_supersaturation {s M : ℕ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M)
    {Q : Finset ↥(gridFinset (10 * s * M))}
    (hQ : ((10 * s * M : ℕ) : ℝ) ^ 2 / 3 ≤ (Q.card : ℝ)) :
    ((gridLineFamily (10 * s * M) (10 * s) M).card : ℝ) ≤
      (((epsNetHypergraph s M).induce Q).numEdges : ℝ) := by
  let m := 10 * s
  let n := m * M
  let hmax := gridHMax n m
  let ℒ := gridLineFamily n m M
  have hM1000 : 1000 ≤ M := epsNet_M_ge_thousand (by omega) hM_lo
  have hM1 : 1 ≤ M := le_trans (by decide) hM1000
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hc1, hc2, hc3, _⟩ := gridLineFamily_card_bounds (by omega : 1 ≤ s) hM_lo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < m * M := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hℒ_pos : (0 : ℝ) < (ℒ.card : ℝ) := by
    have hlow : (0 : ℝ) < (n : ℝ) ^ 3 / (12 * (m : ℝ) ^ 2) :=
      div_pos (pow_pos hn_pos 3) (by positivity)
    exact hlow.trans_le (hc1.trans hc2)
  have hsum_h : ∀ h ∈ Finset.Icc 1 hmax,
      (n : ℝ) ^ 2 / 5 ≤
        ∑ ℓ ∈ gridLinesAt n m M h,
          (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ) := fun h hh ↦ by
    rw [Finset.mem_Icc] at hh
    let S : Finset (ℕ × ℕ) → Finset ↥(gridFinset n) :=
      fun ℓ ↦ ℓ.subtype (· ∈ gridFinset n)
    have hdisj_h : (gridLinesAt n m M h : Set (Finset (ℕ × ℕ))).PairwiseDisjoint S := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      rw [gridLinesAt_def, Finset.mem_coe, Finset.mem_image] at hℓ₁ hℓ₂
      obtain ⟨p₁, hp₁, rfl⟩ := hℓ₁
      obtain ⟨p₂, hp₂, rfl⟩ := hℓ₂
      have hdisj := disjoint_gridLineSet_of_ne hp₁ hp₂ (fun hp ↦ hne (hp ▸ rfl))
      rw [Function.onFun, Finset.disjoint_left]
      exact fun q hq₁ hq₂ ↦ Finset.disjoint_left.mp hdisj
        (Finset.mem_subtype.mp hq₁) (Finset.mem_subtype.mp hq₂)
    let U_h : Finset ↥(gridFinset n) := (gridLinesAt n m M h).biUnion S
    have hU_card : U_h.card = m * ((n - (m - 1) * h) * M) := by
      rw [Finset.card_biUnion hdisj_h]
      have hcongr : ∀ ℓ ∈ gridLinesAt n m M h, (S ℓ).card = m := fun ℓ hℓ ↦ by
        have hℓ_mem : ℓ ∈ ℒ := Finset.mem_biUnion.mpr ⟨h, Finset.mem_Icc.mpr hh, hℓ⟩
        obtain ⟨hsub, hc⟩ := subset_and_card_of_mem_gridLineFamily hM1 rfl hℓ_mem
        rw [card_subtype_of_subset hsub, hc]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_gridLinesAt (by omega) hM1,
        smul_eq_mul, mul_comm]
    have hU_inter : (U_h ∩ Q).card = ∑ ℓ ∈ gridLinesAt n m M h, (S ℓ ∩ Q).card := by
      have hbi : U_h ∩ Q = (gridLinesAt n m M h).biUnion (fun ℓ ↦ S ℓ ∩ Q) := by
        ext q
        simp only [U_h, Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨a, ha, hqS⟩, hqQ⟩ ↦ ⟨a, ha, hqS, hqQ⟩,
          fun ⟨a, ha, hqS, hqQ⟩ ↦ ⟨⟨a, ha, hqS⟩, hqQ⟩⟩
      rw [hbi, Finset.card_biUnion]
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (hdisj_h hℓ₁ hℓ₂ hne)
    have hhle : 10 * ((m - 1) * h) ≤ n := by
      have h1 : (m - 1) * h ≤ m * hmax := Nat.mul_le_mul (Nat.sub_le m 1) hh.2
      have h2 : 10 * (m * hmax) ≤ n := by
        rw [← mul_assoc]; exact Nat.mul_div_le n (10 * m)
      omega
    have hU_rlo : 9 * (n : ℝ) ^ 2 / 10 ≤ (U_h.card : ℝ) := by
      have hsub_le : (m - 1) * h ≤ n := by omega
      rw [hU_card, Nat.cast_mul m ((n - (m - 1) * h) * M),
        Nat.cast_mul (n - (m - 1) * h) M, Nat.cast_sub hsub_le]
      have hr_le : (((m - 1) * h : ℕ) : ℝ) ≤ (n : ℝ) / 10 := by
        have : (10 : ℝ) * (((m - 1) * h : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhle
        linarith
      have hn_eq_r : (n : ℝ) = (m : ℝ) * (M : ℝ) := by exact_mod_cast (rfl : n = m * M)
      calc 9 * (n : ℝ) ^ 2 / 10
          = (m : ℝ) * ((9 * (n : ℝ) / 10) * (M : ℝ)) := by rw [hn_eq_r]; ring
        _ ≤ (m : ℝ) * (((n : ℝ) - (((m - 1) * h : ℕ) : ℝ)) * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    have hunion_le : (U_h ∪ Q).card ≤ n ^ 2 := by
      calc (U_h ∪ Q).card ≤ Fintype.card ↥(gridFinset n) := Finset.card_le_univ _
        _ = n ^ 2 := card_coe_gridFinset n
    have hinc_exc : U_h.card + Q.card = (U_h ∪ Q).card + (U_h ∩ Q).card :=
      (Finset.card_union_add_card_inter U_h Q).symm
    have hinc_r : (U_h.card : ℝ) + (Q.card : ℝ) ≤ (n : ℝ) ^ 2 + ((U_h ∩ Q).card : ℝ) := by
      have h1 : (U_h.card : ℝ) + (Q.card : ℝ) =
          ((U_h ∪ Q).card : ℝ) + ((U_h ∩ Q).card : ℝ) := by exact_mod_cast hinc_exc
      have h2 : ((U_h ∪ Q).card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hunion_le
      linarith
    have hn_r_cast : ((10 * s * M : ℕ) : ℝ) = (n : ℝ) := rfl
    rw [hn_r_cast] at hQ
    rw [← Nat.cast_sum, ← hU_inter]
    linarith
  have hsum_all : (hmax : ℝ) * ((n : ℝ) ^ 2 / 5) ≤
      ∑ ℓ ∈ ℒ, (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ) := by
    dsimp only [ℒ]
    rw [gridLineFamily_def, Finset.sum_biUnion (pairwiseDisjoint_gridLinesAt hm2 hM1)]
    have hhmax_card : (Finset.Icc 1 hmax).card = hmax := Nat.card_Icc 1 hmax
    calc (hmax : ℝ) * ((n : ℝ) ^ 2 / 5)
        = ∑ _ ∈ Finset.Icc 1 hmax, (n : ℝ) ^ 2 / 5 := by
          rw [Finset.sum_const, hhmax_card, nsmul_eq_mul]
      _ ≤ ∑ h ∈ Finset.Icc 1 hmax,
            ∑ ℓ ∈ gridLinesAt n m M h,
              (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ) :=
          Finset.sum_le_sum hsum_h
  have havg_ge : ((2 * s : ℕ) : ℝ) ≤
      (ℒ.card : ℝ)⁻¹ * ∑ ℓ ∈ ℒ, (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ) := by
    have hm_div5 : ((2 * s : ℕ) : ℝ) = (m : ℝ) / 5 := by
      dsimp only [m]; push_cast; ring
    rw [hm_div5, le_inv_mul_iff₀ hℒ_pos]
    calc (ℒ.card : ℝ) * ((m : ℝ) / 5)
        ≤ (((n : ℝ) ^ 2 / (m : ℝ)) * (hmax : ℝ)) * ((m : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hc3 (by positivity)
      _ = (hmax : ℝ) * ((n : ℝ) ^ 2 / 5) := by
          field_simp [(by positivity : (m : ℝ) ≠ 0)]
      _ ≤ ∑ ℓ ∈ ℒ, (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ) := hsum_all
  have hjensen := (realBinom_convexOn (by omega : 1 ≤ s)).map_sum_le
    (t := ℒ) (w := fun _ ↦ (ℒ.card : ℝ)⁻¹)
    (p := fun ℓ ↦ (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ))
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hℒ_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hb_ge1 : (1 : ℝ) ≤
      realBinom s ((ℒ.card : ℝ)⁻¹ *
        ∑ ℓ ∈ ℒ, (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ)) := by
    have hch_pos : 1 ≤ (2 * s).choose s := Nat.choose_pos (by omega)
    calc (1 : ℝ) ≤ ((2 * s).choose s : ℝ) := by exact_mod_cast hch_pos
      _ = realBinom s ((2 * s : ℕ) : ℝ) := (realBinom_natCast (by omega) (2 * s)).symm
      _ ≤ realBinom s ((ℒ.card : ℝ)⁻¹ *
            ∑ ℓ ∈ ℒ, (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ)) :=
          realBinom_mono havg_ge
  have hnum_eq : (((epsNetHypergraph s M).induce Q).numEdges : ℝ) =
      ∑ ℓ ∈ ℒ, realBinom s (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ) := by
    rw [numEdges_induce_epsNetHypergraph hs hM1 Q, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (realBinom_natCast (by omega) _).symm
  rw [hnum_eq]
  calc (ℒ.card : ℝ) = (ℒ.card : ℝ) * 1 := (mul_one _).symm
    _ ≤ (ℒ.card : ℝ) * realBinom s ((ℒ.card : ℝ)⁻¹ *
          ∑ ℓ ∈ ℒ, (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hb_ge1 hℒ_pos.le
    _ ≤ (ℒ.card : ℝ) * ((ℒ.card : ℝ)⁻¹ *
          ∑ ℓ ∈ ℒ, realBinom s (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hjensen hℒ_pos.le
    _ = ∑ ℓ ∈ ℒ, realBinom s (((ℓ.subtype (· ∈ gridFinset n)) ∩ Q).card : ℝ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hℒ_pos.ne', one_mul]

/-- Subset-of-`gridFinset` formulation of `lemma_eps_nets_supersaturation` on `Finset (ℕ × ℕ)`. -/
theorem lemma_eps_nets_supersaturation_finset {s M : ℕ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M)
    {Q : Finset (ℕ × ℕ)} (hQ_sub : Q ⊆ gridFinset (10 * s * M))
    (hQ : ((10 * s * M : ℕ) : ℝ) ^ 2 / 3 ≤ (Q.card : ℝ)) :
    ((gridLineFamily (10 * s * M) (10 * s) M).card : ℝ) ≤
      (((epsNetHypergraph s M).induce
        (Q.subtype (· ∈ gridFinset (10 * s * M)))).numEdges : ℝ) := by
  have hcard : (Q.subtype (· ∈ gridFinset (10 * s * M))).card = Q.card :=
    card_subtype_of_subset hQ_sub
  exact lemma_eps_nets_supersaturation hs hM_lo (by rwa [hcard])

end Supersaturation

end Papers.arxiv_1910_09208
