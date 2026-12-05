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
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Data.Fin.VecNotation

/-!
# Semi-Grundy Functions, Consecutive Normalization, Separation Examples, and Cartesian Sums

This module formalizes Section 3 ("Semi-Grundy functions") of Hortensia Galeana-Sánchez and
Raúl González-Silva, *"Semi-Grundy Function, an hereditary approach to Grundy function"*
(`arXiv:1901.04845v1`), on directed graphs (`Digraph V`):

1. **Semi-Grundy functions and classical Grundy families**:
   `Papers.arxiv_1901_04845.IsSemiGrundy`, fiber independence, strict-monotone postcomposition,
   `Papers.arxiv_1901_04845.IsGrundy.isSemiGrundy`, existence on finite acyclic, loopless
   transitive, kernel-perfect, and odd-cycle-free digraphs, and the minimum-fiber semi-kernel lemma
   (`Papers.arxiv_1901_04845.IsSemiGrundy.isSemiKernel_minFiber`,
   `Papers.arxiv_1901_04845.IsSemiGrundy.exists_isSemiKernel`) without finiteness assumptions.
2. **Consecutive-from-zero normalization**: `Papers.arxiv_1901_04845.IsTightSemiGrundy`,
   contiguous-range and zero-fiber semi-kernel properties, and the order-rank normalization
   `Papers.arxiv_1901_04845.normalizeSemiGrundy` preserving strict order, fiber partitions, and
   `IsSemiGrundy` while normalizing the image onto
   `Set.Iic ((Set.finite_range s').toFinset.card - 1)`.
3. **Section 3 separation witnesses**: finite oriented digraphs
   (`Digraph.directedCycleZModFour`, `Papers.arxiv_1901_04845.semiGrundyExGrundyGt`,
   `Papers.arxiv_1901_04845.semiGrundyExGrundyLt`,
   `Papers.arxiv_1901_04845.semiGrundyExNoSemiGrundy`,
   `Papers.arxiv_1901_04845.semiGrundyExNoKernel`) proving all seven separation facts between
   semi-kernels, kernels, Grundy functions, tight semi-Grundy functions, maximum values, and
   induced subdigraphs.
4. **Iterative semi-kernel peeling and Cartesian sums**:
   `Papers.arxiv_1901_04845.exists_isSemiGrundy_of_forall_induce_exists_isSemiKernel`,
   `Papers.arxiv_1901_04845.exists_isTightSemiGrundy_of_forall_induce_exists_isSemiKernel`, and
   additive closure with exact maximum-value formulas across binary and finite-indexed Cartesian
   sums (`Papers.arxiv_1901_04845.IsSemiGrundy.cartesianSum`,
   `Papers.arxiv_1901_04845.IsSemiGrundy.piCartesianSum`,
   `Papers.arxiv_1901_04845.IsSemiGrundy.piCartesianSum_finsum`,
   `Papers.arxiv_1901_04845.IsSemiGrundy.piCartesianSum_fin`).

## Main declarations

- `Papers.arxiv_1901_04845.IsSemiGrundy`, `Papers.arxiv_1901_04845.isSemiGrundy_iff`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.isLoopless`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.isIndepSet_fiber`,
  `Papers.arxiv_1901_04845.Iso.isSemiGrundy_comp_iff`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.comp_strictMono`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.add_const`,
  `Papers.arxiv_1901_04845.IsGrundy.isSemiGrundy`,
  `Papers.arxiv_1901_04845.IsAcyclic.exists_isSemiGrundy`,
  `Papers.arxiv_1901_04845.exists_isSemiGrundy_of_isLoopless_isTrans`,
  `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isSemiGrundy`,
  `Papers.arxiv_1901_04845.exists_isSemiGrundy_of_hasNoOddCycle`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.isSemiKernel_minFiber`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.exists_isSemiKernel`
- `Papers.arxiv_1901_04845.IsTightSemiGrundy`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.exists_eq_of_le`,
  `Papers.arxiv_1901_04845.isTightSemiGrundy_iff_forall_le_sSup`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.range_eq_Iic`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.isSemiKernel_zeroFiber`,
  `Papers.arxiv_1901_04845.IsGrundy.isTightSemiGrundy`,
  `Papers.arxiv_1901_04845.normalizeSemiGrundy`,
  `Papers.arxiv_1901_04845.normalizeSemiGrundy_lt_iff`,
  `Papers.arxiv_1901_04845.normalizeSemiGrundy_eq_iff`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.isSemiGrundy_normalizeSemiGrundy`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.isTightSemiGrundy_normalizeSemiGrundy`,
  `Papers.arxiv_1901_04845.sSup_range_normalizeSemiGrundy`,
  `Papers.arxiv_1901_04845.exists_isTightSemiGrundy_iff_exists_isSemiGrundy`
- `Papers.arxiv_1901_04845.semiGrundyExGrundyGt`,
  `Papers.arxiv_1901_04845.semiGrundyExGrundyLt`,
  `Papers.arxiv_1901_04845.semiGrundyExNoSemiGrundy`,
  `Papers.arxiv_1901_04845.semiGrundyExNoKernel`,
  `Papers.arxiv_1901_04845.exists_digraph_two_distinct_isSemiGrundy`,
  `Papers.arxiv_1901_04845.exists_digraph_isGrundy_and_isTightSemiGrundy_sSup_lt`,
  `Papers.arxiv_1901_04845.exists_digraph_isGrundy_and_isTightSemiGrundy_sSup_gt`,
  `Papers.arxiv_1901_04845.exists_digraph_isSemiKernel_and_not_exists_isSemiGrundy`,
  `Papers.arxiv_1901_04845.exists_digraph_isTightSemiGrundy_and_not_exists_isGrundy`,
  `Papers.arxiv_1901_04845.exists_digraph_isTightSemiGrundy_and_not_exists_isKernelSet`,
  `Papers.arxiv_1901_04845.exists_digraph_isTightSemiGrundy_and_induce_not_exists_isSemiGrundy`
- `Papers.arxiv_1901_04845.exists_isSemiGrundy_of_forall_induce_exists_isSemiKernel`,
  `Papers.arxiv_1901_04845.exists_isTightSemiGrundy_of_forall_induce_exists_isSemiKernel`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.cartesianSum`,
  `Papers.arxiv_1901_04845.sSup_range_add_cartesianSum`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.cartesianSum`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.piCartesianSum`,
  `Papers.arxiv_1901_04845.sSup_range_sum_piCartesianSum`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.piCartesianSum`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.piCartesianSum_finsum`,
  `Papers.arxiv_1901_04845.sSup_range_finsum_piCartesianSum`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.piCartesianSum_finsum`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.piCartesianSum_fin`,
  `Papers.arxiv_1901_04845.sSup_range_sum_piCartesianSum_fin`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.piCartesianSum_fin`

## Source correspondence

- `semigrundy-arxiv.tex` (`arXiv:1901.04845v1`, Section 3):
  - Definition 3.1 (`\label{def:inciso1}`, `\label{def:inciso2}`, lines 208–217):
    `IsSemiGrundy`, `isSemiGrundy_def`, `isSemiGrundy_iff`, `IsSemiGrundy.ne_of_adj`,
    `IsSemiGrundy.exists_adj_eq_of_adj_lt`, `IsSemiGrundy.isLoopless`,
    `IsSemiGrundy.isIndepSet_fiber`, `isSemiGrundy_bot`, `Iso.isSemiGrundy_comp_iff`,
    `IsSemiGrundy.comp_strictMono`, `IsSemiGrundy.add_const`.
  - Remark 3.1 (lines 219–223): `IsGrundy.isSemiGrundy`, `IsAcyclic.exists_isSemiGrundy`,
    `exists_isSemiGrundy_of_isLoopless_isTrans`, `IsKernelPerfect.exists_isSemiGrundy`,
    `exists_isSemiGrundy_of_hasNoOddCycle`.
  - Lemma 3.2 (lines 225–240): `IsSemiGrundy.isSemiKernel_minFiber`,
    `IsSemiGrundy.exists_isSemiKernel`.
  - Remark 3.3 (lines 415–429): `IsTightSemiGrundy`, `IsTightSemiGrundy.exists_eq_of_le`,
    `isTightSemiGrundy_iff_forall_le_sSup`, `IsTightSemiGrundy.range_eq_Iic`,
    `IsTightSemiGrundy.isSemiKernel_zeroFiber`, `IsGrundy.isTightSemiGrundy`,
    `normalizeSemiGrundy`, `normalizeSemiGrundy_lt_iff`, `normalizeSemiGrundy_eq_iff`,
    `fiber_normalizeSemiGrundy_eq`, `IsSemiGrundy.isSemiGrundy_normalizeSemiGrundy`,
    `sSup_range_normalizeSemiGrundy`, `IsSemiGrundy.isTightSemiGrundy_normalizeSemiGrundy`,
    `exists_isTightSemiGrundy_iff_exists_isSemiGrundy`.
  - Separation facts and Figures 1–6 (`\label{f1}`–`\label{f6}`, lines 253–320):
    `exists_digraph_two_distinct_isSemiGrundy`,
    `exists_digraph_isGrundy_and_isTightSemiGrundy_sSup_lt`,
    `exists_digraph_isGrundy_and_isTightSemiGrundy_sSup_gt`,
    `exists_digraph_isSemiKernel_and_not_exists_isSemiGrundy`,
    `exists_digraph_isTightSemiGrundy_and_not_exists_isGrundy`,
    `exists_digraph_isTightSemiGrundy_and_not_exists_isKernelSet`,
    `exists_digraph_isTightSemiGrundy_and_induce_not_exists_isSemiGrundy`.
  - Proposition 3.3 (lines 326–354): `exists_isSemiGrundy_of_forall_induce_exists_isSemiKernel`,
    `exists_isTightSemiGrundy_of_forall_induce_exists_isSemiKernel`.
  - Proposition 3.4 (lines 363–413): `IsSemiGrundy.cartesianSum`, `sSup_range_add_cartesianSum`,
    `IsSemiGrundy.piCartesianSum`, `sSup_range_sum_piCartesianSum`,
    `IsSemiGrundy.piCartesianSum_finsum`, `sSup_range_finsum_piCartesianSum`,
    `IsSemiGrundy.piCartesianSum_fin`, `sSup_range_sum_piCartesianSum_fin`.
-/

public section

open Function _root_.Digraph

namespace Papers.arxiv_1901_04845

/-! ### 1. Semi-Grundy Functions, Classical Families, and Minimum-Fiber Semi-Kernels -/

section SemiGrundyBasic
variable {V W : Type*}

/-- A map `s : V → ℕ` is a semi-Grundy function on a digraph `D` if adjacent vertices receive
distinct values and whenever `D.Adj x y` with `s x < s y`, `y` has an out-neighbor `z` in `D`
satisfying `s z = s x`. -/
@[expose] def IsSemiGrundy (D : Digraph V) (s : V → ℕ) : Prop :=
  (∀ ⦃x y : V⦄, D.Adj x y → s y ≠ s x) ∧
    ∀ ⦃x y : V⦄, D.Adj x y → s x < s y → ∃ z : V, D.Adj y z ∧ s z = s x

/-- Definitional unfolding of `Papers.arxiv_1901_04845.IsSemiGrundy`. -/
lemma isSemiGrundy_def (D : Digraph V) (s : V → ℕ) :
    IsSemiGrundy D s =
      ((∀ ⦃x y : V⦄, D.Adj x y → s y ≠ s x) ∧
        ∀ ⦃x y : V⦄, D.Adj x y → s x < s y → ∃ z : V, D.Adj y z ∧ s z = s x) := rfl

/-- Pointwise characterization of `Papers.arxiv_1901_04845.IsSemiGrundy`. -/
@[grind =] theorem isSemiGrundy_iff {D : Digraph V} {s : V → ℕ} :
    IsSemiGrundy D s ↔
      (∀ ⦃x y : V⦄, D.Adj x y → s y ≠ s x) ∧
        ∀ ⦃x y : V⦄, D.Adj x y → s x < s y → ∃ z : V, D.Adj y z ∧ s z = s x := .rfl

/-- Adjacent vertices in `D` receive distinct values under any semi-Grundy function. -/
theorem IsSemiGrundy.ne_of_adj {D : Digraph V} {s : V → ℕ} (hs : IsSemiGrundy D s) {x y : V}
    (hxy : D.Adj x y) : s y ≠ s x := hs.1 hxy

/-- If `s` is a semi-Grundy function on `D` and `D.Adj x y` with `s x < s y`, then `y` has an
out-neighbor `z` with `s z = s x`. -/
theorem IsSemiGrundy.exists_adj_eq_of_adj_lt {D : Digraph V} {s : V → ℕ} (hs : IsSemiGrundy D s)
    {x y : V} (hxy : D.Adj x y) (hlt : s x < s y) : ∃ z : V, D.Adj y z ∧ s z = s x :=
  hs.2 hxy hlt

/-- Every digraph admitting a semi-Grundy function is loopless. -/
theorem IsSemiGrundy.isLoopless {D : Digraph V} {s : V → ℕ} (hs : IsSemiGrundy D s) :
    D.IsLoopless := fun _ hv ↦ hs.ne_of_adj hv rfl

/-- Every value fiber `{x : V | s x = k}` of a semi-Grundy function `s` is independent in `D`. -/
theorem IsSemiGrundy.isIndepSet_fiber {D : Digraph V} {s : V → ℕ} (hs : IsSemiGrundy D s)
    (k : ℕ) : IsIndepSet D {x : V | s x = k} :=
  fun _ hx _ hy hxy ↦ hs.ne_of_adj hxy (hy.trans hx.symm)

/-- Every function `s : V → ℕ` is a semi-Grundy function on the empty digraph `⊥`. -/
theorem isSemiGrundy_bot (s : V → ℕ) : IsSemiGrundy (⊥ : Digraph V) s :=
  ⟨fun _ _ h ↦ False.elim h, fun _ _ h _ ↦ False.elim h⟩

/-- Digraph isomorphisms preserve and reflect semi-Grundy functions under precomposition. -/
theorem Iso.isSemiGrundy_comp_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s : W → ℕ} :
    IsSemiGrundy D (s ∘ φ) ↔ IsSemiGrundy E s := by
  simp only [isSemiGrundy_iff, comp_apply]
  refine ⟨fun ⟨hneq, hlt⟩ ↦ ⟨fun w₁ w₂ hw ↦ ?_, fun w₁ w₂ hw hsw ↦ ?_⟩,
    fun ⟨hneq, hlt⟩ ↦ ⟨fun x y hxy ↦ hneq (φ.map_rel_iff.mpr hxy), fun x y hxy hsxy ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := φ.surjective w₁; obtain ⟨y, rfl⟩ := φ.surjective w₂
    exact hneq (φ.map_rel_iff.mp hw)
  · obtain ⟨x, rfl⟩ := φ.surjective w₁; obtain ⟨y, rfl⟩ := φ.surjective w₂
    obtain ⟨z, hyz, hsz⟩ := hlt (φ.map_rel_iff.mp hw) hsw
    exact ⟨φ z, φ.map_rel_iff.mpr hyz, hsz⟩
  · obtain ⟨w, hyw, hsw⟩ := hlt (φ.map_rel_iff.mpr hxy) hsxy
    obtain ⟨z, rfl⟩ := φ.surjective w; exact ⟨z, φ.map_rel_iff.mp hyw, hsw⟩

/-- Postcomposing a semi-Grundy function with any strictly monotone map `φ : ℕ → ℕ` yields a
semi-Grundy function. -/
theorem IsSemiGrundy.comp_strictMono {D : Digraph V} {s : V → ℕ} (hs : IsSemiGrundy D s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsSemiGrundy D (φ ∘ s) := by
  refine ⟨fun x y hxy ↦ hφ.injective.ne (hs.ne_of_adj hxy), fun x y hxy hlt ↦ ?_⟩
  obtain ⟨z, hyz, hsz⟩ := hs.exists_adj_eq_of_adj_lt hxy (hφ.lt_iff_lt.mp hlt)
  exact ⟨z, hyz, congrArg φ hsz⟩

/-- Shifting a semi-Grundy function by any additive constant `c : ℕ` yields a semi-Grundy
function. -/
theorem IsSemiGrundy.add_const {D : Digraph V} {s : V → ℕ} (hs : IsSemiGrundy D s) (c : ℕ) :
    IsSemiGrundy D (fun x ↦ s x + c) :=
  hs.comp_strictMono fun _ _ h ↦ Nat.add_lt_add_right h c

/-- Every Grundy function on a digraph `D` is a semi-Grundy function on `D`. -/
theorem IsGrundy.isSemiGrundy {D : Digraph V} {g : V → ℕ} (hg : IsGrundy D g) :
    IsSemiGrundy D g :=
  ⟨fun _ _ hxy ↦ hg.ne_of_adj hxy, fun _ _ _ hlt ↦ hg.exists_adj_of_lt hlt⟩

/-- Every finite acyclic digraph admits a semi-Grundy function. -/
theorem IsAcyclic.exists_isSemiGrundy [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    ∃ s : V → ℕ, IsSemiGrundy D s :=
  let ⟨g, hg⟩ := (_root_.Digraph.IsAcyclic.isKernelPerfect hD).exists_isGrundy
  ⟨g, IsGrundy.isSemiGrundy hg⟩

/-- Every finite loopless digraph with transitive adjacency admits a semi-Grundy function. -/
theorem exists_isSemiGrundy_of_isLoopless_isTrans [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (htrans : IsTrans V D.Adj) : ∃ s : V → ℕ, IsSemiGrundy D s :=
  let ⟨g, hg⟩ := exists_isGrundy_of_isLoopless_isTrans hloop htrans; ⟨g, IsGrundy.isSemiGrundy hg⟩

/-- Every finite kernel-perfect digraph admits a semi-Grundy function. -/
theorem IsKernelPerfect.exists_isSemiGrundy [Finite V] {D : Digraph V} (hD : IsKernelPerfect D) :
    ∃ s : V → ℕ, IsSemiGrundy D s :=
  let ⟨g, hg⟩ := hD.exists_isGrundy; ⟨g, IsGrundy.isSemiGrundy hg⟩

/-- Every finite digraph without odd closed directed walks admits a semi-Grundy function. -/
theorem exists_isSemiGrundy_of_hasNoOddCycle [Finite V] {D : Digraph V} (h : HasNoOddCycle D) :
    ∃ s : V → ℕ, IsSemiGrundy D s :=
  let ⟨g, hg⟩ := exists_isGrundy_of_hasNoOddCycle h; ⟨g, IsGrundy.isSemiGrundy hg⟩

/-- On any nonempty vertex type, the minimum-value fiber `{x : V | s x = sInf (Set.range s)}` of a
semi-Grundy function `s` is a semi-kernel of `D`. -/
theorem IsSemiGrundy.isSemiKernel_minFiber [Nonempty V] {D : Digraph V} {s : V → ℕ}
    (hs : IsSemiGrundy D s) : IsSemiKernel D {x : V | s x = sInf (Set.range s)} := by
  refine ⟨Nat.sInf_mem (Set.range_nonempty s), hs.isIndepSet_fiber _, fun x hx z hxz ↦ ?_⟩
  have hle : s x ≤ s z := hx.symm ▸ Nat.sInf_le ⟨z, rfl⟩
  obtain ⟨y, hzy, hsy⟩ :=
    hs.exists_adj_eq_of_adj_lt hxz (lt_of_le_of_ne hle (hs.ne_of_adj hxz).symm)
  exact ⟨y, hsy.trans hx, hzy⟩

/-- Every digraph on a nonempty vertex type admitting a semi-Grundy function possesses a
semi-kernel. -/
theorem IsSemiGrundy.exists_isSemiKernel [Nonempty V] {D : Digraph V} {s : V → ℕ}
    (hs : IsSemiGrundy D s) : ∃ S : Set V, IsSemiKernel D S := ⟨_, hs.isSemiKernel_minFiber⟩

end SemiGrundyBasic

/-! ### 2. Consecutive-from-Zero Semi-Grundy Functions and Order-Rank Normalization -/

section Normalization
variable {V W : Type*}

private lemma csSup_range_eq_of_exists_of_forall_le {α : Type*} {f : α → ℕ} {m : ℕ}
    (hex : ∃ x : α, f x = m) (hle : ∀ x : α, f x ≤ m) : sSup (Set.range f) = m :=
  IsGreatest.csSup_eq ⟨hex, by rintro _ ⟨x, rfl⟩; exact hle x⟩

/-- A semi-Grundy function `s : V → ℕ` on `D` is tight (takes consecutive integer values starting
from `0`) if `0` lies in `Set.range s` and `Set.range s` is downward closed in `ℕ` (for every
`x : V` and `k ≤ s x`, some vertex `y : V` satisfies `s y = k`). -/
@[expose] def IsTightSemiGrundy (D : Digraph V) (s : V → ℕ) : Prop :=
  IsSemiGrundy D s ∧ (∃ x : V, s x = 0) ∧ ∀ ⦃x : V⦄ ⦃k : ℕ⦄, k ≤ s x → ∃ y : V, s y = k

/-- Definitional unfolding of `Papers.arxiv_1901_04845.IsTightSemiGrundy`. -/
lemma isTightSemiGrundy_def (D : Digraph V) (s : V → ℕ) :
    IsTightSemiGrundy D s =
      (IsSemiGrundy D s ∧ (∃ x : V, s x = 0) ∧ ∀ ⦃x : V⦄ ⦃k : ℕ⦄, k ≤ s x → ∃ y : V, s y = k) :=
  rfl

/-- Pointwise characterization of `Papers.arxiv_1901_04845.IsTightSemiGrundy`. -/
@[grind =] theorem isTightSemiGrundy_iff {D : Digraph V} {s : V → ℕ} :
    IsTightSemiGrundy D s ↔
      IsSemiGrundy D s ∧ (∃ x : V, s x = 0) ∧ ∀ ⦃x : V⦄ ⦃k : ℕ⦄, k ≤ s x → ∃ y : V, s y = k :=
  .rfl

/-- Every tight semi-Grundy function is a semi-Grundy function. -/
theorem IsTightSemiGrundy.isSemiGrundy {D : Digraph V} {s : V → ℕ} (hs : IsTightSemiGrundy D s) :
    IsSemiGrundy D s := hs.1

/-- Zero belongs to the range of every tight semi-Grundy function. -/
theorem IsTightSemiGrundy.zero_mem_range {D : Digraph V} {s : V → ℕ}
    (hs : IsTightSemiGrundy D s) : 0 ∈ Set.range s := hs.2.1

/-- Every natural number `k ≤ s x` (`x : V`) is attained by a tight semi-Grundy function `s`. -/
theorem IsTightSemiGrundy.exists_eq_of_le {D : Digraph V} {s : V → ℕ}
    (hs : IsTightSemiGrundy D s) {x : V} {k : ℕ} (hk : k ≤ s x) : ∃ y : V, s y = k :=
  hs.2.2 hk

/-- The zero fiber `{x : V | s x = 0}` of any tight semi-Grundy function `s` is a semi-kernel of
`D`. -/
theorem IsTightSemiGrundy.isSemiKernel_zeroFiber {D : Digraph V} {s : V → ℕ}
    (hs : IsTightSemiGrundy D s) : IsSemiKernel D {x : V | s x = 0} := by
  obtain ⟨x₀, hx₀⟩ := hs.zero_mem_range
  have : Nonempty V := ⟨x₀⟩
  have hmin : sInf (Set.range s) = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨x₀, hx₀⟩)
  simpa only [hmin] using hs.isSemiGrundy.isSemiKernel_minFiber

/-- On a finite vertex type, every natural number `k ≤ sSup (Set.range s)` is attained by a tight
semi-Grundy function `s`. -/
theorem IsTightSemiGrundy.exists_eq_of_le_sSup [Finite V] {D : Digraph V} {s : V → ℕ}
    (hs : IsTightSemiGrundy D s) {k : ℕ} (hk : k ≤ sSup (Set.range s)) : ∃ x : V, s x = k := by
  obtain ⟨x₀, hx₀⟩ := Nat.sSup_mem ⟨0, hs.zero_mem_range⟩ (Set.finite_range s).bddAbove
  exact hs.exists_eq_of_le (hk.trans_eq hx₀.symm)

/-- On a finite vertex type, a map `s : V → ℕ` is a tight semi-Grundy function on `D` if and only
if `s` is a semi-Grundy function on `D` and every `k ≤ sSup (Set.range s)` belongs to
`Set.range s`. -/
theorem isTightSemiGrundy_iff_forall_le_sSup [Finite V] {D : Digraph V} {s : V → ℕ} :
    IsTightSemiGrundy D s ↔
      IsSemiGrundy D s ∧ ∀ ⦃k : ℕ⦄, k ≤ sSup (Set.range s) → ∃ x : V, s x = k :=
  ⟨fun hs ↦ ⟨hs.isSemiGrundy, fun _ hk ↦ hs.exists_eq_of_le_sSup hk⟩,
    fun ⟨hs, hk⟩ ↦ ⟨hs, hk (Nat.zero_le _), fun x _ hle ↦
      hk (hle.trans (le_csSup (Set.finite_range s).bddAbove ⟨x, rfl⟩))⟩⟩

/-- On a finite vertex type, the range of any tight semi-Grundy function `s` equals the contiguous
initial interval `Set.Iic (sSup (Set.range s))`. -/
theorem IsTightSemiGrundy.range_eq_Iic [Finite V] {D : Digraph V} {s : V → ℕ}
    (hs : IsTightSemiGrundy D s) : Set.range s = Set.Iic (sSup (Set.range s)) := by
  have hbdd : BddAbove (Set.range s) := (Set.finite_range s).bddAbove
  ext k; simp only [Set.mem_Iic]
  exact ⟨fun hk ↦ le_csSup hbdd hk, fun hk ↦ hs.exists_eq_of_le_sSup hk⟩

/-- On a finite vertex type, the range of any tight semi-Grundy function `s` equals
`Set.Iic (sSup (Set.range s))` and attains its greatest element at `sSup (Set.range s)`. -/
theorem IsTightSemiGrundy.range_eq_Iic_and_isGreatest_sSup [Finite V]
    {D : Digraph V} {s : V → ℕ} (hs : IsTightSemiGrundy D s) :
    Set.range s = Set.Iic (sSup (Set.range s)) ∧
      IsGreatest (Set.range s) (sSup (Set.range s)) :=
  ⟨hs.range_eq_Iic, Nat.sSup_mem ⟨0, hs.zero_mem_range⟩ (Set.finite_range s).bddAbove,
    fun _ ha ↦ le_csSup (Set.finite_range s).bddAbove ha⟩

/-- Digraph isomorphisms preserve and reflect tight semi-Grundy functions under precomposition. -/
theorem Iso.isTightSemiGrundy_comp_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {s : W → ℕ} : IsTightSemiGrundy D (s ∘ φ) ↔ IsTightSemiGrundy E s := by
  simp only [isTightSemiGrundy_iff, Iso.isSemiGrundy_comp_iff φ, comp_apply]
  refine ⟨fun ⟨hs, ⟨x₀, hx₀⟩, hk⟩ ↦ ⟨hs, ⟨φ x₀, hx₀⟩, fun w _ hle ↦ ?_⟩,
    fun ⟨hs, ⟨w₀, hw₀⟩, hk⟩ ↦ ⟨hs, ?_, fun _ _ hle ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := φ.surjective w; obtain ⟨y, hy⟩ := hk hle; exact ⟨φ y, hy⟩
  · obtain ⟨x₀, rfl⟩ := φ.surjective w₀; exact ⟨x₀, hw₀⟩
  · obtain ⟨w, hw⟩ := hk hle; obtain ⟨y, rfl⟩ := φ.surjective w; exact ⟨y, hw⟩

/-- On a nonempty digraph, every Grundy function is a tight semi-Grundy function. -/
theorem IsGrundy.isTightSemiGrundy [Nonempty V] {D : Digraph V} {g : V → ℕ}
    (hg : IsGrundy D g) : IsTightSemiGrundy D g := by
  have hle : ∀ ⦃x : V⦄ ⦃k : ℕ⦄, k ≤ g x → ∃ y : V, g y = k := fun {x k} hk ↦
    (eq_or_lt_of_le hk).elim (fun h ↦ ⟨x, h.symm⟩) fun hlt ↦
      let ⟨y, _, hy⟩ := hg.exists_adj_of_lt hlt; ⟨y, hy⟩
  exact ⟨IsGrundy.isSemiGrundy hg, hle (Nat.zero_le (g (Classical.arbitrary V))), hle⟩

/-- Order-rank normalization of a function `s' : V → ℕ` on a finite vertex type, mapping `x` to the
number of values strictly smaller than `s' x` in `Set.range s'`. -/
@[expose] noncomputable def normalizeSemiGrundy [Finite V] (s' : V → ℕ) (x : V) : ℕ :=
  ((Set.finite_range s').toFinset.filter (· < s' x)).card

/-- Definitional unfolding of `Papers.arxiv_1901_04845.normalizeSemiGrundy`. -/
lemma normalizeSemiGrundy_def [Finite V] (s' : V → ℕ) (x : V) :
    normalizeSemiGrundy s' x = ((Set.finite_range s').toFinset.filter (· < s' x)).card := rfl

/-- `normalizeSemiGrundy s'` preserves and reflects strict inequalities between values of `s'`. -/
@[simp] theorem normalizeSemiGrundy_lt_iff [Finite V] {s' : V → ℕ} {x y : V} :
    normalizeSemiGrundy s' x < normalizeSemiGrundy s' y ↔ s' x < s' y := by
  let R : Finset ℕ := (Set.finite_range s').toFinset
  change (R.filter (· < s' x)).card < (R.filter (· < s' y)).card ↔ s' x < s' y
  refine ⟨fun hlt ↦ lt_of_not_ge fun hge ↦ not_le_of_gt hlt (Finset.card_le_card ?_), fun hlt ↦
    Finset.card_lt_card ⟨?_, fun hsub ↦ ?_⟩⟩
  · intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, lt_of_lt_of_le hm.2 hge⟩
  · intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, lt_trans hm.2 hlt⟩
  · have hx_mem : s' x ∈ R.filter (· < s' y) :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩, hlt⟩
    exact (lt_irrefl (s' x)) (Finset.mem_filter.mp (hsub hx_mem)).2

/-- `normalizeSemiGrundy s'` preserves and reflects non-strict inequalities between values of `s'`.
-/
@[simp] theorem normalizeSemiGrundy_le_iff [Finite V] {s' : V → ℕ} {x y : V} :
    normalizeSemiGrundy s' x ≤ normalizeSemiGrundy s' y ↔ s' x ≤ s' y := by
  rw [← not_lt, normalizeSemiGrundy_lt_iff, not_lt]

/-- `normalizeSemiGrundy s'` preserves and reflects equality of values of `s'`, inducing the exact
same partition of `V` into level fibers. -/
@[simp] theorem normalizeSemiGrundy_eq_iff [Finite V] {s' : V → ℕ} {x y : V} :
    normalizeSemiGrundy s' x = normalizeSemiGrundy s' y ↔ s' x = s' y := by
  rw [le_antisymm_iff, normalizeSemiGrundy_le_iff, normalizeSemiGrundy_le_iff, ← le_antisymm_iff]

/-- Every level fiber of `normalizeSemiGrundy s'` coincides with the corresponding level fiber of
`s'`. -/
theorem fiber_normalizeSemiGrundy_eq [Finite V] (s' : V → ℕ) (x : V) :
    {y : V | normalizeSemiGrundy s' y = normalizeSemiGrundy s' x} = {y : V | s' y = s' x} := by
  ext y; exact normalizeSemiGrundy_eq_iff

private lemma exists_mem_card_filter_lt_eq :
    ∀ (n : ℕ) (A : Finset ℕ), A.card = n → ∀ ⦃k : ℕ⦄, k < n →
      ∃ m ∈ A, (A.filter (· < m)).card = k := by
  intro n; induction n with
  | zero => intro _ _ _ hk; exact False.elim (Nat.not_lt_zero _ hk)
  | succ n ih =>
    intro A hcard k hk
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let m₀ : ℕ := A.min' hAne
    have hm₀ : m₀ ∈ A := Finset.min'_mem A hAne
    rcases k with _ | k'
    · refine ⟨m₀, hm₀, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha ↦ ?_)⟩
      exact not_lt_of_ge (Finset.min'_le A a ha)
    · let A' : Finset ℕ := A.erase m₀
      have hcard' : A'.card = n := by
        rw [Finset.card_erase_of_mem hm₀, hcard]; rfl
      obtain ⟨m, hmA', hcard_m⟩ := ih A' hcard' (Nat.lt_of_succ_lt_succ hk)
      have hmA : m ∈ A := Finset.mem_of_mem_erase hmA'
      have hm₀_lt : m₀ < m :=
        lt_of_le_of_ne (Finset.min'_le A m hmA) (Finset.ne_of_mem_erase hmA').symm
      have hfilt : A.filter (· < m) = insert m₀ (A'.filter (· < m)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, A']
        refine ⟨fun ⟨haA, halt⟩ ↦ ?_, ?_⟩
        · by_cases ha : a = m₀
          · exact .inl ha
          · exact .inr ⟨⟨ha, haA⟩, halt⟩
        · rintro (rfl | ⟨⟨_, haA⟩, halt⟩)
          · exact ⟨hm₀, hm₀_lt⟩
          · exact ⟨haA, halt⟩
      refine ⟨m, hmA, ?_⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp [A']), hcard_m]

/-- Normalizing any semi-Grundy function `s'` on a finite digraph yields a semi-Grundy function. -/
theorem IsSemiGrundy.isSemiGrundy_normalizeSemiGrundy [Finite V] {D : Digraph V} {s' : V → ℕ}
    (hs' : IsSemiGrundy D s') : IsSemiGrundy D (normalizeSemiGrundy s') := by
  refine ⟨fun x y hxy ↦ normalizeSemiGrundy_eq_iff.not.mpr (hs'.ne_of_adj hxy),
    fun x y hxy hlt ↦ ?_⟩
  obtain ⟨z, hyz, hsz⟩ := hs'.exists_adj_eq_of_adj_lt hxy (normalizeSemiGrundy_lt_iff.mp hlt)
  exact ⟨z, hyz, normalizeSemiGrundy_eq_iff.mpr hsz⟩

/-- On a finite nonempty vertex type, the maximum value `sSup (Set.range (normalizeSemiGrundy s'))`
equals `(Set.finite_range s').toFinset.card - 1`. -/
theorem sSup_range_normalizeSemiGrundy [Finite V] [Nonempty V] (s' : V → ℕ) :
    sSup (Set.range (normalizeSemiGrundy s')) = (Set.finite_range s').toFinset.card - 1 := by
  let R : Finset ℕ := (Set.finite_range s').toFinset
  have hR_pos : 0 < R.card := Finset.card_pos.mpr
    ⟨s' (Classical.arbitrary V), (Set.Finite.mem_toFinset _).mpr ⟨Classical.arbitrary V, rfl⟩⟩
  obtain ⟨m, hmR, hcard_m⟩ :=
    exists_mem_card_filter_lt_eq R.card R rfl (Nat.sub_lt hR_pos zero_lt_one)
  obtain ⟨x₀, rfl⟩ := (Set.Finite.mem_toFinset _).mp hmR
  refine csSup_range_eq_of_exists_of_forall_le ⟨x₀, hcard_m⟩ fun x ↦ ?_
  have hsub : R.filter (· < s' x) ⊆ R.erase (s' x) := fun a ha ↦ by
    obtain ⟨haR, halt⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_erase.mpr ⟨halt.ne, haR⟩
  have hxR : s' x ∈ R := (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩
  calc
    normalizeSemiGrundy s' x ≤ (R.erase (s' x)).card := Finset.card_le_card hsub
    _ = R.card - 1 := Finset.card_erase_of_mem hxR

/-- On a finite nonempty digraph, normalizing any semi-Grundy function `s'` produces a tight
semi-Grundy function taking all consecutive values `0, 1, ..., |range s'| - 1`. -/
theorem IsSemiGrundy.isTightSemiGrundy_normalizeSemiGrundy [Finite V] [Nonempty V]
    {D : Digraph V} {s' : V → ℕ} (hs' : IsSemiGrundy D s') :
    IsTightSemiGrundy D (normalizeSemiGrundy s') := by
  refine isTightSemiGrundy_iff_forall_le_sSup.mpr ⟨hs'.isSemiGrundy_normalizeSemiGrundy,
    fun k hk ↦ ?_⟩
  let R : Finset ℕ := (Set.finite_range s').toFinset
  rw [sSup_range_normalizeSemiGrundy] at hk
  change k ≤ R.card - 1 at hk
  have hR_pos : 0 < R.card := Finset.card_pos.mpr
    ⟨s' (Classical.arbitrary V), (Set.Finite.mem_toFinset _).mpr ⟨Classical.arbitrary V, rfl⟩⟩
  obtain ⟨m, hmR, hcard_m⟩ := exists_mem_card_filter_lt_eq R.card R rfl (k := k) (by omega)
  obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).mp hmR
  exact ⟨x, hcard_m⟩

/-- A finite nonempty digraph admits a tight semi-Grundy function if and only if it admits a
semi-Grundy function. -/
theorem exists_isTightSemiGrundy_iff_exists_isSemiGrundy [Finite V] [Nonempty V]
    {D : Digraph V} :
    (∃ s : V → ℕ, IsTightSemiGrundy D s) ↔ ∃ s' : V → ℕ, IsSemiGrundy D s' :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.isSemiGrundy⟩,
    fun ⟨s', hs'⟩ ↦ ⟨normalizeSemiGrundy s', hs'.isTightSemiGrundy_normalizeSemiGrundy⟩⟩

end Normalization

/-! ### 3. Section 3 Separation and Counterexample Witnesses -/

section SeparationWitnesses

/-- The cyclic `3`-tournament `cycTournamentFinThree` on `Fin 3` admits no semi-Grundy function. -/
theorem not_exists_isSemiGrundy_cycTournamentFinThree :
    ¬ ∃ s : Fin 3 → ℕ, IsSemiGrundy cycTournamentFinThree s :=
  fun ⟨_, hs⟩ ↦ not_exists_isSemiKernel_cycTournamentFinThree hs.exists_isSemiKernel

/-- There exists a finite nonempty oriented digraph (`directedCycleZModFour`) admitting two
distinct tight semi-Grundy functions. -/
theorem exists_digraph_two_distinct_isSemiGrundy :
    ∃ (D : Digraph (ZMod 4)) (s₁ s₂ : ZMod 4 → ℕ),
      D.IsOriented ∧ IsTightSemiGrundy D s₁ ∧ IsTightSemiGrundy D s₂ ∧ s₁ ≠ s₂ := by
  obtain ⟨hg₁, hg₂, hne⟩ := exists_two_distinct_isGrundy_directedCycleZModFour
  refine ⟨directedCycleZModFour, _, _, ?_, IsGrundy.isTightSemiGrundy hg₁,
    IsGrundy.isTightSemiGrundy hg₂, hne⟩
  intro u v huv hvu
  rw [directedCycleZModFour_adj] at huv hvu
  have htwo : (2 : ZMod 4) = 0 := by
    have hu : u + (2 : ZMod 4) = u := by
      calc
        u + 2 = u + 1 + 1 := by ring
        _ = v + 1 := by rw [← huv]
        _ = u := hvu.symm
    simpa using congrArg (-u + ·) hu
  exact absurd htwo (by decide)

/-- Six-vertex oriented digraph (`0 → 1`, `0 → 2`, `1 → 3`, `2 → 4`, `4 → 5`, `5 → 0`) admitting a
Grundy function of maximum `2` and a tight semi-Grundy function of strictly smaller maximum `1`. -/
@[expose] def semiGrundyExGrundyGt : Digraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 0)

/-- Definitional unfolding of `Papers.arxiv_1901_04845.semiGrundyExGrundyGt`. -/
lemma semiGrundyExGrundyGt_def :
    semiGrundyExGrundyGt =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 0)⟩ := rfl

/-- Adjacency characterization in `semiGrundyExGrundyGt`. -/
@[simp, grind =] theorem semiGrundyExGrundyGt_adj (u v : Fin 6) :
    semiGrundyExGrundyGt.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 0) := .rfl

/-- There exists a finite nonempty oriented digraph admitting a Grundy function `f` and a tight
semi-Grundy function `s` whose maximum value is strictly smaller than that of `f`. -/
theorem exists_digraph_isGrundy_and_isTightSemiGrundy_sSup_lt :
    ∃ (D : Digraph (Fin 6)) (f s : Fin 6 → ℕ),
      D.IsOriented ∧ IsGrundy D f ∧ IsTightSemiGrundy D s ∧
        sSup (Set.range s) < sSup (Set.range f) := by
  let f : Fin 6 → ℕ := ![2, 1, 0, 0, 1, 0]
  let s : Fin 6 → ℕ := ![0, 1, 1, 0, 0, 1]
  have horient : semiGrundyExGrundyGt.IsOriented := fun u v huv hvu ↦ by
    rw [semiGrundyExGrundyGt_adj] at huv hvu; revert huv hvu; fin_cases u <;> fin_cases v <;> decide
  have hf : IsGrundy semiGrundyExGrundyGt f := by
    rw [isGrundy_iff]; refine ⟨?_, fun x k hk ↦ ?_⟩
    · intro x y hxy; rw [semiGrundyExGrundyGt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        <;> decide
    · fin_cases x
      · change k < 2 at hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        exacts [⟨2, by simp, rfl⟩, ⟨1, by simp, rfl⟩]
      · change k < 1 at hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact ⟨3, by simp, rfl⟩
      · exact False.elim (Nat.not_lt_zero k hk)
      · exact False.elim (Nat.not_lt_zero k hk)
      · change k < 1 at hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact ⟨5, by simp, rfl⟩
      · exact False.elim (Nat.not_lt_zero k hk)
  have hs_semi : IsSemiGrundy semiGrundyExGrundyGt s := by
    refine ⟨?_, ?_⟩
    · intro x y hxy; rw [semiGrundyExGrundyGt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        <;> decide
    · intro x y hxy hlt; rw [semiGrundyExGrundyGt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨3, by simp, rfl⟩, ⟨4, by simp, rfl⟩, False.elim (Nat.not_lt_zero _ hlt),
        False.elim (Nat.not_lt_zero _ hlt), ⟨0, by simp, rfl⟩, False.elim (Nat.not_lt_zero _ hlt)]
  have hs_sup : sSup (Set.range s) = 1 :=
    csSup_range_eq_of_exists_of_forall_le ⟨1, rfl⟩ fun x ↦ by fin_cases x <;> decide
  have hf_sup : sSup (Set.range f) = 2 :=
    csSup_range_eq_of_exists_of_forall_le ⟨0, rfl⟩ fun x ↦ by fin_cases x <;> decide
  have hs : IsTightSemiGrundy semiGrundyExGrundyGt s :=
    isTightSemiGrundy_iff_forall_le_sSup.mpr ⟨hs_semi, fun k hk ↦ by
      rw [hs_sup] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  exact ⟨semiGrundyExGrundyGt, f, s, horient, hf, hs, by omega⟩

/-- Three-vertex oriented digraph (`0 → 1`, `2 → 1`) admitting a Grundy function of maximum `1`
and a tight semi-Grundy function of strictly larger maximum `2`. -/
@[expose] def semiGrundyExGrundyLt : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)

/-- Definitional unfolding of `Papers.arxiv_1901_04845.semiGrundyExGrundyLt`. -/
lemma semiGrundyExGrundyLt_def :
    semiGrundyExGrundyLt = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization in `semiGrundyExGrundyLt`. -/
@[simp, grind =] theorem semiGrundyExGrundyLt_adj (u v : Fin 3) :
    semiGrundyExGrundyLt.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := .rfl

/-- There exists a finite nonempty oriented digraph admitting a Grundy function `f` and a tight
semi-Grundy function `s` whose maximum value is strictly larger than that of `f`. -/
theorem exists_digraph_isGrundy_and_isTightSemiGrundy_sSup_gt :
    ∃ (D : Digraph (Fin 3)) (f s : Fin 3 → ℕ),
      D.IsOriented ∧ IsGrundy D f ∧ IsTightSemiGrundy D s ∧
        sSup (Set.range f) < sSup (Set.range s) := by
  let f : Fin 3 → ℕ := ![1, 0, 1]
  let s : Fin 3 → ℕ := ![1, 0, 2]
  have horient : semiGrundyExGrundyLt.IsOriented := fun u v huv hvu ↦ by
    rw [semiGrundyExGrundyLt_adj] at huv hvu; revert huv hvu; fin_cases u <;> fin_cases v <;> decide
  have hf : IsGrundy semiGrundyExGrundyLt f := by
    rw [isGrundy_iff]; refine ⟨?_, fun x k hk ↦ ?_⟩
    · intro x y hxy; rw [semiGrundyExGrundyLt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · fin_cases x
      · change k < 1 at hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact ⟨1, by simp, rfl⟩
      · exact False.elim (Nat.not_lt_zero k hk)
      · change k < 1 at hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact ⟨1, by simp, rfl⟩
  have hs_semi : IsSemiGrundy semiGrundyExGrundyLt s := by
    refine ⟨?_, ?_⟩
    · intro x y hxy; rw [semiGrundyExGrundyLt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro x y hxy hlt; rw [semiGrundyExGrundyLt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact False.elim (Nat.not_lt_zero _ hlt)
  have hf_sup : sSup (Set.range f) = 1 :=
    csSup_range_eq_of_exists_of_forall_le ⟨0, rfl⟩ fun x ↦ by fin_cases x <;> decide
  have hs_sup : sSup (Set.range s) = 2 :=
    csSup_range_eq_of_exists_of_forall_le ⟨2, rfl⟩ fun x ↦ by fin_cases x <;> decide
  have hs : IsTightSemiGrundy semiGrundyExGrundyLt s :=
    isTightSemiGrundy_iff_forall_le_sSup.mpr ⟨hs_semi, fun k hk ↦ by
      rw [hs_sup] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]⟩
  exact ⟨semiGrundyExGrundyLt, f, s, horient, hf, hs, by omega⟩

/-- Five-vertex oriented weakly connected digraph (`1 → 2`, `2 → 3`, `3 → 1`, `4 → 1`, `4 → 0`)
possessing the semi-kernel `{0}` while admitting no semi-Grundy function. -/
@[expose] def semiGrundyExNoSemiGrundy : Digraph (Fin 5) where
  Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 0)

/-- Definitional unfolding of `Papers.arxiv_1901_04845.semiGrundyExNoSemiGrundy`. -/
lemma semiGrundyExNoSemiGrundy_def :
    semiGrundyExNoSemiGrundy =
      ⟨fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
        (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 0)⟩ := rfl

/-- Adjacency characterization in `semiGrundyExNoSemiGrundy`. -/
@[simp, grind =] theorem semiGrundyExNoSemiGrundy_adj (u v : Fin 5) :
    semiGrundyExNoSemiGrundy.Adj u v ↔
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
        (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 0) := .rfl

/-- Having a semi-kernel does not imply having a semi-Grundy function on finite nonempty oriented
digraphs. -/
theorem exists_digraph_isSemiKernel_and_not_exists_isSemiGrundy :
    ∃ (D : Digraph (Fin 5)) (S : Set (Fin 5)),
      D.IsOriented ∧ IsSemiKernel D S ∧ ¬ ∃ s : Fin 5 → ℕ, IsSemiGrundy D s := by
  have horient : semiGrundyExNoSemiGrundy.IsOriented := fun u v huv hvu ↦ by
    rw [semiGrundyExNoSemiGrundy_adj] at huv hvu; revert huv hvu; fin_cases u <;> fin_cases v <;>
      decide
  have hsink : semiGrundyExNoSemiGrundy.IsSink 0 := fun y hy ↦ by
    rw [semiGrundyExNoSemiGrundy_adj] at hy; revert hy; fin_cases y <;> decide
  refine ⟨semiGrundyExNoSemiGrundy, {0}, horient, isSemiKernel_singleton_of_isSink hsink, ?_⟩
  rintro ⟨s, hs⟩
  let ι : Fin 3 → Fin 5 := ![1, 2, 3]
  have hadj_map : ∀ {u v : Fin 3}, cycTournamentFinThree.Adj u v →
      semiGrundyExNoSemiGrundy.Adj (ι u) (ι v) := fun {u v} huv ↦ by
    rw [cycTournamentFinThree_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ι]
  refine not_exists_isSemiGrundy_cycTournamentFinThree
    ⟨s ∘ ι, fun u v huv ↦ hs.ne_of_adj (hadj_map huv), fun u v huv hlt ↦ ?_⟩
  obtain ⟨z, hyz, hsz⟩ := hs.exists_adj_eq_of_adj_lt (hadj_map huv) hlt
  rw [cycTournamentFinThree_adj] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hz : z = 3 := by
      rw [semiGrundyExNoSemiGrundy_adj] at hyz; revert hyz; fin_cases z <;> decide
    subst hz; exact ⟨2, by simp, hsz⟩
  · have hz : z = 1 := by
      rw [semiGrundyExNoSemiGrundy_adj] at hyz; revert hyz; fin_cases z <;> decide
    subst hz; exact ⟨0, by simp, hsz⟩
  · have hz : z = 2 := by
      rw [semiGrundyExNoSemiGrundy_adj] at hyz; revert hyz; fin_cases z <;> decide
    subst hz; exact ⟨1, by simp, hsz⟩

/-- Five-vertex oriented weakly connected digraph (`1 → 0`, `2 → 3`, `3 → 4`, `4 → 2`, `2 → 1`)
admitting the tight semi-Grundy function `![0, 1, 3, 2, 1]` while possessing neither a kernel nor
a Grundy function, and containing an induced `3`-cycle `{2, 3, 4}` with no semi-Grundy function. -/
@[expose] def semiGrundyExNoKernel : Digraph (Fin 5) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
    (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Definitional unfolding of `Papers.arxiv_1901_04845.semiGrundyExNoKernel`. -/
lemma semiGrundyExNoKernel_def :
    semiGrundyExNoKernel =
      ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
        (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization in `semiGrundyExNoKernel`. -/
@[simp, grind =] theorem semiGrundyExNoKernel_adj (u v : Fin 5) :
    semiGrundyExNoKernel.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
        (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := .rfl

/-- `semiGrundyExNoKernel` is an oriented (asymmetric) digraph. -/
theorem isOriented_semiGrundyExNoKernel : semiGrundyExNoKernel.IsOriented := fun u v huv hvu ↦ by
  rw [semiGrundyExNoKernel_adj] at huv hvu; revert huv hvu; fin_cases u <;> fin_cases v <;> decide

/-- The map `![0, 1, 3, 2, 1]` is a tight semi-Grundy function on `semiGrundyExNoKernel`. -/
theorem isTightSemiGrundy_semiGrundyExNoKernel :
    IsTightSemiGrundy semiGrundyExNoKernel ![0, 1, 3, 2, 1] := by
  let s : Fin 5 → ℕ := ![0, 1, 3, 2, 1]
  have hs_semi : IsSemiGrundy semiGrundyExNoKernel s := by
    refine ⟨?_, ?_⟩
    · intro x y hxy; rw [semiGrundyExNoKernel_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro x y hxy hlt; rw [semiGrundyExNoKernel_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (Nat.not_lt_zero _ hlt)
      · exact False.elim (by change 3 < 2 at hlt; omega)
      · exact False.elim (by change 2 < 1 at hlt; omega)
      · exact ⟨1, by simp, rfl⟩
      · exact False.elim (by change 3 < 1 at hlt; omega)
  have hs_sup : sSup (Set.range s) = 3 :=
    csSup_range_eq_of_exists_of_forall_le ⟨2, rfl⟩ fun x ↦ by fin_cases x <;> decide
  refine isTightSemiGrundy_iff_forall_le_sSup.mpr ⟨hs_semi, fun k hk ↦ ?_⟩
  rw [hs_sup] at hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]

/-- `semiGrundyExNoKernel` possesses no kernel. -/
theorem not_exists_isKernelSet_semiGrundyExNoKernel :
    ¬ ∃ N : Set (Fin 5), IsKernelSet semiGrundyExNoKernel N := by
  rintro ⟨N, hN⟩
  have h0 : (0 : Fin 5) ∈ N := by
    by_contra h0; obtain ⟨y, _, h0y⟩ := hN.exists_adj_of_notMem h0
    rw [semiGrundyExNoKernel_adj] at h0y; revert h0y; fin_cases y <;> decide
  have h1 : (1 : Fin 5) ∉ N := fun h1 ↦ hN.isIndepSet h1 h0 (by simp)
  by_cases h2 : (2 : Fin 5) ∈ N
  · have h3 : (3 : Fin 5) ∉ N := fun h3 ↦ hN.isIndepSet h2 h3 (by simp)
    have h4 : (4 : Fin 5) ∉ N := fun h4 ↦ hN.isIndepSet h4 h2 (by simp)
    obtain ⟨y, hyN, h3y⟩ := hN.exists_adj_of_notMem h3
    have hy4 : y = 4 := by rw [semiGrundyExNoKernel_adj] at h3y; revert h3y; fin_cases y <;> decide
    exact h4 (hy4 ▸ hyN)
  · obtain ⟨y, hyN, h2y⟩ := hN.exists_adj_of_notMem h2
    have hy13 : y = 1 ∨ y = 3 := by
      rw [semiGrundyExNoKernel_adj] at h2y; revert h2y; fin_cases y <;> decide
    have h3 : (3 : Fin 5) ∈ N := hy13.elim (fun h ↦ False.elim (h1 (h ▸ hyN))) fun h ↦ h ▸ hyN
    have h4 : (4 : Fin 5) ∉ N := fun h4 ↦ hN.isIndepSet h3 h4 (by simp)
    obtain ⟨z, hzN, h4z⟩ := hN.exists_adj_of_notMem h4
    have hz2 : z = 2 := by rw [semiGrundyExNoKernel_adj] at h4z; revert h4z; fin_cases z <;> decide
    exact h2 (hz2 ▸ hzN)

/-- `semiGrundyExNoKernel` possesses no Grundy function. -/
theorem not_exists_isGrundy_semiGrundyExNoKernel :
    ¬ ∃ g : Fin 5 → ℕ, IsGrundy semiGrundyExNoKernel g :=
  fun ⟨_, hg⟩ ↦ not_exists_isKernelSet_semiGrundyExNoKernel ⟨_, hg.isKernelSet_zeroFiber⟩

/-- There exists a finite nonempty oriented digraph admitting a tight semi-Grundy function while
possessing no Grundy function. -/
theorem exists_digraph_isTightSemiGrundy_and_not_exists_isGrundy :
    ∃ (D : Digraph (Fin 5)) (s : Fin 5 → ℕ),
      D.IsOriented ∧ IsTightSemiGrundy D s ∧ ¬ ∃ g : Fin 5 → ℕ, IsGrundy D g :=
  ⟨semiGrundyExNoKernel, ![0, 1, 3, 2, 1], isOriented_semiGrundyExNoKernel,
    isTightSemiGrundy_semiGrundyExNoKernel, not_exists_isGrundy_semiGrundyExNoKernel⟩

/-- There exists a finite nonempty oriented digraph admitting a tight semi-Grundy function while
possessing no kernel. -/
theorem exists_digraph_isTightSemiGrundy_and_not_exists_isKernelSet :
    ∃ (D : Digraph (Fin 5)) (s : Fin 5 → ℕ),
      D.IsOriented ∧ IsTightSemiGrundy D s ∧ ¬ ∃ N : Set (Fin 5), IsKernelSet D N :=
  ⟨semiGrundyExNoKernel, ![0, 1, 3, 2, 1], isOriented_semiGrundyExNoKernel,
    isTightSemiGrundy_semiGrundyExNoKernel, not_exists_isKernelSet_semiGrundyExNoKernel⟩

/-- Admitting a semi-Grundy function is not hereditary on induced subdigraphs: there exists a
finite nonempty oriented digraph with a tight semi-Grundy function containing a nonempty induced
subdigraph with no semi-Grundy function. -/
theorem exists_digraph_isTightSemiGrundy_and_induce_not_exists_isSemiGrundy :
    ∃ (D : Digraph (Fin 5)) (s : Fin 5 → ℕ) (X : Set (Fin 5)),
      D.IsOriented ∧ IsTightSemiGrundy D s ∧ X.Nonempty ∧
        ¬ ∃ s' : X → ℕ, IsSemiGrundy (D.induce X) s' := by
  let X : Set (Fin 5) := {x : Fin 5 | 2 ≤ x.val}
  refine ⟨semiGrundyExNoKernel, ![0, 1, 3, 2, 1], X, isOriented_semiGrundyExNoKernel,
    isTightSemiGrundy_semiGrundyExNoKernel, ⟨2, by decide⟩, ?_⟩
  let φ : cycTournamentFinThree.Iso (semiGrundyExNoKernel.induce X) :=
    { toFun := fun i ↦ ⟨⟨i.val + 2, by omega⟩, by dsimp [X]; omega⟩
      invFun := fun x ↦ ⟨x.1.val - 2, by have := x.2; dsimp [X] at this; omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun x ↦ by have := x.2; dsimp [X] at this; ext; dsimp; omega
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_fn_mk, induce_adj, semiGrundyExNoKernel_adj, cycTournamentFinThree_adj]
        fin_cases a <;> fin_cases b <;> decide }
  rintro ⟨s', hs'⟩
  exact not_exists_isSemiGrundy_cycTournamentFinThree
    ⟨s' ∘ φ, (Iso.isSemiGrundy_comp_iff φ).mpr hs'⟩

end SeparationWitnesses

/-! ### 4. Iterative Semi-Kernel Peeling for Hereditarily Semi-Kerneled Digraphs -/

section SemiKernelPeeling
variable {V : Type*}

/-- Every finite digraph whose nonempty induced subdigraphs all possess semi-kernels admits a
semi-Grundy function constructed by iterative semi-kernel peeling. -/
theorem exists_isSemiGrundy_of_forall_induce_exists_isSemiKernel [Finite V] {D : Digraph V}
    (h : ∀ X : Set V, X.Nonempty → ∃ S : Set X, IsSemiKernel (D.induce X) S) :
    ∃ s : V → ℕ, IsSemiGrundy D s := by
  classical
  let chooseSemiKer : Set V → Set V := fun X ↦
    if hX : X.Nonempty then Subtype.val '' (h X hX).choose else ∅
  have hsk_sub : ∀ X : Set V, chooseSemiKer X ⊆ X := by
    intro X; by_cases hX : X.Nonempty
    · simp only [chooseSemiKer, hX, ↓reduceDIte]; rintro _ ⟨x, -, rfl⟩; exact x.2
    · simp [chooseSemiKer, hX]
  have hsk_ind : ∀ X : Set V, IsIndepSet D (chooseSemiKer X) := by
    intro X; by_cases hX : X.Nonempty
    · simp only [chooseSemiKer, hX, ↓reduceDIte]
      exact isIndepSet_induce_iff.mp (h X hX).choose_spec.isIndepSet
    · simp [chooseSemiKer, hX]
  have hsk_abs : ∀ (X : Set V) ⦃x y : V⦄, x ∈ chooseSemiKer X → y ∈ X → D.Adj x y →
      ∃ z ∈ chooseSemiKer X, D.Adj y z := by
    intro X x y hx hyX hxy
    have hX : X.Nonempty := ⟨y, hyX⟩
    simp only [chooseSemiKer, hX, ↓reduceDIte] at hx ⊢
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨z₀, hz₀, hyz₀⟩ :=
      (h X hX).choose_spec.exists_adj_of_adj hx₀ (z := ⟨y, hyX⟩) (induce_adj.mpr hxy)
    exact ⟨z₀.1, ⟨z₀, hz₀, rfl⟩, induce_adj.mp hyz₀⟩
  have hsk_ne : ∀ {X : Set V}, X.Nonempty → (chooseSemiKer X).Nonempty := fun {X} hX ↦ by
    simp only [chooseSemiKer, hX, ↓reduceDIte]
    exact (h X hX).choose_spec.nonempty.image Subtype.val
  let rem : ℕ → Set V := Nat.rec Set.univ fun _ R ↦ R \ chooseSemiKer R
  let layer : ℕ → Set V := fun n ↦ chooseSemiKer (rem n)
  have hrem_zero : rem 0 = Set.univ := rfl
  have hrem_succ : ∀ n : ℕ, rem (n + 1) = rem n \ layer n := fun _ ↦ rfl
  have hrem_anti : Antitone rem := antitone_nat_of_succ_le fun _ ↦ Set.sdiff_subset
  have hlayer_disj : ∀ {i j : ℕ}, i ≠ j → Disjoint (layer i) (layer j) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (layer i) (layer j) := fun {i j} hij ↦
      Set.disjoint_left.mpr fun _ hxi hxj ↦
        (hrem_anti (Nat.succ_le_of_lt hij) (hsk_sub (rem j) hxj)).2 hxi
    exact fun {i j} hne ↦ (lt_or_gt_of_ne hne).elim hlt fun hgt ↦ (hlt hgt).symm
  have hrem_card : ∀ n : ℕ, rem n = ∅ ∨ (rem n).ncard + n ≤ (Set.univ : Set V).ncard := by
    intro n; induction n with
    | zero => exact .inr (by rw [hrem_zero, Nat.add_zero])
    | succ n ih =>
      rcases ih with hemp | hle
      · exact .inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          rw [hrem_succ, hemp] at hx; exact hx.1)
      · rcases (rem n).eq_empty_or_nonempty with hemp | hne
        · exact .inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            rw [hrem_succ, hemp] at hx; exact hx.1)
        · obtain ⟨w, hw⟩ := hsk_ne hne
          have hssub : rem (n + 1) ⊂ rem n :=
            ⟨Set.sdiff_subset, fun hsub ↦ (hsub (hsk_sub (rem n) hw)).2 hw⟩
          have hlt_c : (rem (n + 1)).ncard < (rem n).ncard :=
            Set.ncard_lt_ncard hssub (Set.finite_univ.subset (Set.subset_univ (rem n)))
          exact .inr (by omega)
  have hrem_empty : rem ((Set.univ : Set V).ncard + 1) = ∅ :=
    (hrem_card ((Set.univ : Set V).ncard + 1)).resolve_right (by omega)
  have hex_lt : ∀ (m : ℕ) (x : V), x ∉ rem m → ∃ i : ℕ, x ∈ layer i := by
    intro m; induction m with
    | zero => intro x hx; exact False.elim (hx (Set.mem_univ x))
    | succ m ih =>
      intro x hxm1
      rcases Classical.em (x ∈ rem m) with hxm | hxm
      · rw [hrem_succ] at hxm1
        exact ⟨m, Classical.byContradiction fun hxL ↦ hxm1 ⟨hxm, hxL⟩⟩
      · exact ih x hxm
  have hex_layer : ∀ x : V, ∃ i : ℕ, x ∈ layer i := fun x ↦
    hex_lt ((Set.univ : Set V).ncard + 1) x (by rw [hrem_empty]; exact Set.notMem_empty x)
  let s : V → ℕ := fun x ↦ (hex_layer x).choose
  have hs_mem : ∀ x : V, x ∈ layer (s x) := fun x ↦ (hex_layer x).choose_spec
  have hs_eq_of_mem : ∀ {x : V} {k : ℕ}, x ∈ layer k → s x = k := fun {x k} hxk ↦
    Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (hlayer_disj hne) (hs_mem x) hxk
  refine ⟨s, fun x y hxy heq ↦ hsk_ind (rem (s x)) (hs_mem x) (heq ▸ hs_mem y) hxy,
    fun x y hxy hlt ↦ ?_⟩
  have hy_rem : y ∈ rem (s x) :=
    hrem_anti (le_of_lt hlt) (hsk_sub (rem (s y)) (hs_mem y))
  obtain ⟨z, hz, hyz⟩ := hsk_abs (rem (s x)) (hs_mem x) hy_rem hxy
  exact ⟨z, hyz, hs_eq_of_mem hz⟩

/-- Every finite nonempty digraph whose nonempty induced subdigraphs all possess semi-kernels
admits a tight semi-Grundy function. -/
theorem exists_isTightSemiGrundy_of_forall_induce_exists_isSemiKernel [Finite V] [Nonempty V]
    {D : Digraph V} (h : ∀ X : Set V, X.Nonempty → ∃ S : Set X, IsSemiKernel (D.induce X) S) :
    ∃ s : V → ℕ, IsTightSemiGrundy D s := by
  obtain ⟨s', hs'⟩ := exists_isSemiGrundy_of_forall_induce_exists_isSemiKernel h
  exact ⟨normalizeSemiGrundy s', hs'.isTightSemiGrundy_normalizeSemiGrundy⟩

end SemiKernelPeeling

/-! ### 5. Additive Semi-Grundy Functions on Binary and Finite-Indexed Cartesian Sums -/

section CartesianSums
variable {V₁ V₂ : Type*}

/-- If `s₁` and `s₂` are semi-Grundy functions on `D₁` and `D₂`, then the ordinary coordinatewise
sum `(x₁, x₂) ↦ s₁ x₁ + s₂ x₂` is a semi-Grundy function on `cartesianSum D₁ D₂`. -/
theorem IsSemiGrundy.cartesianSum {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {s₁ : V₁ → ℕ} {s₂ : V₂ → ℕ} (h₁ : IsSemiGrundy D₁ s₁) (h₂ : IsSemiGrundy D₂ s₂) :
    IsSemiGrundy (_root_.Digraph.cartesianSum D₁ D₂) (fun p ↦ s₁ p.1 + s₂ p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ (⟨hadj₁, rfl⟩ | ⟨rfl, hadj₂⟩) heq
    · exact h₁.ne_of_adj hadj₁ (Nat.add_right_cancel heq)
    · exact h₂.ne_of_adj hadj₂ (Nat.add_left_cancel heq)
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ (⟨hadj₁, rfl⟩ | ⟨rfl, hadj₂⟩) hlt
    · obtain ⟨z₁, hyz₁, hsz₁⟩ :=
        h₁.exists_adj_eq_of_adj_lt hadj₁ (Nat.lt_of_add_lt_add_right hlt)
      exact ⟨(z₁, x₂), .inl ⟨hyz₁, rfl⟩, by dsimp; rw [hsz₁]⟩
    · obtain ⟨z₂, hyz₂, hsz₂⟩ :=
        h₂.exists_adj_eq_of_adj_lt hadj₂ (Nat.lt_of_add_lt_add_left hlt)
      exact ⟨(x₁, z₂), .inr ⟨rfl, hyz₂⟩, by dsimp; rw [hsz₂]⟩

/-- On finite nonempty vertex types, the maximum value of `(x₁, x₂) ↦ s₁ x₁ + s₂ x₂` on `V₁ × V₂`
is `sSup (Set.range s₁) + sSup (Set.range s₂)`. -/
theorem sSup_range_add_cartesianSum [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    (s₁ : V₁ → ℕ) (s₂ : V₂ → ℕ) :
    sSup (Set.range (fun p : V₁ × V₂ ↦ s₁ p.1 + s₂ p.2)) =
      sSup (Set.range s₁) + sSup (Set.range s₂) := by
  have hbdd₁ : BddAbove (Set.range s₁) := (Set.finite_range s₁).bddAbove
  have hbdd₂ : BddAbove (Set.range s₂) := (Set.finite_range s₂).bddAbove
  obtain ⟨x₁, hx₁⟩ := Nat.sSup_mem (Set.range_nonempty s₁) hbdd₁
  obtain ⟨x₂, hx₂⟩ := Nat.sSup_mem (Set.range_nonempty s₂) hbdd₂
  exact csSup_range_eq_of_exists_of_forall_le ⟨(x₁, x₂), by dsimp; rw [hx₁, hx₂]⟩
    fun p ↦ add_le_add (le_csSup hbdd₁ ⟨p.1, rfl⟩) (le_csSup hbdd₂ ⟨p.2, rfl⟩)

/-- Coordinatewise addition preserves tight semi-Grundy functions across binary Cartesian sums. -/
theorem IsTightSemiGrundy.cartesianSum {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {s₁ : V₁ → ℕ} {s₂ : V₂ → ℕ} (h₁ : IsTightSemiGrundy D₁ s₁) (h₂ : IsTightSemiGrundy D₂ s₂) :
    IsTightSemiGrundy (_root_.Digraph.cartesianSum D₁ D₂) (fun p ↦ s₁ p.1 + s₂ p.2) := by
  obtain ⟨z₁, hz₁⟩ := h₁.zero_mem_range; obtain ⟨z₂, hz₂⟩ := h₂.zero_mem_range
  refine ⟨h₁.isSemiGrundy.cartesianSum h₂.isSemiGrundy, ⟨(z₁, z₂), by dsimp; omega⟩,
    fun ⟨x₁, x₂⟩ k hk ↦ ?_⟩
  change k ≤ s₁ x₁ + s₂ x₂ at hk
  by_cases hk₁ : k ≤ s₁ x₁
  · obtain ⟨y₁, hy₁⟩ := h₁.exists_eq_of_le hk₁; exact ⟨(y₁, z₂), by dsimp; omega⟩
  · obtain ⟨y₂, hy₂⟩ := h₂.exists_eq_of_le (x := x₂) (k := k - s₁ x₁) (by omega)
    exact ⟨(x₁, y₂), by dsimp; omega⟩

/-- For a `[Fintype ι]`-indexed family of digraphs `D i` with semi-Grundy functions `s i`, the
coordinatewise sum `x ↦ ∑ i : ι, s i (x i)` is a semi-Grundy function on `piCartesianSum D`. -/
theorem IsSemiGrundy.piCartesianSum {ι : Type*} [Fintype ι] {W : ι → Type*}
    {D : ∀ i : ι, Digraph (W i)} {s : ∀ i : ι, W i → ℕ}
    (hs : ∀ i : ι, IsSemiGrundy (D i) (s i)) :
    IsSemiGrundy (_root_.Digraph.piCartesianSum D) (fun x ↦ ∑ i : ι, s i (x i)) := by
  classical
  have hsplit : ∀ (x y : ∀ i, W i) (i₀ : ι), (∀ j, j ≠ i₀ → y j = x j) →
      ∑ i : ι, s i (y i) = s i₀ (y i₀) + ∑ j ∈ Finset.univ.erase i₀, s j (x j) := by
    intro x y i₀ hrest
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ s i (y i)) (Finset.mem_univ i₀)]
    exact congrArg (s i₀ (y i₀) + ·)
      (Finset.sum_congr rfl fun j hj ↦ by rw [hrest j (Finset.ne_of_mem_erase hj)])
  refine ⟨fun x y hxy heq ↦ ?_, fun x y hxy hlt ↦ ?_⟩
  · obtain ⟨i₀, hi₀, hrest⟩ := (piCartesianSum_adj D x y).mp hxy
    have hx := hsplit x x i₀ (fun _ _ ↦ rfl); have hy := hsplit x y i₀ hrest
    exact (hs i₀).ne_of_adj hi₀ (Nat.add_right_cancel (hy.symm.trans (heq.trans hx)))
  · obtain ⟨i₀, hi₀, hrest⟩ := (piCartesianSum_adj D x y).mp hxy
    have hx := hsplit x x i₀ (fun _ _ ↦ rfl); have hy := hsplit x y i₀ hrest
    have hlt_i₀ : s i₀ (x i₀) < s i₀ (y i₀) := by
      dsimp only at hlt; rw [hx, hy] at hlt; exact Nat.lt_of_add_lt_add_right hlt
    obtain ⟨w, hyw, hsw⟩ := (hs i₀).exists_adj_eq_of_adj_lt hi₀ hlt_i₀
    let z : ∀ i : ι, W i := Function.update y i₀ w
    have hz_rest : ∀ j, j ≠ i₀ → z j = x j := fun j hj ↦ by
      simp only [z, Function.update_of_ne hj, hrest j hj]
    refine ⟨z, (piCartesianSum_adj D y z).mpr
      ⟨i₀, by simpa only [z, Function.update_self] using hyw,
        fun j hj ↦ Function.update_of_ne hj w y⟩, ?_⟩
    dsimp only; rw [hsplit x z i₀ hz_rest, hx]; simp only [z, Function.update_self, hsw]

/-- On finite nonempty factor vertex types, the maximum value of `x ↦ ∑ i : ι, s i (x i)` over
`∀ i : ι, W i` equals `∑ i : ι, sSup (Set.range (s i))`. -/
theorem sSup_range_sum_piCartesianSum {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] (s : ∀ i : ι, W i → ℕ) :
    sSup (Set.range (fun x : ∀ i, W i ↦ ∑ i : ι, s i (x i))) =
      ∑ i : ι, sSup (Set.range (s i)) := by
  have hmax : ∀ i : ι, ∃ w : W i, s i w = sSup (Set.range (s i)) := fun i ↦
    Nat.sSup_mem (Set.range_nonempty (s i)) (Set.finite_range (s i)).bddAbove
  refine csSup_range_eq_of_exists_of_forall_le ⟨fun i ↦ (hmax i).choose, ?_⟩ fun x ↦ ?_
  · exact Finset.sum_congr rfl fun i _ ↦ (hmax i).choose_spec
  · exact Finset.sum_le_sum fun i _ ↦ le_csSup (Set.finite_range (s i)).bddAbove ⟨x i, rfl⟩

/-- Coordinatewise summation preserves tight semi-Grundy functions across `[Fintype ι]`-indexed
Cartesian sums. -/
theorem IsTightSemiGrundy.piCartesianSum {ι : Type*} [Fintype ι] {W : ι → Type*}
    {D : ∀ i : ι, Digraph (W i)} {s : ∀ i : ι, W i → ℕ}
    (hs : ∀ i : ι, IsTightSemiGrundy (D i) (s i)) :
    IsTightSemiGrundy (_root_.Digraph.piCartesianSum D) (fun x ↦ ∑ i : ι, s i (x i)) := by
  classical
  let z : ∀ i, W i := fun i ↦ (hs i).zero_mem_range.choose
  have hz : ∀ i, s i (z i) = 0 := fun i ↦ (hs i).zero_mem_range.choose_spec
  refine ⟨IsSemiGrundy.piCartesianSum (fun i ↦ (hs i).isSemiGrundy),
    ⟨z, Finset.sum_eq_zero fun i _ ↦ hz i⟩, fun x₀ k hk ↦ ?_⟩
  suffices hsub : ∀ (A : Finset ι) ⦃m : ℕ⦄, m ≤ ∑ i ∈ A, s i (x₀ i) →
      ∃ x : ∀ i, W i, ∑ i ∈ A, s i (x i) = m from hsub Finset.univ hk
  intro A; refine Finset.induction_on A ?_ ?_
  · intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; exact ⟨x₀, rfl⟩
  · intro a B haB ih m hm; rw [Finset.sum_insert haB] at hm
    have hupd : ∀ (xB : ∀ i, W i) (wa : W a),
        ∑ j ∈ B, s j (Function.update xB a wa j) = ∑ j ∈ B, s j (xB j) := fun xB wa ↦
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (fun h : j = a ↦ haB (h ▸ hj))]
    by_cases hma : m ≤ s a (x₀ a)
    · obtain ⟨wa, hwa⟩ := (hs a).exists_eq_of_le hma; obtain ⟨xB, hxB⟩ := ih (Nat.zero_le _)
      exact ⟨Function.update xB a wa, by
        rw [Finset.sum_insert haB, Function.update_self, hwa, hupd xB wa, hxB, Nat.add_zero]⟩
    · obtain ⟨xB, hxB⟩ := ih (m := m - s a (x₀ a)) (by omega)
      exact ⟨Function.update xB a (x₀ a), by
        rw [Finset.sum_insert haB, Function.update_self, hupd xB (x₀ a), hxB]; omega⟩

/-- For a `[Finite ι]`-indexed family of digraphs `D i` with semi-Grundy functions `s i`, the
coordinatewise finite sum `x ↦ ∑ᶠ i : ι, s i (x i)` is a semi-Grundy function on
`piCartesianSum D`. -/
theorem IsSemiGrundy.piCartesianSum_finsum {ι : Type*} [Finite ι] {W : ι → Type*}
    {D : ∀ i : ι, Digraph (W i)} {s : ∀ i : ι, W i → ℕ}
    (hs : ∀ i : ι, IsSemiGrundy (D i) (s i)) :
    IsSemiGrundy (_root_.Digraph.piCartesianSum D) (fun x ↦ ∑ᶠ i : ι, s i (x i)) := by
  cases nonempty_fintype ι
  have hfun : (fun x : ∀ i, W i ↦ ∑ᶠ i : ι, s i (x i)) = fun x ↦ ∑ i : ι, s i (x i) := by
    ext x; exact finsum_eq_sum_of_fintype _
  rw [hfun]; exact IsSemiGrundy.piCartesianSum hs

/-- On a `[Finite ι]`-indexed family of finite nonempty factor vertex types, the maximum value of
`x ↦ ∑ᶠ i : ι, s i (x i)` equals `∑ᶠ i : ι, sSup (Set.range (s i))`. -/
theorem sSup_range_finsum_piCartesianSum {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] (s : ∀ i : ι, W i → ℕ) :
    sSup (Set.range (fun x : ∀ i, W i ↦ ∑ᶠ i : ι, s i (x i))) =
      ∑ᶠ i : ι, sSup (Set.range (s i)) := by
  cases nonempty_fintype ι
  have hfun : (fun x : ∀ i, W i ↦ ∑ᶠ i : ι, s i (x i)) = fun x ↦ ∑ i : ι, s i (x i) := by
    ext x; exact finsum_eq_sum_of_fintype _
  rw [hfun, finsum_eq_sum_of_fintype _, sSup_range_sum_piCartesianSum]

/-- Coordinatewise `finsum` preserves tight semi-Grundy functions across `[Finite ι]`-indexed
Cartesian sums. -/
theorem IsTightSemiGrundy.piCartesianSum_finsum {ι : Type*} [Finite ι] {W : ι → Type*}
    {D : ∀ i : ι, Digraph (W i)} {s : ∀ i : ι, W i → ℕ}
    (hs : ∀ i : ι, IsTightSemiGrundy (D i) (s i)) :
    IsTightSemiGrundy (_root_.Digraph.piCartesianSum D) (fun x ↦ ∑ᶠ i : ι, s i (x i)) := by
  cases nonempty_fintype ι
  have hfun : (fun x : ∀ i, W i ↦ ∑ᶠ i : ι, s i (x i)) = fun x ↦ ∑ i : ι, s i (x i) := by
    ext x; exact finsum_eq_sum_of_fintype _
  rw [hfun]; exact IsTightSemiGrundy.piCartesianSum hs

/-- For a `Fin n`-indexed family of digraphs `D i` with semi-Grundy functions `s i`, the
coordinatewise sum `x ↦ ∑ i : Fin n, s i (x i)` is a semi-Grundy function on `piCartesianSum D`.
-/
theorem IsSemiGrundy.piCartesianSum_fin {n : ℕ} {W : Fin n → Type*}
    {D : ∀ i : Fin n, Digraph (W i)} {s : ∀ i : Fin n, W i → ℕ}
    (hs : ∀ i : Fin n, IsSemiGrundy (D i) (s i)) :
    IsSemiGrundy (_root_.Digraph.piCartesianSum D) (fun x ↦ ∑ i : Fin n, s i (x i)) :=
  IsSemiGrundy.piCartesianSum hs

/-- On `Fin n`-indexed finite nonempty factor vertex types, the maximum value of
`x ↦ ∑ i : Fin n, s i (x i)` equals `∑ i : Fin n, sSup (Set.range (s i))`. -/
theorem sSup_range_sum_piCartesianSum_fin {n : ℕ} {W : Fin n → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] (s : ∀ i : Fin n, W i → ℕ) :
    sSup (Set.range (fun x : ∀ i, W i ↦ ∑ i : Fin n, s i (x i))) =
      ∑ i : Fin n, sSup (Set.range (s i)) :=
  sSup_range_sum_piCartesianSum s

/-- Coordinatewise summation preserves tight semi-Grundy functions across `Fin n`-indexed Cartesian
sums. -/
theorem IsTightSemiGrundy.piCartesianSum_fin {n : ℕ} {W : Fin n → Type*}
    {D : ∀ i : Fin n, Digraph (W i)} {s : ∀ i : Fin n, W i → ℕ}
    (hs : ∀ i : Fin n, IsTightSemiGrundy (D i) (s i)) :
    IsTightSemiGrundy (_root_.Digraph.piCartesianSum D) (fun x ↦ ∑ i : Fin n, s i (x i)) :=
  IsTightSemiGrundy.piCartesianSum hs

end CartesianSums

end Papers.arxiv_1901_04845
