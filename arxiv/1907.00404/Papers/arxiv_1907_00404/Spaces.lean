module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Dubrovin, "Topological linear
   spaces of formal linear sums and continuous linear operators", arXiv:1907.00404 (v1),
   https://arxiv.org/abs/1907.00404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00404.Filters
public import Mathlib.RingTheory.HahnSeries.Addition
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Bases

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Algebra.Constructions

/-!
# Spaces of G-Zero Functions and Linear Topologies

Formalization of Section 3 of Nikolay Dubrovin, "Topological linear spaces of formal linear
sums and continuous linear operators" (`arXiv:1907.00404v1`):

- Zero sets `zeroSet` (`𝒵(f)`), left/right submodules `functSubmodule` /
  `functRightSubmodule` (`K{𝔊}` and `{𝔊}K`), and filter-lattice identities
  (`functSubmodule_sup`, `functSubmodule_inf`, `functSubmodule_anti`).
- Submodules `uSubmodule` / `uRightSubmodule` (`U(A, 𝔊)`), `FunctSpace G K 𝔊`,
  `uSubspace` / `uRightSubspace`, and linear equivalences with submodules of `G → K`.
- Linear topology `T(𝔊)` via `AddGroupFilterBasis` and `ModuleFilterBasis` (left and right),
  the corresponding topology `filterMapTopology` on `G → K`, Hausdorffness, completeness for
  balanced filters (`completeSpace_of_isBalanced`), and density of finitely supported functions
  when `𝔊 ≤ Filter.cofinite` (`dense_finsupp_of_le_cofinite`).
- Examples: discrete topology for `Filter.cofinite`, Tychonoff product topology for `⊥`,
  non-first-countability for `coAcc ℚ` (and separability for countable `K`), and the
  `coDcc` / `HahnSeries` equivalence (including `ℤ` Laurent-series cutoffs).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_00404

open Filter TopologicalSpace
open scoped Topology

/-! ### Zero sets and submodules of `𝔊`-zero functions -/

/-- The zero set `𝒵(f) = {g : G | f g = 0}` of a function `f : G → K`. -/
def zeroSet {G K : Type*} [Zero K] (f : G → K) : Set G := {g : G | f g = 0}

/-- Function-level unfolding of `zeroSet`. -/
theorem zeroSet_def {G K : Type*} [Zero K] :
    (zeroSet : (G → K) → Set G) = fun f ↦ {g : G | f g = 0} := by rfl

/-- Membership in `zeroSet f`. -/
@[simp] theorem mem_zeroSet_iff {G K : Type*} [Zero K] {f : G → K} {g : G} :
    g ∈ zeroSet f ↔ f g = 0 := Iff.rfl

/-- The complement of `zeroSet f` equals `Function.support f`. -/
theorem zeroSet_compl_eq_support {G K : Type*} [Zero K] (f : G → K) :
    (zeroSet f)ᶜ = Function.support f := by ext g; simp

/-- The zero set of a sum contains the intersection of the zero sets. -/
theorem zeroSet_add_superset {G K : Type*} [AddZeroClass K] (f h : G → K) :
    zeroSet f ∩ zeroSet h ⊆ zeroSet (f + h) := by
  rintro g ⟨hf, hh⟩
  simp only [mem_zeroSet_iff, Pi.add_apply] at hf hh ⊢; rw [hf, hh, add_zero]

/-- Left scalar multiplication by a nonzero element of a division ring preserves `zeroSet`. -/
theorem zeroSet_smul_left {G K : Type*} [DivisionRing K] {k : K} (hk : k ≠ 0) (f : G → K) :
    zeroSet (fun g ↦ k * f g) = zeroSet f := by
  ext g; simp only [mem_zeroSet_iff, mul_eq_zero, hk, false_or]

/-- Right scalar multiplication by a nonzero element of a division ring preserves `zeroSet`. -/
theorem zeroSet_smul_right {G K : Type*} [DivisionRing K] {k : K} (hk : k ≠ 0) (f : G → K) :
    zeroSet (fun g ↦ f g * k) = zeroSet f := by
  ext g; simp only [mem_zeroSet_iff, mul_eq_zero, hk, or_false]

/-- The zero set of the zero function is `Set.univ`. -/
@[simp] theorem zeroSet_zero {G K : Type*} [Zero K] :
    zeroSet (0 : G → K) = Set.univ := by ext g; simp

/-- Left `K`-submodule `K{𝔊}` of functions `G → K` whose zero set belongs to `𝔊`. -/
def functSubmodule (G K : Type*) [Ring K] (𝔊 : Filter G) : Submodule K (G → K) where
  carrier := {f : G → K | zeroSet f ∈ 𝔊}
  zero_mem' := by simp
  add_mem' {f h} hf hh := Filter.mem_of_superset (Filter.inter_mem hf hh) (zeroSet_add_superset f h)
  smul_mem' k f hf := Filter.mem_of_superset hf fun g hg ↦ by
    simp only [mem_zeroSet_iff, Pi.smul_apply, smul_eq_mul] at hg ⊢; rw [hg, mul_zero]

/-- Membership in `functSubmodule G K 𝔊`. -/
@[simp] theorem mem_functSubmodule_iff {G K : Type*} [Ring K] {𝔊 : Filter G} {f : G → K} :
    f ∈ functSubmodule G K 𝔊 ↔ zeroSet f ∈ 𝔊 := Iff.rfl

/-- Right `K`-submodule `{𝔊}K` (`Kᵐᵒᵖ`-submodule of `G → K`) of `𝔊`-zero functions. -/
def functRightSubmodule (G K : Type*) [Ring K] (𝔊 : Filter G) :
    Submodule Kᵐᵒᵖ (G → K) where
  carrier := {f : G → K | zeroSet f ∈ 𝔊}
  zero_mem' := by simp
  add_mem' {f h} hf hh := Filter.mem_of_superset (Filter.inter_mem hf hh) (zeroSet_add_superset f h)
  smul_mem' k f hf := Filter.mem_of_superset hf fun g hg ↦ by
    simp only [mem_zeroSet_iff, Pi.smul_apply, MulOpposite.smul_eq_mul_unop] at hg ⊢
    rw [hg, zero_mul]

/-- Membership in `functRightSubmodule G K 𝔊`. -/
@[simp] theorem mem_functRightSubmodule_iff {G K : Type*} [Ring K] {𝔊 : Filter G} {f : G → K} :
    f ∈ functRightSubmodule G K 𝔊 ↔ zeroSet f ∈ 𝔊 := Iff.rfl

private theorem functSubmodule_sup_carrier {G K : Type*} [Ring K] (𝔊₁ 𝔊₂ : Filter G)
    (f : G → K) : zeroSet f ∈ 𝔊₁ ⊔ 𝔊₂ ↔ zeroSet f ∈ 𝔊₁ ∧ zeroSet f ∈ 𝔊₂ := Filter.mem_sup

/-- Intersection of filters corresponds to intersection of left submodules. -/
theorem functSubmodule_sup {G K : Type*} [Ring K] (𝔊₁ 𝔊₂ : Filter G) :
    functSubmodule G K (𝔊₁ ⊔ 𝔊₂) = functSubmodule G K 𝔊₁ ⊓ functSubmodule G K 𝔊₂ := by
  ext f; simp only [Submodule.mem_inf, mem_functSubmodule_iff, functSubmodule_sup_carrier]

/-- Intersection of filters corresponds to intersection of right submodules. -/
theorem functRightSubmodule_sup {G K : Type*} [Ring K] (𝔊₁ 𝔊₂ : Filter G) :
    functRightSubmodule G K (𝔊₁ ⊔ 𝔊₂) =
      functRightSubmodule G K 𝔊₁ ⊓ functRightSubmodule G K 𝔊₂ := by
  ext f; simp only [Submodule.mem_inf, mem_functRightSubmodule_iff, functSubmodule_sup_carrier]

private theorem funct_inf_decomp {G K : Type*} [Ring K] {𝔊₁ 𝔊₂ : Filter G} {f : G → K}
    (hf : zeroSet f ∈ 𝔊₁ ⊓ 𝔊₂) :
    ∃ h₁ h₂ : G → K, zeroSet h₁ ∈ 𝔊₁ ∧ zeroSet h₂ ∈ 𝔊₂ ∧ h₁ + h₂ = f := by
  classical
  rcases Filter.mem_inf_iff.mp hf with ⟨A₁, hA₁, A₂, hA₂, hsub⟩
  refine ⟨fun g ↦ if g ∈ A₁ then 0 else f g, fun g ↦ if g ∈ A₁ \ A₂ then f g else 0,
    Filter.mem_of_superset hA₁ fun g hg ↦ by simp [hg],
    Filter.mem_of_superset hA₂ fun g hg ↦ by simp [hg], ?_⟩
  ext g; simp only [Pi.add_apply]
  by_cases hg₁ : g ∈ A₁
  · by_cases hg₂ : g ∈ A₂
    · have hfg : g ∈ zeroSet f := hsub.symm ▸ Set.mem_inter hg₁ hg₂
      simp only [mem_zeroSet_iff] at hfg; simp [hg₁, hg₂, hfg]
    · simp [hg₁, hg₂]
  · simp [hg₁]

/-- Join of filters corresponds to sum of left submodules. -/
theorem functSubmodule_inf {G K : Type*} [Ring K] (𝔊₁ 𝔊₂ : Filter G) :
    functSubmodule G K (𝔊₁ ⊓ 𝔊₂) = functSubmodule G K 𝔊₁ ⊔ functSubmodule G K 𝔊₂ := by
  refine le_antisymm (fun f hf ↦ ?_)
    (sup_le (fun _ hf ↦ Filter.mem_inf_of_left hf) (fun _ hf ↦ Filter.mem_inf_of_right hf))
  rcases funct_inf_decomp hf with ⟨h₁, h₂, hh₁, hh₂, rfl⟩
  exact Submodule.add_mem_sup (mem_functSubmodule_iff.mpr hh₁) (mem_functSubmodule_iff.mpr hh₂)

/-- Join of filters corresponds to sum of right submodules. -/
theorem functRightSubmodule_inf {G K : Type*} [Ring K] (𝔊₁ 𝔊₂ : Filter G) :
    functRightSubmodule G K (𝔊₁ ⊓ 𝔊₂) =
      functRightSubmodule G K 𝔊₁ ⊔ functRightSubmodule G K 𝔊₂ := by
  refine le_antisymm (fun f hf ↦ ?_)
    (sup_le (fun _ hf ↦ Filter.mem_inf_of_left hf) (fun _ hf ↦ Filter.mem_inf_of_right hf))
  rcases funct_inf_decomp hf with ⟨h₁, h₂, hh₁, hh₂, rfl⟩
  exact Submodule.add_mem_sup
    (mem_functRightSubmodule_iff.mpr hh₁) (mem_functRightSubmodule_iff.mpr hh₂)

/-- Inclusion of filters (`𝔊₂ ≤ 𝔊₁`, i.e., `𝔊₁ ⊆ 𝔊₂`) induces inclusion of left submodules. -/
theorem functSubmodule_anti {G K : Type*} [Ring K] {𝔊₁ 𝔊₂ : Filter G} (h : 𝔊₂ ≤ 𝔊₁) :
    functSubmodule G K 𝔊₁ ≤ functSubmodule G K 𝔊₂ := fun _ hf ↦ h hf

/-- Inclusion of filters induces inclusion of right submodules. -/
theorem functRightSubmodule_anti {G K : Type*} [Ring K] {𝔊₁ 𝔊₂ : Filter G} (h : 𝔊₂ ≤ 𝔊₁) :
    functRightSubmodule G K 𝔊₁ ≤ functRightSubmodule G K 𝔊₂ := fun _ hf ↦ h hf

/-- Left submodule `U(A, 𝔊)` of `𝔊`-zero functions supported inside `A`. -/
def uSubmodule {G : Type*} (K : Type*) [Ring K] (A : Set G) (𝔊 : Filter G) :
    Submodule K (G → K) where
  carrier := {f : G → K | zeroSet f ∈ 𝔊 ∧ Aᶜ ⊆ zeroSet f}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {f h} hf hh :=
    ⟨Filter.mem_of_superset (Filter.inter_mem hf.1 hh.1) (zeroSet_add_superset f h),
      (Set.subset_inter hf.2 hh.2).trans (zeroSet_add_superset f h)⟩
  smul_mem' k f hf :=
    ⟨Filter.mem_of_superset hf.1 fun g hg ↦ by
        simp only [mem_zeroSet_iff, Pi.smul_apply, smul_eq_mul] at hg ⊢; rw [hg, mul_zero],
      fun g hg ↦ by
        simp only [mem_zeroSet_iff, Pi.smul_apply, smul_eq_mul]
        rw [mem_zeroSet_iff.mp (hf.2 hg), mul_zero]⟩

/-- Membership in `uSubmodule K A 𝔊`. -/
@[simp] theorem mem_uSubmodule_iff {G K : Type*} [Ring K] {A : Set G} {𝔊 : Filter G}
    {f : G → K} : f ∈ uSubmodule K A 𝔊 ↔ zeroSet f ∈ 𝔊 ∧ Aᶜ ⊆ zeroSet f := Iff.rfl

/-- Right submodule `U(A, 𝔊)` of `𝔊`-zero functions supported inside `A`. -/
def uRightSubmodule {G : Type*} (K : Type*) [Ring K] (A : Set G) (𝔊 : Filter G) :
    Submodule Kᵐᵒᵖ (G → K) where
  carrier := {f : G → K | zeroSet f ∈ 𝔊 ∧ Aᶜ ⊆ zeroSet f}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {f h} hf hh :=
    ⟨Filter.mem_of_superset (Filter.inter_mem hf.1 hh.1) (zeroSet_add_superset f h),
      (Set.subset_inter hf.2 hh.2).trans (zeroSet_add_superset f h)⟩
  smul_mem' k f hf :=
    ⟨Filter.mem_of_superset hf.1 fun g hg ↦ by
        simp only [mem_zeroSet_iff, Pi.smul_apply, MulOpposite.smul_eq_mul_unop] at hg ⊢
        rw [hg, zero_mul],
      fun g hg ↦ by
        simp only [mem_zeroSet_iff, Pi.smul_apply, MulOpposite.smul_eq_mul_unop]
        rw [mem_zeroSet_iff.mp (hf.2 hg), zero_mul]⟩

/-- Membership in `uRightSubmodule K A 𝔊`. -/
@[simp] theorem mem_uRightSubmodule_iff {G K : Type*} [Ring K] {A : Set G} {𝔊 : Filter G}
    {f : G → K} : f ∈ uRightSubmodule K A 𝔊 ↔ zeroSet f ∈ 𝔊 ∧ Aᶜ ⊆ zeroSet f := Iff.rfl

/-- `U(A, 𝔊)` is a left submodule of `K{𝔊}`. -/
theorem uSubmodule_le_functSubmodule {G K : Type*} [Ring K] (A : Set G) (𝔊 : Filter G) :
    uSubmodule K A 𝔊 ≤ functSubmodule G K 𝔊 := fun _ hf ↦ hf.1

/-- `U(A, 𝔊)` is a right submodule of `{𝔊}K`. -/
theorem uRightSubmodule_le_functRightSubmodule {G K : Type*} [Ring K] (A : Set G)
    (𝔊 : Filter G) :
    uRightSubmodule K A 𝔊 ≤ functRightSubmodule G K 𝔊 := fun _ hf ↦ hf.1

/-- Intersection of `uSubmodule`s corresponds to intersection of support sets. -/
theorem uSubmodule_inter {G K : Type*} [Ring K] (A₁ A₂ : Set G) (𝔊 : Filter G) :
    uSubmodule K (A₁ ∩ A₂) 𝔊 = uSubmodule K A₁ 𝔊 ⊓ uSubmodule K A₂ 𝔊 := by
  ext f; simp only [mem_uSubmodule_iff, Submodule.mem_inf, Set.compl_inter, Set.union_subset_iff]
  tauto

/-- Intersection of `uRightSubmodule`s corresponds to intersection of support sets. -/
theorem uRightSubmodule_inter {G K : Type*} [Ring K] (A₁ A₂ : Set G) (𝔊 : Filter G) :
    uRightSubmodule K (A₁ ∩ A₂) 𝔊 = uRightSubmodule K A₁ 𝔊 ⊓ uRightSubmodule K A₂ 𝔊 := by
  ext f
  simp only [mem_uRightSubmodule_iff, Submodule.mem_inf, Set.compl_inter, Set.union_subset_iff]
  tauto

/-! ### Bundled space `FunctSpace G K 𝔊` -/

/-- The bundled space `Funct(𝔊)` of functions `G → K` whose zero set belongs to `𝔊`. -/
structure FunctSpace (G K : Type*) [Zero K] (𝔊 : Filter G) where
  /-- Underlying function `G → K`. -/
  toFun : G → K
  /-- Witness that the zero set belongs to `𝔊`. -/
  zeroSet_mem' : zeroSet toFun ∈ 𝔊

instance instFunLikeFunctSpace {G K : Type*} [Zero K] {𝔊 : Filter G} :
    FunLike (FunctSpace G K 𝔊) G K where
  coe f := f.toFun
  coe_injective := by rintro ⟨f, hf⟩ ⟨g, hg⟩ h; congr

/-- Extensionality for `FunctSpace`. -/
@[ext] theorem FunctSpace.ext {G K : Type*} [Zero K] {𝔊 : Filter G}
    {f h : FunctSpace G K 𝔊} (heq : ∀ g, f g = h g) : f = h := DFunLike.ext f h heq

/-- Simplification of coercion of `FunctSpace.mk`. -/
@[simp] theorem FunctSpace.coe_mk {G K : Type*} [Zero K] {𝔊 : Filter G} (f : G → K)
    (hf : zeroSet f ∈ 𝔊) : ((⟨f, hf⟩ : FunctSpace G K 𝔊) : G → K) = f := by rfl

/-- `FunctSpace.toFun` agrees with function coercion. -/
@[simp] theorem FunctSpace.toFun_eq_coe {G K : Type*} [Zero K] {𝔊 : Filter G}
    (f : FunctSpace G K 𝔊) : f.toFun = f := by rfl

/-- Coercion from `FunctSpace G K 𝔊` to `G → K` is injective. -/
theorem FunctSpace.coe_injective {G K : Type*} [Zero K] {𝔊 : Filter G} :
    Function.Injective (fun f : FunctSpace G K 𝔊 ↦ (f : G → K)) := DFunLike.coe_injective

/-- The zero set of every element of `FunctSpace G K 𝔊` lies in `𝔊`. -/
theorem FunctSpace.zeroSet_mem {G K : Type*} [Zero K] {𝔊 : Filter G}
    (f : FunctSpace G K 𝔊) : zeroSet (f : G → K) ∈ 𝔊 := f.zeroSet_mem'

section FunctSpaceAlgebra

variable {G K : Type*} {𝔊 : Filter G}

instance instZeroFunctSpace [Zero K] : Zero (FunctSpace G K 𝔊) := ⟨⟨0, by simp⟩⟩
instance instInhabitedFunctSpace [Zero K] : Inhabited (FunctSpace G K 𝔊) := ⟨0⟩

/-- Pointwise evaluation of `0 : FunctSpace G K 𝔊`. -/
@[simp] theorem FunctSpace.zero_apply [Zero K] (g : G) :
    ((0 : FunctSpace G K 𝔊) : G → K) g = 0 := by rfl

/-- Coercion of `0 : FunctSpace G K 𝔊` to `G → K`. -/
theorem FunctSpace.coe_zero [Zero K] : ((0 : FunctSpace G K 𝔊) : G → K) = 0 := by rfl

instance instAddFunctSpace [AddZeroClass K] : Add (FunctSpace G K 𝔊) where
  add f h := ⟨(f : G → K) + (h : G → K),
    Filter.mem_of_superset (Filter.inter_mem f.zeroSet_mem h.zeroSet_mem)
      (zeroSet_add_superset f h)⟩

/-- Pointwise evaluation of addition in `FunctSpace G K 𝔊`. -/
@[simp] theorem FunctSpace.add_apply [AddZeroClass K] (f h : FunctSpace G K 𝔊) (g : G) :
    (f + h) g = f g + h g := by rfl

/-- Coercion of addition in `FunctSpace G K 𝔊` to `G → K`. -/
theorem FunctSpace.coe_add [AddZeroClass K] (f h : FunctSpace G K 𝔊) :
    ((f + h : FunctSpace G K 𝔊) : G → K) = (f : G → K) + (h : G → K) := by rfl

instance instNegFunctSpace [AddGroup K] : Neg (FunctSpace G K 𝔊) where
  neg f := ⟨-(f : G → K), Filter.mem_of_superset f.zeroSet_mem fun g hg ↦ by
    simp only [mem_zeroSet_iff, Pi.neg_apply, neg_eq_zero]; exact hg⟩

/-- Pointwise evaluation of negation in `FunctSpace G K 𝔊`. -/
@[simp] theorem FunctSpace.neg_apply [AddGroup K] (f : FunctSpace G K 𝔊) (g : G) :
    (-f) g = -f g := by rfl

/-- Coercion of negation in `FunctSpace G K 𝔊` to `G → K`. -/
theorem FunctSpace.coe_neg [AddGroup K] (f : FunctSpace G K 𝔊) :
    ((-f : FunctSpace G K 𝔊) : G → K) = -(f : G → K) := by rfl

instance instSubFunctSpace [AddGroup K] : Sub (FunctSpace G K 𝔊) where
  sub f h := ⟨(f : G → K) - (h : G → K),
    Filter.mem_of_superset (Filter.inter_mem f.zeroSet_mem h.zeroSet_mem) fun g ⟨hf, hh⟩ ↦ by
      simp only [mem_zeroSet_iff, Pi.sub_apply] at hf hh ⊢; rw [hf, hh, sub_zero]⟩

/-- Pointwise evaluation of subtraction in `FunctSpace G K 𝔊`. -/
@[simp] theorem FunctSpace.sub_apply [AddGroup K] (f h : FunctSpace G K 𝔊) (g : G) :
    (f - h) g = f g - h g := by rfl

/-- Coercion of subtraction in `FunctSpace G K 𝔊` to `G → K`. -/
theorem FunctSpace.coe_sub [AddGroup K] (f h : FunctSpace G K 𝔊) :
    ((f - h : FunctSpace G K 𝔊) : G → K) = (f : G → K) - (h : G → K) := by rfl

instance instSMulNatFunctSpace [AddMonoid K] : SMul ℕ (FunctSpace G K 𝔊) where
  smul n f := ⟨n • (f : G → K), Filter.mem_of_superset f.zeroSet_mem fun g hg ↦ by
    simp only [mem_zeroSet_iff, Pi.smul_apply] at hg ⊢; rw [hg, smul_zero]⟩

instance instSMulIntFunctSpace [AddGroup K] : SMul ℤ (FunctSpace G K 𝔊) where
  smul n f := ⟨n • (f : G → K), Filter.mem_of_superset f.zeroSet_mem fun g hg ↦ by
    simp only [mem_zeroSet_iff, Pi.smul_apply] at hg ⊢; rw [hg, smul_zero]⟩

instance instAddCommGroupFunctSpace [AddCommGroup K] : AddCommGroup (FunctSpace G K 𝔊) :=
  FunctSpace.coe_injective.addCommGroup _ FunctSpace.coe_zero FunctSpace.coe_add
    FunctSpace.coe_neg FunctSpace.coe_sub (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instSMulFunctSpace [Ring K] : SMul K (FunctSpace G K 𝔊) where
  smul k f := ⟨k • (f : G → K), Filter.mem_of_superset f.zeroSet_mem fun g hg ↦ by
    simp only [mem_zeroSet_iff, Pi.smul_apply, smul_eq_mul] at hg ⊢; rw [hg, mul_zero]⟩

/-- Pointwise evaluation of left scalar multiplication on `FunctSpace G K 𝔊`. -/
@[simp] theorem FunctSpace.smul_apply [Ring K] (k : K) (f : FunctSpace G K 𝔊) (g : G) :
    (k • f) g = k * f g := by rfl

/-- Coercion of left scalar multiplication on `FunctSpace G K 𝔊`. -/
theorem FunctSpace.coe_smul [Ring K] (k : K) (f : FunctSpace G K 𝔊) :
    ((k • f : FunctSpace G K 𝔊) : G → K) = k • (f : G → K) := by rfl

instance instSMulOpFunctSpace [Ring K] : SMul Kᵐᵒᵖ (FunctSpace G K 𝔊) where
  smul k f := ⟨k • (f : G → K), Filter.mem_of_superset f.zeroSet_mem fun g hg ↦ by
    simp only [mem_zeroSet_iff, Pi.smul_apply, MulOpposite.smul_eq_mul_unop] at hg ⊢
    rw [hg, zero_mul]⟩

/-- Pointwise evaluation of right scalar multiplication on `FunctSpace G K 𝔊`. -/
@[simp] theorem FunctSpace.op_smul_apply [Ring K] (k : Kᵐᵒᵖ) (f : FunctSpace G K 𝔊) (g : G) :
    (k • f) g = f g * k.unop := by rfl

/-- Coercion of right scalar multiplication on `FunctSpace G K 𝔊`. -/
theorem FunctSpace.coe_op_smul [Ring K] (k : Kᵐᵒᵖ) (f : FunctSpace G K 𝔊) :
    ((k • f : FunctSpace G K 𝔊) : G → K) = k • (f : G → K) := by rfl

instance instModuleFunctSpace [Ring K] : Module K (FunctSpace G K 𝔊) :=
  FunctSpace.coe_injective.module K
    { toFun := fun f ↦ (f : G → K), map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    FunctSpace.coe_smul

instance instModuleOpFunctSpace [Ring K] : Module Kᵐᵒᵖ (FunctSpace G K 𝔊) :=
  FunctSpace.coe_injective.module Kᵐᵒᵖ
    { toFun := fun f ↦ (f : G → K), map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    FunctSpace.coe_op_smul

instance instSMulCommClassFunctSpace [Ring K] : SMulCommClass K Kᵐᵒᵖ (FunctSpace G K 𝔊) :=
  ⟨fun k₁ k₂ f ↦ by ext g; simp [mul_assoc]⟩

/-- Left submodule `U(A)` inside `FunctSpace G K 𝔊`. -/
def uSubspace {G K : Type*} [Ring K] {𝔊 : Filter G} (A : Set G) :
    Submodule K (FunctSpace G K 𝔊) where
  carrier := {f : FunctSpace G K 𝔊 | Aᶜ ⊆ zeroSet f}
  zero_mem' g _ := by simp
  add_mem' {f h} hf hh := (Set.subset_inter hf hh).trans (zeroSet_add_superset f h)
  smul_mem' k f hf g hg := by
    simp only [mem_zeroSet_iff, FunctSpace.smul_apply]
    rw [mem_zeroSet_iff.mp (hf hg), mul_zero]

/-- Membership in `uSubspace A`. -/
@[simp] theorem mem_uSubspace_iff {G K : Type*} [Ring K] {𝔊 : Filter G} {A : Set G}
    {f : FunctSpace G K 𝔊} : f ∈ uSubspace A ↔ Aᶜ ⊆ zeroSet f := Iff.rfl

/-- Right submodule `U(A)` inside `FunctSpace G K 𝔊`. -/
def uRightSubspace {G K : Type*} [Ring K] {𝔊 : Filter G} (A : Set G) :
    Submodule Kᵐᵒᵖ (FunctSpace G K 𝔊) where
  carrier := {f : FunctSpace G K 𝔊 | Aᶜ ⊆ zeroSet f}
  zero_mem' g _ := by simp
  add_mem' {f h} hf hh := (Set.subset_inter hf hh).trans (zeroSet_add_superset f h)
  smul_mem' k f hf g hg := by
    simp only [mem_zeroSet_iff, FunctSpace.op_smul_apply]
    rw [mem_zeroSet_iff.mp (hf hg), zero_mul]

/-- Membership in `uRightSubspace A`. -/
@[simp] theorem mem_uRightSubspace_iff {G K : Type*} [Ring K] {𝔊 : Filter G} {A : Set G}
    {f : FunctSpace G K 𝔊} : f ∈ uRightSubspace A ↔ Aᶜ ⊆ zeroSet f := Iff.rfl

/-- Intersection of `uSubspace`s corresponds to intersection of support sets. -/
theorem uSubspace_inter {G K : Type*} [Ring K] {𝔊 : Filter G} (A₁ A₂ : Set G) :
    (uSubspace (K := K) (𝔊 := 𝔊) (A₁ ∩ A₂)) = uSubspace A₁ ⊓ uSubspace A₂ := by
  ext f; simp only [mem_uSubspace_iff, Submodule.mem_inf, Set.compl_inter, Set.union_subset_iff]

/-- Intersection of `uRightSubspace`s corresponds to intersection of support sets. -/
theorem uRightSubspace_inter {G K : Type*} [Ring K] {𝔊 : Filter G} (A₁ A₂ : Set G) :
    (uRightSubspace (K := K) (𝔊 := 𝔊) (A₁ ∩ A₂)) =
      uRightSubspace A₁ ⊓ uRightSubspace A₂ := by
  ext f
  simp only [mem_uRightSubspace_iff, Submodule.mem_inf, Set.compl_inter, Set.union_subset_iff]

/-- Left linear equivalence between `FunctSpace G K 𝔊` and `functSubmodule G K 𝔊`. -/
def functEquivSubmodule (G K : Type*) [Ring K] (𝔊 : Filter G) :
    FunctSpace G K 𝔊 ≃ₗ[K] functSubmodule G K 𝔊 where
  toFun f := ⟨f, f.zeroSet_mem⟩; invFun f := ⟨f.1, f.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Evaluation of `functEquivSubmodule`. -/
@[simp] theorem functEquivSubmodule_apply {G K : Type*} [Ring K] {𝔊 : Filter G}
    (f : FunctSpace G K 𝔊) :
    ((functEquivSubmodule G K 𝔊 f : functSubmodule G K 𝔊) : G → K) = f := by rfl

/-- Evaluation of `(functEquivSubmodule G K 𝔊).symm`. -/
@[simp] theorem functEquivSubmodule_symm_apply {G K : Type*} [Ring K] {𝔊 : Filter G}
    (f : functSubmodule G K 𝔊) :
    ((functEquivSubmodule G K 𝔊).symm f : G → K) = f.1 := by rfl

/-- Right linear equivalence between `FunctSpace G K 𝔊` and `functRightSubmodule G K 𝔊`. -/
def functEquivRightSubmodule (G K : Type*) [Ring K] (𝔊 : Filter G) :
    FunctSpace G K 𝔊 ≃ₗ[Kᵐᵒᵖ] functRightSubmodule G K 𝔊 where
  toFun f := ⟨f, f.zeroSet_mem⟩; invFun f := ⟨f.1, f.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Evaluation of `functEquivRightSubmodule`. -/
@[simp] theorem functEquivRightSubmodule_apply {G K : Type*} [Ring K] {𝔊 : Filter G}
    (f : FunctSpace G K 𝔊) :
    ((functEquivRightSubmodule G K 𝔊 f : functRightSubmodule G K 𝔊) : G → K) = f := by rfl

/-- Evaluation of `(functEquivRightSubmodule G K 𝔊).symm`. -/
@[simp] theorem functEquivRightSubmodule_symm_apply {G K : Type*} [Ring K] {𝔊 : Filter G}
    (f : functRightSubmodule G K 𝔊) :
    ((functEquivRightSubmodule G K 𝔊).symm f : G → K) = f.1 := by rfl

end FunctSpaceAlgebra

/-! ### Linear topology `T(𝔊)` on `FunctSpace` and `G → K` -/

section LinearTopology

/-- Additive group filter basis for `T(𝔊)` on `FunctSpace G K 𝔊`. -/
@[instance_reducible]
def filterAddGroupFilterBasis (G K : Type*) [Ring K] (𝔊 : Filter G) :
    AddGroupFilterBasis (FunctSpace G K 𝔊) :=
  addGroupFilterBasisOfComm
    {(uSubspace (K := K) (𝔊 := 𝔊) A : Set (FunctSpace G K 𝔊)) | A ∈ filterPerp 𝔊}
    ⟨_, Set.univ, Filter.univ_mem, rfl⟩
    (by
      rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
      refine ⟨_, ⟨A₁ ∩ A₂, Filter.inter_mem hA₁ hA₂, rfl⟩, fun f hf ↦ ?_⟩
      rw [SetLike.mem_coe, uSubspace_inter, Submodule.mem_inf] at hf; exact ⟨hf.1, hf.2⟩)
    (by rintro _ ⟨A, _, rfl⟩; exact zero_mem _)
    (by
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨_, ⟨A, hA, rfl⟩, by rintro _ ⟨x, hx, y, hy, rfl⟩; exact add_mem hx hy⟩)
    (by rintro _ ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, fun _ hx ↦ neg_mem hx⟩)

/-- Membership in `filterAddGroupFilterBasis G K 𝔊`. -/
@[simp] theorem mem_filterAddGroupFilterBasis_iff {G K : Type*} [Ring K] {𝔊 : Filter G}
    {U : Set (FunctSpace G K 𝔊)} :
    U ∈ filterAddGroupFilterBasis G K 𝔊 ↔
      ∃ A ∈ filterPerp 𝔊, (uSubspace (K := K) (𝔊 := 𝔊) A : Set (FunctSpace G K 𝔊)) = U :=
  Iff.rfl

/-- Left `ModuleFilterBasis` for `T(𝔊)` over discrete `K`. -/
def filterModuleFilterBasis (G K : Type*) [Ring K] [TopologicalSpace K] [DiscreteTopology K]
    (𝔊 : Filter G) : ModuleFilterBasis K (FunctSpace G K 𝔊) where
  toAddGroupFilterBasis := filterAddGroupFilterBasis G K 𝔊
  smul' {U} hU := by
    rcases mem_filterAddGroupFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
    exact ⟨Set.univ, Filter.univ_mem, _, mem_filterAddGroupFilterBasis_iff.mpr ⟨A, hA, rfl⟩,
      by rintro _ ⟨k, -, f, hf, rfl⟩; exact Submodule.smul_mem (uSubspace A) k hf⟩
  smul_left' k {U} hU := by
    rcases mem_filterAddGroupFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
    exact ⟨_, mem_filterAddGroupFilterBasis_iff.mpr ⟨A, hA, rfl⟩,
      fun _ hf ↦ Submodule.smul_mem (uSubspace A) k hf⟩
  smul_right' f {U} hU := by
    rw [nhds_discrete, Filter.eventually_pure]
    change (0 : K) • f ∈ U; rw [zero_smul]; exact (filterAddGroupFilterBasis G K 𝔊).zero hU

/-- Right `ModuleFilterBasis` for `T(𝔊)` over discrete `K` (`Kᵐᵒᵖ`). -/
def filterRightModuleFilterBasis (G K : Type*) [Ring K] [TopologicalSpace K] [DiscreteTopology K]
    (𝔊 : Filter G) : ModuleFilterBasis Kᵐᵒᵖ (FunctSpace G K 𝔊) where
  toAddGroupFilterBasis := filterAddGroupFilterBasis G K 𝔊
  smul' {U} hU := by
    rcases mem_filterAddGroupFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
    exact ⟨Set.univ, Filter.univ_mem, _, mem_filterAddGroupFilterBasis_iff.mpr ⟨A, hA, rfl⟩,
      by rintro _ ⟨k, -, f, hf, rfl⟩; exact (uRightSubspace A).smul_mem k hf⟩
  smul_left' k {U} hU := by
    rcases mem_filterAddGroupFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
    exact ⟨_, mem_filterAddGroupFilterBasis_iff.mpr ⟨A, hA, rfl⟩,
      fun _ hf ↦ (uRightSubspace (K := K) (𝔊 := 𝔊) A).smul_mem k hf⟩
  smul_right' f {U} hU := by
    rw [nhds_discrete, Filter.eventually_pure]
    change (0 : Kᵐᵒᵖ) • f ∈ U; rw [zero_smul]; exact (filterAddGroupFilterBasis G K 𝔊).zero hU

instance instTopologicalSpaceFunctSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    TopologicalSpace (FunctSpace G K 𝔊) := (filterAddGroupFilterBasis G K 𝔊).topology

instance instUniformSpaceFunctSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    UniformSpace (FunctSpace G K 𝔊) := (filterAddGroupFilterBasis G K 𝔊).uniformSpace

instance instIsTopologicalAddGroupFunctSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    IsTopologicalAddGroup (FunctSpace G K 𝔊) :=
  (filterAddGroupFilterBasis G K 𝔊).isTopologicalAddGroup

instance instIsUniformAddGroupFunctSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    IsUniformAddGroup (FunctSpace G K 𝔊) :=
  (filterAddGroupFilterBasis G K 𝔊).isUniformAddGroup

instance instContinuousSMulFunctSpace {G K : Type*} [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} : ContinuousSMul K (FunctSpace G K 𝔊) :=
  (filterModuleFilterBasis G K 𝔊).continuousSMul

instance instContinuousSMulOpFunctSpace {G K : Type*} [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} : ContinuousSMul Kᵐᵒᵖ (FunctSpace G K 𝔊) :=
  (filterRightModuleFilterBasis G K 𝔊).continuousSMul

/-- Neighborhood basis of `0` in `FunctSpace G K 𝔊`. -/
theorem nhds_zero_hasBasis_functSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    (𝓝 (0 : FunctSpace G K 𝔊)).HasBasis (· ∈ filterPerp 𝔊)
      (fun A ↦ (uSubspace (K := K) (𝔊 := 𝔊) A : Set (FunctSpace G K 𝔊))) := by
  refine (filterAddGroupFilterBasis G K 𝔊).nhds_zero_hasBasis.to_hasBasis ?_
    fun A hA ↦ ⟨_, mem_filterAddGroupFilterBasis_iff.mpr ⟨A, hA, rfl⟩, Set.Subset.rfl⟩
  rintro _ hU; rcases mem_filterAddGroupFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
  exact ⟨A, hA, Set.Subset.rfl⟩

/-- Characterization of neighborhoods of `0` in `FunctSpace G K 𝔊`. -/
theorem mem_nhds_zero_functSpace_iff {G K : Type*} [Ring K] {𝔊 : Filter G}
    {s : Set (FunctSpace G K 𝔊)} :
    s ∈ 𝓝 (0 : FunctSpace G K 𝔊) ↔
      ∃ A ∈ filterPerp 𝔊, (uSubspace (K := K) (𝔊 := 𝔊) A : Set (FunctSpace G K 𝔊)) ⊆ s :=
  nhds_zero_hasBasis_functSpace.mem_iff

/-- Every basic subspace `uSubspace A` with `A ∈ filterPerp 𝔊` is open in `FunctSpace G K 𝔊`. -/
theorem isOpen_uSubspace_of_mem_filterPerp {G K : Type*} [Ring K] {𝔊 : Filter G} {A : Set G}
    (hA : A ∈ filterPerp 𝔊) :
    IsOpen (uSubspace (K := K) (𝔊 := 𝔊) A : Set (FunctSpace G K 𝔊)) :=
  (uSubspace (K := K) (𝔊 := 𝔊) A).toAddSubgroup.isOpen_of_mem_nhds
    (mem_nhds_zero_functSpace_iff.mpr ⟨A, hA, Set.Subset.rfl⟩)

instance instIsLinearTopologyFunctSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    IsLinearTopology K (FunctSpace G K 𝔊) :=
  IsLinearTopology.mk_of_hasBasis' K nhds_zero_hasBasis_functSpace fun N k _ hf ↦
    N.smul_mem k hf

instance instIsLinearTopologyRightFunctSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    IsLinearTopology Kᵐᵒᵖ (FunctSpace G K 𝔊) := by
  have hb : (𝓝 (0 : FunctSpace G K 𝔊)).HasBasis (· ∈ filterPerp 𝔊)
      (fun A ↦ (uRightSubspace (K := K) (𝔊 := 𝔊) A : Set (FunctSpace G K 𝔊))) :=
    nhds_zero_hasBasis_functSpace.congr (fun _ ↦ Iff.rfl) fun _ _ ↦ by
      ext f; simp only [SetLike.mem_coe, mem_uSubspace_iff, mem_uRightSubspace_iff]
  exact IsLinearTopology.mk_of_hasBasis' Kᵐᵒᵖ hb fun N k _ hf ↦ N.smul_mem k hf

private theorem singleton_compl_mem_filterPerp {G : Type*} (𝔊 : Filter G) (g : G) :
    ({g}ᶜ : Set G) ∈ filterPerp 𝔊 :=
  filterPerp_le_cofinite 𝔊
    (by simp only [Filter.mem_cofinite, _root_.compl_compl, Set.finite_singleton])

/-- Evaluation at any point `g : G` is continuous on `FunctSpace G K 𝔊`. -/
theorem continuous_eval_functSpace {G K : Type*} [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} (g : G) :
    Continuous (fun f : FunctSpace G K 𝔊 ↦ f g) := by
  let ev : FunctSpace G K 𝔊 →+ K :=
    { toFun := fun f ↦ f g, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
  refine continuous_of_tendsto_nhds_zero ev ?_
  change Filter.Tendsto ev (𝓝 (0 : FunctSpace G K 𝔊)) (𝓝 (0 : K))
  rw [nhds_discrete K, Filter.Tendsto, Filter.le_pure_iff, Filter.mem_map]
  exact Filter.mem_of_superset (mem_nhds_zero_functSpace_iff.mpr
      ⟨({g}ᶜ : Set G), singleton_compl_mem_filterPerp 𝔊 g, Set.Subset.rfl⟩)
    fun f hf ↦ mem_zeroSet_iff.mp ((mem_uSubspace_iff.mp hf) (by simp))

/-- Additive group filter basis for the linear topology `T(𝔊)` on `G → K`. -/
@[instance_reducible]
def filterMapFilterBasis (G K : Type*) [Ring K] (𝔊 : Filter G) :
    AddGroupFilterBasis (G → K) :=
  addGroupFilterBasisOfComm
    {(uSubmodule K A 𝔊 : Set (G → K)) | A ∈ filterPerp 𝔊}
    ⟨_, ⟨Set.univ, Filter.univ_mem, rfl⟩⟩
    (by
      rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
      refine ⟨_, ⟨A₁ ∩ A₂, Filter.inter_mem hA₁ hA₂, rfl⟩, fun f hf ↦ ?_⟩
      rw [SetLike.mem_coe, uSubmodule_inter, Submodule.mem_inf] at hf; exact ⟨hf.1, hf.2⟩)
    (by rintro _ ⟨A, _, rfl⟩; exact zero_mem _)
    (by
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨_, ⟨A, hA, rfl⟩, by rintro _ ⟨x, hx, y, hy, rfl⟩; exact add_mem hx hy⟩)
    (by rintro _ ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, fun _ hx ↦ neg_mem hx⟩)

/-- Membership in `filterMapFilterBasis G K 𝔊`. -/
@[simp] theorem mem_filterMapFilterBasis_iff {G K : Type*} [Ring K] {𝔊 : Filter G}
    {U : Set (G → K)} :
    U ∈ filterMapFilterBasis G K 𝔊 ↔
      ∃ A ∈ filterPerp 𝔊, (uSubmodule K A 𝔊 : Set (G → K)) = U := by
  change U ∈ (filterMapFilterBasis G K 𝔊).sets ↔ _; rfl

/-- The linear topology `T(𝔊)` on the ambient space `G → K` (not a global instance, to avoid
colliding with `Pi.topologicalSpace`). -/
@[instance_reducible]
def filterMapTopology (G K : Type*) [Ring K] (𝔊 : Filter G) : TopologicalSpace (G → K) :=
  (filterMapFilterBasis G K 𝔊).topology

/-- Function-level unfolding of `filterMapTopology`. -/
theorem filterMapTopology_def {G K : Type*} [Ring K] :
    (filterMapTopology (G := G) (K := K)) =
      fun 𝔊 ↦ (filterMapFilterBasis G K 𝔊).topology := by rfl

/-- `filterMapTopology G K 𝔊` makes `G → K` a topological additive group. -/
theorem isTopologicalAddGroup_filterMapTopology (G K : Type*) [Ring K] (𝔊 : Filter G) :
    @IsTopologicalAddGroup (G → K) (filterMapTopology G K 𝔊) _ :=
  (filterMapFilterBasis G K 𝔊).isTopologicalAddGroup

/-- Neighborhood basis of `0` in `G → K` for `filterMapTopology G K 𝔊`. -/
theorem nhds_zero_hasBasis_filterMapTopology {G K : Type*} [Ring K] {𝔊 : Filter G} :
    (@nhds (G → K) (filterMapTopology G K 𝔊) 0).HasBasis (· ∈ filterPerp 𝔊)
      (fun A ↦ (uSubmodule K A 𝔊 : Set (G → K))) := by
  refine (filterMapFilterBasis G K 𝔊).nhds_zero_hasBasis.to_hasBasis ?_
    fun A hA ↦ ⟨_, mem_filterMapFilterBasis_iff.mpr ⟨A, hA, rfl⟩, Set.Subset.rfl⟩
  intro U hU; rcases mem_filterMapFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
  exact ⟨A, hA, Set.Subset.rfl⟩

/-- `FunctSpace G K 𝔊` carries the subspace topology induced from `(G → K, T(𝔊))`. -/
theorem isInducing_coe_functSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    @Topology.IsInducing (FunctSpace G K 𝔊) (G → K) _ (filterMapTopology G K 𝔊)
      (fun f ↦ (f : G → K)) := by
  let _ := filterMapTopology G K 𝔊
  have : IsTopologicalAddGroup (G → K) := isTopologicalAddGroup_filterMapTopology G K 𝔊
  let coeHom : FunctSpace G K 𝔊 →+ (G → K) :=
    { toFun := fun f ↦ (f : G → K), map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
  refine (IsTopologicalAddGroup.isInducing_iff_nhds_zero (f := coeHom)).mpr ?_
  refine nhds_zero_hasBasis_functSpace.eq_of_same_basis
    ((nhds_zero_hasBasis_filterMapTopology.comap coeHom).congr (fun _ ↦ Iff.rfl) fun A _ ↦ ?_)
  ext f
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_uSubmodule_iff, mem_uSubspace_iff]
  exact and_iff_right f.zeroSet_mem

/-- `T(𝔊)` on `FunctSpace G K 𝔊` is Hausdorff (Theorem `top-UA`, part 1). -/
instance instT2SpaceFunctSpace {G K : Type*} [Ring K] {𝔊 : Filter G} :
    T2Space (FunctSpace G K 𝔊) := by
  refine (filterAddGroupFilterBasis G K 𝔊).t2Space_iff_sInter_subset rfl |>.mpr fun f hf ↦ ?_
  rw [Set.mem_singleton_iff]; ext g
  have hmem : f ∈ (uSubspace (K := K) (𝔊 := 𝔊) ({g}ᶜ : Set G) : Set (FunctSpace G K 𝔊)) :=
    hf _ (mem_filterAddGroupFilterBasis_iff.mpr ⟨{g}ᶜ, singleton_compl_mem_filterPerp 𝔊 g, rfl⟩)
  rw [FunctSpace.zero_apply]; exact mem_zeroSet_iff.mp (hmem (by simp))

/-- `T(𝔊)` on `G → K` is Hausdorff (Theorem `top-UA`, part 1). -/
theorem t2Space_filterMapTopology (G K : Type*) [Ring K] (𝔊 : Filter G) :
    @T2Space (G → K) (filterMapTopology G K 𝔊) := by
  let _ := filterMapTopology G K 𝔊
  refine (filterMapFilterBasis G K 𝔊).t2Space_iff_sInter_subset rfl |>.mpr fun f hf ↦ ?_
  rw [Set.mem_singleton_iff]; ext g
  have hmem : f ∈ (uSubmodule K ({g}ᶜ : Set G) 𝔊 : Set (G → K)) :=
    hf _ (mem_filterMapFilterBasis_iff.mpr ⟨{g}ᶜ, singleton_compl_mem_filterPerp 𝔊 g, rfl⟩)
  exact mem_zeroSet_iff.mp (hmem.2 (by simp))

/-- Left `ModuleFilterBasis` for `T(𝔊)` on `G → K` over discrete `K`. -/
def filterMapModuleFilterBasis (G K : Type*) [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] (𝔊 : Filter G) : ModuleFilterBasis K (G → K) where
  toAddGroupFilterBasis := filterMapFilterBasis G K 𝔊
  smul' {U} hU := by
    rcases mem_filterMapFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
    exact ⟨Set.univ, Filter.univ_mem, _, mem_filterMapFilterBasis_iff.mpr ⟨A, hA, rfl⟩,
      by rintro _ ⟨k, -, f, hf, rfl⟩; exact Submodule.smul_mem (uSubmodule K A 𝔊) k hf⟩
  smul_left' k {U} hU := by
    rcases mem_filterMapFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
    exact ⟨_, mem_filterMapFilterBasis_iff.mpr ⟨A, hA, rfl⟩,
      fun _ hf ↦ Submodule.smul_mem (uSubmodule K A 𝔊) k hf⟩
  smul_right' f {U} hU := by
    rw [nhds_discrete, Filter.eventually_pure]
    change (0 : K) • f ∈ U; rw [zero_smul]; exact (filterMapFilterBasis G K 𝔊).zero hU

/-- Right `ModuleFilterBasis` for `T(𝔊)` on `G → K` over discrete `K` (`Kᵐᵒᵖ`). -/
def filterMapRightModuleFilterBasis (G K : Type*) [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] (𝔊 : Filter G) : ModuleFilterBasis Kᵐᵒᵖ (G → K) where
  toAddGroupFilterBasis := filterMapFilterBasis G K 𝔊
  smul' {U} hU := by
    rcases mem_filterMapFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
    exact ⟨Set.univ, Filter.univ_mem, _, mem_filterMapFilterBasis_iff.mpr ⟨A, hA, rfl⟩,
      by rintro _ ⟨k, -, f, hf, rfl⟩; exact (uRightSubmodule K A 𝔊).smul_mem k hf⟩
  smul_left' k {U} hU := by
    rcases mem_filterMapFilterBasis_iff.mp hU with ⟨A, hA, rfl⟩
    exact ⟨_, mem_filterMapFilterBasis_iff.mpr ⟨A, hA, rfl⟩,
      fun _ hf ↦ (uRightSubmodule K A 𝔊).smul_mem k hf⟩
  smul_right' f {U} hU := by
    rw [nhds_discrete, Filter.eventually_pure]
    change (0 : Kᵐᵒᵖ) • f ∈ U; rw [zero_smul]; exact (filterMapFilterBasis G K 𝔊).zero hU

/-- `filterMapTopology G K 𝔊` makes `G → K` a topological left `K`-module over discrete `K`. -/
theorem continuousSMul_filterMapTopology (G K : Type*) [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] (𝔊 : Filter G) :
    @ContinuousSMul K (G → K) _ _ (filterMapTopology G K 𝔊) :=
  (filterMapModuleFilterBasis G K 𝔊).continuousSMul

/-- `filterMapTopology G K 𝔊` makes `G → K` a topological right `K`-module over discrete `K`. -/
theorem continuousSMulOp_filterMapTopology (G K : Type*) [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] (𝔊 : Filter G) :
    @ContinuousSMul Kᵐᵒᵖ (G → K) _ _ (filterMapTopology G K 𝔊) :=
  (filterMapRightModuleFilterBasis G K 𝔊).continuousSMul

/-- `filterMapTopology G K 𝔊` is a left `K`-linear topology on `G → K` (`Theorem top-UA`, 1). -/
theorem isLinearTopology_filterMapTopology (G K : Type*) [Ring K] (𝔊 : Filter G) :
    @IsLinearTopology K (G → K) _ _ _ (filterMapTopology G K 𝔊) := by
  let _ := filterMapTopology G K 𝔊
  have : IsTopologicalAddGroup (G → K) := isTopologicalAddGroup_filterMapTopology G K 𝔊
  exact IsLinearTopology.mk_of_hasBasis' K nhds_zero_hasBasis_filterMapTopology fun N k _ hf ↦
    N.smul_mem k hf

/-- `filterMapTopology G K 𝔊` is a right `K`-linear topology on `G → K` (`Theorem top-UA`, 1). -/
theorem isLinearTopologyRight_filterMapTopology (G K : Type*) [Ring K] (𝔊 : Filter G) :
    @IsLinearTopology Kᵐᵒᵖ (G → K) _ _ _ (filterMapTopology G K 𝔊) := by
  let _ := filterMapTopology G K 𝔊
  have : IsTopologicalAddGroup (G → K) := isTopologicalAddGroup_filterMapTopology G K 𝔊
  have hb : (𝓝 (0 : G → K)).HasBasis (· ∈ filterPerp 𝔊)
      (fun A ↦ (uRightSubmodule K A 𝔊 : Set (G → K))) :=
    nhds_zero_hasBasis_filterMapTopology.congr (fun _ ↦ Iff.rfl) fun _ _ ↦ by
      ext f; simp only [SetLike.mem_coe, mem_uSubmodule_iff, mem_uRightSubmodule_iff]
  exact IsLinearTopology.mk_of_hasBasis' Kᵐᵒᵖ hb fun N k _ hf ↦ N.smul_mem k hf

/-- If `𝔊` is balanced, then `FunctSpace G K 𝔊` is complete (Theorem `top-UA`, part 2). -/
theorem completeSpace_of_isBalanced {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : CompleteSpace (FunctSpace G K 𝔊) := by
  classical
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  rw [(filterAddGroupFilterBasis G K 𝔊).cauchy_iff] at hℱ
  rcases hℱ with ⟨hℱ_ne, hℱ_cau⟩
  have hpt : ∀ g : G, ∃ k : K, ∃ M ∈ ℱ, ∀ f ∈ M, f g = k := fun g ↦ by
    obtain ⟨M, hM, hdiff⟩ := hℱ_cau (uSubspace (K := K) (𝔊 := 𝔊) ({g}ᶜ : Set G))
      (mem_filterAddGroupFilterBasis_iff.mpr ⟨{g}ᶜ, singleton_compl_mem_filterPerp 𝔊 g, rfl⟩)
    obtain ⟨f₀, hf₀⟩ := hℱ_ne.nonempty_of_mem hM
    exact ⟨f₀ g, M, hM, fun f hf ↦
      sub_eq_zero.mp (mem_zeroSet_iff.mp ((hdiff f₀ hf₀ f hf) (by simp)))⟩
  choose f_lim M_pt hM_pt_mem hM_pt_eq using hpt
  have hlim_zero : zeroSet f_lim ∈ 𝔊 := by
    rw [← isBalanced_iff.mp h𝔊, mem_filterPerp_iff]
    intro A hA
    obtain ⟨M, hM, hdiff⟩ := hℱ_cau (uSubspace (K := K) (𝔊 := 𝔊) A)
      (mem_filterAddGroupFilterBasis_iff.mpr ⟨A, hA, rfl⟩)
    obtain ⟨f₀, hf₀⟩ := hℱ_ne.nonempty_of_mem hM
    refine (mem_filterPerp_iff_inter_compl_finite.mp hA
      (zeroSet (f₀ : G → K)) f₀.zeroSet_mem).subset fun g hg ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hg
    refine ⟨hg.2, fun hg0 ↦ hg.1 ?_⟩
    obtain ⟨f₁, hf₁⟩ := hℱ_ne.nonempty_of_mem (Filter.inter_mem hM (hM_pt_mem g))
    have hdiff_g : f₁ g = f₀ g :=
      sub_eq_zero.mp (mem_zeroSet_iff.mp ((hdiff f₀ hf₀ f₁ hf₁.1) hg.2))
    rw [mem_zeroSet_iff, ← (hM_pt_eq g f₁ hf₁.2), hdiff_g, mem_zeroSet_iff.mp hg0]
  let f₀_lim : FunctSpace G K 𝔊 := ⟨f_lim, hlim_zero⟩
  refine ⟨f₀_lim, ?_⟩
  rw [← nhds_translation_sub f₀_lim]
  change ℱ ≤ Filter.comap (fun x ↦ x - f₀_lim) (𝓝 (0 : FunctSpace G K 𝔊))
  rw [← Filter.map_le_iff_le_comap, nhds_zero_hasBasis_functSpace.ge_iff]
  intro A hA
  obtain ⟨M, hM, hdiff⟩ := hℱ_cau (uSubspace (K := K) (𝔊 := 𝔊) A)
    (mem_filterAddGroupFilterBasis_iff.mpr ⟨A, hA, rfl⟩)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hM fun f hf g hg ↦ ?_
  obtain ⟨f₁, hf₁⟩ := hℱ_ne.nonempty_of_mem (Filter.inter_mem hM (hM_pt_mem g))
  have hdiff_g : f g = f₁ g := sub_eq_zero.mp (mem_zeroSet_iff.mp ((hdiff f₁ hf₁.1 f hf) hg))
  change f g - f_lim g = 0; rw [hdiff_g, hM_pt_eq g f₁ hf₁.2, sub_self]

/-- Finite-support functions are dense in `FunctSpace G K 𝔊` when `𝔊 ≤ Filter.cofinite`
(Theorem `top-UA`, part 3). -/
theorem dense_finsupp_of_le_cofinite {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) :
    Dense {f : FunctSpace G K 𝔊 | (Function.support (f : G → K)).Finite} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU ⟨f, hfU⟩
  have hU_nhds : (fun x : FunctSpace G K 𝔊 ↦ f + x) ⁻¹' U ∈ 𝓝 (0 : FunctSpace G K 𝔊) :=
    (continuous_const_add f).continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hfU)
  rcases mem_nhds_zero_functSpace_iff.mp hU_nhds with ⟨A, hA, hAU⟩
  have hcompl_fin : ((zeroSet (f : G → K))ᶜ ∩ Aᶜ).Finite :=
    (mem_filterPerp_iff_inter_compl_finite.mp hA (zeroSet (f : G → K)) f.zeroSet_mem).subset
      fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  let g₀Fun : G → K := fun g ↦ if g ∈ Aᶜ then f g else 0
  have hg₀_supp : Function.support g₀Fun ⊆ (zeroSet (f : G → K))ᶜ ∩ Aᶜ := fun g hg ↦ by
    simp only [Function.mem_support, ne_eq, g₀Fun] at hg
    by_cases hgA : g ∈ Aᶜ
    · exact ⟨by simpa [hgA] using hg, hgA⟩
    · simp [hgA] at hg
  have hg₀_fin : (Function.support g₀Fun).Finite := hcompl_fin.subset hg₀_supp
  have hg₀_zero : zeroSet g₀Fun ∈ 𝔊 := h𝔊 (by rwa [Filter.mem_cofinite, zeroSet_compl_eq_support])
  let g₀ : FunctSpace G K 𝔊 := ⟨g₀Fun, hg₀_zero⟩
  have hdiff_in : g₀ - f ∈ uSubspace (K := K) (𝔊 := 𝔊) A := fun g hg ↦ by
    change g₀Fun g - f g = 0; simp only [g₀Fun, hg, ↓reduceIte, sub_self]
  exact ⟨g₀, by simpa [add_sub_cancel] using hAU hdiff_in, hg₀_fin⟩

/-- Construction of a `FunctSpace G K 𝔊` element from a `Finsupp` when `𝔊 ≤ Filter.cofinite`. -/
def ofFinsupp {G K : Type*} [Zero K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (φ : G →₀ K) : FunctSpace G K 𝔊 where
  toFun := φ
  zeroSet_mem' := h𝔊 (by
    rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
    exact φ.support.finite_toSet.subset (fun g hg ↦ (φ.mem_support_toFun g).mpr hg))

/-- Pointwise evaluation of `ofFinsupp`. -/
@[simp] theorem ofFinsupp_apply {G K : Type*} [Zero K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (φ : G →₀ K) (g : G) :
    ofFinsupp h𝔊 φ g = φ g := by rfl

/-- When `𝔊 ≤ Filter.cofinite`, the range of `ofFinsupp` is dense in `FunctSpace G K 𝔊`. -/
theorem denseRange_ofFinsupp {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) : DenseRange (ofFinsupp h𝔊 : (G →₀ K) → FunctSpace G K 𝔊) := by
  classical
  refine (dense_finsupp_of_le_cofinite (K := K) h𝔊).mono fun f hf ↦
    ⟨Finsupp.ofSupportFinite (f : G → K) hf, by ext g; simp⟩

end LinearTopology

/-! ### Examples (`Example \ref{top}` 1–4) and Hahn series bridge -/

section Examples

/-- Example `top` (1): when `𝔊 = Filter.cofinite`, `T(𝔊)` on `FunctSpace` is discrete. -/
theorem discreteTopology_functSpace_cofinite (G K : Type*) [Ring K] :
    DiscreteTopology (FunctSpace G K Filter.cofinite) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have h_eq : ({(0 : FunctSpace G K Filter.cofinite)} : Set (FunctSpace G K Filter.cofinite)) =
      (uSubspace (K := K) (𝔊 := Filter.cofinite) (∅ : Set G) :
        Set (FunctSpace G K Filter.cofinite)) := by
    ext f; simp only [Set.mem_singleton_iff, SetLike.mem_coe, mem_uSubspace_iff, Set.compl_empty]
    exact ⟨fun h ↦ by subst h; intro g _; simp, fun hf ↦ by
      ext g; exact mem_zeroSet_iff.mp (hf (Set.mem_univ g))⟩
  rw [h_eq]; exact isOpen_uSubspace_of_mem_filterPerp (by simp [filterPerp_cofinite])

/-- `functSubmodule G K 𝔊 = U(G, 𝔊)` is open in `(G → K, filterMapTopology G K 𝔊)`. -/
theorem isOpen_functSubmodule_filterMapTopology (G K : Type*) [Ring K] (𝔊 : Filter G) :
    @IsOpen (G → K) (filterMapTopology G K 𝔊) (functSubmodule G K 𝔊 : Set (G → K)) := by
  let _ := filterMapTopology G K 𝔊
  have : IsTopologicalAddGroup (G → K) := isTopologicalAddGroup_filterMapTopology G K 𝔊
  have h_eq : (functSubmodule G K 𝔊 : Set (G → K)) =
      (uSubmodule K (Set.univ : Set G) 𝔊 : Set (G → K)) := by
    ext f; simp
  rw [h_eq]
  exact (uSubmodule K (Set.univ : Set G) 𝔊).toAddSubgroup.isOpen_of_mem_nhds
    (nhds_zero_hasBasis_filterMapTopology.mem_iff.mpr
      ⟨Set.univ, Filter.univ_mem, Set.Subset.rfl⟩)

/-- Example `top` (1): when `𝔊 = Filter.cofinite`, `filterMapTopology` on `G → K` is discrete. -/
theorem discreteTopology_filterMapTopology_cofinite (G K : Type*) [Ring K] :
    @DiscreteTopology (G → K) (filterMapTopology G K Filter.cofinite) := by
  let _ := filterMapTopology G K Filter.cofinite
  have : IsTopologicalAddGroup (G → K) :=
    isTopologicalAddGroup_filterMapTopology G K Filter.cofinite
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have h_eq : ({(0 : G → K)} : Set (G → K)) =
      (uSubmodule K (∅ : Set G) Filter.cofinite : Set (G → K)) := by
    ext f
    simp only [Set.mem_singleton_iff, SetLike.mem_coe, mem_uSubmodule_iff, Set.compl_empty,
      Set.univ_subset_iff]
    exact ⟨fun h ↦ by subst h; simp, fun hf ↦ by
      ext g; exact mem_zeroSet_iff.mp (hf.2 ▸ Set.mem_univ g)⟩
  rw [h_eq]
  exact (uSubmodule K (∅ : Set G) Filter.cofinite).toAddSubgroup.isOpen_of_mem_nhds
    (nhds_zero_hasBasis_filterMapTopology.mem_iff.mpr ⟨∅, by simp, Set.Subset.rfl⟩)

/-- Example `top` (2): when `𝔊 = ⊥`, `filterMapTopology G K ⊥` coincides with the product
(Tychonoff) topology `Pi.topologicalSpace` when `K` is discrete. -/
theorem filterMapTopology_bot_eq_pi (G K : Type*) [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] : filterMapTopology G K ⊥ = Pi.topologicalSpace := by
  refine IsTopologicalAddGroup.ext (isTopologicalAddGroup_filterMapTopology G K ⊥)
    inferInstance ?_
  have hpi : (𝓝 (0 : G → K)).HasBasis (fun I : Set G ↦ I.Finite)
      (fun I ↦ (uSubmodule K Iᶜ ⊥ : Set (G → K))) := by
    rw [nhds_pi]
    have hb : (Filter.pi fun _ : G ↦ 𝓝 (0 : K)).HasBasis (fun I : Set G ↦ I.Finite)
        (fun I ↦ I.pi fun _ ↦ ({0} : Set K)) :=
      (Filter.hasBasis_pi_same_index (fun _ ↦ by
        rw [nhds_discrete]; exact Filter.hasBasis_pure 0)
        fun I _ _ _ ↦ ⟨(), trivial, fun _ _ ↦ Set.Subset.rfl⟩).to_hasBasis
        (by rintro ⟨I, _⟩ ⟨hI, -⟩; exact ⟨I, hI, Set.Subset.rfl⟩)
        (fun I hI ↦ ⟨⟨I, ()⟩, ⟨hI, trivial⟩, Set.Subset.rfl⟩)
    refine hb.congr (fun _ ↦ Iff.rfl) fun I _ ↦ ?_
    ext f; simp only [Set.mem_pi, Set.mem_singleton_iff, SetLike.mem_coe, mem_uSubmodule_iff,
      Filter.mem_bot, _root_.compl_compl, true_and]
    exact ⟨fun h g hg ↦ mem_zeroSet_iff.mpr (h g hg), fun h g hg ↦ mem_zeroSet_iff.mp (h hg)⟩
  refine nhds_zero_hasBasis_filterMapTopology.eq_of_same_basis (hpi.to_hasBasis
    (fun I hI ↦ ⟨Iᶜ, by rw [filterPerp_bot, Filter.mem_cofinite, _root_.compl_compl]; exact hI,
      Set.Subset.rfl⟩)
    (fun A hA ↦ by
      rw [filterPerp_bot, Filter.mem_cofinite] at hA; exact ⟨Aᶜ, hA, by rw [_root_.compl_compl]⟩))

/-- Example `top` (2): `FunctSpace G K ⊥` is homeomorphic to `G → K` with the product topology
when `K` is discrete. -/
def homeomorph_functSpace_bot (G K : Type*) [Ring K] [TopologicalSpace K] [DiscreteTopology K] :
    FunctSpace G K ⊥ ≃ₜ (G → K) where
  toFun f := f
  invFun f := ⟨f, Filter.mem_bot⟩
  left_inv _ := by ext; rfl
  right_inv _ := by rfl
  continuous_toFun := by
    have h_ind := isInducing_coe_functSpace (G := G) (K := K) (𝔊 := ⊥)
    rw [filterMapTopology_bot_eq_pi] at h_ind; exact h_ind.continuous
  continuous_invFun := by
    have h_ind := isInducing_coe_functSpace (G := G) (K := K) (𝔊 := ⊥)
    rw [filterMapTopology_bot_eq_pi] at h_ind; exact h_ind.continuous_iff.mpr continuous_id

private theorem isWF_biUnion_finset {α ι : Type*} [Preorder α] (s : Finset ι)
    {f : ι → Set α} (hf : ∀ i ∈ s, (f i).IsWF) : (⋃ i ∈ s, f i).IsWF := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact (hf a (Finset.mem_insert_self a s)).union
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Example `top` (3): for `G = ℚ` and `𝔊 = coAcc ℚ`, `FunctSpace ℚ K (coAcc ℚ)` is not
first-countable (`¬ FirstCountableTopology`) for any division ring `K`. -/
theorem not_firstCountableTopology_functSpace_coAcc_rat (K : Type*) [DivisionRing K] :
    ¬ FirstCountableTopology (FunctSpace ℚ K (coAcc ℚ)) := by
  classical
  intro hfc
  obtain ⟨U, hU⟩ := (𝓝 (0 : FunctSpace ℚ K (coAcc ℚ))).exists_antitone_basis
  have hmem_D : ∀ n : ℕ, ∃ D : Set ℚ, D.IsWF ∧
      (uSubspace (K := K) (𝔊 := coAcc ℚ) Dᶜ : Set (FunctSpace ℚ K (coAcc ℚ))) ⊆ U n := fun n ↦ by
    rcases mem_nhds_zero_functSpace_iff.mp (hU.mem n) with ⟨A, hA, hAU⟩
    rw [filterPerp_coAcc, mem_coDcc_iff] at hA
    exact ⟨Aᶜ, hA, by simpa only [_root_.compl_compl] using hAU⟩
  choose D hD_wf hD_sub using hmem_D
  let cumD : ℕ → Set ℚ := fun n ↦ ⋃ k ∈ Finset.Iic n, D k
  have hcumD_wf : ∀ n, (cumD n).IsWF :=
    fun n ↦ isWF_biUnion_finset (Finset.Iic n) fun k _ ↦ hD_wf k
  have hd_step : ∀ q : ℚ, ∀ n : ℕ, ∃ r : ℚ, q < r ∧ r ∉ cumD n := fun q n ↦ by
    have hwf : (cumD n ∩ Set.Ioi q).IsWF := (hcumD_wf n).mono Set.inter_subset_left
    by_cases hne : (cumD n ∩ Set.Ioi q).Nonempty
    · let m := hwf.min hne
      have hm_gt : q < m := (hwf.min_mem hne).2
      exact ⟨(q + m) / 2, left_lt_add_div_two.mpr hm_gt, fun hmem ↦
        hwf.not_lt_min hne ⟨hmem, left_lt_add_div_two.mpr hm_gt⟩ (add_div_two_lt_right.mpr hm_gt)⟩
    · exact ⟨q + 1, lt_add_one q, fun hmem ↦ hne ⟨q + 1, hmem, lt_add_one q⟩⟩
  let d : ℕ → ℚ := Nat.rec
    (Classical.choose (hd_step 0 0)) (fun n q ↦ Classical.choose (hd_step q (n + 1)))
  have hd_gt_prev : ∀ n : ℕ, d n < d (n + 1) ∧ d (n + 1) ∉ cumD (n + 1) :=
    fun n ↦ Classical.choose_spec (hd_step (d n) (n + 1))
  have hd_strictMono : StrictMono d := strictMono_nat_of_lt_succ fun n ↦ (hd_gt_prev n).1
  have hd_notMem : ∀ n : ℕ, d n ∉ cumD n := fun n ↦ match n with
    | 0 => (Classical.choose_spec (hd_step 0 0)).2
    | k + 1 => (hd_gt_prev k).2
  have hD_wf : (Set.range d).IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro g hg hmem; choose k hk using hmem
    exact not_strictAnti_of_wellFoundedLT k fun m n hmn ↦
      hd_strictMono.lt_iff_lt.mp (by rw [hk m, hk n]; exact hg hmn)
  have hD_nhds : (uSubspace (K := K) (𝔊 := coAcc ℚ) (Set.range d)ᶜ :
      Set (FunctSpace ℚ K (coAcc ℚ))) ∈ 𝓝 (0 : FunctSpace ℚ K (coAcc ℚ)) :=
    mem_nhds_zero_functSpace_iff.mpr
      ⟨(Set.range d)ᶜ, by rw [filterPerp_coAcc, mem_coDcc_iff, _root_.compl_compl]; exact hD_wf,
        Set.Subset.rfl⟩
  obtain ⟨k, hk⟩ := hU.mem_iff.mp hD_nhds
  let dk : ℚ := d k
  let eFun : ℚ → K := fun q ↦ @ite _ (q = dk) (instDecidableEqRat q dk) 1 0
  have he_zero : zeroSet eFun ∈ coAcc ℚ := by
    refine coAcc_le_cofinite (G := ℚ) ?_
    rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
    exact (Set.finite_singleton dk).subset fun q hq ↦ by
      by_contra hne
      exact hq (@ite_eq_right_iff _ (q = dk) (instDecidableEqRat q dk) 1 0 |>.mpr
        fun h ↦ absurd h hne)
  let e : FunctSpace ℚ K (coAcc ℚ) := ⟨eFun, he_zero⟩
  have he_in_Uk : e ∈ U k := hD_sub k fun q hq ↦ by
    rw [_root_.compl_compl] at hq; rw [mem_zeroSet_iff]; change eFun q = 0
    exact @ite_eq_right_iff _ (q = dk) (instDecidableEqRat q dk) 1 0 |>.mpr fun heq ↦
      False.elim (hd_notMem k
        (Set.mem_biUnion (Finset.mem_Iic.mpr le_rfl) (by change dk ∈ D k; rw [← heq]; exact hq)))
  have he_in_uD := hk he_in_Uk
  rw [SetLike.mem_coe, mem_uSubspace_iff, _root_.compl_compl] at he_in_uD
  have h10 : e dk = 0 := mem_zeroSet_iff.mp (he_in_uD (Set.mem_range_self k))
  change eFun dk = 0 at h10; simp only [eFun, ↓reduceIte] at h10; exact one_ne_zero h10

/-- Example `top` (3), positive remark via Theorem `top-UA` part 3: when `K` is countable,
`FunctSpace ℚ K (coAcc ℚ)` IS separable (`SeparableSpace`). -/
theorem separableSpace_functSpace_coAcc_rat_of_countable (K : Type*) [Ring K] [Countable K] :
    SeparableSpace (FunctSpace ℚ K (coAcc ℚ)) :=
  (denseRange_ofFinsupp (K := K) (coAcc_le_cofinite (G := ℚ))).separableSpace'

/-- Example `top` (4): membership in `coDcc ℤ` is equivalent to containing a lower ray `Iio l`. -/
theorem coDcc_int_mem_iff {A : Set ℤ} : A ∈ coDcc ℤ ↔ ∃ l : ℤ, Set.Iio l ⊆ A := by
  rw [mem_coDcc_iff]; constructor
  · intro hA
    by_cases hne : Aᶜ.Nonempty
    · exact ⟨hA.min hne, fun z hz ↦ by by_contra hzA; exact (hA.not_lt_min hne hzA) hz⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
      exact ⟨0, hne ▸ Set.subset_univ _⟩
  · rintro ⟨l, hl⟩
    exact BddBelow.isWF ⟨l, fun z hz ↦ by by_contra hlt; exact hz (hl (not_le.mp hlt))⟩

/-- Example `top` (4): membership in `coAcc ℤ` is equivalent to containing an upper ray `Ioi m`. -/
theorem coAcc_int_mem_iff {A : Set ℤ} : A ∈ coAcc ℤ ↔ ∃ m : ℤ, Set.Ioi m ⊆ A := by
  rw [← filterPerp_coDcc, mem_filterPerp_iff]; constructor
  · intro hA
    have hfin : (A ∪ Set.Iio 0)ᶜ.Finite :=
      hA (Set.Iio 0) (coDcc_int_mem_iff.mpr ⟨0, Set.Subset.rfl⟩)
    by_cases hne : (A ∪ Set.Iio 0)ᶜ.Nonempty
    · obtain ⟨M, hM⟩ := hfin.bddAbove
      refine ⟨max M 0, fun z hz ↦ ?_⟩
      by_contra hzA
      exact ((le_max_left M 0).trans_lt hz).not_ge (hM (by
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, not_or, not_lt]
        exact ⟨hzA, le_of_lt ((le_max_right M 0).trans_lt hz)⟩))
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
      exact ⟨0, fun z hz ↦ (hne ▸ Set.mem_univ z : z ∈ A ∪ Set.Iio 0).elim id
        fun hz0 ↦ absurd (Set.mem_Iio.mp hz0) (not_lt_of_gt hz)⟩
  · rintro ⟨m, hm⟩ t ht
    rcases coDcc_int_mem_iff.mp ht with ⟨l, hl⟩
    refine (Set.finite_Icc l m).subset fun z hz ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hz
    exact ⟨by by_contra hlt; exact hz.2 (hl (not_le.mp hlt)),
      by by_contra hlt; exact hz.1 (hm (not_le.mp hlt))⟩

/-- Example `top` (4): in any linear order `G`, `FunctSpace G K (coDcc G)` is linearly equivalent
to `HahnSeries G K`. -/
def functSpaceCoDccEquivHahnSeries (G K : Type*) [LinearOrder G] [Ring K] :
    FunctSpace G K (coDcc G) ≃ₗ[K] HahnSeries G K where
  toFun f := ⟨f, by
    rw [Set.isPWO_iff_isWF, ← zeroSet_compl_eq_support (f : G → K), ← mem_coDcc_iff]
    exact f.zeroSet_mem⟩
  invFun x := ⟨x.coeff, by rw [mem_coDcc_iff, zeroSet_compl_eq_support]; exact x.isWF_support⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Evaluation of `functSpaceCoDccEquivHahnSeries`. -/
@[simp] theorem functSpaceCoDccEquivHahnSeries_coeff {G K : Type*} [LinearOrder G] [Ring K]
    (f : FunctSpace G K (coDcc G)) (g : G) :
    (functSpaceCoDccEquivHahnSeries G K f).coeff g = f g := by rfl

/-- Evaluation of `(functSpaceCoDccEquivHahnSeries G K).symm`. -/
@[simp] theorem functSpaceCoDccEquivHahnSeries_symm_apply {G K : Type*} [LinearOrder G] [Ring K]
    (x : HahnSeries G K) (g : G) :
    ((functSpaceCoDccEquivHahnSeries G K).symm x) g = x.coeff g := by rfl

end Examples

end Papers.arxiv_1907_00404

end
