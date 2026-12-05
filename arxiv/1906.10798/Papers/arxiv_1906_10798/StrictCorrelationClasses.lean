module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "k-stretchability of
   entanglement, and the duality of k-separability and k-producibility", Quantum 3, 204 (2019)
   (accepted 2019-11-05; DOI: https://doi.org/10.22331/q-2019-12-02-204; arXiv:1906.10798,
   https://arxiv.org/abs/1906.10798). Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_1906_10798.CorrelationMeasuresI
public import Papers.arxiv_1906_10798.CorrelationMeasuresII
public import Papers.arxiv_1906_10798.LevelIStates
public import Papers.arxiv_1906_10798.LocalOperations
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.PosetCoarsening
public import Papers.arxiv_1906_10798.QuantumChannels

import Mathlib.Order.Partition.Finpartition

/-!
# Level III Strict Correlation and Entanglement Classes

This module formalizes Section 2.4 of Szilárd Szalay,
*"k-stretchability of entanglement, and the duality of k-separability and k-producibility"*
(*Quantum* 3, 204 (2019); `arXiv:1906.10798`):

1. **General subposet Level III classes (`CoarseClassUncorrStateSet`, `CoarseClassSepStateSet`)**:
   given any subposet `S ⊆ SetPartIdeal L` containing `⊤` and any nonempty upper set
   `u : NonemptyUpperSet S`, the strict class of states belonging to `D_x` for all `x ∈ u` and
   outside `D_y` for all `y ∈ S \ u`, together with pairwise disjointness across distinct upper
   sets, exact state-space partition, and `LO`/`LOCC` conversion hierarchy.
2. **Full Level III classes (`XiFilterUncorrClass`, `XiFilterSepClass`)**: Eq. (13a) and
   Eq. (13b) indexed by `\underline{\boldsymbol{\xi}} \in P_{\mathrm{III}}`, including
   both the set-difference form and the intersection-of-complements form in Eq. (13a)
   and Eq. (13b), pairwise disjointness, partition of `\mathcal{D}`, and operational
   `LO`/`LOCC` state-conversion order restrictions.
3. **Simplification of strict correlation classes
   (`P_{\mathrm{III}*} \cong (P_{\mathrm{I}})^\partial`)**: the exact intersection identity
   `\mathcal{D}_{\xi_1\text{-unc}} \cap \mathcal{D}_{\xi_2\text{-unc}} =
   \mathcal{D}_{(\xi_1 \wedge \xi_2)\text{-unc}}` (`xiUncorrStateSet_inf`), existence of the unique
   finest uncorrelated partition `finestUncorrPart α ρ`, and characterization of nonempty strict
   correlation classes as `strictUncorrFilter ξ = \uparrow\{\downarrow\{\xi\}\}`
   (`nonempty_xiFilterUncorrClass_iff`).

## Main declarations

- `CoarseClassUncorrStateSet`, `CoarseClassSepStateSet`, `disjoint_coarseClassUncorrStateSet`,
  `disjoint_coarseClassSepStateSet`, `iUnion_coarseClassUncorrStateSet`,
  `iUnion_coarseClassSepStateSet`, `le_of_lo_coarseClassUncorrStateSet`,
  `le_of_locc_coarseClassSepStateSet`: Level III strict classes over any subposet `S ⊆ P_II`.
- `XiFilterUncorrClass`, `XiFilterSepClass`, `xiFilterUncorrClass_eq_inter_sdiff`,
  `xiFilterSepClass_eq_inter_sdiff`, `disjoint_xiFilterUncorrClass`, `disjoint_xiFilterSepClass`,
  `iUnion_xiFilterUncorrClass`, `iUnion_xiFilterSepClass`, `le_of_lo_xiFilterUncorrClass`,
  `le_of_locc_xiFilterSepClass`: Level III strict classes over `P_III`.
- `xiUncorrStateSet_inf`, `finestUncorrPart`, `mem_xiUncorrStateSet_iff_finestUncorrPart_le`,
  `mem_xiFilterUncorrClass_strictUncorrFilter_finestUncorrPart`,
  `xiFilterUncorrClass_strictUncorrFilter_nonempty`, `nonempty_xiFilterUncorrClass_iff`:
  intersection closure of product state sets and exact characterization of nonempty strict
  correlation classes (`P_{\mathrm{III}*} \cong (P_{\mathrm{I}})^\partial`).

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`): Section 2.4
  (Eq. (13a), Eq. (13b), `LO`/`LOCC` conversion
  order restrictions, and simplification `P_{\mathrm{III}*} \cong (P_{\mathrm{I}})^\partial`).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Matrix
open scoped BigOperators Kronecker
open scoped Papers.arxiv_1906_10798

section StrictCorrelationClasses

/-! ### Level III Classes Relative to a Subposet `S ⊆ SetPartIdeal L` -/

/-- Strict correlation class on a subposet `S : Set (SetPartIdeal L)` indexed by a nonempty upper
set `u : NonemptyUpperSet S`: states `ρ ∈ FullStateSpace α` that are `ξI`-uncorrelated for every
`ξI ∈ u` and NOT `υI`-uncorrelated for any `υI ∈ S \ u`. -/
def CoarseClassUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) (u : NonemptyUpperSet S) : Set (H_L α) :=
  {ρ ∈ FullStateSpace α |
    (∀ x : S, x ∈ u → ρ ∈ XiIdealUncorrStateSet α x.1) ∧
    (∀ x : S, x ∉ u → ρ ∉ XiIdealUncorrStateSet α x.1)}

/-- Strict separability/entanglement class on a subposet `S : Set (SetPartIdeal L)` indexed by a
nonempty upper set `u : NonemptyUpperSet S`: states `ρ ∈ FullStateSpace α` that are `ξI`-separable
for every `ξI ∈ u` and NOT `υI`-separable for any `υI ∈ S \ u`. -/
def CoarseClassSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) (u : NonemptyUpperSet S) : Set (H_L α) :=
  {ρ ∈ FullStateSpace α |
    (∀ x : S, x ∈ u → ρ ∈ XiIdealSepStateSet α x.1) ∧
    (∀ x : S, x ∉ u → ρ ∉ XiIdealSepStateSet α x.1)}

theorem coarseClassUncorrStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) (u : NonemptyUpperSet S) :
    CoarseClassUncorrStateSet α S u =
      {ρ ∈ FullStateSpace α |
        (∀ x : S, x ∈ u → ρ ∈ XiIdealUncorrStateSet α x.1) ∧
        (∀ x : S, x ∉ u → ρ ∉ XiIdealUncorrStateSet α x.1)} := rfl

theorem coarseClassSepStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) (u : NonemptyUpperSet S) :
    CoarseClassSepStateSet α S u =
      {ρ ∈ FullStateSpace α |
        (∀ x : S, x ∈ u → ρ ∈ XiIdealSepStateSet α x.1) ∧
        (∀ x : S, x ∉ u → ρ ∉ XiIdealSepStateSet α x.1)} := rfl

@[simp, grind =]
theorem mem_coarseClassUncorrStateSet_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) (u : NonemptyUpperSet S) {ρ : H_L α} :
    ρ ∈ CoarseClassUncorrStateSet α S u ↔
      ρ.IsDensityMatrix ∧
        (∀ x : S, x ∈ u → ρ ∈ XiIdealUncorrStateSet α x.1) ∧
        (∀ x : S, x ∉ u → ρ ∉ XiIdealUncorrStateSet α x.1) := Iff.rfl

@[simp, grind =]
theorem mem_coarseClassSepStateSet_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) (u : NonemptyUpperSet S) {ρ : H_L α} :
    ρ ∈ CoarseClassSepStateSet α S u ↔
      ρ.IsDensityMatrix ∧
        (∀ x : S, x ∈ u → ρ ∈ XiIdealSepStateSet α x.1) ∧
        (∀ x : S, x ∉ u → ρ ∉ XiIdealSepStateSet α x.1) := Iff.rfl

/-- Set-difference form of `CoarseClassUncorrStateSet`:
`(\bigcap_{x \in u} \mathcal{D}_{x\text{-unc}}) \setminus
(\bigcup_{x \in S \setminus u} \mathcal{D}_{x\text{-unc}})`. -/
theorem coarseClassUncorrStateSet_eq_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) (u : NonemptyUpperSet S) :
    CoarseClassUncorrStateSet α S u =
      (⋂ x : S, ⋂ (_ : x ∈ u), XiIdealUncorrStateSet α x.1) \
        (⋃ x : S, ⋃ (_ : x ∉ u), XiIdealUncorrStateSet α x.1) := by
  ext ρ
  simp only [mem_coarseClassUncorrStateSet_iff, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion,
    not_exists]
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h1, h2⟩⟩
  obtain ⟨x₀, hx₀⟩ := u.nonempty
  exact xiIdealUncorrStateSet_subset_fullStateSpace α x₀.1 (h1 x₀ hx₀)

/-- Set-difference form of `CoarseClassSepStateSet`:
`(\bigcap_{x \in u} \mathcal{D}_{x\text{-sep}}) \setminus
(\bigcup_{x \in S \setminus u} \mathcal{D}_{x\text{-sep}})`. -/
theorem coarseClassSepStateSet_eq_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) (u : NonemptyUpperSet S) :
    CoarseClassSepStateSet α S u =
      (⋂ x : S, ⋂ (_ : x ∈ u), XiIdealSepStateSet α x.1) \
        (⋃ x : S, ⋃ (_ : x ∉ u), XiIdealSepStateSet α x.1) := by
  ext ρ
  simp only [mem_coarseClassSepStateSet_iff, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion,
    not_exists]
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h1, h2⟩⟩
  obtain ⟨x₀, hx₀⟩ := u.nonempty
  exact xiIdealSepStateSet_subset_fullStateSpace α x₀.1 (h1 x₀ hx₀)

/-- Distinct upper sets index disjoint strict correlation classes. -/
theorem disjoint_coarseClassUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) {u₁ u₂ : NonemptyUpperSet S} (hne : u₁ ≠ u₂) :
    Disjoint (CoarseClassUncorrStateSet α S u₁) (CoarseClassUncorrStateSet α S u₂) := by
  rw [Set.disjoint_left]
  intro ρ h₁ h₂
  apply hne
  ext x
  exact ⟨fun hx1 => by_contra fun hx2 => h₂.2.2 x hx2 (h₁.2.1 x hx1),
    fun hx2 => by_contra fun hx1 => h₁.2.2 x hx1 (h₂.2.1 x hx2)⟩

/-- Distinct upper sets index disjoint strict separability classes. -/
theorem disjoint_coarseClassSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (S : Set (SetPartIdeal L)) {u₁ u₂ : NonemptyUpperSet S} (hne : u₁ ≠ u₂) :
    Disjoint (CoarseClassSepStateSet α S u₁) (CoarseClassSepStateSet α S u₂) := by
  rw [Set.disjoint_left]
  intro ρ h₁ h₂
  apply hne
  ext x
  exact ⟨fun hx1 => by_contra fun hx2 => h₂.2.2 x hx2 (h₁.2.1 x hx1),
    fun hx2 => by_contra fun hx1 => h₁.2.2 x hx1 (h₂.2.1 x hx2)⟩

/-- Whenever `⊤ ∈ S`, the strict correlation classes `CoarseClassUncorrStateSet α S u` cover the
entire state space `FullStateSpace α`. -/
theorem iUnion_coarseClassUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    {S : Set (SetPartIdeal L)} (htop : (⊤ : SetPartIdeal L) ∈ S) :
    (⋃ u : NonemptyUpperSet S, CoarseClassUncorrStateSet α S u) = FullStateSpace α := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun _ _ h => h.1
  · intro ρ hρ
    have hρ_top : ρ ∈ XiIdealUncorrStateSet α ⊤ := by
      rw [mem_xiIdealUncorrStateSet_iff]
      exact ⟨⊤, trivial, (xiUncorrStateSet_top α).symm ▸ hρ⟩
    let uρ : NonemptyUpperSet S :=
      { toUpperSet :=
          { carrier := {x : S | ρ ∈ XiIdealUncorrStateSet α x.1}
            upper' := fun x y hxy hx => xiIdealUncorrStateSet_mono α hxy hx }
        nonempty' := ⟨⟨⊤, htop⟩, hρ_top⟩ }
    exact Set.mem_iUnion.mpr ⟨uρ, hρ, fun _ hx => hx, fun _ hx => hx⟩

/-- Whenever `⊤ ∈ S`, the strict separability classes `CoarseClassSepStateSet α S u` cover the
entire state space `FullStateSpace α`. -/
theorem iUnion_coarseClassSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    {S : Set (SetPartIdeal L)} (htop : (⊤ : SetPartIdeal L) ∈ S) :
    (⋃ u : NonemptyUpperSet S, CoarseClassSepStateSet α S u) = FullStateSpace α := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun _ _ h => h.1
  · intro ρ hρ
    have hρ_top : ρ ∈ XiIdealSepStateSet α ⊤ :=
      xiIdealUncorrStateSet_subset_xiIdealSepStateSet α ⊤
        ((mem_xiIdealUncorrStateSet_iff α ⊤).mpr ⟨⊤, trivial, (xiUncorrStateSet_top α).symm ▸ hρ⟩)
    let uρ : NonemptyUpperSet S :=
      { toUpperSet :=
          { carrier := {x : S | ρ ∈ XiIdealSepStateSet α x.1}
            upper' := fun x y hxy hx => xiIdealSepStateSet_mono α hxy hx }
        nonempty' := ⟨⟨⊤, htop⟩, hρ_top⟩ }
    exact Set.mem_iUnion.mpr ⟨uρ, hρ, fun _ hx => hx, fun _ hx => hx⟩

/-- Operational `LO` conversion hierarchy on `CoarseClassUncorrStateSet` (Section 2.4): if an `LO`
channel maps a state in class `υF` into class `ξF`, then `υF ≤ ξF` (`υF ⊆ ξF`). -/
theorem le_of_lo_coarseClassUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S : Set (SetPartIdeal L)) {υF ξF : NonemptyUpperSet S} {ρ : H_L α}
    (hρ : ρ ∈ CoarseClassUncorrStateSet α S υF)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    (hΦρ : Φ ρ ∈ CoarseClassUncorrStateSet α S ξF) :
    υF ≤ ξF := by
  intro x hx
  have hmem : Φ ρ ∈ XiIdealUncorrStateSet α x.1 :=
    hΦ.mapsTo_xiIdealUncorrStateSet α x.1 (hρ.2.1 x hx)
  exact by_contra fun hnot => hΦρ.2.2 x hnot hmem

/-- Operational `LOCC` conversion hierarchy on `CoarseClassSepStateSet` (Section 2.4): if an `LOCC`
channel (or selective `LOCC` outcome) maps a state in class `υF` into class `ξF`, then
`υF ≤ ξF` (`υF ⊆ ξF`). -/
theorem le_of_locc_coarseClassSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S : Set (SetPartIdeal L)) {υF ξF : NonemptyUpperSet S} {ρ : H_L α}
    (hρ : ρ ∈ CoarseClassSepStateSet α S υF)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    (hΦρ : Φ ρ ∈ CoarseClassSepStateSet α S ξF) :
    υF ≤ ξF := by
  intro x hx
  have hmem : Φ ρ ∈ XiIdealSepStateSet α x.1 :=
    hΦ.mapsTo_xiIdealSepStateSet α x.1 (hρ.2.1 x hx)
  exact by_contra fun hnot => hΦρ.2.2 x hnot hmem

/-- Selective `LOCC` instrument conversion hierarchy on `CoarseClassSepStateSet`: if outcome `ω`
maps a state in class `υF` into class `ξF`, then `υF ≤ ξF`. -/
theorem le_of_locc_postState_coarseClassSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S : Set (SetPartIdeal L)) {υF ξF : NonemptyUpperSet S} {ρ : H_L α}
    (hρ : ρ ∈ CoarseClassSepStateSet α S υF) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ) (ω : Ω)
    (hpost : ℰ.postState ω ρ ∈ CoarseClassSepStateSet α S ξF) :
    υF ≤ ξF := by
  intro x hx
  have hmem : ℰ.postState ω ρ ∈ XiIdealSepStateSet α x.1 :=
    hℰ.postState_mem_xiIdealSepStateSet α x.1 ω (hρ.2.1 x hx)
  exact by_contra fun hnot => hpost.2.2 x hnot hmem

/-! ### Full Level III Strict Classes (Eq. (13a), Eq. (13b)) -/

/-- Level III strict correlation class `\mathcal{C}_{\underline{\boldsymbol{\xi}}\text{-unc}}`
(Eq. (13a)) indexed by `\underline{\boldsymbol{\xi}} \in P_{\mathrm{III}}`. -/
def XiFilterUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξF : SetPartFilter L) : Set (H_L α) :=
  (⋂ (ξI : SetPartIdeal L) (_ : ξI ∈ ξF), XiIdealUncorrStateSet α ξI) \
    (⋃ (υI : SetPartIdeal L) (_ : υI ∉ ξF), XiIdealUncorrStateSet α υI)

/-- Level III strict entanglement/separability class
`\mathcal{C}_{\underline{\boldsymbol{\xi}}\text{-sep}}` (Eq. (13b)) indexed by
`\underline{\boldsymbol{\xi}} \in P_{\mathrm{III}}`. -/
def XiFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξF : SetPartFilter L) : Set (H_L α) :=
  (⋂ (ξI : SetPartIdeal L) (_ : ξI ∈ ξF), XiIdealSepStateSet α ξI) \
    (⋃ (υI : SetPartIdeal L) (_ : υI ∉ ξF), XiIdealSepStateSet α υI)

theorem xiFilterUncorrClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξF : SetPartFilter L) :
    XiFilterUncorrClass α ξF =
      (⋂ (ξI : SetPartIdeal L) (_ : ξI ∈ ξF), XiIdealUncorrStateSet α ξI) \
        (⋃ (υI : SetPartIdeal L) (_ : υI ∉ ξF), XiIdealUncorrStateSet α υI) := rfl

theorem xiFilterSepClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξF : SetPartFilter L) :
    XiFilterSepClass α ξF =
      (⋂ (ξI : SetPartIdeal L) (_ : ξI ∈ ξF), XiIdealSepStateSet α ξI) \
        (⋃ (υI : SetPartIdeal L) (_ : υI ∉ ξF), XiIdealSepStateSet α υI) := rfl

@[simp, grind =]
theorem mem_xiFilterUncorrClass_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξF : SetPartFilter L) {ρ : H_L α} :
    ρ ∈ XiFilterUncorrClass α ξF ↔
      (∀ ξI ∈ ξF, ρ ∈ XiIdealUncorrStateSet α ξI) ∧
        (∀ υI ∉ ξF, ρ ∉ XiIdealUncorrStateSet α υI) := by
  simp [XiFilterUncorrClass]

@[simp, grind =]
theorem mem_xiFilterSepClass_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξF : SetPartFilter L) {ρ : H_L α} :
    ρ ∈ XiFilterSepClass α ξF ↔
      (∀ ξI ∈ ξF, ρ ∈ XiIdealSepStateSet α ξI) ∧
        (∀ υI ∉ ξF, ρ ∉ XiIdealSepStateSet α υI) := by
  simp [XiFilterSepClass]

/-- Second expression in Eq. (13a):
`(\bigcap_{\upsilon \notin \underline{\boldsymbol{\xi}}}
(\mathcal{D} \setminus \mathcal{D}_{\upsilon\text{-unc}})) \cap
(\bigcap_{\xi \in \underline{\boldsymbol{\xi}}} \mathcal{D}_{\xi\text{-unc}})`. -/
theorem xiFilterUncorrClass_eq_inter_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξF : SetPartFilter L) :
    XiFilterUncorrClass α ξF =
      (⋂ (υI : SetPartIdeal L) (_ : υI ∉ ξF), FullStateSpace α \ XiIdealUncorrStateSet α υI) ∩
        (⋂ (ξI : SetPartIdeal L) (_ : ξI ∈ ξF), XiIdealUncorrStateSet α ξI) := by
  ext ρ
  simp only [mem_xiFilterUncorrClass_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun υI hυ => ⟨?_, h2 υI hυ⟩, h1⟩,
    fun ⟨h2, h1⟩ => ⟨h1, fun υI hυ => (h2 υI hυ).2⟩⟩
  exact xiIdealUncorrStateSet_subset_fullStateSpace α ⊤ (h1 ⊤ (NonemptyUpperSet.top_mem ξF))

/-- Second expression in Eq. (13b):
`(\bigcap_{\upsilon \notin \underline{\boldsymbol{\xi}}}
(\mathcal{D} \setminus \mathcal{D}_{\upsilon\text{-sep}})) \cap
(\bigcap_{\xi \in \underline{\boldsymbol{\xi}}} \mathcal{D}_{\xi\text{-sep}})`. -/
theorem xiFilterSepClass_eq_inter_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξF : SetPartFilter L) :
    XiFilterSepClass α ξF =
      (⋂ (υI : SetPartIdeal L) (_ : υI ∉ ξF), FullStateSpace α \ XiIdealSepStateSet α υI) ∩
        (⋂ (ξI : SetPartIdeal L) (_ : ξI ∈ ξF), XiIdealSepStateSet α ξI) := by
  ext ρ
  simp only [mem_xiFilterSepClass_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun υI hυ => ⟨?_, h2 υI hυ⟩, h1⟩,
    fun ⟨h2, h1⟩ => ⟨h1, fun υI hυ => (h2 υI hυ).2⟩⟩
  exact xiIdealSepStateSet_subset_fullStateSpace α ⊤ (h1 ⊤ (NonemptyUpperSet.top_mem ξF))

/-- Distinct Level III filters index pairwise disjoint correlation classes. -/
theorem disjoint_xiFilterUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {ξF₁ ξF₂ : SetPartFilter L} (hne : ξF₁ ≠ ξF₂) :
    Disjoint (XiFilterUncorrClass α ξF₁) (XiFilterUncorrClass α ξF₂) := by
  rw [Set.disjoint_left]
  intro ρ h₁ h₂
  apply hne
  ext ξI
  rw [mem_xiFilterUncorrClass_iff] at h₁ h₂
  exact ⟨fun hx1 => by_contra fun hx2 => h₂.2 ξI hx2 (h₁.1 ξI hx1),
    fun hx2 => by_contra fun hx1 => h₁.2 ξI hx1 (h₂.1 ξI hx2)⟩

/-- Distinct Level III filters index pairwise disjoint entanglement/separability classes. -/
theorem disjoint_xiFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {ξF₁ ξF₂ : SetPartFilter L} (hne : ξF₁ ≠ ξF₂) :
    Disjoint (XiFilterSepClass α ξF₁) (XiFilterSepClass α ξF₂) := by
  rw [Set.disjoint_left]
  intro ρ h₁ h₂
  apply hne
  ext ξI
  rw [mem_xiFilterSepClass_iff] at h₁ h₂
  exact ⟨fun hx1 => by_contra fun hx2 => h₂.2 ξI hx2 (h₁.1 ξI hx1),
    fun hx2 => by_contra fun hx1 => h₁.2 ξI hx1 (h₂.1 ξI hx2)⟩

/-- The Level III correlation classes partition `FullStateSpace α`. -/
theorem iUnion_xiFilterUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] :
    (⋃ ξF : SetPartFilter L, XiFilterUncorrClass α ξF) = FullStateSpace α := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun ξF ρ hρ => ?_
    exact xiIdealUncorrStateSet_subset_fullStateSpace α ⊤
      ((mem_xiFilterUncorrClass_iff α ξF).mp hρ |>.1 ⊤ (NonemptyUpperSet.top_mem ξF))
  · intro ρ hρ
    have hρ_top : ρ ∈ XiIdealUncorrStateSet α ⊤ :=
      (mem_xiIdealUncorrStateSet_iff α ⊤).mpr ⟨⊤, trivial, (xiUncorrStateSet_top α).symm ▸ hρ⟩
    let ξF : SetPartFilter L :=
      { toUpperSet :=
          { carrier := {ξI : SetPartIdeal L | ρ ∈ XiIdealUncorrStateSet α ξI}
            upper' := fun _ _ hle hx => xiIdealUncorrStateSet_mono α hle hx }
        nonempty' := ⟨⊤, hρ_top⟩ }
    exact Set.mem_iUnion.mpr
      ⟨ξF, (mem_xiFilterUncorrClass_iff α ξF).mpr ⟨fun _ h => h, fun _ h => h⟩⟩

/-- The Level III separability/entanglement classes partition `FullStateSpace α`. -/
theorem iUnion_xiFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] :
    (⋃ ξF : SetPartFilter L, XiFilterSepClass α ξF) = FullStateSpace α := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun ξF ρ hρ => ?_
    exact xiIdealSepStateSet_subset_fullStateSpace α ⊤
      ((mem_xiFilterSepClass_iff α ξF).mp hρ |>.1 ⊤ (NonemptyUpperSet.top_mem ξF))
  · intro ρ hρ
    have hρ_top : ρ ∈ XiIdealSepStateSet α ⊤ :=
      xiIdealUncorrStateSet_subset_xiIdealSepStateSet α ⊤
        ((mem_xiIdealUncorrStateSet_iff α ⊤).mpr ⟨⊤, trivial, (xiUncorrStateSet_top α).symm ▸ hρ⟩)
    let ξF : SetPartFilter L :=
      { toUpperSet :=
          { carrier := {ξI : SetPartIdeal L | ρ ∈ XiIdealSepStateSet α ξI}
            upper' := fun _ _ hle hx => xiIdealSepStateSet_mono α hle hx }
        nonempty' := ⟨⊤, hρ_top⟩ }
    exact Set.mem_iUnion.mpr
      ⟨ξF, (mem_xiFilterSepClass_iff α ξF).mpr ⟨fun _ h => h, fun _ h => h⟩⟩

/-- Operational `LO` conversion order restriction on `XiFilterUncorrClass` (Section 2.4): if an `LO`
channel maps a state in `\mathcal{C}_{\underline{\boldsymbol{\upsilon}}\text{-unc}}` into
`\mathcal{C}_{\underline{\boldsymbol{\xi}}\text{-unc}}`, then
`\underline{\boldsymbol{\upsilon}} \preceq \underline{\boldsymbol{\xi}}`. -/
theorem le_of_lo_xiFilterUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {υF ξF : SetPartFilter L} {ρ : H_L α} (hρ : ρ ∈ XiFilterUncorrClass α υF)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    (hΦρ : Φ ρ ∈ XiFilterUncorrClass α ξF) :
    υF ≤ ξF := by
  intro ξI hξI
  rw [mem_xiFilterUncorrClass_iff] at hρ hΦρ
  have hmem := hΦ.mapsTo_xiIdealUncorrStateSet α ξI (hρ.1 ξI hξI)
  exact by_contra fun hnot => hΦρ.2 ξI hnot hmem

/-- Operational `LOCC` conversion order restriction on `XiFilterSepClass` (Section 2.4): if an
`LOCC` channel maps a state in `\mathcal{C}_{\underline{\boldsymbol{\upsilon}}\text{-sep}}` into
`\mathcal{C}_{\underline{\boldsymbol{\xi}}\text{-sep}}`, then
`\underline{\boldsymbol{\upsilon}} \preceq \underline{\boldsymbol{\xi}}`. -/
theorem le_of_locc_xiFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {υF ξF : SetPartFilter L} {ρ : H_L α} (hρ : ρ ∈ XiFilterSepClass α υF)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    (hΦρ : Φ ρ ∈ XiFilterSepClass α ξF) :
    υF ≤ ξF := by
  intro ξI hξI
  rw [mem_xiFilterSepClass_iff] at hρ hΦρ
  have hmem := hΦ.mapsTo_xiIdealSepStateSet α ξI (hρ.1 ξI hξI)
  exact by_contra fun hnot => hΦρ.2 ξI hnot hmem

/-! ### Intersection of Uncorrelated State Sets (`P_{\mathrm{III}*} \cong P_{\mathrm{I}}^\partial`)
-/

/-- Auxiliary marginal factorization across a second partition `ξ₂`: for any subset `X : Finset L`
and any `ξ₂`-product operator `partitionTensor α ξ₂ σ₂` with unit-trace factors, the marginal on `X`
factors over the nonempty intersections `X ∩ Y` (`Y ∈ ξ₂.parts`). -/
private lemma subsystemMarginal_partitionTensor_inter {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ₂ : SetPart L)
    (σ₂ : ∀ Y : ξ₂.parts, H_X α Y.1) (htr₂ : ∀ Y : ξ₂.parts, (σ₂ Y).trace = 1)
    (X : Finset L) (a b : ∀ i : X, α i.1) :
    subsystemMarginal α X (partitionTensor α ξ₂ σ₂) a b =
      ∏ Y : ξ₂.parts,
        if (X ∩ Y.1).Nonempty then
          subsystemMarginal α (X ∩ Y.1) (partitionTensor α ξ₂ σ₂)
            (fun k => a ⟨k.1, (Finset.mem_inter.mp k.2).1⟩)
            (fun k => b ⟨k.1, (Finset.mem_inter.mp k.2).1⟩)
        else 1 := by
  let subCompl (Y : ξ₂.parts) := {k : L // k ∈ Y.1 \ X}
  let eCompl : (∀ j : {j : L // j ∉ X}, α j.1) ≃ (∀ Y : ξ₂.parts, ∀ j : subCompl Y, α j.1) :=
    { toFun := fun τ Y j => τ ⟨j.1, (Finset.mem_sdiff.mp j.2).2⟩
      invFun := fun η j =>
        η ⟨ξ₂.part j.1, ξ₂.part_mem.2 (Finset.mem_univ j.1)⟩
          ⟨j.1, Finset.mem_sdiff.mpr ⟨ξ₂.mem_part_self.2 (Finset.mem_univ j.1), j.2⟩⟩
      left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      right_inv := fun η => funext fun Y => funext fun j => by
        obtain ⟨B, hB⟩ := Y
        obtain ⟨x, hx⟩ := j
        have hpart : ξ₂.part x = B := ξ₂.part_eq_of_mem hB (Finset.mem_sdiff.mp hx).1
        subst hpart
        rfl }
  let mergeY (Y : ξ₂.parts) (u : ∀ i : X, α i.1) (ηY : ∀ j : subCompl Y, α j.1) :
      ∀ k : Y.1, α k.1 :=
    fun k =>
      if hkX : k.1 ∈ X then u ⟨k.1, hkX⟩
      else ηY ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hkX⟩⟩
  have hlhs :
      subsystemMarginal α X (partitionTensor α ξ₂ σ₂) a b =
        ∏ Y : ξ₂.parts, ∑ ηY : (∀ j : subCompl Y, α j.1),
          σ₂ Y (mergeY Y a ηY) (mergeY Y b ηY) := by
    rw [subsystemMarginal_apply]
    have hterm (τ : ∀ j : {j : L // j ∉ X}, α j.1) :
        partitionTensor α ξ₂ σ₂ ((subsystemSplit α X).symm (a, τ))
            ((subsystemSplit α X).symm (b, τ)) =
          ∏ Y : ξ₂.parts, σ₂ Y (mergeY Y a (eCompl τ Y)) (mergeY Y b (eCompl τ Y)) := by
      rw [partitionTensor_apply]
      refine Finset.prod_congr rfl fun Y _ => ?_
      have hsub1 : (fun i : Y.1 => (subsystemSplit α X).symm (a, τ) i.1) =
          mergeY Y a (eCompl τ Y) :=
        funext fun k => by
          by_cases hkX : k.1 ∈ X
          · simp [mergeY, hkX, subsystemSplit_symm_apply_mem α X _ τ hkX]
          · simp [mergeY, hkX, eCompl, subsystemSplit_symm_apply_notMem α X _ τ hkX]
      have hsub2 : (fun i : Y.1 => (subsystemSplit α X).symm (b, τ) i.1) =
          mergeY Y b (eCompl τ Y) :=
        funext fun k => by
          by_cases hkX : k.1 ∈ X
          · simp [mergeY, hkX, subsystemSplit_symm_apply_mem α X _ τ hkX]
          · simp [mergeY, hkX, eCompl, subsystemSplit_symm_apply_notMem α X _ τ hkX]
      rw [hsub1, hsub2]
    simp_rw [hterm]
    trans ∑ η : (∀ Y : ξ₂.parts, ∀ j : subCompl Y, α j.1),
        ∏ Y : ξ₂.parts, σ₂ Y (mergeY Y a (η Y)) (mergeY Y b (η Y))
    · exact Equiv.sum_comp eCompl
        (fun η : ∀ Y : ξ₂.parts, ∀ j : subCompl Y, α j.1 =>
          ∏ Y : ξ₂.parts, σ₂ Y (mergeY Y a (η Y)) (mergeY Y b (η Y)))
    · exact (Fintype.prod_sum fun Y ηY => σ₂ Y (mergeY Y a ηY) (mergeY Y b ηY)).symm
  rw [hlhs]
  refine Finset.prod_congr rfl fun Y _ => ?_
  by_cases hne : (X ∩ Y.1).Nonempty
  · rw [ite_eq_left_iff.mpr fun h => absurd hne h]
    let aXY : ∀ k : (X ∩ Y.1 : Finset L), α k.1 :=
      fun k => a ⟨k.1, (Finset.mem_inter.mp k.2).1⟩
    let bXY : ∀ k : (X ∩ Y.1 : Finset L), α k.1 :=
      fun k => b ⟨k.1, (Finset.mem_inter.mp k.2).1⟩
    let eXY : (∀ j : {j : L // j ∉ X ∩ Y.1}, α j.1) ≃
        (∀ j : subCompl Y, α j.1) × (∀ Y' : {Z : ξ₂.parts // Z ≠ Y}, ∀ k : Y'.1.1, α k.1) :=
      { toFun := fun τ =>
          (fun j => τ ⟨j.1, fun h => (Finset.mem_sdiff.mp j.2).2 (Finset.mem_inter.mp h).1⟩,
           fun Y' k => τ ⟨k.1, fun h =>
             Y'.2 (Subtype.ext (ξ₂.eq_of_mem_parts Y'.1.2 Y.2 k.2 (Finset.mem_inter.mp h).2))⟩)
        invFun := fun p j =>
          if hjY : j.1 ∈ Y.1 then
            p.1 ⟨j.1, Finset.mem_sdiff.mpr ⟨hjY, fun hjX => j.2 (Finset.mem_inter.mpr ⟨hjX, hjY⟩)⟩⟩
          else
            p.2 ⟨⟨ξ₂.part j.1, ξ₂.part_mem.2 (Finset.mem_univ j.1)⟩,
              fun heq => hjY (by
                have hmem := ξ₂.mem_part_self.2 (Finset.mem_univ j.1)
                have heq' : ξ₂.part j.1 = Y.1 := congrArg Subtype.val heq
                rwa [heq'] at hmem)⟩
              ⟨j.1, ξ₂.mem_part_self.2 (Finset.mem_univ j.1)⟩
        left_inv := fun τ => funext fun ⟨x, hx⟩ => by
          by_cases hxY : x ∈ Y.1 <;> simp [hxY]
        right_inv := fun ⟨ηY, ζ⟩ => Prod.ext
          (funext fun ⟨x, hx⟩ => by simp [(Finset.mem_sdiff.mp hx).1])
          (funext fun ⟨⟨B, hB⟩, hneY⟩ => funext fun ⟨x, hxB⟩ => by
            have hx_notY : x ∉ Y.1 := fun hxY =>
              hneY (Subtype.ext (ξ₂.eq_of_mem_parts hB Y.2 hxB hxY))
            have hpart : ξ₂.part x = B := ξ₂.part_eq_of_mem hB hxB
            simp only [hx_notY, ↓reduceDIte]
            have hcast :
                ∀ (P : Finset L) (hP : P = B) (hp : P ∈ ξ₂.parts)
                  (hne' : (⟨P, hp⟩ : ξ₂.parts) ≠ Y) (hxP : x ∈ P),
                  ζ ⟨⟨P, hp⟩, hne'⟩ ⟨x, hxP⟩ = ζ ⟨⟨B, hB⟩, hneY⟩ ⟨x, hxB⟩ := by
              intro P hP _ _ _
              subst hP
              rfl
            exact hcast (ξ₂.part x) hpart _ _ _) }
    rw [subsystemMarginal_apply]
    have hsplit_term (τ : ∀ j : {j : L // j ∉ X ∩ Y.1}, α j.1) :
        partitionTensor α ξ₂ σ₂ ((subsystemSplit α (X ∩ Y.1)).symm (aXY, τ))
            ((subsystemSplit α (X ∩ Y.1)).symm (bXY, τ)) =
          σ₂ Y (mergeY Y a (eXY τ).1) (mergeY Y b (eXY τ).1) *
            ∏ Y' : {Z : ξ₂.parts // Z ≠ Y}, σ₂ Y'.1 ((eXY τ).2 Y') ((eXY τ).2 Y') := by
      rw [partitionTensor_apply, Fintype.prod_eq_mul_prod_subtype_ne _ Y]
      congr 1
      · have harg (u : ∀ i : X, α i.1) (uXY : ∀ k : (X ∩ Y.1 : Finset L), α k.1)
            (hu : ∀ k : (X ∩ Y.1 : Finset L), uXY k = u ⟨k.1, (Finset.mem_inter.mp k.2).1⟩) :
            (fun k : Y.1 => (subsystemSplit α (X ∩ Y.1)).symm (uXY, τ) k.1) =
              mergeY Y u (eXY τ).1 := by
          ext k
          by_cases hkX : k.1 ∈ X
          · have hkXY : k.1 ∈ X ∩ Y.1 := Finset.mem_inter.mpr ⟨hkX, k.2⟩
            rw [subsystemSplit_symm_apply_mem α (X ∩ Y.1) uXY τ hkXY, hu]
            simp [mergeY, hkX]
          · have hk_notXY : k.1 ∉ X ∩ Y.1 := fun h => hkX (Finset.mem_inter.mp h).1
            rw [subsystemSplit_symm_apply_notMem α (X ∩ Y.1) uXY τ hk_notXY]
            simp [mergeY, hkX, eXY]
        rw [harg a aXY (fun _ => rfl), harg b bXY (fun _ => rfl)]
      · refine Finset.prod_congr rfl fun Y' _ => ?_
        have hk_notXY (k : Y'.1.1) : k.1 ∉ X ∩ Y.1 := fun h =>
          Y'.2 (Subtype.ext (ξ₂.eq_of_mem_parts Y'.1.2 Y.2 k.2 (Finset.mem_inter.mp h).2))
        congr 1
        · ext k; exact subsystemSplit_symm_apply_notMem α (X ∩ Y.1) _ τ (hk_notXY k)
        · ext k; exact subsystemSplit_symm_apply_notMem α (X ∩ Y.1) _ τ (hk_notXY k)
    have hsum_split :
        (∑ τ : ∀ j : {j : L // j ∉ X ∩ Y.1}, α j.1,
          partitionTensor α ξ₂ σ₂ ((subsystemSplit α (X ∩ Y.1)).symm (aXY, τ))
            ((subsystemSplit α (X ∩ Y.1)).symm (bXY, τ))) =
          ∑ τ : ∀ j : {j : L // j ∉ X ∩ Y.1}, α j.1,
            σ₂ Y (mergeY Y a (eXY τ).1) (mergeY Y b (eXY τ).1) *
              ∏ Y' : {Z : ξ₂.parts // Z ≠ Y}, σ₂ Y'.1 ((eXY τ).2 Y') ((eXY τ).2 Y') :=
      Finset.sum_congr rfl fun τ _ => hsplit_term τ
    have hcompXY := Equiv.sum_comp eXY
      (fun p : (∀ j : subCompl Y, α j.1) ×
          (∀ Y' : {Z : ξ₂.parts // Z ≠ Y}, ∀ k : Y'.1.1, α k.1) =>
        σ₂ Y (mergeY Y a p.1) (mergeY Y b p.1) *
          ∏ Y' : {Z : ξ₂.parts // Z ≠ Y}, σ₂ Y'.1 (p.2 Y') (p.2 Y'))
    have hprod_sum :
        (∑ p : (∀ j : subCompl Y, α j.1) ×
            (∀ Y' : {Z : ξ₂.parts // Z ≠ Y}, ∀ k : Y'.1.1, α k.1),
          σ₂ Y (mergeY Y a p.1) (mergeY Y b p.1) *
            ∏ Y' : {Z : ξ₂.parts // Z ≠ Y}, σ₂ Y'.1 (p.2 Y') (p.2 Y')) =
          (∑ ηY : ∀ j : subCompl Y, α j.1, σ₂ Y (mergeY Y a ηY) (mergeY Y b ηY)) *
            ∑ ζ : ∀ Y' : {Z : ξ₂.parts // Z ≠ Y}, ∀ k : Y'.1.1, α k.1,
              ∏ Y' : {Z : ξ₂.parts // Z ≠ Y}, σ₂ Y'.1 (ζ Y') (ζ Y') := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hrest_one :
        (∑ ζ : (∀ Y' : {Z : ξ₂.parts // Z ≠ Y}, ∀ k : Y'.1.1, α k.1),
            ∏ Y' : {Z : ξ₂.parts // Z ≠ Y}, σ₂ Y'.1 (ζ Y') (ζ Y')) = 1 := by
      rw [← Fintype.prod_sum (fun (Y' : {Z : ξ₂.parts // Z ≠ Y}) (u : ∀ k : Y'.1.1, α k.1) =>
        σ₂ Y'.1 u u)]
      exact Finset.prod_eq_one fun Y' _ => htr₂ Y'.1
    exact ((hsum_split.trans hcompXY).trans hprod_sum).trans (by rw [hrest_one, mul_one]) |>.symm
  · rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    have hdisj : ∀ k : Y.1, k.1 ∉ X := fun k hkX =>
      hne ⟨k.1, Finset.mem_inter.mpr ⟨hkX, k.2⟩⟩
    let eSub : (∀ j : subCompl Y, α j.1) ≃ (∀ k : Y.1, α k.1) :=
      { toFun := fun ηY k => ηY ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hdisj k⟩⟩
        invFun := fun u j => u ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩
        left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
        right_inv := fun _ => funext fun ⟨_, _⟩ => rfl }
    have hmerge_eq (u : ∀ i : X, α i.1) (ηY : ∀ j : subCompl Y, α j.1) :
        mergeY Y u ηY = eSub ηY := by
      ext k; simp [mergeY, hdisj k, eSub]
    simp_rw [hmerge_eq a, hmerge_eq b]
    rw [Equiv.sum_comp eSub fun v => σ₂ Y v v]
    exact htr₂ Y

/-- **Intersection of uncorrelated state sets** (Section 2.4):
`\mathcal{D}_{\xi_1\text{-unc}} \cap \mathcal{D}_{\xi_2\text{-unc}} =
\mathcal{D}_{(\xi_1 \wedge \xi_2)\text{-unc}}`. -/
theorem xiUncorrStateSet_inf {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ₁ ξ₂ : SetPart L) :
    XiUncorrStateSet α ξ₁ ∩ XiUncorrStateSet α ξ₂ = XiUncorrStateSet α (ξ₁ ⊓ ξ₂) := by
  classical
  apply Set.Subset.antisymm
  · rintro ρ ⟨h₁, h₂⟩
    have hρdm : ρ.IsDensityMatrix := xiUncorrStateSet_subset_fullStateSpace α ξ₁ h₁
    obtain ⟨σ₁, hσ₁_dm, hρ₁⟩ := h₁
    obtain ⟨σ₂, hσ₂_dm, hρ₂⟩ := h₂
    have hmarg₁ (X : ξ₁.parts) : subsystemMarginal α X.1 ρ = σ₁ X := by
      rw [hρ₁]
      exact subsystemMarginal_partitionTensor α ξ₁ σ₁ (fun Z => (hσ₁_dm Z).trace) X.1 X.2
    refine ⟨fun Z => subsystemMarginal α Z.1 ρ,
      fun Z => isDensityMatrix_subsystemMarginal α Z.1 hρdm, ?_⟩
    ext p q
    calc ρ p q
        = ∏ X : ξ₁.parts, subsystemMarginal α X.1 ρ (fun i => p i.1) (fun i => q i.1) := by
          conv_lhs => rw [hρ₁]
          rw [partitionTensor_apply]
          exact Finset.prod_congr rfl fun X _ => by rw [hmarg₁ X]
      _ = ∏ X : ξ₁.parts, ∏ Y : ξ₂.parts,
            if (X.1 ∩ Y.1).Nonempty then
              subsystemMarginal α (X.1 ∩ Y.1) ρ (fun k => p k.1) (fun k => q k.1)
            else 1 := by
          refine Finset.prod_congr rfl fun X _ => ?_
          have h := subsystemMarginal_partitionTensor_inter α ξ₂ σ₂
            (fun Y => (hσ₂_dm Y).trace) X.1 (fun i => p i.1) (fun i => q i.1)
          conv_lhs => rw [hρ₂]
          rw [h]
          refine Finset.prod_congr rfl fun Y _ => ?_
          by_cases hne : (X.1 ∩ Y.1).Nonempty
          · rw [ite_eq_left_iff.mpr fun h0 => absurd hne h0,
              ite_eq_left_iff.mpr fun h0 => absurd hne h0, hρ₂]
          · rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hne,
              ite_eq_right_iff.mpr fun h0 => absurd h0 hne]
      _ = ∏ xy ∈ (Finset.univ : Finset (ξ₁.parts × ξ₂.parts)),
            if (xy.1.1 ∩ xy.2.1).Nonempty then
              subsystemMarginal α (xy.1.1 ∩ xy.2.1) ρ (fun k => p k.1) (fun k => q k.1)
            else 1 := by
          rw [← Finset.univ_product_univ, Finset.prod_product]
      _ = ∏ Z : (ξ₁ ⊓ ξ₂).parts,
            subsystemMarginal α Z.1 ρ (fun k => p k.1) (fun k => q k.1) := by
          let S_ne : Finset (ξ₁.parts × ξ₂.parts) :=
            Finset.univ.filter fun xy => (xy.1.1 ∩ xy.2.1).Nonempty
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun xy : ξ₁.parts × ξ₂.parts => (xy.1.1 ∩ xy.2.1).Nonempty)]
          have htriv :
              (∏ xy ∈ Finset.univ.filter
                  (fun xy : ξ₁.parts × ξ₂.parts => ¬ (xy.1.1 ∩ xy.2.1).Nonempty),
                if (xy.1.1 ∩ xy.2.1).Nonempty then
                  subsystemMarginal α (xy.1.1 ∩ xy.2.1) ρ (fun k => p k.1) (fun k => q k.1)
                else 1) = 1 :=
            Finset.prod_eq_one fun xy hxy => by
              have hn := (Finset.mem_filter.mp hxy).2
              exact ite_eq_right_iff.mpr fun h => absurd h hn
          rw [htriv, mul_one]
          refine Finset.prod_bij
            (fun (xy : ξ₁.parts × ξ₂.parts) (hxy : xy ∈ S_ne) =>
              (⟨xy.1.1 ∩ xy.2.1, by
                have hne : xy.1.1 ⊓ xy.2.1 ≠ ⊥ :=
                  Finset.nonempty_iff_ne_empty.mp (Finset.mem_filter.mp hxy).2
                rw [Finpartition.parts_inf]
                exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr
                  ⟨(xy.1.1, xy.2.1), Finset.mem_product.mpr ⟨xy.1.2, xy.2.2⟩, rfl⟩⟩⟩ :
                (ξ₁ ⊓ ξ₂).parts))
            (fun _ _ => Finset.mem_univ _)
            (fun xy₁ h₁' xy₂ h₂' heq => by
              have hval : xy₁.1.1 ∩ xy₁.2.1 = xy₂.1.1 ∩ xy₂.2.1 := congrArg Subtype.val heq
              obtain ⟨x, hx⟩ := (Finset.mem_filter.mp h₁').2
              have hx2 : x ∈ xy₂.1.1 ∩ xy₂.2.1 := hval ▸ hx
              exact Prod.ext
                (Subtype.ext (ξ₁.eq_of_mem_parts xy₁.1.2 xy₂.1.2
                  (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx2).1))
                (Subtype.ext (ξ₂.eq_of_mem_parts xy₁.2.2 xy₂.2.2
                  (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx2).2)))
            (fun Z _ => by
              have hZ := Z.2
              have hZ' : Z.1 ∈
                  ((ξ₁.parts ×ˢ ξ₂.parts).image fun bc : Finset L × Finset L => bc.1 ⊓ bc.2).erase
                    ⊥ := by
                simpa [Finpartition.parts_inf] using hZ
              rw [Finset.mem_erase, Finset.mem_image] at hZ'
              obtain ⟨hne, ⟨A, B⟩, hAB, heq⟩ := hZ'
              rw [Finset.mem_product] at hAB
              have hne' : (A ∩ B).Nonempty := Finset.nonempty_iff_ne_empty.mpr (heq.symm ▸ hne)
              exact ⟨(⟨A, hAB.1⟩, ⟨B, hAB.2⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩, Subtype.ext heq⟩)
            (fun xy hxy => by
              have hne := (Finset.mem_filter.mp hxy).2
              exact ite_eq_left_iff.mpr fun h => absurd hne h)
      _ = partitionTensor α (ξ₁ ⊓ ξ₂) (fun Z => subsystemMarginal α Z.1 ρ) p q := by
          rw [partitionTensor_apply]
  · intro ρ hρ
    exact ⟨xiUncorrStateSet_mono α inf_le_left hρ, xiUncorrStateSet_mono α inf_le_right hρ⟩

/-- Finite-finset infimum extension of `xiUncorrStateSet_inf`: for any nonempty
`S : Finset (SetPart L)` and `ρ`, `ρ` is `ξ`-uncorrelated for all `ξ ∈ S` iff `ρ` is
`(S.inf' hS id)`-uncorrelated. -/
theorem mem_xiUncorrStateSet_finsetInf {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    {S : Finset (SetPart L)} (hS : S.Nonempty) {ρ : H_L α} :
    (∀ ξ ∈ S, ρ ∈ XiUncorrStateSet α ξ) ↔ ρ ∈ XiUncorrStateSet α (S.inf' hS id) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hTe : T.Nonempty
    · rw [Finset.inf'_insert hTe id]
      change (∀ ξ ∈ insert a T, ρ ∈ XiUncorrStateSet α ξ) ↔
        ρ ∈ XiUncorrStateSet α (a ⊓ T.inf' hTe id)
      rw [← xiUncorrStateSet_inf α a (T.inf' hTe id), Set.mem_inter_iff,
        Finset.forall_mem_insert, ih hTe]
    · rcases Finset.not_nonempty_iff_eq_empty.mp hTe with rfl
      simp

/-- The unique finest partition `finestUncorrPart α ρ : SetPart L` with respect to which a quantum
state `ρ` is uncorrelated (equal to `⊤` if `ρ` is not a density matrix). -/
noncomputable def finestUncorrPart {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ρ : H_L α) : SetPart L :=
  let S : Finset (SetPart L) :=
    @Finset.filter (SetPart L) (fun ξ => ρ ∈ XiUncorrStateSet α ξ) (Classical.decPred _) Finset.univ
  if hS : S.Nonempty then S.inf' hS id else ⊤

/-- Exact universal property of `finestUncorrPart α ρ`: for every density matrix `ρ` and every
set partition `ξ : SetPart L`, `ρ ∈ XiUncorrStateSet α ξ ↔ finestUncorrPart α ρ ≤ ξ`. -/
theorem mem_xiUncorrStateSet_iff_finestUncorrPart_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {ρ : H_L α} (hρ : ρ.IsDensityMatrix) (ξ : SetPart L) :
    ρ ∈ XiUncorrStateSet α ξ ↔ finestUncorrPart α ρ ≤ ξ := by
  let S : Finset (SetPart L) :=
    @Finset.filter (SetPart L) (fun ζ => ρ ∈ XiUncorrStateSet α ζ) (Classical.decPred _) Finset.univ
  have hρ_top : ρ ∈ XiUncorrStateSet α ⊤ := by
    rw [xiUncorrStateSet_top α]
    exact hρ
  have htop_mem : (⊤ : SetPart L) ∈ S :=
    @Finset.mem_filter (SetPart L) (fun ζ => ρ ∈ XiUncorrStateSet α ζ) (Classical.decPred _)
      Finset.univ ⊤ |>.mpr ⟨Finset.mem_univ ⊤, hρ_top⟩
  have hS : S.Nonempty := ⟨⊤, htop_mem⟩
  have hdef : finestUncorrPart α ρ = S.inf' hS id := dite_eq_left hS
  rw [hdef]
  have hmin_mem : ρ ∈ XiUncorrStateSet α (S.inf' hS id) :=
    (mem_xiUncorrStateSet_finsetInf α hS).mp fun ζ hζ =>
      (@Finset.mem_filter (SetPart L) (fun ζ => ρ ∈ XiUncorrStateSet α ζ) (Classical.decPred _)
        Finset.univ ζ).mp hζ |>.2
  refine ⟨fun hξ => Finset.inf'_le id ?_, fun hle => xiUncorrStateSet_mono α hle hmin_mem⟩
  exact (@Finset.mem_filter (SetPart L) (fun ζ => ρ ∈ XiUncorrStateSet α ζ) (Classical.decPred _)
    Finset.univ ξ).mpr ⟨Finset.mem_univ ξ, hξ⟩

/-- Every density matrix `ρ` belongs to the principal strict correlation class
`XiFilterUncorrClass α (strictUncorrFilter (finestUncorrPart α ρ))` (Section 2.4). -/
theorem mem_xiFilterUncorrClass_strictUncorrFilter_finestUncorrPart
    {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    ρ ∈ XiFilterUncorrClass α (strictUncorrFilter (finestUncorrPart α ρ)) := by
  rw [mem_xiFilterUncorrClass_iff]
  constructor
  · intro ξI hξI
    rw [mem_strictUncorrFilter_iff] at hξI
    have hmem_ξ₀ : finestUncorrPart α ρ ∈ ξI :=
      hξI (NonemptyLowerSet.mem_principalLower_iff.mpr le_rfl)
    exact (mem_xiIdealUncorrStateSet_iff α ξI).mpr
      ⟨finestUncorrPart α ρ, hmem_ξ₀,
        (mem_xiUncorrStateSet_iff_finestUncorrPart_le α hρ _).mpr le_rfl⟩
  · intro υI hυI hmem
    apply hυI
    rw [mem_strictUncorrFilter_iff]
    obtain ⟨ξ, hξ, hρ_ξ⟩ := (mem_xiIdealUncorrStateSet_iff α υI).mp hmem
    have hle := (mem_xiUncorrStateSet_iff_finestUncorrPart_le α hρ ξ).mp hρ_ξ
    intro ζ hζ
    exact υI.lower ((NonemptyLowerSet.mem_principalLower_iff.mp hζ).trans hle) hξ

/-- When every subsystem is nontrivial (`∀ i, Nontrivial (α i)`), for every partition
`ξ : SetPart L` the strict correlation class `XiFilterUncorrClass α (strictUncorrFilter ξ)` is
nonempty (witnessed by `blockGHZProductState α a₀ a₁ ξ`). -/
theorem xiFilterUncorrClass_strictUncorrFilter_nonempty {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (ξ : SetPart L) :
    (XiFilterUncorrClass α (strictUncorrFilter ξ)).Nonempty := by
  classical
  have hex (i : L) : ∃ p : α i × α i, p.1 ≠ p.2 :=
    let ⟨x, y, hxy⟩ := exists_pair_ne (α i)
    ⟨(x, y), hxy⟩
  choose pairs hpairs using hex
  let a₀ : ∀ i : L, α i := fun i => (pairs i).1
  let a₁ : ∀ i : L, α i := fun i => (pairs i).2
  have ha : ∀ i : L, a₀ i ≠ a₁ i := hpairs
  let π := blockGHZProductState α a₀ a₁ ξ
  obtain ⟨hπ_pure, hπ_mem⟩ := isPureState_and_mem_blockGHZProductState α ha ξ
  have hfinest : finestUncorrPart α π = ξ := by
    apply le_antisymm
    · exact (mem_xiUncorrStateSet_iff_finestUncorrPart_le α hπ_pure.isDensityMatrix ξ).mp hπ_mem
    · exact le_of_blockGHZProductState_mem_xiUncorrStateSet α ha
        ((mem_xiUncorrStateSet_iff_finestUncorrPart_le α hπ_pure.isDensityMatrix _).mpr le_rfl)
  refine ⟨π, ?_⟩
  rw [← hfinest]
  exact mem_xiFilterUncorrClass_strictUncorrFilter_finestUncorrPart α hπ_pure.isDensityMatrix

/-- **Simplification of strict correlation classes**
(`P_{\mathrm{III}*} \cong (P_{\mathrm{I}})^\partial`, Section 2.4): when every elementary
subsystem has dimension `≥ 2`, a Level III correlation class
`\mathcal{C}_{\underline{\boldsymbol{\xi}}\text{-unc}}` is nonempty if and only if
`\underline{\boldsymbol{\xi}} = \uparrow\{\downarrow\{\xi\}\}` (`strictUncorrFilter ξ`) for a
(unique) set partition `ξ : SetPart L`. -/
theorem nonempty_xiFilterUncorrClass_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (ξF : SetPartFilter L) :
    (XiFilterUncorrClass α ξF).Nonempty ↔ ∃ ξ : SetPart L, ξF = strictUncorrFilter ξ := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have hρdm : ρ.IsDensityMatrix :=
      xiIdealUncorrStateSet_subset_fullStateSpace α ⊤
        ((mem_xiFilterUncorrClass_iff α ξF).mp hρ |>.1 ⊤ (NonemptyUpperSet.top_mem ξF))
    let ξ₀ := finestUncorrPart α ρ
    have hρ₀ := mem_xiFilterUncorrClass_strictUncorrFilter_finestUncorrPart α hρdm
    refine ⟨ξ₀, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_xiFilterUncorrClass α hne) hρ hρ₀
  · rintro ⟨ξ, rfl⟩
    exact xiFilterUncorrClass_strictUncorrFilter_nonempty α ξ

end StrictCorrelationClasses

end Papers.arxiv_1906_10798
